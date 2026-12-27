import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9445818464107210014928) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 53332287348821)) (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 2064391) (lf 58827026554915) (lf 58827026554915)) (lf 5033746499) (lf 53332690034719)) (node (node (lf 100615985504407) (lf 3375401) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622121) (lf 123157382692916) (lf 35737416622121) (lf 35737416622121)) (lf 128107668971721) (lf 15638257831)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719541) (lf 128657222615126) (lf 106115288719541) (lf 106115288719541)) (lf 14966972615) (lf 132507057873125))) (node (node (node (lf 303109) (lf 2040039) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 12885426181) (lf 1368103) (lf 1368103)) (lf 4228341815) (lf 136903762043081)) (node (node (lf 1204243) (lf 3178765) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 15033171985) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 84122774184073) (lf 3473717) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084346957107568115856) (lf 128655075131446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206509478091) (lf 132506789404841)) (node (node (lf 12819112095) (lf 3440987) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184537) (lf 16913268832) (lf 136902151184537) (lf 136902151184537)) (lf 123709085556937) (lf 9298240007368016167116))) (node (node (node (lf 79790579942186610048679940) (lf 141304224653501) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 16107217008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1581121) (lf 9150593986187843141784)) (node (node (lf 29139004497941) (lf 3227925) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 105563317338136) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 141302345441441)) (node (node (lf 50029859676187) (lf 3350935) (lf 50029859676187) (lf 50029859676187)) (node (lf 93091568025198314593337380) (lf 109964048269376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6241787981) (lf 8855486620552901755048)) (node (node (lf 87045020344130017658339344) (lf 3457381) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584825526706189451290) (lf 1744981) (lf 132507192090831))) (node (node (node (lf 1417361) (lf 8657838145) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 14227767303) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744801) (lf 122060489179290)) (node (node (lf 7822122132367603810436) (lf 3522845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 107598678076773038304280644)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437233557518980268054) (lf 128656283091016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6376005711) (lf 130307900137643)) (node (node (lf 3422871587) (lf 3482023) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 14295793812) (lf 62129722695761)))) (node (node (node (node (lf 1335429) (lf 9445818464106941382832) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 3539327) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 53332287348761)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 12080783412) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 6510338127)) (node (node (lf 6715326495144419672198) (lf 3195179) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 12684861589) (lf 3424597) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719513) (lf 123159932829786) (lf 106115288719513) (lf 106115288719513)) (lf 1712209) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 1892535) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 14228168788) (lf 30239724199971) (lf 30239724199971)) (lf 4228309023) (lf 136904298930389)) (node (node (lf 5570207763) (lf 3293453) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 1884177) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 53332689952801)) (node (node (lf 101715094446217) (lf 3408183) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857203) (lf 105565599039546) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 136905372803301)) (node (node (lf 14966579355) (lf 3277149) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405433594008) (lf 16644866148) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8855378520966094717072) (lf 9298226494919463764140))) (node (node (node (lf 6198790635083801870468) (lf 140754468831420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 1187847) (lf 26940786663461) (lf 26940786663461)) (lf 96718788228421268288241712) (lf 51133398212635)) (node (node (lf 83418980732527781374738436) (lf 3211543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 119856968712216) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 1153045214564843680)) (node (node (lf 50031738707987) (lf 3473729) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568025198314593222676) (lf 123158187999296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315628109) (lf 61030211084387)) (node (node (lf 123708011454623) (lf 3211625) (lf 123708011454623) (lf 123708011454623)) (lf 103916399583387) (lf 48933972254741) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 141304224751809) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 14630469639) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728417) (lf 53332555817037)) (node (node (lf 30238247673875) (lf 3277089) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 125355600674856) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 107598678076771388835266596)) (node (node (lf 2214830107) (lf 3457353) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552431766) (lf 119860995244116) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 1071986469458493610)) (node (node (lf 87650737709102135901454371) (lf 3391859) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658630518499183001628) (lf 48934106488855) (lf 111225898279995991730552880)))) (node (node (node (node (lf 1597575) (lf 958515) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 10200743941) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 53332287234073)) (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 12885426193) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 6376087631)) (node (node (lf 18143619768341) (lf 3457327) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 105565330604086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829174317131) (lf 62129453998121)) (node (node (lf 2214846487) (lf 3359063) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703145) (lf 131956025983066) (lf 106115288703145) (lf 106115288703145)) (lf 53331750395977) (lf 139104127639725))) (node (node (node (lf 319495) (lf 17249018073) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 14630821978) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372719) (lf 136903762026649)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 16107315312) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 106390194929471084095471648)) (node (node (lf 6789122479188201341064) (lf 3522871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 119859250413626) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 1318945) (lf 3375457) (lf 1318945) (lf 1318945)) (node (lf 34638710399019) (lf 2031846) (lf 34638710399019) (lf 34638710399019)) (lf 6107603027) (lf 62129856929871))) (node (node (node (lf 368657) (lf 210015311741022) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 12080021511) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96718788228420168508112928) (lf 12765570287955625000986)) (node (node (lf 99516339626131) (lf 3490073) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 128653061865496) (lf 3288719403) (lf 3288719403)) (lf 12027664488512300269574) (lf 6778806339)) (node (node (lf 87421711769747) (lf 3391811) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366442524820) (lf 131954281152576) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 59930564976683)) (node (node (lf 123708011454617) (lf 3506539) (lf 123708011454617) (lf 123708011454617)) (lf 103366643761306) (lf 102762974726248130400632852) (lf 1080995317913600174))) (node (node (node (lf 253959) (lf 141303956250849) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 15301927012) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 53332555767885)) (node (node (lf 47832447000599) (lf 3178789) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 16912810024) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877828) (lf 128108474179749)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813337) (lf 128657088397396) (lf 31339772813337) (lf 31339772813337)) (lf 100949364644900102929465414) (lf 62129722712165)) (node (node (lf 93469629776035) (lf 3539315) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472891) (lf 12617969311018801217558) (lf 132507192074417)))) (node (node (node (node (lf 873787397950718084) (lf 1666395640378834994) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 12080685108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211743) (lf 119311441764505)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 14362001425) (lf 129205167055019) (lf 129205167055019)) (lf 55531042021443) (lf 105784551419033653416149022)) (node (node (lf 84628054252200188107210772) (lf 3309873) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 119858981978166) (lf 132503030849705) (lf 132503030849705)) (lf 58829979607107) (lf 128108608659657)) (node (node (lf 6375596059) (lf 3490135) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280873) (lf 15436873824) (lf 136901614280873) (lf 136901614280873)) (lf 101553310987325458780586000) (lf 139104396091597))) (node (node (node (lf 1368199) (lf 16711884985) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 1884165) (lf 127005875314855) (lf 127005875314855)) (lf 864796144299327646) (lf 136903761928345)) (node (node (lf 1220629) (lf 3391763) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 7969822190145161576584) (lf 3522875) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579221) (lf 128655343566906) (lf 31339638579221) (lf 31339638579221)) (lf 5436448843) (lf 132506789159081)) (node (node (lf 35736342732825) (lf 3514795) (lf 35736342732825) (lf 35736342732825)) (node (lf 32439015923739) (lf 16913350762) (lf 32439015923739) (lf 32439015923739)) (lf 5839151171) (lf 7449960527))) (node (node (node (lf 630813) (lf 210014103650366) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 12482723847) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 117108525703317) (lf 3244315) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 98967321215016) (lf 4228243499) (lf 4228243499)) (lf 118211393167559) (lf 1876069)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (lf 1062963875027697860) (lf 13355938164705535279146)) (node (node (lf 2617548835) (lf 3375473) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 119311307415701) (lf 62129856946257))) (node (node (node (lf 9961593105864873607174) (lf 1157563659344281824) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 16107044871) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 1826911)) (node (node (lf 84022336846697872777953286) (lf 3162407) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 127558718357668)) (node (node (lf 6241361941) (lf 3375437) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 119861129461846) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 59930565189677)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 14967054551) (lf 132507057660081))))) (node (node (node (node (node (lf 286739) (lf 9445818464107210014896) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472877) (lf 48934106603593)) (node (node (lf 1433735) (lf 3195139) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 2064519) (lf 58827831894059) (lf 58827831894059)) (lf 6644359235) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 3424553) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 125356405981236) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974313) (lf 131955757547606) (lf 101717107974313) (lf 101717107974313)) (lf 16040714439) (lf 139104396091627))) (node (node (node (lf 565253) (lf 2040023) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 12885991488) (lf 25841275035683) (lf 25841275035683)) (lf 4228341807) (lf 119311441666201)) (node (node (lf 1543675923) (lf 3195149) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 15033573472) (lf 3288703019) (lf 3288703019)) (lf 97926090784102505085681668) (lf 122610245099679)) (node (node (lf 101715094462613) (lf 3506485) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855234388183685070992) (lf 131953610063926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410282221763) (lf 136904835915977)) (node (node (lf 14966595743) (lf 3490139) (lf 14966595743) (lf 14966595743)) (node (lf 136901614182553) (lf 15436906596) (lf 136901614182553) (lf 136901614182553)) (lf 132505178579145) (lf 9298240007368016167084))) (node (node (node (lf 79791760533807327459983364) (lf 17181941996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 2031621) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356162593) (lf 1794139)) (node (node (lf 46732801155093) (lf 3277077) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 109961363914776) (lf 12685025453) (lf 12685025453)) (lf 8412670172896167501956) (lf 1153045214564909264)) (node (node (lf 32437539397651) (lf 3375425) (lf 32437539397651) (lf 32437539397651)) (node (lf 93091568025198314593337364) (lf 116561118134336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7315529805) (lf 9150634525732254580904)) (node (node (lf 87046200935750735069642768) (lf 3506533) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11584834533905444192282) (lf 51132995624981) (lf 132507192090799))) (node (node (node (lf 1417373) (lf 70926084087873) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 14228185172) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 14698496154)) (node (node (lf 7822230220957683957892) (lf 3178785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91277957943850287122169894) (lf 117659019165736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8486466157489772093574) (lf 107598678076773038304280612)) (node (node (lf 837756402579759250) (lf 3375433) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579116744491030) (lf 131954818023496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449747535) (lf 131407411765419)) (node (node (lf 6644097059) (lf 3506545) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 118761551593620) (lf 111225898279995991999184976)))) (node (node (node (node (lf 1597573) (lf 9445818463007429755056) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1089543) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 48934106505241)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 12215001142) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 6510338079)) (node (node (lf 7896026205551489900678) (lf 3260715) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446957) (lf 16644472884) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443769480) (lf 62129454227529)) (node (node (lf 846764701413228692) (lf 3473749) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136902151184567) (lf 125358956118106) (lf 136902151184567) (lf 136902151184567)) (lf 53331750412361) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 1761463) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 14362001413) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115691405495) (lf 123709622493337)) (node (node (lf 1812127763) (lf 3326221) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 1884305) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 53332555735073)) (node (node (lf 119307280490633) (lf 3424567) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187619) (lf 109963645616186) (lf 3557187619) (lf 3557187619)) (lf 129206509461699) (lf 132506789388489)) (node (node (lf 12819095703) (lf 3342685) (lf 12819095703) (lf 12819095703)) (node (lf 9150418326558640242840) (lf 16913301604) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8855446076609906966672) (lf 9298240007367613317292))) (node (node (node (lf 7379382255801213173892) (lf 16980476092) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241189) (lf 1187975) (lf 57727112241189) (lf 57727112241189)) (lf 96718788228421268288241696) (lf 52232909905995)) (node (node (lf 86321931657363) (lf 3227927) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 123155503644696) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 9445746397715736690848)) (node (node (lf 10404224882845128286226) (lf 3506497) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447573) (lf 125357211287616) (lf 103916265447573) (lf 103916265447573)) (lf 100344827939109294114947140) (lf 61030211084363)) (node (node (lf 106113677893785) (lf 3359083) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637226) (lf 64327672045589) (lf 131407411994799))) (node (node (node (lf 253969) (lf 141304224686305) (lf 253969) (lf 253969)) (node (lf 128104984289417) (lf 15033171975) (lf 128104984289417) (lf 128104984289417)) (lf 141300197630113) (lf 53332555816989)) (node (node (lf 47830433718291) (lf 3391779) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 15436415016) (lf 16040468655) (lf 16040468655)) (lf 57729259987013) (lf 107598678076773038304034852)) (node (node (lf 1946378261) (lf 3490121) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 129758144315562)) (node (node (lf 11208532131) (lf 3424627) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 52232641470487) (lf 111225898279994892218925104)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 10201636888) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 123709622509781)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 12886089792) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 6376087583)) (node (node (lf 48929945346069) (lf 3178801) (lf 48929945346069) (lf 48929945346069)) (node (lf 91882494649641645356941328) (lf 109963377180726) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 58829979623499) (lf 1621353596925313064)) (node (node (lf 4228128799) (lf 3408215) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 16644784218) (lf 106115288703129) (lf 106115288703129)) (lf 62127843418185) (lf 139104396091621))) (node (node (node (lf 581639) (lf 17249018041) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 15033171973) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 136904298930377)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 2031633) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 106390194929471083827036192)) (node (node (lf 7969714099905612644488) (lf 3359035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405331) (lf 123157785346106) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 35736342749209) (lf 3408225) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638710399003) (lf 2064614) (lf 34638710399003) (lf 34638710399003)) (lf 5704933443) (lf 62129856929839))) (node (node (node (lf 630801) (lf 210015311740990) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 12080701492) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691421881) (lf 12765570287955624935450)) (node (node (lf 117108525670547) (lf 3522841) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 102815008792731) (lf 3424579) (lf 102815008792731) (lf 102815008792731)) (node (lf 101167217803412) (lf 16644571200) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 61030076604459)) (node (node (lf 7084274890716363292816) (lf 3342701) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466155389082) (lf 102762974708232082422267924) (lf 1080995317645164718))) (node (node (node (lf 385055) (lf 141303956250817) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 1884167) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 53332555767837)) (node (node (lf 30238650327059) (lf 3195173) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485861384) (lf 130307497435301)) (node (node (lf 4093911069) (lf 3260747) (lf 4093911069) (lf 4093911069)) (node (lf 35737953558569) (lf 131955623329876) (lf 35737953558569) (lf 35737953558569)) (lf 14027448523) (lf 62129722712141)) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 12617996333166656798742) (lf 141303419347177)))) (node (node (node (node (lf 1089541) (lf 7852564565) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 12214255621) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592311) (lf 123709622509769)) (node (node (lf 1319057) (lf 3178761) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 14362484822) (lf 129205167022243) (lf 129205167022243)) (lf 46734412161093) (lf 123710025195735)) (node (node (lf 84628054252196339615170568) (lf 3375413) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751766697) (lf 123157516910646) (lf 106114751766697) (lf 106114751766697)) (lf 12175256455500821782594) (lf 128108608659625)) (node (node (lf 4228112407) (lf 3539287) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 128657893703776) (lf 136901614280857) (lf 136901614280857)) (lf 101553901283135817486237712) (lf 139104396091565))) (node (node (node (lf 1630343) (lf 141303956185305) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 1884293) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299262110) (lf 9150593986187843240136)) (node (node (lf 29138736029715) (lf 3424531) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 123710025113761)) (node (node (lf 7969822190145161560200) (lf 3195197) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834773) (lf 131953878499386) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 136904835670185)) (node (node (lf 53328528777241) (lf 3375461) (lf 53328528777241) (lf 53328528777241)) (node (lf 11584834534455804051498) (lf 16644964464) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5839151123) (lf 7449960495))) (node (node (node (lf 630829) (lf 2105473) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 12885426183) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389105) (lf 14899962058)) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 100066832859176) (lf 7449468971) (lf 7449468971)) (lf 127007486189767) (lf 57731139264581)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930775) (lf 123158724870216) (lf 34638441930775) (lf 34638441930775)) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 2885984291) (lf 3408241) (lf 2885984291) (lf 2885984291)) (lf 35738222026781) (lf 14497259716) (lf 62129856946225))) (node (node (node (lf 1302673) (lf 1157563658807279808) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 16107233392) (lf 32438747504683) (lf 32438747504683)) (lf 4765294659) (lf 53332690034775)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 129757741613220)) (node (node (lf 6241624093) (lf 3457359) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542169) (lf 123159664394326) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 62129722662989)) (node (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 122609976533143) (lf 141303419314385))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8892402629997261095088) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3473791) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472861) (lf 48934106603545)) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 10201735192) (lf 58827831861283) (lf 58827831861283)) (lf 6644392003) (lf 6510338135)) (node (node (lf 118209782161559) (lf 3457321) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446959) (lf 15436513332) (lf 62126769446959) (lf 62126769446959)) (lf 7969930299079227113608) (lf 15503777959)) (node (node (lf 10805813397) (lf 3375445) (lf 10805813397) (lf 10805813397)) (node (lf 101717107974297) (lf 16644751446) (lf 101717107974297) (lf 101717107974297)) (lf 16040845519) (lf 132507057873101))) (node (node (node (lf 1122437) (lf 2039991) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 13422862408) (lf 30239321546787) (lf 30239321546787)) (lf 4228341791) (lf 136903762043033)) (node (node (lf 1812111379) (lf 3244301) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 1008928926440472734)) (node (node (lf 119307280507029) (lf 3522869) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497320592) (lf 16644489270) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 10671579287) (lf 3178845) (lf 10671579287) (lf 10671579287)) (node (lf 7084382990303170461848) (lf 128658162139236) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132506252353737) (lf 8855504637150434525356))) (node (node (node (lf 79791760605864921497911300) (lf 140754468831420) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 2031749) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738221944865) (lf 51133398278219)) (node (node (lf 46732801187861) (lf 3326229) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 1013431976446263456)) (node (node (lf 50031738724379) (lf 3408193) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568007182266614972436) (lf 117660629778496) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 6241755205) (lf 9150666052578913616040)) (node (node (lf 106113677910169) (lf 3539301) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559979) (lf 46734814781461) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 141304224751857) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 14362001415) (lf 101716168319113) (lf 101716168319113)) (lf 141300197728441) (lf 122060489179290)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 119858042454056) (lf 11879702699) (lf 11879702699)) (lf 8486466157489704943750) (lf 107598382910851810972958756)) (node (node (lf 981871590655615122) (lf 3408201) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819308727) (lf 16644636744) (lf 12819308727) (lf 12819308727)) (lf 5302214727) (lf 130857723322570)) (node (node (lf 3422904355) (lf 3539313) (lf 3422904355) (lf 3422904355)) (lf 11658630518499585654812) (lf 1761367) (lf 111225898279995991999184944)))) (node (node (node (node (lf 1204359) (lf 958563) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 1089553) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 53332287332425)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 12482723857) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 6376087639)) (node (node (lf 7896026205551422750854) (lf 3309867) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446953) (lf 16912908340) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443753096) (lf 62129454227497)) (node (node (lf 1302559) (lf 3490133) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 15436824666) (lf 101717107875993) (lf 101717107875993)) (lf 62127843434569) (lf 130307900350637))) (node (node (node (lf 73735) (lf 136354878636214) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 14362386518) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691405487) (lf 136903762026697)) (node (node (lf 3422740499) (lf 3162383) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 15704662122) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 106390194929471084095537232)) (node (node (lf 119309428007061) (lf 3473719) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 129207314800843) (lf 132506789388457)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433495704) (lf 15705358442) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855446076609906933904) (lf 1957999))) (node (node (node (lf 7379454313395251101828) (lf 140754468831420) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339370061861) (lf 10201653272) (lf 31339370061861) (lf 31339370061861)) (lf 96718788228421268288176160) (lf 50033349713947)) (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 125354526933016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834057990211) (lf 1153045214162190496)) (node (node (lf 10404368998033204142098) (lf 3522881) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 15436611648) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 61030211084331)) (node (node (lf 123705863938201) (lf 3391851) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637210) (lf 102762974726248130400632900) (lf 1080995317913796814))) (node (node (node (lf 385041) (lf 141304224686273) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 15033491552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 51133398294605)) (node (node (lf 30238650343447) (lf 3457315) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 131952670539816) (lf 11745452199) (lf 11745452199)) (lf 48933703852101) (lf 130307766132933)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558581) (lf 125358553464916) (lf 35737953558581) (lf 35737953558581)) (lf 7449731143) (lf 130857655943338)) (node (node (lf 11476967587) (lf 3473779) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 12617996333166656897094) (lf 141303419363565)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 11275378728) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 119311441764553)) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 14227767313) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 6376054863)) (node (node (lf 48930482233367) (lf 3211569) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783085) (lf 116560447045686) (lf 106114751783085) (lf 106114751783085)) (lf 58829174300739) (lf 132506789404901)) (node (node (lf 2080595991) (lf 3424599) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 16913219674) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192781) (lf 132507057823949))) (node (node (node (lf 1122439) (lf 16712016089) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 15033475168) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 123709622395033)) (node (node (lf 10403111059) (lf 3293455) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 2031761) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 106390194929469984315408416)) (node (node (lf 7969822190145161576596) (lf 3391803) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (lf 1053962173398212802) (lf 136905372803273)) (node (node (lf 53328528793625) (lf 3440993) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064422427) (lf 131957099724906) (lf 33539064422427) (lf 33539064422427)) (lf 5704933395) (lf 7584211023))) (node (node (node (lf 630789) (lf 210015311609918) (lf 630789) (lf 630789)) (node (lf 89464347790445215167578120) (lf 12214255623) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691421873) (lf 12765561280206010400794)) (node (node (lf 117110136283283) (lf 3162395) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 16644243480) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 7181459523)) (node (node (lf 120407194837147) (lf 3178821) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366241058964) (lf 16913006656) (lf 103366241058964) (lf 103366241058964)) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 8265006124671624773776) (lf 3285391) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1548349) (lf 102762974726246480931749908) (lf 1974385))) (node (node (node (lf 647199) (lf 141303956119745) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 1884295) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 12839366271999406604316)) (node (node (lf 47832446984211) (lf 3227941) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 129757943210180)) (node (node (lf 6241394717) (lf 3293515) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558553) (lf 16644735060) (lf 35737953558553) (lf 35737953558553)) (lf 14027448519) (lf 62129722712109)) (node (node (lf 29139809902627) (lf 3449251) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 12617996332616565440534) (lf 132507057856721)))) (node (node (node (node (lf 73733) (lf 7852564533) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 12214902838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592303) (lf 136904298930391)) (node (node (lf 1450129) (lf 3211529) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 14630469649) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 123710025195727)) (node (node (lf 84628054252200188107194376) (lf 3391797) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030833321) (lf 125356540198966) (lf 132503030833321) (lf 132503030833321)) (lf 12175328513094859710530) (lf 136905372803303)) (node (node (lf 6375858207) (lf 3359067) (lf 6375858207) (lf 6375858207)) (node (lf 106115288604825) (lf 131956428636256) (lf 106115288604825) (lf 106115288604825)) (lf 114912858317001) (lf 139104127590605))) (node (node (node (lf 1122313) (lf 141303956054201) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 15704563818) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 864796144030826654) (lf 8265118743802991411352)) (node (node (lf 46730922074131) (lf 3178773) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 100065759117336) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 141302345490593)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 16644522042) (lf 31339638464533) (lf 31339638464533)) (lf 6241755211) (lf 9150666052579048063176)) (node (node (lf 53330676293661) (lf 3391845) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455804051482) (lf 16913399920) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107586627) (lf 13503521126143666798638))) (node (node (node (lf 9887797121271134814212) (lf 8657969249) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 12886007872) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744825) (lf 122060489179290)) (node (node (lf 117110136348821) (lf 3391773) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 105564391079976) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 57731139264549)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947558) (lf 125357748158536) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465227) (lf 13355938164155175485482)) (node (node (lf 6644080675) (lf 3441009) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 14497259668) (lf 62129856913457))) (node (node (node (lf 1433745) (lf 1157561459784024256) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 2031623) (lf 32438613270563) (lf 32438613270563)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 84023517546408279781031942) (lf 3227943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 26941189365801) (lf 117659824472116) (lf 26941189365801) (lf 26941189365801)) (lf 128107668906181) (lf 16040927463)) (node (node (lf 85837127663781805736280084) (lf 3490127) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339638497305) (lf 125358687682646) (lf 31339638497305) (lf 31339638497305)) (lf 14966972619) (lf 62129722662957)) (node (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 999917878962077846) (lf 141303419314353))))) (node (node (node (node (node (lf 1204357) (lf 9445818464107209818288) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 3506559) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 53332287348809)) (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 12080021521) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97322144410151951708749891) (lf 53332690001951)) (node (node (lf 100615985488019) (lf 3162411) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416605737) (lf 128654940913716) (lf 35737416605737) (lf 35737416605737)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3391829) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 16913186902) (lf 106115288719529) (lf 106115288719529)) (lf 8781650092566125297862) (lf 132507057873069))) (node (node (node (lf 1220741) (lf 1892567) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 14227767301) (lf 30239724216359) (lf 30239724216359)) (lf 4228309039) (lf 123709622493385)) (node (node (lf 3422724115) (lf 3260685) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 15302008932) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 1843297)) (node (node (lf 101715631349909) (lf 3359031) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691421747) (lf 16912924726) (lf 3691421747) (lf 3691421747)) (lf 129207314784459) (lf 128108608430249)) (node (node (lf 12819095707) (lf 3195229) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594024) (lf 131956697071716) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8265082710607389065360) (lf 9298240007368015970476))) (node (node (node (lf 110512261243017) (lf 17181941948) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 2064517) (lf 1384489) (lf 1384489)) (lf 96716463925156082222497824) (lf 51133398278171)) (node (node (lf 83417800140907063963435012) (lf 3162391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 117657945423896) (lf 12684992677) (lf 12684992677)) (lf 43435608825923) (lf 1153045214564909216)) (node (node (lf 50031738740763) (lf 3440961) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025196665124454420) (lf 119859653066816) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7315497029) (lf 1925227)) (node (node (lf 123705863954585) (lf 3178857) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559963) (lf 51133264076821) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 141304224751841) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 14362402902) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728433) (lf 53332555817045)) (node (node (lf 17044108140563) (lf 3244321) (lf 17044108140563) (lf 17044108140563)) (node (lf 11879702695) (lf 123156577386536) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 107598678058756990325784612)) (node (node (lf 1286173) (lf 3424585) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (lf 6375989323) (lf 130857723322538)) (node (node (lf 6644129827) (lf 3359091) (lf 6644129827) (lf 6644129827)) (lf 11658617006051033448476) (lf 52232775720983) (lf 111225898279995991998988336)))) (node (node (node (node (lf 1335431) (lf 958547) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 1187973) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 53332287332377)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 12483436602) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 52232909938719)) (node (node (lf 1253401) (lf 3522861) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 102266795671606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1663051) (lf 57731139051561)) (node (node (lf 2214846491) (lf 3539285) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 128657491050586) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192783) (lf 139104127639757))) (node (node (node (lf 188423) (lf 17249018089) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 14630469637) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 119311307448473)) (node (node (lf 82814444134824463330082835) (lf 3211535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 16107044881) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 106390194929471084095537184)) (node (node (lf 101715631349897) (lf 3506487) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 16108011632) (lf 1531963) (lf 1531963)) (lf 5839167571) (lf 7584211051))) (node (node (node (lf 237585) (lf 7449862207) (lf 237585) (lf 237585)) (node (lf 57728185999397) (lf 11275395112) (lf 57728185999397) (lf 57728185999397)) (lf 96718788228421268019740704) (lf 12765570287955625001034)) (node (node (lf 117108257235091) (lf 3424537) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 15436283928) (lf 1433647) (lf 1433647)) (lf 12027628456416746422278) (lf 7181475939)) (node (node (lf 10404369013426501148690) (lf 3547567) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103366442524836) (lf 128655746220096) (lf 103366442524836) (lf 103366442524836)) (lf 13758980293) (lf 59930565173323)) (node (node (lf 123708011454621) (lf 3457387) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844155546) (lf 102762089264516544363790356) (lf 1080995317913796782))) (node (node (node (lf 647185) (lf 141304224555201) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 15301640199) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 51133398294557)) (node (node (lf 47830836387863) (lf 3522851) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 16644374568) (lf 12819226795) (lf 12819226795)) (lf 57730333810761) (lf 130307766132901)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813353) (lf 15436775508) (lf 31339772813353) (lf 31339772813353)) (lf 7449862223) (lf 1941613)) (node (node (lf 11476983971) (lf 3506547) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 12617996333166656897046) (lf 141303419363561)))) (node (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 12080021509) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 136903762043093)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 14228267092) (lf 129204361715875) (lf 129204361715875)) (lf 55530505150531) (lf 6376054815)) (node (node (lf 18143619751945) (lf 3244337) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 117659958689846) (lf 106114751783081) (lf 106114751783081)) (lf 58829979639883) (lf 136904835916005)) (node (node (lf 4228112411) (lf 3473751) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 125359358771296) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192777) (lf 132507057823917))) (node (node (node (lf 1237127) (lf 16712016057) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 15301910628) (lf 127005338443943) (lf 127005338443943)) (lf 864796144299327662) (lf 136904298930329)) (node (node (lf 84672462880915) (lf 3326223) (lf 84672462880915) (lf 84672462880915)) (node (lf 90673421238059478307651620) (lf 2064401) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377215173) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3440955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 15436562490) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 136905372803241)) (node (node (lf 53330676293663) (lf 3490145) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576115739) (lf 16644915306) (lf 34638576115739) (lf 34638576115739)) (lf 6107619411) (lf 7584210991))) (node (node (node (lf 368669) (lf 1720445433782452286) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 12214919222) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421857) (lf 12765570287405265141786)) (node (node (lf 99516339658901) (lf 3195163) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 16912678936) (lf 3154468903) (lf 3154468903)) (lf 127007083520195) (lf 7181459491)) (node (node (lf 102814874558611) (lf 3195205) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 116561655005256) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 13355938164705535475754)) (node (node (lf 1335331) (lf 3309935) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 102762974726248130400518164) (lf 70926084202605))) (node (node (node (lf 647215) (lf 141303419248833) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 15704342535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 12839352759550854397980)) (node (node (lf 47832447049751) (lf 3309861) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 129757943210148)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (node (lf 31339772715033) (lf 16913170516) (lf 31339772715033) (lf 31339772715033)) (lf 14966989007) (lf 59930565189709)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021045) (lf 122610110881991) (lf 141303419347153)))) (node (node (node (node (lf 172037) (lf 7852433461) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 12482723845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592287) (lf 123709622509721)) (node (node (lf 1712273) (lf 3227913) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 14630920282) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 15436529718) (lf 132504104607913) (lf 132504104607913)) (lf 120410416455883) (lf 132506789404873)) (node (node (lf 10805829787) (lf 3391835) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184553) (lf 16644833376) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573321) (lf 139104127590573))) (node (node (node (lf 40134926082057) (lf 1153058409375531192) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 16107044869) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 860289795624386718) (lf 9150562459341049888920)) (node (node (lf 46732801122323) (lf 3195157) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 8412670170696942895236) (lf 141302345441489)) (node (node (lf 32437673631771) (lf 3309885) (lf 32437673631771) (lf 32437673631771)) (node (lf 93089501971846011145191444) (lf 16912957498) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436448837) (lf 9150666052579048063144)) (node (node (lf 53330676293657) (lf 3424613) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834534455803985946) (lf 2064632) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6107586579) (lf 132507192090855))) (node (node (node (lf 1286289) (lf 8657969217) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 13422878792) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 14899962010)) (node (node (lf 6641530511650192507012) (lf 3440925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 109962437656616) (lf 7449468967) (lf 7449468967)) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3227975) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947542) (lf 15436677192) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465223) (lf 131407546245323)) (node (node (lf 2886000675) (lf 3457393) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 118761551593620) (lf 62129856716849))) (node (node (node (lf 1695889) (lf 3162371) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 2031751) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 6510338139)) (node (node (lf 87421443301523) (lf 3309863) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688749) (lf 119858847760436) (lf 62125695688749) (lf 62125695688749)) (lf 128106595131529) (lf 15638257863)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 15436791894) (lf 35737953443865) (lf 35737953443865)) (lf 16040714443) (lf 13429734148748914294828)) (node (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 1777753) (lf 141303419117745))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc2af85ec9a630194033840a9a5f18046664c07980e34b601586f893d327a440c4d2b84121bda620c03918812cae5968b2b16662cc4668c60d0b623342694c2c30815349e1948327161d349640f881d16d9348e3678bac9a43060c33148ad93ee22b268fc48b0a65347601381890dd5336640c8cd90bd9346e013802b0bc1346603c80f9116627544664d1786520d0268ac30d0fd526264fa8988937f27d44df48cf93ea233a689c30d089d259e4fa89669263253c4984a8f83fe0d121c5c09d0136103c547838b08e933be3d68cef15552a3e04e809b151d339e3038ce69a231ebc67b8cc89a1f28143f489df93c2277a278c59709e1343641087d29a171e4c04f809d10ca1ca44054c1b842a1c6c37c498d931a306c1a14d09882a214a683c7711a0134164fd8279126a0eea62fcc5f10a1340e078837519aa106c66d835e9a031b3c3714cff8e361bd2458c8b100f133f638a86f499f703940984c4398861aba4dbc9b9136d33e64c889b097b300145ec88e299ef1f8c4fec9fd13fe276267ac7d30ec9041604d8099020a0e3c09c4cf3864e0d02678c0d506a933be04f809d10ca1c74404495f92be01e2676c1bf0d5d33ae061834499d31834673c5970d59339642f841b18c2338e1ae8ce1940624ae4fa892a982f206c0ff8341182e302a66fc105071204e266ec1710d5d336e4cc89b9125d33664c989fb13d1317662e8cc299af207c6514cd581e217ba665cccb0685334e18687e499a3127c2e64ccf8f5a2012666c5af0b99332e4c8891a99931ebc4284c6390c2318a625c6cf0ee21ebc42e8c4b0dc5331e62486e287170e2c5454cc587aa212a661c5af0ba1308e20a8c229983208c54d494d9412112c44bc897129901f604e809b00fa01ec23a8825087d32fe197835e997b165c3f14cbb90c6165c3f54a8f881e108423983f1151d32e624e86e0996732cc55a4cb78ede212a65ac5b30b6a2f6a659c821155532c64328842995f001447d888393f2220a656c1bd17c72f8c03c4cab864e0d7a654c1b70832113a060c0c10685329e1eb844a994b19e432f48a191420172651c5af1943030c2e84c9f893e1b82440c98b0dc121fe440887e993b030c1a14c9b84fe0a14328864f028a052428c851317b5326660b86e2992f122c2a784c0990b21b46424c958d9e2ec43df8bb699270d141a3836b07aa11da648c387191f08e413a49c1880a2702646c5550aa61bd2644cc8919171e744214c899852210a63ec1cf0d8d2ba65cb861d16f92b7e63e8ae915be1c345ae4ae98e221c2c5744aa38136027c54d8aa30c3a1b2a63ecc7d174d320e421879d0f3e320a643c709005200ac512870f0df228da642c8430f361e64641c069190310144234c7f86fa00fc08e4c7d96c61c3c5764c7b96be1c3c5754c798cfe2e4a63bc39d03a204e263ac40106a131ce40582eb100131c6117827292d327844b44c6f8842311a636c41b10a531ae1f8884698d32f544254c6787ee211a632c76f0fcd316e62d8a4298c71a14630c41b10a9317e60985ec932b27d44ca4c5d97da17b24c8c9ff1321316e4108a3898b3036c2ee4c57861a096262ac1b10271314e10a893b8e5a1bda463c9f91275158e46389f711c515862b0856298430e4461048b787d60d3a447c079111e22da625cc4910a1224644885ce930f261c4fd89b29437286c6254c5182c20f4a625cc4b1485313e3ca8068989b10044234c4b904628aa481c9f51205312647e89ba987b12dc37a46eb8f3230f2372c6e5101a1baa623c68510a9286e0788a1b104a290a622c851188723f44d84c4185e60232448c9890d6a22444da4be997d227f261fc91d1289158e2b18850923b27ec48e49bd93f626f261ec79b00d123464dc88d0987712cc2ed4927924e27fc4a148d593ee235261cc1af0879175e42a856f10a5173e2e7880f0bad22be03c814d115e235e4fc88d6986f17b42b68850986b1ed44284c3388020e042384c3187ee0f32617c4b90bc230b61a686fa920b008c00f85af0ba5224e4498904985712b42ed4c298f3e01a2613c8fd12353046011801f182130965eb891a984719fc42a4c21863e11da492c897124927062018068912b22544c6498b8ba627044f0898a983f0d1460ec98d183726e44914c1993f6261a60bcbf1124123f64ff89fc869327cc47e433f867e20441a449338776226644c893292d722544b54c158f122112609c99513ea280a4afc8b113e6257a608c5b10ba5303e2008844981b236c485c9d51215302e40d849f0dcd25b64b689f712a9302637c86f70aae1e5c0344c078df21bdc2ab84ba980b1b3c3b88756939727fc4e54c038d9e1d72600c5510cc52ffe32d8bfd8aa2210a5fdcacb01862c025e5cbcb00092fe605c834497ef0f345fac1af0cbd2fce0b0865e97e3224c4e04bef81e20d7a5f6cbe913212fae3b285850cb5221644280bf110600125f4c89913092f9e1fd8bd497cb1d9c3b682cb0aa201a2451c05d0386228c4fc88e497c722bc5f0c05d17bf22144514bdd910202fc43fc87f00092f6e002805d10fe27dc4504bd993ee21fa5ebc9ff124d2f563c8878f00d12f4e1f583cc97a310844294bcf89a62f36294848e979701e444189f9115d2f264578078978f122c3b2438d871a04e25e2c2150df12f0e5ba8b850c022e7a5e0c027016606040b1807b00d1) (ReplayFast.packedGroup 6 0x15dc2c0850a8f470a6c3d14da394862e7c53e8ab317762b5435786ad037606d46d0c5950b1e2f8a27cc4f909fa20126cfc0dd07fe0d426cec0f10be5366617882f503e135865928a5f1679351614d8d7f0ecd34b66bf876493e7022c2be876d13e60a72644c5810afa123a085c1ad02152a0e0df86b094db29ec5364a7f882a10845884a7b90aa297c6a24a7594be2c8c6648b2094e306a40b1407f80fe01ec3524a6d965231845874a678d9e1b82531c0291a59297e210885494bb16143e98a57810e1a92529c08501021a92527c7ef0fe61d92526cb9f15aa18445b24a4b835a0432523c70d1751013604c804c83d307a44964a35946a2b6c1ba8ab8946b0dfc1b98abc9433291455a8068942b03642ee4a0f86460b1415c876693ff2e7c5c2860915a927ee032816293df07b44f749f986520de40ff834093ef10441b9844893eb14bc24749f38eca0afc3b649f1837e0dfc22849ef857608624f6c3271b3127ae4378c888033290400c49e9945a27a24f3ca2913cd278651189e093ab28744ea49b9948e26e24d6ca351359269e52289a6934728944d1499f9432267a4ceca131339266651d899892fb28dc4be497b942a25ea4a0ca0f128100d60128034813b00a46b0408d85ca0272026c0250099012601280488097009402540438122010a020c091008101160488044808700b40214041805a0102022c02d00890046008808c801f003c046400d801a023200cca7b003127a6533801893cf298c00c49e194ba00624eaca57003126e65418018935b29b400c49a794fe00624d1ca5f0031267e5298018933b293400c499994ea00624beca71003125ee52780189283292c00c408381060062040c081003100ee01d8018807300e400c4035806a0062042c085003100de01b801880bb250402e400592820012462c941118901e64d68078911726b44454975935a25d2453c9d5114d22364ea888c91132754444497393aa25ca443c9f3110d23d64f988f4919727cc46548c193e6230244fc9f3113d25e64fc89a692df27e44b7490993f22422479c9f911e522fe4fc88be920f27dc48348f993ee23e2476c9f511d923764fa88dc915727d4455495393f627a2243c9fb090d22ee4fd88ba82fb27ec0be40af93f602ba4a8c9fb133d24d64fd893491d727fc475494f93fe267215bc94f056d22e64a788b8916b253c45a4939929e24e2469c94f11a5237e4dc88de922326e44d1490f937226622b8c9e10ae10b8e4f082e283d327840f4481993e22062477c9ef103123b64f5881891d7279c40c48e193da20622b8c97b0ae1237e4be85708a9725e42a5448792a2121a46ec953090d0b8e48882e2856f243c15b41e991da07a245dc8eb03d122e647781e882fb23740be48b591c205f2459c8df02f902be45c80ae915722ec0574079916a01e2453c8b300f10176455805c914b229402e488d914e0172002c88d0009222e4458004911322240024887910e00126ccc8111b31305e3878c169acf0e8c6b34d598746356263ec86f18f903ee01780fa862302541884313812a0c4a0e0c0930381070e04981c28193007c064430f812a0c3a101c02104050816010820481fb00bc07e40f9805e03e2115c031045508b6018822c89a300cc26844cf8066133a252c0230949128e01184a28b33025c2cc4043803a010a020c01d0081166e04b859a808b007402240c7803e031a6b0c2bb1ac1365e1ca88b6813b02746cb41058c4a04122d6c09f0b59139601d84e489c300ec27044e38076138a25fc02b097d013601a804c8b4f027c2d345ab813e16aa2d4c09f0b51037e01380de81c3009c07040e3804e038a191c09d06450c8604e832083a7026c0e94049806a0122025c0350095042601b8108821700dc08542438072090a11ec0390479043601b810c897700ac25d4325813a0c9210fc029043d075604d81d4848300e412042458072091211fc039047d130601584c0897b00ac25e44c38056130a10ec0290439086e014821a843300a410c4d63804e358a68fc54f1a3d325e0158c969b37081c108829e9b33205419882030dc5365e15c83249b2b06fc1bd844a9b27011c09c4d398f5e34e26c8c52d0cb518fe36486c303a218fa6c7c9fd10a536360e584769b1714b43e487649b130dc45f749cf93c2273a6c3c047027536163b08662923f27d448f49cd93f627320bfc17f08e1360e3c587650a9e1bd26c0c1a9079935fe3c2878700d135f614983ca915b22b403c4d7b857e0a7a16fc2e105be0d726bcc4291aef1a2c42a4d7582f20d0a454c05d135a22a26b9c68d1ae316dc2f64d6f90261b825efc89d1107220c0024915861e01745ef89149adb0b54169835c9ad7205c66a495793f2255a6b4c3f11089359e39d8d658c7220fa6b1c0b30302038a6b0c1ed0439357e02381309abb07bc1e54d5b93fa1f926acc0470c7204e26abcc1319a935560f982769aa70a6c1e54d518b6e2da2627c4b50de91e8e1e983cb03062f923cbc797189d1e863d080670f45256e4fb895a9a9f1b8c37286d1094535366638cc89a971c346694d49865e10841de4d4797a2214c6a2c4151621350e03280630f49350642384398cbe196c165818317fa01a221bc439010e10da69fc4291a7b1a5c42a4d3b99ee2f4269cca0310a534de5738b9d16660c3420a84489a6b0bc414f4d338d06)) (q (ReplayFast.packedGroup 6 0x2ec2089c1131bdb2ea454cc82117450ede18187e882270ebc1db8113177e2e145858da9153237a66f48b929bd710942118be29bd30ca42db89531bcf28046f2c855082a2d4c6decab5148a2b8e5188cc9153f32145dd4a2b865216dc4a98a0110aa10544778911121e23ac48d89b11456336254ccda915de36cc5a986cf1463291455a8563176d28ae1d985ee822717046d48a31145a2e1c5718a2b15362a645328b7915fa2dec6d981ff06522d142b18b810d9e2a1c5018a07123e24ac47689b70b7e16f44128b1708420dbc1ae835f1a2e0d1411283df07ba221c43f88a5117a19a4064811102261aba543ca5f104a2c5a518c5c1150e28bc5348a3115ca2a7c57f8b951b6607fc1948b470ac62e3c3678dbd1406247c49588ed0b7216ec4128b1908420dbc1ae835f1a2e0d1411280f107be378e064888911852a1e5468a871bc320845824a878b6e2a1c6e94dd1904a3742543c3291b6620946e88a0311da2a1c6efc8211699374652f8821163d36ee41284369b5705245ed4c1194022152543c8211a362aac5434b8b9426158a598c8c111490ece0cd85610066108c428856d114e22b446188e916561944357814507652cae194866b0cd222841ee83471a2e028c1be80c8951b20845d943b3876607041be8d16950f158c691495f8066108c428856d12be133a2b0c09701261aca1dbc3b7081e158252cc9b70bda25564aa86ac942f1294002895892ab120c2af85cd09d214fc4aa45619b52158450b8bc310aa280c5008989132a2e7c5c98ba9170a16dc2f685ef16ea254460886670ba2193c6d585cc943f0ca44a945619b522ccc5968a1f14b22cd457a8b31165e199c30088550ac216c45018c1912a226545958d2f1986194432784e70932031405f8a86942f36fc6d48dc10b5e285c5c48b8b145e29a454e8ae515fe215430081ff140236ec6dc4a178b5e285c5cb8b030cce18041948855140628045038989132a23b44a889b70b9a17b4241864f0d5a14ec2748dd8942f37442d78a8d1602285c42a8667140628044c4899512a2173466185ed0bde193c6d5c49f0932028c6ef4a8d90aa0ca42d78a03140226244ca88ed12a230442f68db70cce193c2b28dc2876f36ac6d483b716662cb450f8a59151a2cd457a8b31165e199c2d886010ac230644a88b2b0b9a330c328864f09ce126406280bf150e243c4c88a071362215442886af032615a41708ddb9b5e052a543c5ed0bde37740ca895302960cac528c88711b115865968b330c022cc42d88667151a29644c989b3140217b42f786ad0d5e2154428855f03220b8444788a712c2236c5288651134226242b04a51832202ac0b4814a8ac32cb459885b11666199c59585cd09ce126426743b79b52158457d8b011606285c5288a8715fe2bf433385b10c02376c60c89510b9a1944327849f0932051c0a48ddf0bda243c503885510a2108c1db85691792254c36988829bbf37744a983351b8937763698dc49bb728046ebca5f104a2bca2b0c5611b7f20845b745639086211c2028bd48ac30ca46d4856314de2a945cb8b7d1716199c2db86011b7e30644a889530b9a330c328864f08fe030c05f81470a7615842f68dd71bb315944aac4a512aa256c2674561921e264450389b110aa108c20a85609baf17b42f7856509d21ab44d888fd10aa297c2118d189bab232c4584dbf9402297c4128b1c8ac736fc2b18dd390422baa2b1c5631b8237463008db69b9f297c6e6c9531401158e6d48dc10ac636da6e5cbfd091e155c4214db790422e624b9c76f1085158e2d883290cce25cc4c989b30bda17bc35686af0abe316c0c88db706de0de41be85630ca226844c48dc311d9158e0c88145029207042b180f89b6f025c2af803303fe16c46e586d10da6370c4c2898f129e2494328864f1a2e05140a485391b6d370e36986d100661734661849f017e370a6e5c09703fe16c419488ed11de20644d08895124a19443278cc313f2345c0a2853901860f746e4c1c11b8f223447449738cce16c41948c19123a25444a98c110b9a330c4fc86510c9e1b4436986cf093e128406280c3017e051c6e285ed132226c435686af0aba070428e897311d1371601985651b87133c00289609b8320845bf4dbf9b522e245728b791b7e36ee1b78dba9b7f16bc0ff8601153a29a45178db9140236f652f8dbb904a2c626dcc329183224744a983451a2e1b4436980c5017e0f7443f88a11b6b19c425085cc9b572f0c6d48b7514862e7c5778a7d17522e4c59e8bbf170a2c2c33385b1065236cc6d58a031402281c4c488ed12a226dc6da8cc29b572cf46d98b530652199c0ff8ab314fa2ad45228a431ac236ac1b5838915aa030c1a28c1d198536de1ee8bda9b6b1b4436986510d5e02940b580c310fe051c47181c09b5736cc19485b10cce07fc42a8851084a108c6d5837d0ac226d44d98989132a23b44a885d10bda1b443698651014a15b45e545618b62199c35686af0ac2229c47481c102d205c432885d1131226826d5c8551b6a26d44d9891f12a236ac68b4db590aa108c21283290d5a1abc2b081b1179211c44b783d51382345c29b891b129e23ac32786d10d9e14726d9c41513f236c661388549b5f235c5e44dad92de14726d5c3b30ca127e61eb89f89b5336a45c4868d16f536a633f868516f1369e197835c9b4b) (ReplayFast.packedGroup 6 0x320c56f8acd07423592726c70d04963214725c8211475092e4108bae804b280c48f8e3506520ecc49581ff004a092c4128da70c432c7450e8c82804b1dbc50389b7140a277c7248025005628dc52c8793145a290467487e3144a162439786210a1939263b786eb190629bc5528ba71c8f1f943f183031b41391648f8e3506520ecc495841507ae112468b8343077a0eec1808307049207d405f814d1b4e236446d890b0512390c443882514a9390e2d986d511d939060618d95187e0d0a71fcbd505221d9a71ec5af0bdd38ee1eb81b7089538e668b8e3787aa211a71ac32907be36be062834295c7282444b8a01126a280c48f8329082a0f5c1de83bb06861124052814d05a236ba03fc11300fe2b8c5df4e2f8022003401c4d4191ae242414483c1014a0532625c7150ded2b8e5ba8d1b15de2b8c1bc8ab516a628c421c8c83190a19e45d48bbb03fe291c6254ae395de210c68d8e2f15c619e455a8d409c671e2468f4ae390aa10545a98d1b156a2b8a718c1ff0dc938be42383d51a36190c50188c1123e2d4c68b8ab5190607fc5d44e2b880a27045fe85570cc638ac2f0407f822601fc54648c19412225c50089351406247c194841507ae23026f2c05d135619da03fc07f1bca2b82457c2db115d37966f2868510462d9a21cc8470872210a6f2ca29152e0ca43218e2f16da320c5a1841507ae0de46f288549c5f28a454b81ff1b662d0c6428b730e1a312c2b18b7080ff0ca41d78d21104601fa690c84710860b2c68d8d411a421e243ce80690306062433185e11c5b15f468f407f908e210c16583d5075e017c54d807f0816197c1c5813d188e389c1de4d21908e210c1658d1b1a8234840c4806917fa198c715c0b314e134861658d1b0bba17843168557097a01a42458d2095f3127c57c4e298f5e2f42713c939141138960ff8db885fb199c2d883290c1e0bf465081f503f6261460c894f11d626cc328864f0d5a05140a484850a722f6a711c6730ce22f8265ac345102617143734c1f83ea07ec65a474f86fa0bf60618c1f19410ade2428a0112a2282464d86d70a26145c3a7888310fe22845e483dd03f60bf415b4977890a36cc36786d311060014472897703821ac429c855d0a3938862d985b510fd387e5a58717169932863078ca09c3b16fc4434d118ee2165c6884e1b90462efa70cc5970f5e1f8a70bcaa914e62f8a70ac2231159384e36a85bd12a52e5630c85da82272e5470581128b2319a42c886ac9c231be437a82c90431383e5778dfb1775383618684489c17209c5d84e098bb6213425c89c0972b208c08944a5861a27c21d9c01f00420d12089cda902261b641d984a516ee2e545d08b0d170e199c1948a5914be2c9c703c825177d296630085af1406281c4c4899514b223b24aac825164d12962528b85094a2c2c6d484a517862e4c5cf83290db225541d78bb1105235826ebc9b70d5925562db8a03140e26244ca88ed136e17b45ba866712a9239e5dd88c58f5e2eda252cdc10db236a46e888e7160e2bec5808aff0b5e18043338dd7140628045038989132a25444db85d10b9a17b42f7864f0ca21ab435780a308f6144c0a284e90222129406388c512b1239e473882116de18045cc48e79556239c6db4e058ba60d1424881f30df1380e4128b209ba31e2442148e79b52239c4878a071ba1239e2db86d90bda20841948b6f0cce239c52f8e01904a2c7a5abcb5716d6180c5ad4b578c02181c5ab4dff98262142473ca03140e262447689b712a90ece08988e707662a326fecc471b2a37de44b8a08876737846db83b31b8217fc30386091bed37e625b85da9bef37dc6ef8415188e280c504891f1256225c6fc4dfb861a0de42244df987ae0ca46f4883f06d6208441284491a2e2bac58f824906b937de6f4883f074237d64108ace9bd31c5c3978b5e9bcf0e8441f43b39b5237041d98aaa9bcb280c5008a09123e24d444b88c186860ef46ca844b02d202940c7814d0192230446c4b2b88420d7a555c82117190ece6e985b7065217041d9841506f20f5c6238a031402282448f899511da24d444b8d17068617b42f783bd1b2a00840fa80a30066120c0a28de28767379441083b314762aac5a68b2b190a2eba595caab0b6e170466487af140628045028a07123e26544a889df136e17b42f784c51bd2379c5af862d096e2caa6f3ca3914e62aa436b86d50b6e1c446f34de9947229cc55486d70daa16dc384872f16be379e2cb84cb0fc625843a781490cad37964108de4965720fc28483a100910ece2db83290b8233644a988eb11de264c4d98a01123624442f7885518b60ecc0f988211656379651d8aab169a158c5d64b2b99922ebc3c987290ded239e0898bbf11ce2c2a4b0c00510fe258445e84cf19ce19ac3348b2b03f62282473cb8515de36a46f48de5173e2e4c50488971bce24d448e83290b82290c53e88e7082a0de41eb8d9506860ef41dd8d17089205140a481db03f60c0406488bd120e21fc36a828891cf204c5a98a310daa1b5c5d888e70bfe27fc3038b65096e1c6437c86f50f3a0b2450c80d90bc5239e5d88b53156629f455a8a451486281c4db8a03132a24ac19485ef1bea20a46428b2517760dbc66a80f701ea0d74443822711ce22c42c78d330d5a05d40e04df5884237ce4148b249be312c42474def9052))) (q (q (ReplayFast.packedGroup 6 0x378458547df8d9e2c1a3dec79310851d3e36986d111051a663428e3c804b00942b7cdb7173d0c1e1bc83d7082a0ca448d8923123a226447e8895128a0ef41dd885310aa112c224819905b615bc0b48307115a2f2444788e31142235c4d781c3029a1a6406186050b76330c2a285d2804b009403f45c99c463284127c5b30b6a220a089c1ef053901fe5468bbe804b01fc012811281fb23ac4dd86e2804b009457780fd004a0dbc1bc8b530652093c6de8a01164a213c55a8a4510562e142d78a1912a5170e24f85d2849f2ad45228679087103f6012824f01fa2bba048c091012a096207ec5c1154e103c212842108462c9407e882b178503f655a8a45115e242c3a7885101fa1ed454f40fd915e242c3a78851156a2914641884f156629f452183290c8622b403c88b1179223fc4eb88cb1242246c4918bf11126264444a88d1136e03f42d785ed11d61b4c3688dc3110e388c05f85c881fb22645598a7d1792235c03c89d711fe22b447188b114860ca42e180fd00ae0f742e485b30b6a0534443827d078117262e988eb0d9e1b4c36d822d0f7a0c2412940fd915a25fc44d8bc91c46172407e895f0d5a0164021859b148e1f7c12c45c3956a291422080c50186070435785c3156323ac50cc5630d9e2eda465ca1916491d3e59281bb8d0a15b207ec0c31162232c5e48e230b921d3c0dd85b501fa046250ccab314860ca471a8e531a2e0d1445083d5018614dc56a838908e211bc0e58a19058a210a553c5c1154e2ab67058bc2954f22bc4858c47150f382c5c2495f893e1c3c2e688131815242e4278ab314fa290c1948a03140226fc48f8e25068a204c2e289730dd122be0ff884e811f28340478c831549213e5228ab519062ea22e4c8ad1792228471184a10b9d093e0128b530c860094577824f0d161a243428415020a214c427832907ae39041948a7d1566172448d8bd711320d7c45780ab077917261948e35068602fc53e8ab3115e172449448af86be0b7c6ea80fa909f15b459245c9926a0ef445783ba8adb20ac5c2424f8c86041442a824d882a2d4a082cb530133280c48f8e531c6a0ca41d98a09112e280449a841507ae38ec22483bd0776345c1a1830103b602fc0a68a7d00fb236446d88871216390c14440258652374c012836f06f20df472b8c81013201f434281051cb632146dc884280fb0dac1d7807d0652374c04c836f049a210c556805f1376270c4c888fd112a26dc42a84250846093c30085af120a17b42b088eb006615b424186d31792257c441849f017e174a127c823150d09361b78e5081330df41b780990cf21a140828e5b087104165458a85020a2a6a04cc36f06fa210c3b7836b10a2280c50289bf123e26544ef884707aa09341a380b90b92026404d8a8b150a04c409d810501ca17fc71e8a9a849b0dbc0ff824f049a1f947248aa71a162ac22e4ce4900bf1dbc6408e4d0dc61b3c6b28bd51c0500966e9802500be213c2e486851086330472d8c81190a36e65ea8e5d0f5e29064118b808b93210c55685c90716211c42a83d51406247c68b45c99ba6210c2e48a5f148229dc677cd650ac529de4128a749483359464245c98ede32041948a031402281c4df891f136e0ecc1a28e4d0dc61b9440986cf0b9215846dc8a0b17aa29da427cdd3004a017c1948a410cf2213c71c8937108e0f541de813d0cbd29066e9805f1c72280c7224a23893e1b92038ca230dd62f5470f405f83fe33bc03881ff075e391433c805f1482210a02fc05f00c2102c4234a41948210e2606c14d181a0a2272ec823170539161d78ae3904a29b2038c1ff19de2b8c212868b00e133be4218aad948239145538cef0f122ac43d78aac948328dc3c48793147a1ebc5204e459902320c6428bd5174e1ebc5d24ae38c86282444b8a01126a280c0ff8e4516962b8c3c487931c3f2d3c3d78b5095c707fc5a581f31c3e1bda012c0250cf22b8c72f885317a239741c58d65087139863678b809cbf280c71cc91f1c712b8e6e981ff15c6214c5e88e5d0716392272ec8251a8d2b8e6e981ff004a1a14344868b0cf20ca4500893515c6396c72e884707aa197c09e838b077939766418e5895c72b8c20a8e5c95c7280c48f8e3503fe190c4218ae31cbb288c549843895c7282444b83d708961124049830d15c629bc3c98a789caf209458840259ba62144501891f1ca6009472b8e389cb7208c5164e5990462df272bc42510a2280c1948a01126a24ac0ff8071108e0f541de819506be2094545862080e307d40ff8a09112e38ec038806b1406247c7298e3506520ecc50389b7140224d45a58e570f121e4c4238b4f16a20f547218343077a02fc0c78887114a19c42ca86b09caf282444b8e3b140224d4501892b0652211441283d516220ef472ac19506bd394e1ee81fb1a2d00966e988511406247c012842114920e2c71c8e5183fe392641286209acb209450e4a49904a29fa012c6431ba621445018a01126a282444b8e45123e38d419483b3108e0f5468b8343077a07fc0fa80bf0186053446c88db1ca210140128a49154e221c4218e430f122ab2012c1ff1406247c71a8329076628144ef80251c923594421402583fe07cc501891f1c6a0ca41d9802b141a28dc4468671004a1bea724ce49108539461948a91111a19c452c8e4f90462d126b2c7090dd6) (ReplayFast.packedGroup 6 0x29e451f8b51082a0f5c1bc844b08920d0c68b83bd0776394c0de8301014a07d406488bd120e21fc709828891830264460841510aa208c6d448c1804a026443483af168e19fc57148859722308c5a84617882a2152038c025013221a40388a09112e3a0c6ef45cf8d6616440da8be280f715d42d5407186fa21944348a490652215442985d70cfe1a2c5348a9d168e2e441eb8e831cca1edc4a388a7123e236c060834301760532030c099151a221432180990b820ca4012886910ca01844298a03140a281c460891f1256277c4db8b510b9e01c456086310bba02e44128b1106de0d741a2834304920f5465b87e480e3173c5488a210c86170419483af06fa030472980710c2e18b45a28b410d0a165c6738d750fc501c61be810f0bba176c03d80b91cd20d141a1866303fe0f542be8b4b1c66212a030c025013221a432185c106520ebc3d68955104a018450188c1123e2a4c5608b110c620dbc2ee80b901b20d0c0388cc480c3346c42a8c470cf2330432d865f0bba176c2a7848b1cd203640678bc102c6018404480811c7e347a4aac025013221a46ef86430b8223047328855027a3292442c025013210844aa88691491173e388870d16822d2c129c62d1bf1088e4148b4c837739c432d4099973e3904012822315de2efc04c836b06de0de41be8b2516a621b40dd8bbb04a62ec2267c6fb13de1daa129cb75156629f45218aef140e26dc50089510652094c5c985b10cce254c6d1864f0ca233a42878149028e2d9415b8977176e2ea43c4876b0e320bf64f786f684a7190c4138bc3170a2dd4501898904a619cc0628cc284a72b545ba8ab314fa290c5778a07136e280449a8a03132a247c1948b850b5e17b471e89530906039417e84cf11ae36e412983dd03f60f041a3827d1109094e711825285fb139c2cb804d0c7631543594099844639045ba8ab314fa290c5df8aef140e26dc50089511406247c4c483291c6a026463c8b930b62199c17e89530c9e19442878149028e0adc4bb8bb717521e243b589ef0df61bdc24885cd0c1a2d94082c719176102667208223004a2efc71c8bb115de2dd4321810510da2eec501891f1c6a0ca42e78099104e2f0a04ccb7515de190c04c8a03123e38d47298ab31486281c4db892b065225745b28ce90b2e388c35988e5038210940c8835f1be5257632180991406247c71a8e53156629f45218a010652139c4138b850b5e38945018995140216bc2f68a5912a6388c24184cf91ca25744b084ce8b9f2acc53e8a43140a277c501891f1312030c307834503e607fc5d485cf09221be437d87090e321dbc3c48b651c322eda2e7c5cf0ba619c460f42239c7239046ea8bbf17622bbc501891f004a088c4368b5307ae0de46d98d17175207cc515c7150f261bda111c22315de009443e8bbb1cae2a7c5c984411456181c5478b649b4719ac73b4cdd976e1b3c5d44a8f86522b54501891f151d28ae50083290b6e254c5598a43140626542f6848314562a7e1b78df29457280c4ca85b70bda17bc50389b7123e394c66e82530cd22f84472895d12c2133c2cb8dbd0d65258650389b71406265403a8a9e84a71abc3568191038216546e342239412225c0128e8316a621b45d88bbb15de2e4c2e08a2b104e2eec501891f06fa394c060810f156629f45218a07136e26544818a0106522e144ff85b70bde254c2f680eb01de120c6d18077060625840fa822304a5368e5dd837d021e2acc53e8a43140e26dc501891f1b46368433486b311420444715887e94570df40878b93156629f452185c1140e26dc5018995123e280419487090e22291c5b284b7104e1bd437c8b8513fe1e240f985b7176e28ac1a285ef0bda384c36b80bb022234cc4b04e83882a39fe1eb8d949bab2efc32185c11c82280c495891f065200945778a4314fa2acc73f8ad511822d4c4368bbb1bde2c94210836f06be0d745478bb1044e2d946ea8e57904e2e126eac7111406247c1b78e531182281c4db8a0513be03dc3038cdd1baa395c3da8e6c951f18bc2ee8df901722a3c5d448c186f22302740c6070b2e339c0ba86b29bab391c6ea8d758a92379266eca07136e280c48f832907be35d466e83429cff382c7208aef06fa280c4958329170a2ec44148b251cfb10845f74e7b8f122eda73cc5930ee61f8a73bc1450ca139d6328853d0cad39ce73486629ce306a43314e6f838239b645388e89cd71acc2a086ae9cd3060405980de9ccf06042f04e6586520f5c6ca83bd18d324d44a2407b9a36176c2ee865f0cb602e40c080b302c6122c2a78343011201ec1ea8c690a6535d61948d749c8339045cf4e638cce2e4a72fc789109535d61ef8d749caf07046d086b29ca337bc5924e4d92120a22720c3af1bde358471cc685150d38ae0fa83449c3f1e2437d40c186520f7c06043b78f6e0eda701c42508462f226eac6af0d5a07042a18dc696570cbc59545a78a9a169a6e1c1bf08952a26544800d0022003c4cf4dbd832207026dcc195015605326b2c00f134d2cc659880c89a17028c2dd85ee9983185c3188ac69437007c00e8a1b023530de0fa8bda960f16ec05585ee954f12c42ed4a9f838234ca50cc0bf068d24ce499891a93af03141a349af865238d41a180bf0299257e2da80bf0ba1242e34a8c36804b009444c48cb9086211c71584389133)) (q (ReplayFast.packedGroup 6 0x1c642486370c522a1454b8e370d1500ae50289df1406247c522887506520ebc0158c831a4222bc4238843190e28a43d783d50ede1a2c3f18a130b12074431b86cc805720840388a0314022814410892b14c629144128329175a1ebc58f842106de0d7c6d38c5b16be2aa45398b8d01ea03dc11382251c2600ac5e54a6390ea3742522c8750c662084424884f174607fc3868a3b0ac629146918a03137e1b8c3b88bac948b33245d6484f90ea18cc424872f14c632044f5463f904a2c8a116c22d15dd15c66248cc8849b02e42e9422d845a35d41948d1a83330664687422d845a2fe45dd8bbf009a0ca45a083af0ae219e45228ab516ca1c4431f8b85049a213c5ba8bb5175207fc5588bb70f5e1b3c6058c171376272c47e8c050762214a558cab5148a158a51ecbf111c1213e3098a3d18fa1b1c36185dd0bb6074406f8553002a12f231fcab5148a19e42f2868d1726213c4658b750b5e18fc2c48563176e1ebc367877111c2277c3f14257805a00c453781ff04ad025e04b80950fd1108e2118a9b8f6e214a51ec6131c1231f4507c79d1851027e04881ff1549026e04d809f0d9122be0148a3d190509361be836f15aa0934592457196ca1c445da8ba903fe28c466486cf0ee2331a015c58d0996145c2b84029982a1e24014802b0df5009e013802b0bc628a2424c09b013e1b3230dc6d10da636ca126c1d10c3e337a116c22d049a2efa116cbf906522d041d7822d0cf22eec5228ab5177e21245c288af1752291c0ff84391726186c5ba85b10ac62edc367877101f9186e30d8a3119821b0c3d78771137a16244ed87e2915f2e1430d8c7d156a29144f54849956a291433c868d1726232c4278b7503fe16bc424863515aa0df406183451562246a424c1ff156a291463e86c70d8607442d08ad513820df40618849068a2f5448d8bb7084b1b3c4754389945a2a6c641422d97f22eec5df8b41075e22bc56a81d1071228041168a8687132ad4522885510a233246b0840f0f5a2edc1c4847108ea10145f282e5141d08b65a083af065234dc5ba85af15aa18d427389bd123a254c2128a03140a240c4ef822d176b1b6442742558b3201744c1422d95aa07445598a7d14860ca43538ba9148e07fc36886d3135e36cc1b5836f13ae36f45f088a1113a23ec4c0887f008602fc649834705f60f5412a8471045a103c03b8599176936f6184877d0fd6162436649d786520f7c4eb4db38652394c71a834517bb2f7445049af89421dec7184425968207445598a7d14860ca41d7885510a233246b0840f084a108c3d687b5176e0e245e48bb108e20bf41ea89af175134de5188db31402332260acc15080a27aa457c32916820ebc1be8d3710aa280c50089bf1312247c4ca8e53018236f45c28cc116ea030c4578344998333044bb8a311752291c2488dc78d9e370e3b886e09b7b2acc53e8a4306fa36cc5ba80c30c0a328c2d78e3d068a174c4a980eb03ea11fc2a28bda9b672ad452286271462232c5c985b712a61b3c6fc8ba89a6f10847284bf986522d045fc8d751a3734dc68d8bba9b4319b42e64d379aea2eec5a98c1f882a343c6fb8854849b093469b891d128a307a6bac37916a534de1268d7510a634dc5044d7597761eb43d78b53176e2ec44fc82fd175134de44b8c1e9a37093453e8ab316a6307c1eb8199928e25144a1891f126a23f47298d17077a06641dd4d0f87ae3832660c61b1bf1329606185d298f3189c6fc4c1f96a60f5c7074bf990de2efa5dac7b706062ed25e0c3090fd52d060128de116812ed66878852974f0dfc0df844e9683009458542fd8f121c6417e876695c7122c54fc54f09792a4e73485e0952310546e14a8f8e3230f252dc6d5110d2926264830092ef18542ed409983e62fe2030c6190bb90096012809900c225dc5d04a219cda070a50cc91f068526be0ff8a190e9d25de5738aa114d60ca41d7886910ca2d245ce841507ae0de469b8947128a250c48f893511fa394c68b83bd077621540ccc5d710a607d40cc82db17921ebc72649618a9e198a442c6f70df61cbc25d468b86fa3272180c5b90bd90ade04b8da080fb208470040618132374c04c802500c201f454642238b5e17b203ec32910d2219403e8223056e10541eb8379061a11244a389451286247c49a88fd0686345c72983bd10aa214c2eb816b03ea066433f87b70f5e29a454e8d4117910ade1948b43168e28845488a5b0cfe16c4333830114062804503898911da25444db8ca11b46193c3288ce90a1e05240a38b41056e25dc5a78b4b0f121cbc17e876a860319fc722422386522dcc5c88a79147e2abc5a888850cfe16c4333841507ae28046d9893512a22e9c1dd8c9b0c9e09e45da850f0f121daa03ec6430446280c5008a09126a225c03e895d1bbd01f648f832916e629e451f8b51082a0f5c1bc8e3b08920d0c68b83bd0776394c18080a503ea01f44d742238c860ca44b082230d161a14727841507ae0de4186885308921edc3d78947128a247c49a8e530686345c1de83bb014a05ac0fa8c0c84470ebc42a8a6d082a088a4b0cb51082a311c72e48c1904201c64118b7e80c30264030807115190a261be80c11ca62f82038c5c101320094434886500e223045018a011412247c44b8289120e257620a895587ae37ea483c8691bbd0a2649a83291722) (q (ReplayFast.packedGroup 6 0x1f2c5d24e2b8d1a3322531c81d0e1e127c4c58a629c4b0f84100833e9c1f2f243378be08d1f03bc3478e3c9c1b16dc7064a6383fe298c40a8c0a9c1b1a342f74119837e0462704c7ad0ecd380634688549bf716dc33d85ee9bbf16bc2f84dd38b0a1d9216ec2dd1ba537560f081d90681374e16984489b7b0ccc2da8952922f0d2448b4db387ee0d526d7c783108535ee3028cd49aeb0c342cb87e883f70f840fd8340995f32bc1154d6187c20d046a0c2ab089134de14c83d29a3723d41024d0f869208aa683c2f708791066193836d083203dc1af4c3783f630da680c81f07c636ba677c695099617b2653c36d0822329a673c7af10a5337e433884699970fc464e4cc790e61cd441f4a6383fe1c3c5314cc18f7222b2076c42901da0d7a652c67f10aa1944207813d0799002e1f28009911a24f2003c00b0012001c72589a6994720844cc4c9d90d2211a649c35f184b30941a14c8788fa146a640c0f70bdd01c6386807098ff0fc41e54c7d88020d5262fc3eb0795104e2098e3a82e7113c0b98448985314fc2a08ccc983f3074225817502e2330a60ec17b02ee330a60bc76f1989305618282df0fc9027e34a809e94f319ec53c4bf990de211a5dac23508620da25d2c2990ecd2e2e20d835c96bb03940d8813095d31b44369887e94c7127c40f8c0b068a204c5314adf861a27da55bc81f0b5e18140618ccb19a92ad63028d0295631e0c3b2407b8a1201ec2864aaf930e1aba552c4a109322f6a551c6010b5e33545f68ca0952f15f43314a8583460752540c8610d0a29b253cc86319cd29de30985dc94df0804680478d8f1a1e2c0344a4581b60d423d4c06500c61ea2520c7350a1928fe203840900d128f64988818947734844238a3790860fe41fd855700d128b62d78605194928a60ad8662931b26342e94a258b4a142a50ec48909c9284e2d286cc941b0f341e982bd0819282e1e682bd07a5067e0cf86c492430b5c0ef8286915f0f341e882ef1af5224e10a86f690931c3436787af0dc21a2e6a5863f937a276a038c81d0d9e28f40384621902a0d0230ec1a303a5186e0c485dc894714ec25145eb947a1b822e1c6d3065623b21d9c6d30656254a183c393116d04260d2810885130d7c16e836084af02ec1968342845b003c008803683eb182c5c241dd897233f20ccc5b10ca103064358846813f1ed42658c5e81370774102409191a6266a00dc22d0036374a047c89511dd00ae1bd8c9c803708b41948b41003600ac0478a81156e2ef45aa841507ae0de40cc408f8cf20ca41d788670122023c31b86290c3a18cc060809b168a2d9c56383d706f2027c61f868a8183210c4238d310596102c0c181870cc21b242b985a8813f1054687409b86521a5c34a868d168e29a454e841507ae0de46878947128a250c48f893511fa345c1a18e53077a108c42981f502d62f243d78d4081230ca43538a79147e2abc5a883d7011e18dc314861d15a62dcc5c1868b0d1a0c1a047c8670cf20ebc3638843108e061c02fc2cb081500ae54688750cf20ca4353824b012218dc314861d0c6600ac56f805f15462ba45638b67145a07fc1be80c30ac60d145c0892117e201c202fc02b012218cc31486370bfe21d433c83290d2e1a54346809b011e0df41b78acd14262b140ff85630b5e210c568805f0d9e28f2047c6a7011e1ebc04f89211236248c5f889df112623f444a88d100e2025c12b8423159a2db45ae8bc90186328c73c897918fe05d433a409f86520ecc1448a03137e240c0388257013e2b345b680c116b90a2619483b30f5e108c429828903fe01c468b89bb0762272c602428994de2a945668b6d16ba2f2414480c113ba39e2047c63f115e248c44a808f17162b42047c5c30ac628a40478a248b872dc45b0808f8b5e030c2e1402b8122187431b88750652186c1be85eb06b2316c1c48679013600ac0478a028c372a145098c828bd71b6443a867901363922048c875104a17ac1b78875104a186c0488849140626fc3108e5913d71c34038484990ea209430d85eb01222f443d7862190ea21245208e5b0ac517ae33c86208123212433c83290d2e1a54310842118b60244501891f12560d7c6d3802f0bd603d4113822511da22bc36786d5154a2f2a457c63f108e07fc1ea8d168123108434a86970652108c5e887af0c7e07fc386884707aa345c490891b11262f5c048825706be2f242f580f50e9e23aa31fca370ac62e92310c849143a210c42386c30aaa270230dc875104219e463e8849147627aa047c92b0db21a5c34a808f115e1884210835f1b4e00bc2f580f5044e08944588a5b11d900ae36c88af0f5e2f44310401b845a006c01540c1807e16bc061837d06522624467891f11da174c08d83450182394c24d847f01d630da1c5c48d0af61382015c38b005515de36386cd0aee16a21c5cddf06f2307a015cb51082a0f5c1bc88551406282448f892b112e345c22482491b4e18fa00dc22d1682092c5468a4500562b7c00d8a77140626fc00d8027153201c60ff8d06804f20845d6401b948a21d4194838b1406247c00d80710ac5006e48f8329144a28dc0ff801b0c6e18a45098a2906fa33aa00dc1ff141a282c00d891f137e20940138a1d135e302c1b7861a871721d442a8a5f071633ba531cc1d0ba500ae43a832914c629dc501891f0056) (ReplayFast.packedGroup 6 0x1baa641ccb31905270665989c0981332cc6044be799662f9a024ccb30091012e659804a80d332cc0344be599662f925eaccb317a9278665989e09e3b229409f88b09e370b1c10e4d65996600446b24f1991062f8419581fa9ccb32cc10a88930df2155c7324f1788362d421faccb307e93c5606b839306a13c4e6598bd50ecd3c466598a3f0f26313a6c0c1af1b013c3e00a80130982019c10e4f0d8bba178431384bc9e17106c42b4f098ed61d94178829c917f22fc4644e51996639444214f07996621a42b14e33873e21cc719452b802e14ac14f4f059966149c03481550cbd3b8e0d28ee29e071b1c3fb86c49e0306bc77fc1a70cbd3bf60ad83d09df71ce474f4ef991fa3802478c8f911e1305645088a5115a23d44f68c1491ef222c47b4ef7835e1b2277ac3a31b0d169e2b985a69de7108419783629de309e43ab4eef846609ca776c4211dd7254c50088589dd3169431986c29dcf2bd41978af29dcb180433d86ac9dc702d40b144f18e16127c30684f0845b32cc006822c8a9b15cc2a685aa955f183c0df8aaf19410466061837b023130966128bee9dc332cc0078011001a26e276fc4e51dbb1424285855309813b6e17482749d9b011c13b4e9f808e09d217ac2f51a8b32cc6a24e8790363a1a00dc247003521263b88848950311045404025866e009274ac3751d3d2ade1938ab694df217476649eb8ef229ba3edc81d13d51f3e659818100d11f363e6808b0f9d1f5e3eb87da9d0f1c2c74a41fd804207f2424c85f10913a0e19b801a9adf206c6b74aa3903e2a8a55bc371156d2a464308a909cdf024c7374e179472385a71bc6cf1d0d33ae40f8cea8d1f181434741fb86f207ea2e1c81d0b8507763ca81dc935f1c344d74a6f903a29ba1d9c81d076538d64308e829943207c6504dc5890237126eec4851bb927ce2c289f2993f1b3c64f4bb5903a38da4afc81f12bd27e640f8e34894720744fc4387870e2ed2176c47d0945044e17681128e4b07b43924109816a042276cccb3001e00340088998988332cc6204d45801e351276bc8d3131d3b5625b85e09da710846d34cf386da33ca656c1b719593b4643488429d9f27bc1e54ecd8d0a332206fc01301bd38663888e189d97030c1b883429d9312c42f04ec781b60e5c1a94ec587220d3a761c41b1c813b060f6821a87cf0fdc425400980120f9a75fc62f0bb93af614d87669d77036c1aa4d6f983226f46b74cbf882232fa75cc3970c5e036c6c34bdf808202fc5ef4d6f9ade17321b0c32706c13ade36981d90dc536261938d889d6b005406f4451855e0ad42284eb38a92150c35a4eb1843e07c234cc6010d313abe0f5821a9d5b1df44504eab8f5e363c6a54ea984ee09d40f5821c9d4f218433f8c609d4b26545018c629d4721540cdc19b0bdd28ee1828a3a9d4303bc34b85ee9217264447e890a98af00fc1bf8c569d3f106c5f74e9d8a5e196a3edc76f0fb6212c1ea84489d3705841e84e999302166a64fc81b0e16327a74bc1610cc53a562cb849f0fc618fc3704e9392a624a45f74e918b6e37347004e8f827604e4058810c9d1b142c50e850c90070c7c4014e8b880a2f5264cc70f03fe32644fc4e8987ee0f2a743c7710ea92a7e5e38a9e9d0b104419789f71cf331a41dd4e7785361daa732c353069e06247324e71869e0fd61f983f500d139b61a9834f0dee1be40c485571ccb0b2c03442d585aa2a6a72ec3990736012231ec63d0092141a66bc60519ad396e4888a069cb30bdc21f80890fa1327e3b88c9e9c3b16f470e419792a2206c327819910aa15a40cb80a502d60b8445388b11792236c443874f02960cd44a94ddb8cae193c0cb816f1bb5394e423884307f61baa728cbd50812211a727c80d0ee6144c3aa4e4d8bc21bcc1aa4e4b937e247c31086e695172a2c007800d00222752724c02300421b92722c6df0c412a5e54b865e9987180440f80c51c4a261c6614e41864e0db41ae4e2f8b2a19c471c4e25837a19cc3574d7f8312037a310c80d0c4128ee1858be2860311ec1804007800e28ea51bc007146d28fe0038a3e845b001c1164a0f800e283a3c6c0070f1910e600384389a8b001c71748cb800e232a2b1c0070ac534b60038d448f47001c3d14083800e020a529c00714a532760038d2c8103001c0404037800e00da042c007010900e600380388077001c01d4797800e1e5a642c0071afd1bae00386ea9907001c64149c1800e2702604c00719092f9e0038c0880d3001c0344be5800e2f925eac00717a927860038be68b93030c0df8e371c4a04742e4889d008926b62ab84bc93471a34428497d8a9e14c24bdc2c3064925260c18162928321ac421483d989a21a44d3472585760a7200cc019134d00d61a883550732086a00cc007007220944ea894117aa10243c180190f1e1e443c4876f010600d464e89e1064a217c20d883d069e086c13a8725133120f60038409003225f401d8035010a0e6c1cc899d12f6086c186870d06aa0374260884710ce20f44d685ab0a0a2e9c4d1894913be32ea64ec409193a269a71fc45d18612f6e0038bda9c771a5c20f88569c731a14356456b8be215ac2f74bdb90de158a0fec1fd03ee2f6a60ec5af0ba607fc71b8499068a0cfc40a832d183a1b8c44382b5114938de0fc832b0689298e2d780c314c538ce39b883e974b))))) (q (q (q (ReplayFast.packedGroup 6 0x20847d94723897e1c8c5d94dc38c1a2dea624cfa3177d2ee664b865a8bef00d464b840f05ee10b417486630cb60f1c42585f695e32c941b68b528bef17dc2488fb70cf22bc45df88211d621c247e64af1900e20bc5df4453946a2d4a01acc971f6a17dc248803515e210ec5dc8f751f6227ec27e8fd30cb619e42c28c4908a631d4768840f0e122dd47e287271f263f446e14fc59f8a3f4642d88429f8b2ef47e2445388ba114c4264c4990da3f4422a884c95e3325c7da84910e122ee47ba89fb0cb61a8434e8bbf0e6a2bc25dccc970cc527ee008800d13f61302578cbab17721b3c6244035806a3e2c5784fd390de213422bc4570d993f46436880695e310dc4128af09f9f25244254af1810e325c33180351086216c32d84371eea19e417482f7011617dc20784910e122bc45ba8fcf1f26370e5de8855140626fc5d48bb71b862eea7e7c49116ea2ef43938fc6977b206c5d44af1900e21ac218c82b0d4900d60438c9704ce198c7d88f7509fa196c33c85f7081e12443848fb71f9e36ec2188bbf0e461cec7e6885b1f961b3434d8457039e058c00a84c100ce00d459f8bab17722ddc5de8b2715e22e1c586832f0b5e01c27d8c0b31f6136ee6dd8bbe9f9f021c7ba8735177d042605a81091f6204ea7e5cbbd10ba2e827d9cf931f6e21547bfca03137e3f2c5d54f75897e130c00a89fa8bef13ec2a984c284cf3dd4780800f1f7e099c7b383c710962a342fb4eb1977a217c5aa45f784ce3dfc7b342679eea3c0400782ef1882099c37881f089c317dc27042f3903a1b9a133cfbf010e099c00b80131ece058c7d880651f5a12f2133cf75002e3ecc13386f105e6003c0af81af0cba347c293829b09761d9c38c872b0fa50bce1798849852a07c2133cfb31eea005c24884c1192e12fc03280671cee13f427f865b035e003c6208295085a099c39d873510920f9c75848499f6e2eac5dc8af1177a21245aa4fcd9f262e8c42a8a03137e3f2e3708bb90ee22ef2133c1af001e10cc2168295188219e40098bbf07ce038c0f8821f04ce1ce47e5810d026e2dd45858b53170a2c9456a85af064e2ad27e5c69b0cc621f41e3884c9f93212c1e386629f8f2eec5d48aef176e21245a94fbd975e2eb44248b4c9f673dd47de86f11f66347c7df800f035e3efc77f800e9f8b2d0459e4fc19f2a21527dfc2f705de1d9a7d9cfb31f8206bc7df4fc380362c2a7e0c65d02aa3efe0078c4105de07c27dec0170982325c0328fb29f7716bc5c24fb98e762efa7dbcbab10362dda7d9cfb31f6b06bc0d3865c9f67004c0b186629f6306040b14faf96ca2e143038b9e9f5b13f42ee4fab826e04e40c280e29cff2e6459b8b4d160a39fc5674fa99382212a7d3c381069d3e9659785af16593dd67ba808b011210fc4128f750116022421d8bbf1f17212c22c88429eeb3dd47c58a97078e212c7d1c71d17653e861c98a449f3f1c545d84f9d8e62090a79ec3991e793e6e1cc834e9eeb3dd44108a97078e3e664258bb29f2f2e1c3428ba09f2b2e643428b7e8487209412181f098932ef45c38bb917562ddc5d0877110361b846248a6e9f27348c5d14f9187ce2eca7c7cab715ad3e365c28685173d3e2e7bf8a969f131c040f84f8798921b827bacf751f0b1a747c1cbbf1f03212c42183f110f93dd67ba8bbe9eff0f1c7bec84b177d3dee1a78355072e03827bcc3e7177d3dde7bb8f79158a18245b54f798c0218145654f7796f62d9c3078ac69eeb3dd428f8f309eeb19841e3884a9ee700346b24f718ece1e146428efd87ea3bf27b7c2f308793db60d280b502193dae2a986cc9ed30c7c39082749103206c4404f67952e347c3314f65908e210c3c48a0f030606247b1ca970cc6347c2f04f6180d20ff47a34f5f840e3bba7aec71b0412301a7adc61918b13d6610883569b5705146d5468b8fb61dc43454f578d6e176a7aac31704d9137e26f803a9e7316a436640c190863ce406042c59012200416283209ea723d44524f519de20f2a7a7c011001a003c4f4432584ea09cc16083249e9b01a47a5c4b90bb53c164d685e086470b041914ceb8c561772622c4d90bf91b06026813702621b0431d48f18d3e3c1218cc7c306322012152c1d905ae0a9447842db85b6077c1154aa3988a1ac2005caa301e233ac55b86730ce20464100800a9e930afc1e54cc18f7633027a3c0d706a13d161fb83e706a2035c37543fd87fe0ff40344f438cbe196c0ad852700d123c611588f104093d062248c3f068135f61fc8d7c8c3b1b3430e86c2974f218c5d34f3f84121be25d3c30d174d3cf6103834e9e77211c4218f398f3228fa79bc0490a090a5e14b800e9e6b0f440d381649e670fbc1f680689e63212c797c3fb1e5b0fe40344f2b908e210c1fd8a0e9e53144c5f14f2790d6394a6a0c2b11a813c961b98331044a2e2a791ca011e4324d46a44f1f8f821f0c0064e8b819e3afa731ce63173d32ce6598e8a9cbb32cc72e4e71996639c231eccb30c79394e6598e529cdb32cc7364bdb99662f6a003ccb3000d28de6598a36947f32cc51f4a0f9966283a3c6ccb30f1900a66598028887332cc21c4d2199663482465ccb31195158e65985629a5b32cc69647a399661e8a64eccb31939003e659800e801b32cc0064011996600423cbccb30f2d32166598c849a3b32cc68e46eb9966) (ReplayFast.packedGroup 6 0x2c2c6348b749fcf2cf442583d51086216c5a9830d10522c9456f8e85128609e447e87670f5a351a7e1c61716992ce63158c5894eb29d47e18b3896772cec7418b089fcb2cdc20a8b4c9fc306b47f04fe388362ca27f0c1a50cb93f0e6648b3a97d714b45f54fb3862a0b3254bc297152d374e2968dd29dc70e0c1a74d658106359254bc76705ea2a5c3e943a980960ea413649fb96fe3354567473f8fd20abc3f144ff970a2dd43028ad482ff060c0bf44fb874e04c2146c32f19b1067e7a9820282c70cbc59240b5977e02d40b180890376347c2938ae31096270427e84fb108621f434f819f0cbd058e5df80b51dc63ecc0b1884b10863f0c5ed83d510b61adc33c869d0bba02e43fe81890a4e2b8c0348a3f09fe0b0c16382bd051a1cfc78982f513f609b2146cbbf02c63b8c7d98fc310861adc2ee87fd0a4e1a741468f7282c73b8c2608c9700ca019c3318fe102c53ece7718bbf016a3ecc39e8fe30966210c7d4887c816302c401b4fe3992e3f8c32d4fb39dc6362c7d98fc31f8b209c3524ee397622efc7e28679016a212c7b3884307aa04f442d8829164a2cf47918a74953f1d94178876a851b1f2c7718767051a2a7c2ee4fe38982325c03280670cc629c47f0c0131e113f2604387d29f67362c2608c9700ce1dac0dd82971e113c7e108834e8ed32bc4585425d8b5e17aa11fc57f1a3d02d601a823f177e3f247d9873900ca153c7e686630ffa06ec4258c090cf204f453880b51b5e0f546988f1f04ba216c3b48279167a3f7e53f8a7b1c4e0efa7e4c23f0e8613f45df8daf1812212c3f78fc90966177451f818908160af47894fdd97523f6e40e8b0a9f972ca420d8b0e9f93325c3b24ee79c4e0eea771c2970ecd2a7e034829d01a6020a3fec65b1fae198a3a1cae30e861efc3b243699f620d52150cd271dcd09065c08b9b1f96311a11fcbbf12822efc7e28a9f09fa3f642608067192e198c0328a7100260a8438f873909fe00d411f8241105a06a43508fc910861fbc3fe423f9fb2325c33184c100ca29c4059801303523b8c33c882b0d4a022c11f836906d6210c604884b10b62a141ea8133167a2e7c5a98ad50c2e37dc5484fd99ece17747ebc1a91f612a7e5df8fc50cf200d457184bd0cc601944258c09027a29c4771884307aa34c4059885b04ba29b45008935167a3524592425d90521d0c1c18a9f04ba0da27e2c65b1f8a325a7eacb9f15aa183c5ba4fd3967e10845934fcd95c6196a7e5cb39082a2d3a7e4c00d02c53f1632d8fc30112347a3fec7fd05f13efe2088b4a9f7b2ebc3d78bac8b0f1a742c34dc78e521cd425e436596ea2ef41b28ba9176e371c5dd4fb38e5a1ce425e4e619cc22df27d6c08308793bfe5c38b0d164e362456b4d919f7e0a4c3b3876b0a5a1f4a5cec86919052d465a88b9d10be2d225a8c85d10c22d425e3cbbb10ba2e7a1e2c08907892a7e1c18352952f07c40414a19973e2eec4318b5292c30e141a947f1816e020221dcba110c22d521e2c08b087d0d964e1889516ea33345c2426795d63ef45d1403584ce00d41b2843b0de23efc1e2896109623c043f88fa313711fc67df8bf31e86197c0428293078e1d9c16687f10dfa1f4a1e2ce5f07f20fec1e2806913e7153c3b54961806a10ec7df836504ce25840d78fa313e612ac4dc49f392c206bc01a8fbf0e4627ca4b0c365006a099c74e845997e626e221dc36512c210ec780836508b228647d1803504ce3f247808ae313e71d942c28ee088b33c041b2803504ce3a745f9865f010602141e3884b1dc110ee1b2803504ce325c7da8e970cb610ec3b28585002226e43b583c5109510ee17b8bc701050d9601a83651f7e116478084b908760d9422c84b104ce3c0401a8fbf152e27cc00689b8952f3efc32f8a9702c6060c42589b888b300d41b28fbf04ce2a7c0d789f30022116425a8ee108773ea421d4a9f806a0d947df82671d3a11643978eff134e2a5e6c8800c88b31c8c7d984ba86cb3c0450c83651096210c22c843a86cb2864133803506ca3c047e18fc5001a2a5c2c28fb11f5a2a7a7e2c267006a0d947808fc51f9312a44dc4fc595c6198c0b180631e112a7e54f87649f87196c32f8ae31f623eb250ccfbf0069115e43a845693f70dac5d48b3d16a62c2c30b881d065228645014365992e3ed41b289fb13e6196a4fdcc9713f6198a7d9c0671e110d9617b8764806b0d9401a896190960f1c1fc83fb12c201a2218cbf30862196a7d1c00d0afa3a5a7c5ce97134d0d961b28f8b00693dd61fe8cf0806b00d45df8e1b8e2e2eca6ddcb3d1f862bba391c54f091612ea21bc3fd06a90d9670d80350de2103c21b843b0116347c39186791b76210c425866310b60f5409e8fb1105e0d941a98855140224d450dcb3d16160ca41de40d181a202da391ce1b0e4610ea508ca1b1421386e0448d1f1f69381e19483d7077931a640f8b40806b00d47b383c71773212c03f44319a3e122c0424035806a3c045dc884b1ece210c7d884590bba13f4571865b0d6e10ec218843698930ef46348a90977300d47808e07087e1c8c6248bbf0c522ee2624cf011c0e10fc0458e1b0d492ee67b38fb10bb92eae5d5881d161910c604584308e47022c68f865a8bef0e5c1a84035806a325c7e485f7192e3ed420784910e122efc6248bb90cf21c8c008869d1f96)) (q (ReplayFast.packedGroup 6 0x403642d884685df0bbc1e6500b865223aa804c50f0cb93cde4238daf10861bac68e81831ec51ae635c81d11e6d401e4e589baa00b3ccc2168472996b26f448e8cb512a5400e00980e084db0e44108826ca00322747ff4f9d8f063cc23c3cf331f390b363c382cc9fff01042794ff9873a074423b4ff5830e1b227f6c5271ced3f3e77e85270ed53bf677e8068859b0fcc18e829304220b327e6ca3f108d3efe4368d68930326047df4fc7885a10bc7b94fbf9792166c0db86b09f770fd47ce4095812602542274fb38b4615627d1ca3f10953e761e683cb02b60a4c0344f8b90d636ba7c4c5270ab13b0615d8ec0818321ac0604f858ace321a7c1c3e308953dfe2f0862f1cd13de606a85e09ec3397c1638789041e28fc2938f089e9f3fa45cf4f49939e2812796c79312813c5e06b83569c372a4c32f4e0981ba17826e3c2791c1135965c281f50c062b5459c8b748ddb1bb401a4d5d9ff621521f6c3ed1e912f3e4e6875497573e8c5f94ba5801e0a7a4eacbcf01091b1e1f68d5d13a9140636485010d8d2cee1c98f60961314b43e08764952f176c2f080db0c8114a6294801095170f341e882ef053d2a26008815f0cc913ee02684fa94e30fd46344a63807600dc2fe4a0d96e62c2440f8b3a93d3349457d881b160525265de8b74806b00d47f6894893cf18c462c48079f26201a4cec5850fa12526546803490932dcc5c18b23156e2b4a41ac3eb072a1fc2403c9bf0dc22e8a3f8c3cb05ca11ba0bfc17f14e1114e301860515850da64a48368806b00d4245865b006a122c00a8453177e198c0dd8fce8d433eec5ba45719f7e2cd2229cbbf1fa2114a27ecbbb10be2d4a25dcb5310c22e7a229cbbf006a122c10f866302b615c422984910cf2186c5ba8bbd0e1212ea229c03509fa129c245866302b62efc2b8861b07ce06ec5d8872110963c9c229808b1f89114e0ad83f1150a013400a80e300221a845e1863b10523db4099845317522d945ba8aef170a2c2c5318ad489772edc5d48bbb0ee212ea30dc84b095a3cb227ec0350916198c0ad84fd177d15c625784fd9e5a212a25dcbb717522eec2b88a6685170fb4145424390aa090c6648f1685170a2c7d942639ff22c92121cb4f18c22c8210fc1bb17d62a7c008403584c600d442d80b590862a3201ac263016a00d427e821f0cb6197c21884bb1a3e0f2441082c701163e747e6873b0485087e1318fed04c600d47bc88210cf21244384821f1c362eac7c98fbd1efe214222ccb2117022adc568421f806a02d47bc826309fa116471686630792056c0dd87290e6e1c746e380670aa6103410f861b0116090a30dc873100d13f6131884b1519116671689e6806b098c05a8459006a2fcc32d865f1e861fc40af82c70a9e371c29680b5137208ec54b403584c63fb422c8035016a26744f38835006a02d47bc854f0cb2325c5718f3309fa186a41ac035016a098c7bc872f0e861c8c2a786591e6620d430dc61b1419116605a80351aa6212c22c8035016a354c42489e79d2e26e24cece770cb23e42424c65907991d0e33183c90ed50be611782f884c7098c5d844bb8cb6197c2a7828f82b601a2131c0b5006a098c6c58ba509761d0c147829b001e057c1e947438e3e1c843a147f1816a3d0c35ec3f910950a3e25d80b5051e1c9c5718f8a851f098c25d80b5006a1d1427e828f0dfa3e2c3b3854f192e196414980690bba06241e644bb84c602d401a84bb0dfa1e8a25dc263016a2e9441487190e36013438a8d8b1ef212ec72f88431f020fc41ea83f907f60e9c7a180690cf21adc35e869b0d3e12e47d18a8915163d3c74789e7156e267225dc263016a2e946c5803509763e2c2a78659079a0f4c15e806903123b840d687f0897702d4147cbf3134d098e05a8f790976098c38f872115c612f47b38e9700ce087c4d38bbf10960f247c44263897602d47bc803510923d9c0af8161134e0a3c3938fcd04c63e0a4cfccc90f5e356a131c2330d3a003c11d829504c63fd2147cf6702b612443a284b300d20a3c1e583f907da2eac7e34849897602d47bc84c1097e325c03387271d2e06ec32d821f134e3e1411dc8490476003a25dc0b50de212ec7b384b902be05840ad80690e02267c4eac28f03e1267e0428d6489771c6438d804d016a20a438a86f11ef212ec39180651d2e198c32d80e30cf2209c3808bbf1086212c7c086b710de1af41ea83c9074e04ec0f8899d13ce267c4f48ab713a93ff61938b230fb62b6a52dca5b11613c5e78b8b229ff72d3420d8b1e9f230a6c1e94f799ef220847c880b49ff3106c5a945f98bf2196a7fbc355025a0d3a7fac6fd05f1201e00788491b320b9c4034ff382be1a7c32e4d658e023594424c849001d3fbe3b28a9f0fa53de67bc80b5816a3fb47f74a578116295a7f8c7fd0bb93fbe54680b49fdb20bc4214fe78ffa3d9c68f8df381123ec267aca9f17d633d26e1cba315d62d342518b0496af2d5c5ac8dc316cd31a61aa834f073603822f4c5af0bd2173205ac0b5177e210c425885b17621c5438d8df310fa3ea420084b918d22cf26f9c0b517623f9c5df88431096216c437871b0e2a0f5459e8bb717762bbc5a987af1a12282444b8adf1be53fae6fb8d089fd31a6c32d4fe7816a2efc421884b10b62ec438a871b167a2bbc5dd8fe71f522f6c20084b918d3) (ReplayFast.packedGroup 6 0x207c06286730ba13ba65df902f1751172640f85c8832f16c40cb4c1d903e3072005c6010015324e40f8c929d571dc47554c25864e3092772c72b1e210ffe1ff8f149c5f2174717495d90be2572516c81f1459322e4378bf9191627022e4c37b0b91065e00f8196983b241460e400b86e2002a52cc81f14b1391e04b8e46996b207465a43ef87de403a291c52300d1353e7248d4e93db39244f64c25903e309235cc6bb0d711fc621687f0821306940844ecd9fb2176a55ac5af1569386642e8e1890e721cc7744cc38ce6330a725c81d1c95326640e8c989c5f1804717401b866e006a015c81f005520d621688349b6b206c6da460f802e3d7208cc60f023136163338ee495030ebc54049d7903e275a136c31b04d928362208a0c990f14ec7c244e18b021382295c08b0a5525f629d8c86805321bc014448b891625f25efc39d1d992e5e3c486f693f71a1c280c1b70d5d10e6188844c807b2ecc8268823176610e47838d850a022d445cb8b57205e2f7c5d78b3716de2e645bf8fe51f2a2d7c5d189fb0b2e16bc7e0870b1036127c1cd8a03007a281a4fdcd85176610e4783882513f52f7e5ab8b5113d241740878baf16fe2cdc51c8a7316de2e645828fe51f2a2d7c5d185af00363f042cb849f0e16280c4c48967132a170c2e984f314922f7a817c7890dea40bc37b4b97887236145d9850120e241bc5cb8bb308723c1c6c28825166e27ee7bb8b5114fe3f045b78b7f1f2a2c7c50185af132a27ea838cbb308723614280906d176610e47838d8520bb20945a882a120ba29fc73fcfc11412225c73f506f8f123d8437b506d972e1e2437a86f7096a40ca21cc823104a10e2713c4151a12389c7034439976610e4433886910b636147de8b37147229cc5548b6f17322d345bf8baf1fca3e545d68b1f1a8e18042d7832f140628045038995126a26dc34c85ed1c5e389407b80f50cbe04f41de83c307b20a0c142906b914a385c2668886972f18e432d854d172d41a640f8a1ea0cf2d9c5a18ac517fe2c52832c5510f49418e10b86f68af715ec285443988722eca830c7711d0d36166c28bb2a0bf2d144308b7aa0bb2cb45998b2f1f4a2ca455f8b0f0d0a2ad282dc8d502994166736821504ee09cc18b8244a0af08547714e6d841e39b2612c0c306e2309277ac6391de9415631b904ea0a708541cc8e6ca0a318dc1cd883ea09f0e8c41f4a0d941a0dd455d50418f5a1fa2603c20f180d40be3918e45953e1c943b54d238c662cd260ac8750c6e379a5ffc32f06ea40ba5cbcc970a0612342bd84e496bb13142c48502966b21c42d286c2941b0db41b88ac0905f0cbc4a989291d291fd630b8a1f14010386059818101c114065d88bb30a02348441d85dd0cbe176c0c0803517aa3f9a3a0cb9910c62d32280cbb1176614043a08867108e210c50781830cbd1d065d98bb10a021ca65ce872916a21cc43a08a0d16de2c1440f8b968e8320bc330c847191628fa280cbb117662d743a08867108e210c3fa82cb166a34c420587a50306061c33086c90a5a14042d44b35908e2ffc4e047419762208c8208b5d05422ecc5d887090e82091c39d873716ae2ebc59b8a3914e62aa45b78ba3163e2c145cc8b7f16be108440d885d0b5e31bc827809f140628145048b4d137e262448f892b11da277c44b83d706da36d460f8d610832391460a474196ba2ec43a08735175e2cd46918b969bef37dc71a403d9312259c4ca89b70ba600f4279504f90ba1f5476888690ac61dbc7c98fbd1d0d2e5e59b8b9910ba2d0259ac7d5166a2c0c5cb8d2510ba3a0a047c08f0b991d065d88bb30e82361643284389a47207440d8afa96bb2ecc5d887091b0a41048278d230e760e6481e8b57166e2dbc5d18b99163e2d7c5bf881b1f2a2174210849f0b2e16bc6238a03140e26244b38995136e174c27989fb007b1a6435980b9007a2d72691d04f20822ec45d98d85208e1c243a084e7166e2dbc5d18b1f15d60cbc210903d1732217440d8aa914e628e45bf8f951f8216bc3008a03140e2624481899511da26dc6da869919aa348c36886d301ea3c1c4418b4d113a0c341b98e25008607f412c504f97622ecc8238bae9b0b219c42388431b0a28fa826c8670871412e7c48fa2a09321a4626504790ca3cea822c30d1e81410e0fc8c0c9e4304f47904fc981123f22820c825176140fe31485daa07b208c5d8403983d600e281dc36f161540e63b988a0992703d405f8c92a06b212c50786ef206930b62f08e09141e30b44255037941e212c37d82c7081540d60c0835497032e045f78ad0a067397c32f82c72063060c0344f7f9efe176a817c41117dd3036224844b05a2063c606502d834206ac09c4c85863611b2584cc85161111d61ce8474843f14bc10f502b81ae17da75fc0d91d7d40a60c881c2919731ac4655027908e210c1fb8a3f0aae1544812c7fd0bc1408e0ad865e93c3278442350218a4e33d280fc54d0b5615e43b2501d835a1a9280dc41d056d36162a8865a8a47056c6c28efc8a3f147c29184e4a03318d41cb80d7039a361a7aac84b0bee035c5ea422f845e3d524d5c05d135619d280bc5a10d85405668e8842815302a4064501390da213423b81cb0dd540463178c589fdb1e147f64fcf843607b47e74ff5908e1fcc42547f58fea3fd4375500f82b6198c2be8fc70799))) (q (q (ReplayFast.packedGroup 6 0x3172166c46301220fcc584882507320b343d58bab1a663e6c73887850a4e1d0a699c16118ca34cc1a68d811e8534ce0b080b702162fca632c0cd01fe02da3d5c46301220fcc5848825208e1eac4dc4b098f860a647b847ab8a5e02441f984630376004421e8b0900ca3eea1a5c16107ea0d2c29380b702161992291cec104360b1c74d43f388c6024422183f317660a6c00983f71d123cf41e8815b17aa31a46c88fce87e7118c04888250a4634cc1f9834f06aa0e6c07083d1079a0a64780843c87e70fd41f9852718ca26e40b087ab0cca374c7f74d3388c634cc10d8ec105920b1c6c883ca9a67118c1088c65137205843d58f431ba61a947f78d810a4e0fd23d5cc010f5531962978c650f56155c74e81bb191332243524c658a5e33d2291c3f71ca2148c60ec833069d148e291821b059236446be452384220f9c3c785228f2b1e5462747a780ca018c3d34bf587ea01a40ad8a8a88870244231844317651e2e3c5902088f71cc4829444587ea39c41a8821701ae01a2221c2f3104a0a561fb83e7141e1e743cf815b1dfa30c4457829517ea10f2179c78907cd08a637d80350ded02465bf809116de2c145a68463088608a45d987ad1fb23ef43c487650a4e3cc2114cb9917663f645d7807d0d0a330c40f8601155229cc51c85af05e6106c193836d140628145038a091312247c495899513be26dc44b84191c820d7c2f68e2f1ac203d4452844504520c1444387d908f634ba222caa9147222942f68a731c2e0adc2668d330d5a221c3ec84451ba9302e1808a0b8656285a3ecc449089e0f543558c6510951726505829e888710ec7ec8b50882f105c182844e85e71a1478541ad864e23b208cc41f203502465828ba3169a2dfc5b7906b16a22ecc4f4906d147229cc5cc86010d0a330c0488aeb06f20c34386811905e626d44ee81ad1c5e32ec3db87b508850bce24f81ff137e392c60b8a2282332bac3428cc30c022aa45398a390232280c17944438efa1f6470b81b70d650bce4128d5c835b280c4ee870d061a1a1471d88570fd2334c20e877d056d0466386830d03fe0de42d789bf1312240c48f8995135e307412c85ed017e030c021889b113a2ba478c847b05e502465cc8685198618045398a3913d2091c04885970e1604644da89dd140638bc35981b7035a1edc3da8e1706161df465d41ad90ae110c3f44119893e16bc4df898912ce265451685d309e6292405f804111362ba443f81f9181502465cc868516be04645018a6f175a06b4567809101e201f208ccb5f0e76091c3428601155229cc51c85af132a172434c85ed159e03942628047074618e476e80151f5502463008119012238f2836d06b175d06b639d81ad20d917264c488cf123e1722838c3050fc92a262978a88a0d7118c5d9905d90ca394a827c85510a2103c3d687a2a09b18cc397883e807b2cdc582803d17663f0e43386609cbb21c431985a5107e3974746403d960a00f433c8b6f16fe2d345d185af10362ecc8238867104a2ebc7288b1f10be3e4c6e74f39877a04f4331446388c62ec26e7c32f1b9d3c563998e649dcb1e4c772884a8e531bb437d42e784ee09cc173824488c7118c3948741960a41245d94729807a19e423186431e2a204c5398b9916de28e45548b7f166e2d3458286011da22ebc3a08bb30c2e280c5008a07141224ac4ca8935136e225c34c85ed1c5e38942418825163e03d479c8ba30e522bac7928adf110e0f644524f398da62ba444388a111b20f646dc8d489e2b00f433c846314e62e645b78a3915522dfc59b8b4d160a18042d78f15175e1d0420a86171766280c5008a07141224ac4ca89b7112e1a642f68e2f1c4a209458f832f01ee03d44a9881b17461ca457583731e4a2b7c6d383d9044e41aa78acb051da3411c5d9497b9406265434c4729873200f452b8729042a39b4122826f12f60d3a50fccd519b62ffa3fac8bd018d118e5d8817f9e2a1fd40bf8b3708c641345d9439f873e1cec41f4463902a203434e8679066e2ecc433884710860f541658d310816061c2318baf16de2d3442f8fc31d06280c48f802b159e18dc6b38f3888c73f6422bcdaf1f25097e31988710e6a20fc2d28c7310161bdc00782c104be08620bfcf150fea19e45b78b7f166e207c2d78329143e23ac50089bb1236115c43a8bb3173a3c1c7688c0917f22e8c5d68baf0596270464f90650aae15540bf8b5e88af0ca45b78337169a0f5c30b802b10b6217c5678baf176618dc7ec8dc30e6e413a0bfc69d0c661b3422b8463107e1cec35c866309ca00540bf43a5907e20941d24a138c66284a719c6330b4a38cc7f2c0491d1931ce43887350b4a31ca528cb4b00562b323facf150cf2190c3fa8813102a29cc5cc8b6f14722dfc59b8601176641345a683d710c23f9430b8cc3140628044ca89350d3217b41de83bb09062c1c6dc81e714a141365ce8f071f251fd678a8b9916de2dfc59b881f0b5e1fd450f8a0117663c1c6048bad14de2eba3facb7f16de16bc40f8b37173219e45a688610fe9331e1d08639198d06b631c80470e76369435281ad03463562807c37b1579378e1b68cf3068607e46f14fd990ca1ef27cac5550b553e1618d821317bd3b2e40f8eca9ebb273c47048f5896a01a2102c81f1142229443f88f5017e0d0c1a3837904093c5601e8bb09e23) (ReplayFast.packedGroup 6 0x49e239812708dd0c5618a8b0292fb1ccc79f48359eca20d24b6c719161122161ce8d92836b06d415b487393fe367456a42ed85da25b44be4835a04e210c423883505961e92424c5450a7e1ab22b8c4d7091d0c5658e8571062920de23284691d1d20d625985511efe198a35ec7910d79202e40b83bc863b0c7410882769013012c1384801841a1bda3f8ca0f00d2212c16386f68fa306dc51d47cd872e39923d4c5e101b240da3c5c843108e409c02fcd4300bd1a2e50c868a8f0f28dc423476d96ca2eec365c70b17511a2e5dd8bb717522bbc5a9868b16150a2e14580108d8f06f4225463d8c7a3a3a35dc379157118f60ea8463830a177217ac63d05ea118a35ccdc3166d001e00385da8b93409c42380071afe17822cfc0b90235161e5978b2d1f4a2c3c6bd8abe8a5329c45a1451f8f961db2134c269160513963679060881b24ac26143c797fa3a5a1d0cec107a10e7e2e483d2872b208401e431596fa2c746c48acc85ef04bc024426996da09a452842f18e062012174c2f70fa10b963d787710d9e0ae63aa8f4910a50a2e26e8bcc84d72d645ad8b6314de2d82134cb03064e2c7212fca0d201d05fe39d83a31d3d0276438873720a900f64118013802600f4009817f04be027466387351c661a74439409d8026097c43a817f0c660e7c04e8d9707d60e5441a8323209a11dc1a88ec103a203841e8409d8026097c43a8c6b02fe18cc04e842f085a3b8434e859f0d850276009825f10ea05fc319839f199609a413587a1013a1a7434f8ee105160ae401a88370fe23ccc2ac86cd0a3e1ae215cc8750c660e7c60a8fe48517168435d8f33062a2004034409d84be004c43a817f0c66332c134826b0f421f345f990171e66197c1e5815f02b6027403486c7051626e42948ee084d7097c0098ccb161a2ddc4128b27133209ac33c869d1dc20a64628810d07960f4c1ea8d6307423e3c5c3426b802605fc12f863310ea405c3c342698026097c43a817f0c660e7c3978c15009209a4135869d0d3e3a342d086bb1e6611cc1e582e505722e92135c63310ea1cbc1cf90171e66197c42483cb02b612ac4f7806907da2212134c78b0f0d097e009817f0c660ba443887350b4a2094134825f1cba1a7459a426984d61a7c0d086ca84bf0f1c009817f0c660ba439a8871107e3c9c2d2825f1a461a7434f8e8d09ca1cd41348ee11012202c17887a90819097e4388d230d3a1a7c12f879702b6284c0c383cc878f004c0bf82e90e6a21c441285a5078e348c34f826b9a0e09ac21e43c7802605fc31982e90e6a21c441f8f270b4a2664691869d1d1a0f1c272c3a5025e284a1e3c73504d23b843e1880885d3004c1748bb310ce319a174c01305d22ecc433884710863cbc1e38c0085d32094636801302fe13945618b2716ee3ac44f48b870b5e0ba47c98b55161a2a24271c3271b990ba6009817f09ca2b0c2718299104a0ba41ea83ca89cb2ecc4128c6d002605fc43389e10696359c33c8ab709c90ba65938b5508360ba2294c59f09a614a42c344e380262ecc27189e0958718cc433884707f63cbc2d0861c94e32d145888ac1149716bc6bd49998d3e29c2424cecf0df105fe009817f00791d0663d8ba2881b10341e542e9970e2ddc5868c2515ad09ae174880882ff05fc0098f27176505fe009826b007b05fc3a0803c862b0c54802426b802609ac43a8c6b1765138e34f869d1db109ae5d98c1d0cf232ac4128c6d00261a74271869f10ce211c42183d507f60fdc79785511d2e292c07188490c6e372c33183c707922adc13542f990be2d32135c7cd1332003c27283a305f220fc135813690932e8c4248a0307ea2ade5a6885f175d21265b789bf160a11644248c9f16b22c4c55b8ac29957004c5d98c8990ce0d2a636c013176631a64338f2a98cb2c2437a855100d10e861d081d10c6e04d262ec3271d95307600989e117652eae7de885296131be416486f495133ef46364a7194e2057c5f98f91010129c60438089151127864338847108631ac1fd8f2f0aaa2ff436486c31fe618dc0e948d3848a09d211ac23504e920060ad82ef85de0f42175c80b10020bac19047ab843a0b9a2d5c50b0a12154c2d5478586be2cac7f1463d9a8a0c92009c8230025148e5d78aeb0e222d7a281c76f10823d42272cb4d17463ef41fa8a0513be2eb45d78aeb0ee2352a261c36d19550fd67fd83f488c70bac13a440d85961032221c55709850d2e4f08842859b338c429420b9b363b02009cbb30026332c2314091864e2962005c3270b5e35ec4c9899b123a234c005401396fe02447688bb308860d2c048846307ee3cf44128b9916a20b345b78ba31036005c0098f9307ce1dbc6a18c6903e6082c0f68efd20ca3a242ab8555081e3ed421e87850116280c27289bf0a461b8c38485030c7218f21a5c34b17651e1634283f48a47206c3718baf07e71c2c5af434b88c602441fb82cd0696058474d8a8b115e0aec60e88448697118c04883f7059a110c1a583f302b631a410d82c907cd0fd67de885687e72a2c1e8806700c63b04538434b88c60fdc7cd821117ea2a2c1f385570aa2057c32d8c8914a50b36231809107e60b3414d8b091ee21f04007815f07a23fb41fa42cd81220fcc2218463104a2c2416687ab02c22eac2918c650f0a0d2c5fb47859ce2149c74b43998b5e)) (q (ReplayFast.packedGroup 6 0x352462e818f038102665dd8679176e33245018995123e2efc6458b9f088217041678b0b064e17142ff82ed02ea18543178b8515aa0dc466a880f013105d638485ff177619e45db8cc9140e26dc50289df14022734501892b173e1ebc5598a430c862d942cb8bb10d5a1acc0ba828b0fce209c52b8b850c82267408785110616070417f82d111ca2f8429e87588a23063421480f70d4a0d8c2c082210e0d0c2e5b28a7d0cf22e14320810f1cde156c26586a511be143c0dd42ed8bfe17046648a07136e28144ef8a03132a1ebc5598a430c860bb42888597101e2d9430a862f06162e122e2c5db0bba3b347b38f810302283a288c3270b82332450389b7140a277c501891f0f5e2acc521864305da165c5b28df90c5e2b541b8809981322ec2176c2ed0d590da61c88e648323064c0c8835e85db1f8c359817505150b3e2008c2d109612e47168f670de6283c7ba81bb02b60da204cc719096e1be404c85e085171dcc3ba8de4835b08ec33c8bb7164a2efc5dd8ba919921b3c501828b0d3621bc14a8b85189a25245ba85af035a2c2a145cbb717761ebc5d48679199228044e68e3714061b3c5928b9f17620a2c4a48b7509ca36f44138b75132a290c5c28bc30b5e088c47683311b890a2e5d48bb7177619e46648a01140626544df8b250c860b3c38486cb14321c2c4138b8505da203c40e8b0b05164044185ccd515a90bb65db8bbb0f5e273471b850f0376170460287710d9e19e43218a570d4a26742ad858105da1c1c374823303e6076c185840119e22754254808486172e14287866314862c2c7bf83270952254c04285bb1d16371443942cf8b822e7c3d78cc91402273471b8a0513be280c4ca8771164a1f8c2c7859716ca0bb41e4880f103a2c2c8088ad5104e2e141458cd4852b21bc465428b8bfe27fc62c8b0a84772ec45dd8bbf047619e414582950a22290c53e8ab316ea2edc592826316a62cf43d78a75065e280c5008a051412247c4958995126a27344ef8897061621f4353869b0d3a1a7c5c28f730b5e35ec1678ad50b8a0b341af80f501ee1f34406881f16161a2c577830d02e62adc58487e10aba1d523e6c32f0f5e0b347218dcf0dae222c44488ff11d208ac2afc30d02e627b2288c28b0cf2290c53e8ab316ea2edc592826316a62cf43d78a75065e280c5008a051412247c4958995126a277c44b830b10fa1a9c34d869d0d3e2e147b985af1d2a0b3c56a85c517160d7c07b8511103e2c2c2af85ed1aca2d943c58aef19a6305c56f478b872e3c522afcad5156629f43458aef061a05cc3f4855f16111a2e38d87cc8a2316bc495832f1b9e390c36b85108b8b2d4c592836b15e20dcc5858aef0e363992288c7af120a2e2c1af80f5111621fc47f822b061a334c0b9903886172c941978b5304c61b64423866107aa2c2c1dd8adf103e2bc41a082a51c810a5611d828b0cf20ebc795887d0d361a7434f8295148629f45598b75176e2c941318b53170a3dcc5858cc90f5e16bc167881f15e20c9c5018a01141223b41668e43123e24ac4e688970dae358468084c3083203d44458883110e24345e488a512421dcc288875885173d9443e86b71eae3b3425c8f670dda056c3f8423b97762efc11d89490cf20a2c34d869d0d3e2ea418586cb143217143848b75176e2c945c28f730d9e1dc466487af0b5e08dc5018a0112a626544e683271af61d5c5858ad504f20e5c0238edb1d110c2e5d4823b05161a6c4a48679148629f45ba8bb7164a098c5a98b850d9e1dc466483c91d5616bc4cf8a03140236f44a98499061626fc47b428b929219e41458ba90b8b2dd45db8b25167a1b3c6e785af1cad0a2e43e8679108e0f541fb828b176e2ea452389490d9e290c53e8b75164a2d4c585876919920c9c5018a01141233946de891f1c86225c6ea82dd195d0a2e43e884707aa25243458bb712922ea43678b75164a2c2c664832715e2280c5008953123e17141a1423b84762efc766878b0d6e21f211dcbbb05162efc11d90270f0e211c2ed85e11e5e18ac5fe8e7284771a7c34e869b0cf23d5c35b84911c5a3d9c2ee8e97164a08ec365868b0486280c4958b851752204440e8b5316163a5459c8ad4847712a42598f2f0f9e212c15f82c9079608ec7d6468b976e2ea41e4c6cf0ee23e1c664428b97762efc43e8679106a409c3c38f81108e176c2f0876f1e5e2ff40dd86631d2e0f24734861914ae0a2c5298b4b03e607c411988c50d152d2e5d48fdb0d962ea45db86cf1a9929c65888b4b15820cbc538437586ea2b5259ac71b112528860c7816914412afe55f8c5d15e927b60e1844e91ef27b419888f696130c341138a21089d2b360e284749587247c6794a71968a2d3c5f786cf14790f765a68b5f1aea2baa0f5c1eb04890a2645288a1110e29c407a8288878321fc44388a111b209fc1ee814d07812ae615d829e920b0c2c3ba87e4812f025c48287e50fc630a451d4a6582b6283a019c033005e377c5324ab78fd21f9c38487110ede1bd45b284b51f452a263ba83090fc929c6456887f01ea15aa528cbbb1433291c57746cb8d962d92506cb7513c32d9424f8ba88d0f2f9c109806887b31a1c6404095812a28ec5f083d9089126e61ec8be0933300bc68c47298f121ca45cb47d19572287c56d44738b2e132c65d87d10d65017e423805f1085) (q (ReplayFast.packedGroup 6 0x21122c0ca0310b114465bf8511159e18145b74511865e340c56744db9d1a369436144d99bae281a26ac5db1086211c2ab89c089a70f6c4dc448d96922c6c5658bff166511d656b8b55164e3e5c2308c6088d723f47534461940624ac4ca845488bf280c4958b2a88ab35ac74a440d943e2c540df8a1f16322184540866718850d9e20783cb07dd04361b3810d16cd0fbe53f8fca870f127c4404367821a354218ecac716f633b45a242f1968606fc56240d182a2034208eced702390b9e630841b081a280a146cd471f96214a122cf1f00d108d640e8342846303c43048dfa845f1dec756422d842e01a210ec6f5107621320e2ce6316e9069636b8952824b334c4fe8d4681633e1447a4015802a011c1ce8237007602c40928d45038a069418d8bdf058e11da0d2c03b016208745ef8455002a359c4238bbe824b09d4139831b043902c67c28829002a359c7e380151ace011c0bf839d046e10fc0e281ab02620204065803981c62efa00ac0b1008e0e7411b803b10b6117c2308c9104ea2f7c6a2902d035610bc0d781a70bfe18e431a862f0c4604c43928879002a08740718125007205fe26b84ab0a0d038e0348a0f189d005605c806700c6084c07180151e1e141c3818f130a6619946d4817f140229d20bfc949183204de5ba8e63021a1742058c047073a08dc663831f1ed22f7c6a281c501620b1c23b886d177d02c6023803b063e0e747b48bdf046602c40e28069043a049401c84d70956141c09b8acd08ee06ac0c48130826f1fdc1854125873a032c1f740b180ca019c2d1821d096a1e5c1788506807700ec31c8bbf016205fc0348137073a011c3938f5f024a0d9c066883d09ae129c283417f826e1c9c1174137807618e45d841258802155442540ff88020e7418f9012816302c41ce80d70396357a01dc0b1073a011c09b8c77024a221406681c501fe05fc11681a5046200ec11a803b045a02c444281c5008e0e7409b80db0e4e1a2c11b80111db908d67dc8e8d0a1216ac2a9831d00d100ee0588885008e0e7409b80cd01fe08b40e281a50076135c5d942318bfa1354531422d82fe02c4622822d024a011c39384db0a161674034822f84220c6c5ef422d811602c444281c5073a011c116873b104a359c41b846b1e7a234a116c0ff177d05fe07f804702fe3ee46d2417f808e02c444281c518ee05fa0d2c207045e003a0bfc6a5024f209c81e40ff81fe02c4023839d026e033406d8125020220f444281c509a600441c3831709aa135c0938c4102fe20b2093c0b1110a011c1ce8137019a036c0928101107a07142698011070e0c5c26a84d70802049c434882c81ff011c1ce80b1026e033406d8125020220f42008c7701fe01a41088f7a81ff129c28485050e7216747ca884a816303fc058873b176104961ce80d7023f072c6c3410d8b6216bc5bc4101840e10047bd40b181fe04941ce8047021a02240818101038a416475c80b1002e3b7a058c125073a04340e28d8701ae3ae408180ff0202011c82c80891d1a06940d580b1048a0b9c2848211069a131424680690b4215547f083cd1c8a212c7c98fb71b522c9c5bb8ba1170e18042d7828d167d043623a80ff024a0e7402380db019a035c08f82310162091428484d309aa08b40868317046908c600b82071cda31c4007823109b23b72122c0b1094e0ff4034831b048903fe092839d008e1c9c11b80ff045a136c2c080cd1052209c08640ff8e4e0e740238f5f024a03fc0d581c50102361c26b80d70a1614242a983fd190a01a211bc237062e09d21b3c39d18e904960928639073a1442122c5c504ea11b41b382448b8b022c043831704ea31042364581873a011c6c3850b0a12072c2a983fd1eb201a2118c037021a081c11882728a2331d45df44758a220e741a8846918ea11d2288c39d18ea3bd45df44759ace2efa1f7c0ff038a357a185c7190de90bb667c85ee859f100443488448557219c421429586a239c406e82c900d10a2e0ec82d3055608ac48b830e847b211c3f6884a847708ac47d88ff110601e42dc8683099a17b20d6c189141d05d62ec81811cd22f5482540998cf2026442d8bbf176e2c945dd87af10ba217c5cf8b530d361a7434f8c8b052a2e147b98ba9189a25245ba85af0d9e2c2c193895300e2264c5008aef1af6216418b8ad5081e074423a4099847606b45928bbf19160264556817516ea2eec33c8bb71992280c4ca8c8b164a0b3c145823c859f1c245ba8bbb0cf22edc6648a07136e322c5cf8a0308822d94388859719d22ec457786b30ce6209c167836916150b3e40f8bb7064e390c4ca892b14fa290c33c8a57170a26742d78e3d0a2235ec47680f503821b5c5ec417596ea322c5568bbb0cf22edc6648a07136e28144ef8a01126a280c4ca891f19161ebc592817516ca0b3c11ecb0b17622c9433c8719104e295c5c2899d0b5e088c6bd84c515aa1c1c1c9878b1cda08f2167c67917762edc3d78c8b1992280c48f8a01126a28144ef8a07136e05d45b2828b97622eec33c8bb71992280c193881f1c86281c4db8a01126a2654495898919162e7c5598a7d1486190c38c882714ae2e144ce85af1c5e38f428889531e2203d436b83c1167a0fbc5078f8082eb2e7c5dd8ab3148611042cb8ce90d661f8c39f86730ede388c4258f8111ca0f542008b3d1616) (ReplayFast.packedGroup 6 0xf541868adf1d0a250c13c88fd17ca1eb46844511859e37ba247c1b1089909f6204848e829b20441de83bb160e053446c88db110e09f444642cf920e0b3c40d8a9889b3136430b448d81e20ddc66a8cdb165511ee4bd8a6e87bb219c82a42cf859e2084483881f16090b3e4108bb310460b3a1c4c017180d0b3e412838907ba0e6c200835101ae283c167440d8e5e10321eec29507de3f0c19087d516a2241c410803d1f8236a450389b707ba1cbc5cc8b5f19d2199c5c643dd9f860c843ea8b51052a0fbc7e08a0513be0e24206902f17323ef423d83210faa148c1ee440d92421bfc20488e8871320841c48321052a3f0c7bb8b9d091a1a1440787d516a20fbc6238a03132a161c294803d081a144455e448d87de1f545a8848d1256280c4108fc087132c5c4d78869071124fe500893512a227346d1864f134e393c28b893e935f0a54597842106423f0c5bd885d1eee241c410803d1f8236a45bc8a070cce26dc18e499d842a2cd450788411e2d06be0d786a49177217c6844321864220161258bba86430c84483881b1f6e27a48238ba8864301fc1908907103e3f64585459d9b56228470a88ba86431e4c65887930642154e67e8bb0864326743788bb106421efc40243218f26167410b86f1042a2bbc5a980c1176e26bc4148b2504c626e47d18553104e06ec32d87c514ae0c824dcc373120e2e7c53e8a43156620444078b93038a19fc7538a03140224ac4a88f2517160d7c3278199044e065405585190a2e2f2a4d7cee50e4520163c98d831f450c861908804933b1e4c6588c4b176124fe5f08e03115224fc40883e9077a051c4ce49a7901a1dd413f8756933b204445088a91bd622b449f828307d20eea1c0c86f07020d3c377884c92fb035c1c2835092431e7c83149178e22334a483cdbf16e923de53789fd1c3123d62c286a491e327f4664422d845a0d3a474c39b1e8d237e7978e5e8ffb19fc3278e5b10a11fb640682b88f87122c2bf87668f831f043e1800c8e0323c40dd46ff8e5e038a35ac6d30455182e5698b23170603c43028176853f022414f44979106125c5f04551865e28f46d344e38ece15fc3b544df89c6318226ec4331a6d10f61e883cb034e10f2247cd43108911c643185970d69034e0698080864b0a6c1e842f5864a021c17a4443896e25f2217cb8515aa182c5b2436995aa0da42ff8df916ca209c0fa43998dee1bd410b84b900d10da641384fe84db0b2410d423796ca180c3068f4f1709059621783ca82171f24080c7cb001903fe217800c8033006407f8101106e2f52080c39108020d44626886f0722006401d88210802072406b80cd020220a450784430102209c1a782c920ca123c262810b115e0594105c0990cb505963f68165010e082a085cb57129202e43fe810a826f2e143458b92821736a40e28b8507322dd2068c4011d890066626882710522084068872700961c6c437886d080207241c8870106a21bfc1a7826d0172038410381370cc6197c2a88c9720ca295c2be810b00d227d400c40d190de21b4410840103920e44414882706a20da41a780b901c20b2410381370cc6197c2a8906514ae15f408580690a5e006600680d1003104de4a484ff173e2b545928b85026e2e4c5f6823083930e4404285570aa215547bc83fd08020d3c5228207010215c4247804b09ba137c37f8237001a020c4108a96810721bc0e48ef708e10206040808287fb20845df4245940631ba042c3911b3e0ff41224083810a020c00648d395aa2e4c5928b3d170a1a342db8d5714bd232e2ab85e0906f019451f902a8f8f074431a88848f8b1f1c3e2800c85bf0b7c3dc88b088b321bc4e08470884b10946928d2708b20434693881912a624944c9858707ae20ec56389311042231222ccdf5156a20dc73044259a4a04346938b1d162a2c4455e8b0f06f6030c1eb8b27068620dc48d842508b1231659b8b4d163e2ffc5674881802e019c2ab8f0890f3037403448738f26314a0bbce0118263832018c1f9103a000c5da834102ee2cc2017c02f00620d8452a42e190a20b8442a483d93462c5a41bcbdb104220dc5a6483b80563174588483790ce211c1ea834b1a4e00ac48d88fd0b82208401e88351b5e20844118415175e2e345bf885f1c0120d64108b368ccb12a42ed429f811610f214acc6710ce0a7c14a8907104a20844118acf16fe2dbc58f8665173120b62ab85da8fef1fdc5ea429598ce0f9c1fb8833052a155c3ffc8310bb50aee2ed85dd0aae1f3a14fc3f7108e0fdc1cd835101ae29141ca80cd0fda0d3c0f682bb10d220943ff8087053e2f546518069011221942928d0d0ec91ffe0b282ef087a0f323f6c3f70fd91fde06e85dc8fdb3cd474447e191fa253c65247cd8cfe1ab235ac1bf0c221ad2267c789099d1ce65ea884a8d1738343468dfe8d0719e452f466581e23a9434c463d8b6217342358984801f18cc00740118d1a3392007c7351449003676c800f0022003441089a68bfb018c1498f128b8b16e436a895283d718c40238d67074618f404480871d1a1ffc77d81eb04ed11d63538b8715ae182421d84748b5718ac553437986f20c340ff841b18c20c9c6728a031e8208944df891f11da0f841f189af068a1b445ee4197832e2142191c32308d9143610a86f3009214322d1c0dd1c991676200879310da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c64342cf8e561e5214ec33d0ba503ce0e886350d9902be483881f059e2efc58580f3070210047d382cf12922efc057879d120e207c585838104ab100442540af859e2efc483881f16160e0420080f3129210dc1a7839301c2397c12a8381120e207c1678b0b01e610dc5df8401069e0e4c070829d0ede02ba14ec381059e3ea45df42559c7e319a057c321059e2edc1c087af015e2e7c42e8b2508821f544068b3d04aa10845c982b901324022128c7af1a7507161cb8f16836b0dcc208830d136224044a18d8513f6163c2ca8095113a2f24021822704a103ce07982cf1292241c40f8b0b041e085c0578b9f177e0c84407885d036a1eb43d78bb1176e1e247b08e450ece2e4c0e2850f053a19fc327808b12a2122c4d9830b19d22d920dac321059e241c0578b9f10ba03cc40f8b0b177e252440781b5176e1e247b08e451726071428787fc836b06d41c0c907059e02bc40f8b0b177e252419087d510fa19820dac2cf015e06d47058f8c836b0b3c0578907103e2c2c4a48217177e1004079844104aa2e4c425879d16763f5456a8a0f02ce1dbc1908b9f10ba2cf410a8aef14fa290c5598811101a33245018a01140a281c4ca8935139a277c4db89a70eaa1d5c70c850f05062d940da86711c46223449e83e90702380c79c43818a1e0b3c0578fd512921bbc483881f16160c843ea880f0ab615947ca85ed0a1a17e45c241b58d5e06d4356425586420b3c48380af173e217459e8a7d14862acc40f880f0cce19fc49f885081e70b3c4a48907103e2c2c1078217015e2e7c5df83210faa203c4068c6707ee03cc3c4879d115e2edc5fa87cf027a2e4c0e2835110fa117433f87af0a06194448889d081e7241c1678bbf103e0f9c58540af859e241c5df881f161602bc59e83e7059e2efc483881f161625240578b3d18ce216c1fb83210a222edc3d7880d0ede1e743cf80f30de60d543e78c3107a2103c13c8ce7046f3d243ab40f3859e2efc483881f161625240578b3d18ce283c437885b0a222edc19080f3139e2814673840f04c630c40ad8b931c5615b2079c2cf177e25245078167120e207c58580af167a319c3cf879d0ede21bc5a9885b07ee0c842888bb70f5e290c559880d0a061d5c207827919ce3bf41e88a09172640d43e788971c9e1be41a8821506d62bbc1868449054e0022057c0af0642241c167881f16162efc4a48511176e1ebc35380f30dea1bec3848381042a2bbc2ae8a01140a282449a89cd13be225c4d3823716a6217c6698773198a0c8418682cf14862acc40883bd089211341bf8169031e228a11bc401041721bc42640f3859e241c40f8b0b177e2524507820b01e6103c20a842116a62c9443781cf186503ce48382cf103e2c2c4a4821515de2efc50781670f3a28fc3b7900d06420b3c2888bb70f5e1a9c5218ab3101a339c15c8a01140a27344ef89a701e6334c18687110a461f9a079c2cf177e03cc4a4420b859e2efc4a4876f015e0c84483881f161614445db87af0df21c241c0820b18362bbc11b8ce7140a277c66980f2846f0b3c4838949103e2c2c5df879d147e4032105c2cf176102be1678949177e02bc20a80f2815f02bc167820b17262efc248894901e60c8448382cf0a222edc3d78a7d14862acc407880d10be22ec15c8a010eea1dcc4a889cd0eba0a0c11b86570caa1a4c3488e0e846f0b3c2888bb7101a0c843d789cd0eba0a0c1428a7d14862acc4078147028a36ac4508487115a133454340af859e241c1058b930642207c5858bbf129214445db87af14fa290c5598811101a146428b8513015e07cc10a8aef19162d4c20a88bb140224d44e689a7046e0eec1e1816d028e167211bc321059e14445db87af117628044e689a7140a277c49a830d082a217c28985170a321a9c53e8a431566204414287511b561f943f383bd0e220f6c12a40af859e241c1058b93015e14445db85130a322efc190881f161625243d78a7d14862acc40886f7070215745008935139a269c11b82851b5633141de455d8f5e22ec6738b5310b6303a1c0c41508422d4c5928401070108de1678bbf102233141dd40af859e14445db8321177e25243d7876f141e1bcc0578a01117603ce6458b52815f059c16789070a222edc28985170a320c8440f8b0b0f5e29f45218ab31022203c4068951139a269c3ab88a1050a0a0c43f8dab115a1a4c32885cb015e039c0798ad5164a035c4b0420b859e2efc1908907103e2c2c4a48511176e1ebc3538a43156620343308c8b10b62d4c45d8a01140a27344ef89a7046e1dbc50788410de61d540b3850f04162bbc1868cd3156e1c44291c5390aba0952105c907059e144440f8b0b06421f54771820a846f0c8448382cf103e2c2c5df89490a222edc3d78c8b16a622ec5048897140224d45018903082a198442d86ed0d4e29f45598811101e3e8c42588930dee12d42a783d515de07cc5b282371fd20ef41dd830d0e22315c5c28283089a027c5104511859e2efc4a48e5f059e241c5df8bdb16a6207c5858e5110b60c8440883d507ee102459e84150a222b542918aef061a0dfc2248945128624d447e83bb1a1209e43d68be48a47241c167881f16162efc4a48789166a2ec2288c2cf120e2efc5ed8b53103e2c2c4a483f7167a3944204885b06421444592852315de0e5c4ce8bb08a47) (ReplayFast.packedGroup 6 0x3c0948cea84d728740458583058902462d288710e6a18cc02488211046136a017c02715562094017885b10d236dc33d88210cce19fc2d883f514062804504891f12a2225c32785c1015e28e45548a73163e3fec5a6832706de0b3418682271952358468082de805f36dc6f4885d004e2aac33f802f130a23f4664402f904a217436c867b0b6219fc3338091104220fc411836b10a2280c500892b12a200bc328864f0a2614645bf885d0b8202bc23d86011a5e172452c80ab14150246333867f0c7218941358b1301222d6202fc867058640fc3c3805e8557219c81f8847055625862ab8a3e81df03bc0758bca9293039409e8092927f37dc2fc493d930a264470649018e6e304c750467b90423ef22e7c6110cf63a042e747178e2e1bd2474c7bf0ecd228e24c86e69127224c177865f0cc615f4006489382be2fda432c7af1c6d087610e8863941e20ee06e84091c99087641d88390bb61bec1a6821d16a520ee2f0883989723e8a2d1c3e70b46283a404c9bf11da3ff41938b20900f2b240618b688fff334c3fec9fd13451fe620f8d7686230c4422742398e4208e438347df99c231ba0d2c33103491f6634b8ea28f631ab4357854319591826450822f04021b922a0c05b0a92150424b8e312001135638d8bb0823720d459e4119861a06fc42e89e313ca26dc44b86b313e22e9c1f08118817b170405780eb017a174c76b811a88c31a5461a442598c6182434284608587219c31484d4806b18c450a83a3004e10942ed85dd1fe22f54090840b006a0b0c5cb8277008e2b8a3d5c18917a91e5635b85dc82eb17842ed8f570c561afc0ba865e8f1b164c27947419382213239bc41f1a791cae3db841d10a51c7619680bf06891bbe47f822a892f20743a786e30dc207e424b46c996162c941738b528d771e341cc46b98c2a37e2349c7590eb61ecc3d88a5a82a3177406c8aa7141e3d3440080ce806f00dc0a88092823b04742e841b590c606d2348c3731611198640e8de28cab218c3ec412590be04920f5ccc703d503f640e80fc89b3218426c463f864e324a31ec32f1cf9182e40d8cd08bf3218461145cb8f7e327206acf07004d020606a808082af055c040415182a202020aec15d0101032e0658080819f033c04040cd819a02020b0c161010102ce05980808143028404045c9803e16bc2e080af0046174a280c6670a010e36023838c8aef073c2bb459d81b218c40994587946a2b0456e8377162115ee5998b1b16922b2c50f8b7a8adb2dcc3058b908acb15943c483fc8acf280c4958fd31dfd15963c48bb288470394442430388460c0c6ad415982b202022a8c62f1bf1148e2008019108913361a285d3060230da243c71b0032224a23ac3d50e71115e808803c888f10241a844258c62009c2ee80d90e7103f619381ff01f90fce5718d1f0ae6011c2bd43c7804e2a321bec7c50e0d099e23a8ba084832c6c3428b16804f009c1ca41d599ce0902090c189058e0d342054027804e34840908fe710621772090c0270ffe3482013c027024200ac12541238bb6177406c83c682430df4418837d10ce216c66582950056176c2ee84911ece056c0af8e6903aa0f1c4108b050242048c6ac8ae30cb619e45d1881d07e60f22091cba3103a099a090c5dd052a176c7b38e690242048c1be886702be332c0ad81d5104a208c74743e98cf20b9a1e3c4b9141e3cc21bec395000e211c3188f2f078e172218ec63f0dc50c5618a8ac10d762aea18ac31506fa0dec56e431595ee0dfc56c42df8a2e3ca2015c825208e00aa16dc9c1108d09a62db8b8c80573024411802b0e3a3f645d1802b0e3a2dfc82e82a100561c7413487371fb221945828b8d0d7220742db891b08ae23aa134c02b0e3a219479b803c84bf211c80a85dc816f199c31e402b805632c43758865108e347420283d51e76394c3c1876f1fb220844128823054202dc79b85dd0c5a18a42f086310e8212445a68b370a4628d4501891f1256201c18a8486816f209415088211f26208c0578013021a206449286b8805732c43758865108e061c68e84051e76394c3cd87831fb22094150882110463e4c05b80af002604344768a030056284c291402b99621e0c4328e531e7620941508fd90f36211c68e80b7015e20847c98823002604344768a030dd6101401583dd0a4500ae658878310ca394c79d882505423f643cd88471a3a02dc05788211f26208c009810d103224c449288ed14061bac202818707aa159c8338523005617fc2298f0315fa2d1433c842480570434150802b07d2097c41d8ac0816f20842ee862d0bc220e4318804b135a005c3d54093816e0202015c3ef015e1594150876f04d2159c015881911de2384498890f17e2419c019856d03e6024c579883b1579024e476893707760ef440c8931128e091c2a8835f170208840ca84cd05f61fe422386c9012619e477582df06920b6a015c31d04d21b3c5a78ad100562dc22b6c6e91a2e2be218ac315103a2bf457b8bff1575159e5878abf165915965388b28863b1f7c5814107a0be0c7201bc107006d15764108b05064e01f2291c821169a01f45cc8ea7171914465bf868d1719143648f86b8899b0274404448795e62c7456d81ff103a0d021f4cabb15ee2bfc57a8afd15e60e063468a1e867b217c75543218ace0a1c486897500f2)) (q (ReplayFast.packedGroup 6 0x35602788a480df013c5f04035809e2282013c03d009e326a003c0271042001c5d940279046208400980270c5a00d403783c718760354412845704cd03563fb8fa2806b01bc41188210026009c3168c3b078e20940ae81af01aa0fbc01a8e7e835f05740378823004e01f40d78ba110f62d545c38d67084a2b5a0d7c821104a208c009802700de057439d81eb04cd057603788231042004c013862d18760f1c1298825176603541f78fc11042143450140d5881a090a037c0d51519009e1e3802710462084009856504520aec10f8beb0376149c034806f01ba083c0ae8159203a197a037c8231042004c013856505762fac0dd8527043e08a41098069104a27bc10c8767035e01bc8198bb280df1eb40268a5d0d4a40740d1802b0b3a01ba0d7cf4302b606bc7c842bb804e20842b28229058e3e62013ca8d10462084009802b004e0fd441885db15c633d43318791057510361fd840c84871af403442138486084c104901d0cb201a40698092801f0274663800e894b17fc5e18c5913fd11f62db8380887b21e478643c5835223d20b1c16316790c8e04583c506450ffe20083ff0e710b0e1dd83c302da36e201eca7d104229ca003c03d0c52219c003415d82b2024a0a9c29b052605740a9852500d1021e0438089058610f217ac86d10850906436856282a3257c07a893c80df20d42b38bd104822142036c46704ea09dc1198f1a805b1c0c17a401d809e00740168be280d718ac0a840538bc212e451f835480a3055c034404f88fa01ac036805100de013c0298e1689131e04474447f972e1e2437a8e450a9e3e8a179c2f31ec111f64108ab288bf0b5418741058aca041461e443b863601a2219c627187510c661d8068881b056c44943f5869634821e5c62b0c3e1a821d2ca7d14862f2a04dc2b31ea6026a1cac37108be297a1c7c7211005026e36f809a86cf11fc32782230a7637746ec4315886238b433142f98b1e19f435642f7902e1942178c47d0a39090e0488228837706ec352865a83ab036c2f041b58d02140208cc6d3066a23aa083c5270f1e1d0a075c2c7031201a2048c209042601a40ac865e806705640698f62805f2a34411872f00660e540da83010cf602440ea82bf0db2139c057810d1b520bc40178f77062a041c08c8aa1146629ac5c48ae716d62b2c5bd8b0117f6268c345866d0cde280c0758989123e26542668c0b1459046618a810d015e090c33886730cce2a745348b4715ca2de45178b91171e2bfc5648807061a0464537847b1406280450480eb1312247c4ca89cd112e13345168b8d0caa2054248830b081e140a121c315021a2dcc5a18b71144e29845708afb16ce2b145b48cc9061a06fc480866b140e282408c89b7112e1acc252865507c2406a017c395012236a43978033060219ec0ea82bf09ce20941258243140a28244ef889705ee0be40178b43162a2b8457d841b06de0c3432a402f8496199c5728b8f005e2bfa17cc24b17362b9c1b38b6a85ef02440ea82bf0e5e00cc1ca8301104a36a41218a09112e28044a88a031256247c12584e705f20bdc5cd8ae706cf00bc5804301972e1e244f786f50f861daa17cc825049618e41ca80911b52075415f80330e5e02bc1218a031402281c5048989123e24ac4ca8951136e225c17b8dc11a5e180424886ad16ba088a17bc10d015e2d0c58a8a9516e2289c5308ae115f62d9c5b4841b06de0c9c7208419061a193c0fd822702e60b7a178cf2b03690bae50389b7140626544c48d2f0c021724717830112be282c52c41079b520434024810717122dac5658b7b1602268c5f48cd6820f21445f48f77015e21445018a07132a26dc08386af0d5a17b42c484c50a0e12442e682f083ab332c0dac091072a00cc0578835036a20945a08823021a36a47bb81d510ba2c6c5738acb091a2dea0eacaed15a62c8c2468b8281231cbc433884f012106d63978639036a30544338090836b2d0442d8de7057d00ce3978295006641bc01340338e5e248437f840900660d3c419884680671cbc49086ff02ce07cc82488251f861cbc14a82eb081a139c411867b106a0afc2c383ef0ada3ddc0868da903aa15ec5018a05140e282447e88cf125626544ef89b7112e28448338529006606d43338655061a2b920dacda90ac21abc08381bf0fa22af40da8ac885d72e5c3c48e450dea122c25a84ab01161c9405a42c58bba176c06c8bd50c350afe21d802b16a102d63b3876b0afe14c2048c0910169071e6cc87d2825f1ff43f44091801e0b14319883f071e414404885a110420bac5d988230496001c0978c891e5e3e4c3d2805f160a0afc057810d06ce0be45d58ba31012280a003c007007904be41a8b050496071c5ea8a15015e04ba0e3c8230cf6071a175c00f0496094c0578a8d160a31a40978834858b02442d0863310420e947e68bb285870f2c135c43508660032048c633107e1b0c36682f70121071e288826a825f0be4741412985de0032048cda50c6620844118e8c801f1cd443885a50586003c033855705d5003e1618129012218cc39a8871107e169450986c3025e071c0e68da5001e00342448c730f2e1302161c8710b4a18cc39a883f0122290409786cc84d70fbc286858082530244319873510e220fc2d2826b0bbe04a4520426b90e21cd44118821012218cc41f85a504d6) (ReplayFast.packedGroup 6 0x1fc2008007109630245dd834d176111d65cf86790cfe115e32d8b9288a7036c1cb821506a50f76408835d06be089411380f501ee013a1e3c72d07063992050c4b9096201a40508167005d0e9649a8951004e0eea1d1ca0f107602ba1cdc4b90f3a15621ccc0d903150d3600c8a18862b06dc2c142bf815e036c80885e106aa17dc4d682c9002e086a14ac3bb0c92009a147c62f0bc5092e2598976842f02bc7d184b9015e176c2f080dd07321bec10b820f069a01a4040884d0ab237c43fd84f70d7e15d42d6420d8de617820d6c67b11cd041e1d783f707f208340d6821909aa3cac4208f2f020e1bd418a84af02c106b659e83f7161608341048aef1bde043659e8f2b066e06b4057824b1e5e210425c85530219092e7be8e5f049506b659e81ad04521ca4125ca0f0f26092a106cf2b108208a20d6cb25064e0cdc123807d167a3cac42d81f3041a0a3c1ea8f2f07e206b41a08b5304c62eec48d8f411f3e23f417d8c8d199e214a147c337167a091c106884a84a7296442a420d93de3cac3ce879f1082083410c424b8132408a106c20d051e0f420d6cb25064e0cdc123807d07aa0fc45a98263208904360578bbf1efa3cac7c083fb1e5e0fe47a684b90d6e18ac70d40ef8cae194c292866b01a902de5c28a4315aa27fc077813680fb2bbc81d8b24807b309c19f402b95aa209c5c280f11b1224bc48782311c1a2e7c63c842e801f416c01a4007951a01f4003832f106a0a542ae40079046001c0078da9104a208401e82bf1aba280c0d680af021a23b4411882116fe00ac00782bf000e20941258823021a02bc6d488211aba281c4db8a0112a2280c4ca807d14722e645c68b6f169a180434c8667016e03d453c8366835b209401e8823000e003c6d48821057e3574501892b035a0a544f388c516fd06b6412803d10423fec0078821173200f44108b4d104a208c003800f0056092c01e81ad1182203c6d48821057e35745048897140e26dc50289df140624ac03e8e9514722e345828acf103a10641b68631174602741298b5f0c0e29e404f85910b06177432a844901b211d433d42ab8dea12e479841ad807a208c4108b7f104a20847fd88251046001c0078da910420afc6ae8a03035a282444b8a011732378462d88ed132a24ac48f800f057e208c0038da900fa20841558b8d169a3b0c26181e301ea159c15d8ba30906094c6b9860716bd0aae155836d16990aae6c485c112a20d741af81e301ee03d45a688bd1ac2027401a80c906860f5c5c686691cea193c0a5848504d3115c46d409d87c61b1a01ec823000e208404e803d035b09a45bf409d90d22084641904917462074582403d813a21a4015803d0ac619ea04ec86900fa10846358834807b208c003800f1b523bac4348c8310d220842b18f928027217401e400f9042003c5468c8b17b63e4c015867b10ea208c0038013021a02bc03e88251996313441a82a108421444775402f857600d2007c09d1046001c009810d00fa20944108b6f169a3fec0d68acf001e092c54688671ace00bc5758ba3074a0cf45828e51175906b64118007104214445bf807d0c0a06b204ec823000e004c086807d104202745bf851116de2d345678453035b2ad450f855d106a0a545d9409d835a027412583a31046001c009810d00fa20944108b7f171a2d7c5b78b4d1ff6180c42f809f02ee380407280f7140628244c4889705562e8c39883dd17650aae5b78603171a28e431b80af093e33342e98bb30cda19bc05c8cdf0b0604d41ea848e835b18dc009800700fa208c4128821035a0e6c15583c687eb087c01a43c7849601345bf8b8d0a222d7c5b78b4d1ff62bac301885f06e60c340bb8d5d01ca282409c88970362113a0d6c013015e001c03e8823104206b41258b05078e2d34575885f00362ecc6348834878f2e8c1d2c10d015e28e42888b6f169a2bac42f8378855700ac5d94013802606b60158a8c8027004c546405f905a01a2009c0130c52177443382ab1086211c3d5805e802718a454685dd10ce211c0d68842800f001c42d88231042004c1e383f51765013e02783a48137013c04d42eb809e372201ec03d05d5150601e804f0a8103be01e804f01dd182602786088c7300f402787b08b9f00f402785ce8c67013c01e869285bf013c01e82de892f013c01e8496864300f4027832089a7013c269422f809e08ba018c04f0061053601e804f0299065e01e804f032d189601e804f154908ee01e804f04750de6027803d06f10f06027803d0781067e027819e851300f40278288812b00f404a461b809e00f43484473809e00f42394097807a025a005c04f0015177e0278998840b00f402782048b9300f4330459d807a285a2c3c04f1229160e01e804f1475160602789aa8af700f402789808adb00f40278daa8acf00f45744561807a013c660453b809e00f478e4009809e0022294c03d009e376a292c03d1c3907f601e804f03f9093e01e824e8a3b00f4710450d809e388a281c03d0e9d140601e8e4689b7013c01e8dea899b00f473742b7807a0ada260c03d1115001601e800488af00f4444440d807a220a1f7c03d110d0aee01e887e84cf00f40278bc8848700f402788b0843f013c01e88ac842700f4027888e83d700f402788a680f300f40278078835f013c446415d809e22a202ec04f00b9))) (q (q (ReplayFast.packedGroup 6 0x3b0c2f68221098a37c438380cf01261eb42f0813d0972389c3f881571679012e0038fdd10522c944138b850a1e02bc407804b01422b540a681d717760064086826d173e11d42528c7d19aa03744ca8bd5140602da0ebcb250a1e20445a982631d2a24ac50184fd18c2380433c8456814302bc06d82bf12c21782025cfdd164a2e1428788431f46212c1f3885b00ce0f542008b3d1e122d4c1318bb700962bbc2478ad5029a2ffc5dd892b1a71012e7ee80af109610041318b531f462ea45c2850f067a2eec060834d08ea075a01fc00710522c944138b851022012c577807f01423f7401f884310b607c456a80f1029a0ddc5dd80d110de212c1f38b5307aa2cf43c2892715bd07c60578b850a1e2ce423a901103af12945b281379086216c592880f10960f9c2008a6d16a6098c5018373125626546778a4907b900fe0038fdd002e02bc01f80db20223c1201fc0071fba005c5928b85015e204456a80f1029a0ddc5dd80d1021a2d4c0eb8e9516ca10bc4d6892f007e1784468859e821b10045fc40d195aa2e14287880f173e11d44ff885d19aa12344ca8b3d1406413c05bca6f176d028603f800700962bbc4148b25104e2e1428780af01421dbc50787890f262edc5dd81ad016e2b5407880d1096e37e463c85e10bfe2e7c0c0885d0cc604da068cb85164a2b540788bbb0a1e085c585803316ca10bc47b8b9f19162d4c27e8125021a04da05bc0070aa201ac5b288f7173d0286287807f042e012c0038827170a20a40578a8f0dea200402684b9108601a442d884b1e5e27040c48183030e177413183a70cc617fc5c988d319f605da025c007177e08cc00b800710522c944138b85015e02847ee82071d8e2b5405b804b01a2075e00380af164a3f740a68bbb10222d4c13184fd1d2a10944958b9f140610cc6738fa3087a1e445db414d818230245cf842516a502de05782071d8e2b540f8827304e20e445a984af011902861198007104e2e1441480af101a08245cb8a2b0df21bdc0f88bb7177606b425b876f074609e43ab89cf140a29bc5cf8c8b00d602341d44033815e203403f814d000e0a543b787890f262edc5dd82ab10b600cc5d880a1096e1bcc5b2871115de08cc05b8b3d105207c45928279035a08dc71440b7800e053403f82950f262eec50780af00662ec405084b716ca1c4457782330de607c413c82ab10b61e245db876f0a1e20344138a29170a2e4c0d68237134502860a6807f052a283c05780330556210438486f903da028473383d08143053403f82950f121e4c0038a0f015e1c2437c81ad177600cc1048aef0e222d9435c8b8503ae0aac42d8bb70ede1354585850f101a2cf48128b930a32145c28989a3074a280443789cd0eae0a0c75f80b6806702bc03f8007029a0a54507878900660aac42d879317762edc26a8b0b1486143c40881ad01422d4c16d8b3d07ae105471388bb027a28043318935139a2e4c1dd89a70a260a142b642db800e053403f82950f2602bc155887d17621354585870900d6283c2878a2910522e4c592802b84c600aa050c14d00fe0a543c48793035a0aac420885b000e2eec5db8a0f0ede143c406886f173e11d46648a031402281c4e689b70eae09e40508b3d07a2039e05781811d92055a050c007029a01fc14a8789176e1dbc4068757015e283c01982ab10b61e4c5dd850f075e269c050853d0a2614e45c986ad0bfe3fc2019cbb708f214640198b928143053403f8295141e059c0038a4301aa1e245db828505060ebc057879f0a1e204440780a107de40942f08b930172036416f856d1156039c56a42ab829a0a5403f80af000e1e4c5dd8789176e1e7c3ce876f09aa290c4068f651e562e4c59e85190a260aac27a80a1035a1d5c4e78a0511760b6c5a944f59e562cf40578f6517262c2c0eb884713820e965a98bbb176e290c27e81ad1a12389c500856d139a269a155c14d00fe0a5450782ab0312211a155c5e1015d0a5603f8843029a01fc38480af0556053403f87090a1e0a547228b96852b02bc03f8007176e212c1ea8b3d10b613545858a43029a1c24408880f0dee1bd425c87f1138203ac0c18b531ece2e4c14a8b9f14ee21ac5c28bbb035a10543468e2b1c4e280432483a4852b001c14a8b52814309fc14280a0852b001c59e84d51486204440784150bf219fc500893512a20a5450d44d5829a01fc28782178746085a0a6c14d0907001c7ee423d8ae202020a6c07f015e143c003814d14322eec5d48aef0e1e2d941a68a3f17621c24241884b015e1e6c37580dd06aa3abc11e80af0e0e13d42ee4483800e28645dd80af10963824375434d8f3212cc7d9414d80fe001c1a681270a1e02bc24183d507ee28fc2048b3d0a6e123c0a684810eda12cc31385a10c3a21042ac4481818201fa0a6cad516a610545c28a431022203c5cf84bb1f1a27fc0df8c471202280c5008a07132a24d44db85ed077a1abc240864902de0532247c0af01b62d4c20a8b851022203c59c84a50bc22e7c25d8f8d095a311c5018a011d8e265449a82070bde25241de448380fe001c1a68b53024e2e14057848f09062e1403f8ad5176220a459284af884a03045cf448f800e2d4c057881117761db45d884fd10522c94131848f15aa109474a8b9f1256189c501884b19ce1fdc5db448f815e120e06d85f6869b) (ReplayFast.packedGroup 6 0x283c25b85e10f121e74317804902fe17fc63c86f9178e041443e8f2b1eca234a082c0dd075627bc0c280eb1cd20f441918bc70a6606ec46940d18e3212dc06881051c121aea0bfcc79096e1c6461e817f0ae215cc7ca41058e3212dc37c820f187a1e9c2f08c650479034638c8df90c5e12dc61e8e11020a1e9c06841059bf218b408243fd8c5a2efa1eec719187a1e4c1fe43b784121c6c77743a98bb6177425980d300d10e9e02985d90df5068618f846f1842200c0d087c4874b001c59241d5897207521d1c85b1e750e6e10a8a0f147e07120ecc0d503b2346a1c0c5130cda193a1b4c39d1b190c66196814a8607304c6b9430187de25c2179c0a306bd0b8e24f870f14cd05ae4a78198814b02940b5814a85bf235c13342db8cda126c2c985130a950b064c2891b1c09002e302848d0015065e4c989951832280c66685d10932065a15fca0112a2280c4c4866f0ba205ac32842ab8f6e089c16642958ac200d2139c7df165509b63868997132a277c4da85cf0efa2f0211bc59900ba260a114c4cd0d65086624f898b1445085e484826683df02fc062802e83c300643f641d789821bba042cbdb1e0e30247c085630f122f543c78d9f01ba021422e8db31d823a220c7cf07176105d630c818f0c3202dc5ed8f071f0205d209ac45d026905d630c81751e0e2cf20c7c563016e216c5ed8f071096176c7c089c1031e12e408d8fdd1681063e1ce85631e0e212c2ed85dd08ce270425684b90a9e033c3b58e4503de09bc413873c82eb05d408f8739049627020bacf070ac6216c5ed8b410d723f7208fc0d9073a047a002c00512b1053613982c104e904e66d2901d0d4a068c09c41378f6e0c0a08ac7b504cd04062138a9a816b001c5c9409183c20794171402b8f1200ac01480911cbe30bc7d1402b9ba21e240158fa31cbe12e40ee84010e2e21f2015c0b51ba202444348b9f172619fc01540b58f122a3c3948d8b05e602440358fa90b5a12e47c440918122001c08a40918f12397c048806700c60fe416382bd206e08a425880b48123397c0038dd10f12040438d8b970dea12e4258813701d61e540484101800e1e24080814d045204da0a6c0071ba21bc40ba8137826e2e4a080c789172e0c044f787671b161c040804115977e1e245478dd110fa1c5451587bf09121d944f785a70632045439241379cbe190c3c48137170a1a340158bb0826f02bc53b86130312176c5538f4d09720af405a4115815e212c79783f907f612e40ee85db0dea1bec2f08f810e36086431580de8057190c057881100562b5408a8b3d177e1e247e88829164a108452f8a031402247c49a8e5f07aa0eec13c87670ed615fc24581d50dea1bec2f08b0b0e3607cc05c807d067d04560158ad5177e02bc72f813707f20fec3158f4c8057190c0878bbf029a2c2c0578829022a00ac09bc789015e3e0472f81dd1e5d00ae5928029005504565df87891fa2190c087814d10522c9458580af151e2cf409b839514be293408a8a090052225c6538b52826f190c0878bbf0f123f4409b414d8f123f441b483e7105204de41388d281a3037c2f040a186ee18f46708e2881332704105406b8f2621b40ee874080970a0c13f82de807f19e432e8da88033001c00c40338f063e8a00ccbb10a1e00fc00c8007177e3f7438d871500662e4c376865b099e20a404c4033815e01ac003803f00323f7438a8bbb0e362bbc5858bbf0066143c0d680a1191603445a9830d104e2e1409787ff0b121dbc1cd804b1095028601f8019000e3f7438a806b035a2edc289851717761c6c577871916ca2efc52180330a1e2e7c23a859710ba33245008a05126a277c70c873f0ede02844258f810cd619241ea8b3d09b6286a068cc8b09f902865cf8bb71776290c019850f101e06b423a8aa310a22804502895113be19441db818f02d20b7a035c007007e00647ee8bbf0a1e1e2437e8764809727047978b53167a10547f589548033001c413850f177e085c5c2806b15aa20a40258b25029a2eec0eb8401021a212c068801915dd01ae03580af0c622efc03580af0c5618c430c8f8d0c5e17fc01f850f042e028409b81f1880200644254137807e01ac2ff80af0c621864317862b1f1a143c10b80a10e4221f47e6884707aa0fdc2478b3c81432d945c28aef0e8a3cec3f98829026d01ae0578c59000e395c00385e500d627fc4148007014201fa035c829000e2c9403f81f107ee179456a850f042e00fc408880f07ce3fd45dd806b021a00645cf8f8d15de33541bb899b132a24c45018bef14de103c5db8e8917a60fb43c78ec10f9e10da0f8c5e5000e2b54287807f101e2cf40f88b9310522c9411b838116a508de626885b11a5020604085dc83e33fc405740b7942a2f52050c0af01822ce4086806b83ae2b5201fc007177e00fc0038829164a209c28780af0096085c585806b1812320c6458bbb10b62e7c23a80a10aa22d942cb80b70dea039e42584b9138102de42d8033015e1dbc5078789108203640e58bb7031609440738b3c81432e7c5dd8b85101e2b544ff80f119aa0e544ca8b3d14063e045378e7a80d700fc025800710522c944138b8516a601ac56a842503ae3cb45cf406b800e2d4c287803f0096085c5858829164a209c5c280af101e15440358faf173e11d425d8c630d92280c072892b132a)) (q (ReplayFast.packedGroup 6 0x16dc1dcc82708790ed622d8c5b113214fc1da43b7905213fa1dac09d00de099c662825a866b15bc22d83350bbd0d361dd83c309a6178a19ac45b082a0ebc2b7867f00fe115c3bc87770d9e316c3b7893512a218041a680190ea2182c1da8651066a3baa1dac64910960f541df434d88b610542b7867f0976316c22b87770ef2180442b8a03139a254449a83af0db201fc2ec86cf0ede1d743038283050a19ac19180ef109601bc23c814707720ed413383b7092a156c51f84470a6a0d32300c951126a19fc3dc87bb0e9a1d2c300866b00de099c0a38657102e0f0a305c8170c9a0f0a303c75d0c9e0a142de83228c031ee43dd874b0ca6051c0a283f48bc7051c13344c792a224d46d18145101512563bb877901aa01bc36783bb077a1d441418285028e15b42928267092a131c46e43b788b6046c20a87790eee1b3c36c856f18b622642418329076e178c49a83bb1c0e1d343238eea8bc7116c08d85df0add0ede20a83b70bbf28042fc43b7865224d44a883bb1c0e009c14285bd0ad90cd608d8335076d14664a885df0a32193a2efc95112a6066419a856c8bb3115c40287711bd914fe414800685e314fc0db86ab0d52099c327896f05e10dce1d2837308cd117e3f285430fd10ff6315825e8783204c1fe4013903e004a02ac055078100c63468030801716bc005431388be0c4a000c32b0001068639081a0817b181405e45318c8614c229ac6430a6902d633180b48b9f196c05a45c98cbe02d20b0c161016905660ac80b482ab055405a415b82b602d20afc15f0169169e35180b48b471a7c05a45458d3a02d22a0c69b016914b629680b48a5f14bc05a45278a4e02d21fec81507f90f062a285408583207c160419786520f02018c5b7032d002e342800a800300040184125888204920d0c39103410aae21382aa8433206c10c446590c237f2036c46500d915de42f87fe892f392424b40158e4e005215fc5b1057d02f62da80bc886301942bb425f90d6097a1c0c62708610b8e396868684b7218412d42db8b620e020f7c81b05c505963b982da803f007c0f7408782ca021a2cfc8610ff116761fb85a28b13217c395419f872e2672058c7330161008e0118624804300840cf45858046167208fc62f023d00ae01580ae8137008404d457f903e1c722bcc54f110115d6333860a84e309c421d405185360142150c65d016902ae1508007023620142b7889908b60e9453d83d705ce33945008a09126a225c27b83bb013a112405582a303be30322b9c3d71dcd001e003876880fb001c03e455d800e29422a9c0071f1911d6003847482c7001c0b1404f800e013a1e5c007079513f600384fc8a97001c66e4539800e1db2217c007085d14ae0038fd48a43001c506451b800e2782288c0070d95141e0038ee889f7001c27d4263800e098a25dc007097513fe0038af086cb001c1b244f7800e286a27ac007178d136e0038bbc89ab001c27f44b7800e36ea257c0071f5d12960038f80893f001c36041f5800e07d224cc007148d123e0038a4c8917001c4ff4489800e28c2242c007192911be003863a875b001c1d64467800e2bba22dc00716a51166003887c88af001c5db4447800e2d92221c0070c8110f60038b848877001c5e14437800e2b52170c2e10bbd09c600389ff20223eba0a5c271029510ce2ee85e10c2a26b2216c00717610ff636886d305110dd60038b2506ea2d4a1eecbdb00fd0f3e2d08506805f0cb401743b7800e290c59e8bb70292051401743ab865e28f465f428b800e2e140fa8cd484930924145431d863a32f21d4c85d19d108ee4ca823a86db10546fe43238ada03ba18ac1bd06290c0e06b844681df03bc334865280971d5c025875483cf0cbc6a483bb03ce0fbc2b6827b048507b60f68ab8842f085c1434301864e1722179cd8f19a508b645f80fa832b0c9c1b68c6105ce137c6728a031402316c0f1891f12a2194432780ab032a12141f788d9014a08b40a542998b0a15e4362427191aa00d2132c80f0032193a130c3031c01096e0db841f0895041e33f80b5000e19e4083884b14ca197a017c5190a2600ba11ec7b320e108b61f1834280a7178402984b90de63e8a107c06f1d31029e05382f284130e1451f897d0459073e180851a83770fac1aa83510722086a0c2c789041e3e8c25c8e1e82ff019431580d90bc60b1425e41538cca0ea2040c6650101014614c829302a60034290852b00a104c643789c108b211bc0e7843a81ff10b407f405f80ce017c4f985da820b30ac04040d39d6e0cc41ae40d1873a032c0984049846608241db845b04e100e638c8c3d00721e2406840398092110c25b87191bf218b44b68ed5020a034c01c4105830a37e431784b70092306c4b683dd1daa39a422185711d6a05fc0828d350afe0ba41e74185830a012425b8c1b08861c644b683dd1daa37e43178e690c5a31e435c8829178e39640bf80d3037505fe0248719096e1be426b817f04b61c1a0c2c7191bf218bc25b8049183625b41ee8ed51cd218b463c86b910522f1c0c281bb98ca038c01f81ba830b012438c8c3d096e0f7476a84431bf218b463c86f90f4e04140698185108e05fc43e826504c211b20ddcb3d164e2c345c38ad701e20e52082c1891da9012638c8c3d00921e4c068c3fd1bf1012641487190d7237e43168c3d01a2) (q (ReplayFast.packedGroup 6 0x274c3bf417d8faa12920b5c817087a154c17085ee82bb226408ec76f07ce01fa07cc07f0ede008c08d832904aa2262011c3f11095000e0b5898480031dbc36c807f0bb2000c08d8fbf044a205c001800108ae01fc3bc87770ade316c3b784bb08b6047416f832706560cb41d2814f140628244c48995112e008c19d8339018a030c12d81af119a03e434c828680471b6426d85c10ade05f4339802302ba174a0bec6d909b617040ae85d0829f0cdc22d8c5b10a6167c2eb885503420a0421687bb036e19fc01a88d70a1a07a406283e3029e05f44a242df8ede01fc00181eb83d6046a143c3b908590a0642987bb050107b61e882ef03d90a062cf85d704cd047608d845704c604740f5c3e71131047622d85c10976205c2b78c5b06560cb408e815d905610ea08ec41f083a04740db821f03d6099c01a88db0a1a3c4406283e31832262445989b3029e19fc712411d8f721a244288a03140226244e68f1102ba00d448682bb050e1454601401d883e1074557801d0cfe1a2416f814e803b030c1bd81bf083e10745578ca1023a1a244c7801d07c622d2127c3f71d1230c4070835106aa0e0c7604225885a1b6400084db0b82115c2ec807f0ef21ddc367856f18b61dbc413843d0aa610ec2d788ed136a280c17a84bb08b61cdc712829510a107a622d889918b6214c2eb81a10f7606dc01a853f1f0506862cf856110a5000e001813f885a03ee41385528007115c36c807f0bb20004132842d10521b6426d87790eee1b3c62d876f074a10840d08899000607a4141874d1dd621642da85af049e14745018a01119223ec01a891f125624d41ef89f91a9231741b7813f045603ec1b141e9800622641d284210db2136c3678c5b001e07a442c87ad0f721eec112846700fa07fc14083df1266275a140c06f006a099c28e88ed103224dc4988e55078507a65018a011c8624d46de82bb07760f7c01a400f874a10841d784bb08b615cc536400391320e9421083af0db2136c3678c5b00060a140fc82810b62003c0f482250976116c53683d71586280a112c86d071d07a61d2846700fa08940f48da6801f1eb43e28859031a280c500891f126a275c00783c28503108440c8dcf1dd622e442d84bb0f5a08941c7846683430e9436c84db0ef21ddc367876f05020a141888dcf05ee216c25d81f703410bde40c8dcf1172216c25d8225034310040d0846685030e94210876f06321ee43dd874d05020bdc6e7428198b616d42d9851d07de00d417b82810a76116c1ed8fde86333bac188c5af07710bde42d8c0f09750996132842c850321b46074265875e08fe414816280031b642ec807f18121b6403f89070bb21dbc000802f085a076e22d811b082a212c1ea84bb0db215bc0ed82330426176c13285c9027a209c21e8c471402282449a889709ee036c11f42658afa3f140c480b908b6046c20a83d509761b642b785a7087a311c5018a09123e225c11f80db025604b42418d291682052c3908c8e847f0f5422d8437152220a41ba42338b9e3f5c05a42139c5a347c6f985c883b7116c42583d5097617842ee81db023610540b6820f90520e920edce2d0a9e2b8c11f85c91f4613e40c18d2882db02d423a813d1e462152017c84b07aa12ec36c83e71e5e0fec0178437024e154c0a0842d02da17842ee8ae3095a173c05a8a8509c2057c0b088291eda13ec390823306f905b605c882904c636c40a5c899074a001c1938234828318bc61d402f8976116c017807581de098a039c39f14ae1722017c8990ade043c6ca894311fa215433c84750b92153c54940018976116c03f890708ae1de43bb87710ade1dbc19a83b500ea00bc2b7867f0976116c20e8857140225441328a09112e281c4db8a031256247c08d86cf00e60004077c829085900061f383a50cfe116c62d8899000e137c000809d0a4a0352039c0770976116c2b78c5b021e06fc54186af0c22122c107882b074a0dd4225844f02da0bdc6b6402f8cfe107442b8a01139a2544501811b08ae1b6462d866b07ce06bc06a88990906236c33586cf00e619142e1802f11d901ce039875d05021494077831911d901d61da86d900fe241c19a811b0ade19fc25d845b08ae1de43bb86cf18b61dbc0a0851710a2280c500891f139a1d7403a866b10960f9c0d7815d07aa226424188c3121a0a1c001832b03b60d041a3837b019101d622b867f10a228044a8851700ea046c62d864f0ca6084c2df81bd0295084e22b85170cfe21445518a010b1625444e684470c9e194c3ae85b7027a09e421e824b1e5e0f420a0c3b5120e050421641b7837a06dc1fa414180fe0cd408d856f0976115c3bc87770ee21b3c3b784ff0622125422d856f037a19fc25d8c5b10ae280c5008a07141226fc4a889b7112e099431c86b1028201e410989191306166c27384ed09de123c37381f30a6a22641f181ff087105062b7867f028211e432843118ede13fc33f845b18b60574037891904ce107c0db8857140628045038a09137e25444db889704ca18e42bd86b10c2213b427784370dce07cc188853587ee3aea188c45b113214fc0ff831089ff19fc22d8c5b0cd6212c1f3806f07aa099c20f81b710ae14fc4a643b588ae1eec21687b900fe241c19a811b0ef21ddc1da84959052098a1dac56f0cfe12ec3b788551412225c1f383b488f3) (ReplayFast.packedGroup 6 0x5762a0815c82d324ec6f64035800200d403f80c10bb100d600084810069057609e85c8806b0e9408d845b0822058c02e8907015e000435384570ede20143ba877309fa339c5018a091256390c44b82af074a046c22d841102c6316c2338373061a3c943c289f702e6113c269803511ca0aec074902880bb00043b7805d128201fa02ec15d08b601741d2800108ae1dbc402807f04c613f46738a03125606842ed84b91f4601743b7815d00fe000422b880504c613f46738a03123e0e9422d892b0342176c25c8a09112e280449a87730eea1b6444c80071d86177405c884b1132316c1ea8f2f0896112427b833f061a05a40ec41a18c2618ac21e843717fe36240f5415d80ba0004035cc8b00fd0176000876f00fe25042ec404d87ae046a00ec35106aa08541d640018002007422b806b120e10b4026889900ba046c0ae8ded013602bc129880509ea03ec413856f0ede10f40d085af04aa12444d8830b19d2111a129c001003a115c0358907085a013444c805d023605743b78ded013602bc38a86f5092203ec41381a18ede10f42d78ccd130a099412a415d8ade316c3b7807f1096100422d8415055224d44138a0110522a0421e409b904e10ea02ec15d009b1dbc04d811b009a20140be807e809b10b40008457003a01ac02684670136046c413876f04a6241c057856f087a154c21d85af034209544c2891b1e221f5462d876f00fe01747df81fb08b5095647e88eb0e922142129c85b00fe35a425d409b8ede0994026806b015e0092026c76f009a01fc402825308ae0134402876f000201ac216807f04aa37b438d86f70ee62cd444c801d08ae13d44028ce71406247c0f9890713ae280449a80af1c8615bc62d8829074a209c21e809b0b5e11ec07b80f50cce06940cb40d18396034212ac80510520e94210825382fa046a026c2550099026e2b7843d0aa6094a026c7d5085a00046f6876f166a2264123806b08b612ec41483a504c6209c48380af0ade316c21e8553087616bc6618c470342137c501804d01362b0a154c76f0a9219cc421884b08b20f543ea83bb05520172132c85b05ed09563b782f500fd01ae035807e847709e462f421785b2085a0a7c4b10de901ae0a7876f0046053c22b80011bda1dbc216806b09ea05ea01ec56f0cfe37b403584f510960f5420089c1113212e437a86fb0e3607cc2f088290172214403e803c82f701ac402811b10960f5420089c1113212e42f086f50df602e438d81f310520e9403e803d1c51053e216814f086e01fc0008ded003a115c3b7817b1e561164112c1dd1e6105ee22d811b02f622641eb8415007212ec2b78c5b0ede210c42584591a6228ac38a80eb0fe201840c3843d0aa612bc4148c47074a001c5018a0114120b9c07b80f5125624d444b80e51c820eec27d82dd050a091c11d4209888e15bc62d843d095e29242c8856c82f7036c029414f80fe00046f6876f029e2264421845902df10b40ee8fa2829f116c2b784bb029e05bc03a8d9482df1dbc16f414f800237b403f814f02de116c2b781bf021e12ec62d894b136e01d40bd842d009a00e42478eb282f71194143416f88b615bc3ea84591e56046c71a894b136e10b42388039088d053e03f876f04aa116c000801d08ae05ec44c837b0a9215bc0df807f097617046f68c5b0ede1f54026816f00ba0acc1548451029e251c4a289430176247c4a889cd11fa0d04310880f0032167c3ae87bb0f7215844d286770cfe17e4294885482df116c2b7816f1096082479781dd0859082644c811b1c6a10544a2893509ed05ee2a4807f08b637b42b7876f0b3a046c20a884308b20824112816f02f63122112c7d518b6089415a805c844b116c20a8ded18b61f54104805d15220aa473c4209821e116c1ba837f078e119a00ec001003a08946f682650412046a18cc44705c300e421642df87aa2ee207cc327041d01361f083e300b90076026843701f2116c16f846706fe15bc0df84bb1022000422b89070a560b8444c8b410186053c00e85430a92151c448414f85660ad42288c3f067d00760a787d50ade116c19684bb102e204462d805d0ce600720a7c07f02361dbc252401d803a053a17bc84300fd0b863b7842d00fe0f9c11f42df800237b43b7807f05be0b8408d81630652226410a8ee3074e3d2c51f42e18b3a0896112889885bf000403f80f908b615bc0268437037e12ec40b8ded18b61dbc483852b05be2264194837b0186046c17081f3094a212c3ea83d51e5e0cfc29b8923123a22544a28f1108a20172170c93b09490b7e0008ded0ede0abe59a842c85030fdc1a8834f01c207b2026c0ef009a241c0008ded074a058c19388990413167403f404d809a17040b5c12708750136093804c829f01fc25d88170ade316c3b78329065a05ac3ea814f00ba280c4c48f1082d7129408d404d844a2264000807f0aa603e425d845b0ede0134501861707ce046a026c07f0aa610f440b876f132a17bc1f380ad01ca15bc40884bb087a068403f85530b82043c22d8ded0ede046c0b1832f082a185c1c2820902d628247128897009a1f5412ac4591085013603f84bb08b637b462d880500ba21cc16782af056a11bc0268c550899089619381b781de0e920b5c43d102e26d44d8899511fa242c3ec816a8343150c2a485471c72261c697405d80ba))))) (q (q (q (ReplayFast.packedGroup 6 0x12403f41a7852e147a024c791009101ae0e8885b00fe01ac02440578026022429c83a511320c9c6f684830ede01f4003807f00ae216c27a806b03a2012431583cb0a4217ac2b1854a828b26f460c829d1445032e07b80f5009d015e003844100fa091c1d28013090637b444c8089087a01fc29c8447064e201462d876f06d602a409d805708521a5c69f80f7140628144df891f125626544ef83631d6e05140d6822b17aa32cc47d88f90396032c48987eb061e0bec12482ad08ee1b8c1a3886f0a0612bc6854145800e01f41d280131bda201404484470a72091c03f80a90ede1f8c11580cb11f504ee2c687b519ee1182054c76f0f6e04045008a05139a277c65e87e50ade0bec168886f180a3fe4659845680af001c220807d048e0e9400984831bda2264044843d00fe14e4193880518b6043c3b7821f04ce22f448980cb026204ec2d785b90b7610340fc86e3137627144de88fd124a276c3f58313055a015c0548346827723844768bf113be280c37187eb04020c4a098c10f04ce10f462d84411026152c2818bd501ea059c2668bdb020710f42b78553095e0bb435940cb800e004c0448539088e0e9444c8327100a316c6f684830ede01f42cb85930ade0744437806b009217fc31583cb120e14842f5854b0a062f5405f816704320804037408980fa004c00380890c6a0f74045c1d101161e82044c8051132004c6f684830ede0e9403e800706d613d4081808908ae06b46a1854b0196011c0848907028201a418d82c904ee1c9c21641098b5e0a1a065c32712a623ac47085eb13b628044dd89cf0fca33245e886e313d61d5c43282d503f20c82044c103000e01f41d280131bda01fc27a88051132120c3b7836b17aa32cc3c8811f120e02242b784e7064e316c3b785b10cfe199c2168827087a10ec06581511ade00c44a8836712a5022608f81cb09ea011c40280830262188c044813b021217ec2e44131823615bc62d8483087a154c21d85af18de10b46e78a03140a1c9c4ca89df1d521a641ec82fb01ea1fac3f285030b1e1edc1334103800e01f4009807f09ea20141b58709085a209c08181308273072c041413180fa004c21688270aa610f42b783a511320c9c6f68483000e0dac0658c1912a6152c36d8bd51966072c08f89070876174c05c8d5f1eda062a081c43d008e16bc2db8907023e18bc2ed8bd502720fcc2e740cb932628046648c4708ae0d6c5ea8699023e241a045c86f00d61e942aa81d88107056c192818b019614bc05a404990de0764218855500d10056406814480270aa403f83a511320dc421b801300fa001c1b58a0f0f3a1014045801510de3fe418b800d010606ac3e385a8802b1e24009808b05d2103c0038a0f035a1014402876f09ea15bc7ca8853140628045028a07132a24d44ef89b7002a111c2cb8cbd0fce1c2421688270ade001c07f811b074a22641b88437064e316c21e8553095e38e4359804918821a9438384c5071635c42e74049881e001c0e58167088206340d381c10732238c472890711aa143434c8d8505460b0a00ac3a511320dc421b807d000e011c399842d00920052045c78908ae001c1d2889906e210dc50781cb035a10143ce8805064e316c00986d90ede01f4123836b026211b427a856f05f60c5c159800d0116165c22382e1120e041c5018a01140a265472189df0fca040c21e86990b5e1c4c07a81a50576271a081c1030111041e7148851020e046a045c76f0fce09946c740898c462212035c31b05963fe2009c2a90db20e9403e800706d601ac353880511320c9c1b884370112111c2a880af120e01fc3c48a0f08ae072c093843d0aa610ec53785af08f6004c5018a01034a039407a86711312390c6af8585049902262b2806b05520e9444c837100fa001c1b58457035a01fc402859709ce10dc62d86a709ea156c04580890ede091c2208a0f0f3a10140b381cb057209944298a03140a281c4ca89df136e1f9c17d842d08da10fc08382b510261b5c413843d095e08a471c83d90d6617bc17f82eb05a203d429e863284531a9c21e84af07b208a215ac2b902ce316c22082b50a1e1d5c15182d10b0e144c06842658f3a1dbc210826502360bec3f3810711e10ae64e789cd140a276c67387e705f6099215ac2b90eaa09944e682fb13b61f9a159c76f101a006403f81e10eaa10844e7811b140a041c664406b8ade01ac00342af880a0da2154c79300fd0996207842108da3ccc08d42558a5a1d92129c52d0a8a173a10ac5270b9d08163d68f1283d718bc211413b8c4604ec6b180b5192e153428241d990de1b32068c15b016902c602384ab01a202c20a2c019179d00d6077803480071704057866f028a000c2e6411d82c2172202ec5b118b6254428c8199023604f41e8403580020174035805d006a1dbc03f8fbf0bb1017601a800100ba01fc79385d880bb0e9408e8899064e001c131845b08ae00d402e8907015e000462d876f0db201fc7958f2705be216c40281ad19ce1dd43b982cd1406247c7218d0103b1047608e8035806a01fa0d0c371086d00d601a8001034221dc4b941a1806a000403585d8806b058c08d805d120e02bc1d2845718b6116c20880351132001c1eb81a10bb2201436c87750ee613f40d68ce7059a280c48f8e4313f207666ea8204834301fc000876f1281) (ReplayFast.packedGroup 6 0x2a041398a031402281c50480f51256265449a89b7112e0d746a483bb089611240ef81bd05460824606416d84c6012c7c5856f0f06116c0498437074a0f9c7d1884b02c6046c1ea8a91128a250c49a88fd077a3a9c09e85270169012e22b80531bda0e9422d841b02de201467382e5140624ac4ca804b1672143c1d28437024e10f474a881706660cc40b686790d1a173a0b6c43d01e2316c2fa828b1b89012e0b781ad00a637b44028457074a116c20d8ce714022734504889705ca143c01a854b01261164423856f0836316c1ea83f70896096c08d81bd009605b20b7c0c108b60e942b78127087a109421b80531e7605bc3cd86eb1082404406d8c590bc226b400b883704363fda0b7c45708b60e942b78127087a318c5008935140626544958425086e036c2a9841b00a637b462d809307ce3e8c4258163023614dc10583d51716111c2578d49077610b452481df04fe15b40ed405382de397c3c48053030a0fdc51f8121074e04120b7c45702de20141d2845b0836339c5018a091256225c0ea8b39086e089c21e8e950b3a058a113ca770c2603742ed8a0f1071075622d80930ade167422c811b108e0f5451f8a9103aa10da0b7c79302dd08763758458843310540bb420b89660a3a0cec4bb018213f2049c0ef06d60dd40ce80db1eb6404459c820b04e21784571821d08b60e9421e811b0432104404981771eda02d210ec3a316a108661ba80e5167212ec049c36b06ea082c0f58b391eb6036c22d83a50aa631845008935023629141ea8a3f1a9204f42f084ad06a6081c049420b87ee29120f5c37308b506761ba821d08a60dca036c359000e1004036884a80af1a5402b419b833a066a0dcc1b90b05069e0738e69016a17242a78f5681cf17742f086b70a9e173a064c0e719fd029e05380c882f701a42ee8189109505d61d2811b02c63bb2009cc0904160954009879d09ea1294124802b02f6115a009c255181220141058ded0906004c0a084470a7205d422b81f90aa611d42a78b9482eb019c032873917aa0fc40d3401384aa3024032822708ae122439c8bd502ea216c23483f1087a12dc08d882900260e9413981eb043109562008fa0844f089c0a08446849b20145378a0301f303e447642279812201410584e7044e2e54248854f097213d423a8ded090614e41e442278e8e00d46048805041610f42a9822709061e7425c8cff11ee119a113c249044e37b2124c79d097233fc27a84a5096d089e402870b03f22012105c86f03a205120e4c4a90ae106be33b81af135106ae42188470596173c2e48bfd206106a61f5835506a20e441d041a18842297c6e78a030da224ac6d38b2b044e032a0b0c4850ecd01f6293876a80db0dac0e48a4508ce0ddc21b404182b601046968160808314bc3b2403d84021b8a003c03d000e01fc43681a0807b01fc009c00700263ea401e804100da02bc2a8848280db019c032803d00fa10b439380e3008200f403e842d104e10f40d48007002603cc2a987270342216c0328047100a01b439c83a511320c9c22b854b1b9a33220d4c5af0282241a079c86f041603cc2d089c0807b01fc01e856f000e004c4378842834f01ac2938f09016a173c0d481a6807b10b403f8447100a004c02083a5000e1a9c42e85970356241c252803d10962704124845702ea149c3b280b5078a173a124c11b0e8e1ebc0bd80350a2234ea01ec6a700fe004c0d58907094a046c40284470b2e217421683a50082001c10c8457006a06b4128870b00790866402885d0cfe297c50389b7140224d450189950842111c2cb86a711320c9c62d810f088205d4425843d095e0f5474085b707b233bc3598591077608a413d82ea83f3217468841ab900a111c44c83a5103e06ac0ecc60d10ba19fc2d88667075226d44d989b11312254447e85cd0c9e332442880890936124c2b48dac835710b403f801300fa001c0d5807f0b82201442e86a7085a111c00983a500fa115c0d684e51bda33fc08384a510961c8c500811b07aa070679080b48357170435384a500d616b442589c10806149c2ac8f090af2183c25f41a18026210a0a2c62b1ed6176a08aca9f001a168c2e741018f6e0452044c1011af20454428406b8f920952024c7650a4e01a2009c00700fa0104009804900fd015e26585f280930c7c375886d055d01061d281a11131004e0098ded09061dbc1d2807d000e22644028089088e14e402085ff00ae012422b87a1035a152c04580a90ade165c0e0405780d613d2024c04100ae004c044844700fa001c02481ab0add0126306890702ea01fa020c0570bca004c0448539088e20140878ded09061dbc03e8247000e0514409807f009213d42b7859703b205d448385210b663a1c37087b5138625ac27884f309a201044ad889a83b302242238805000e01f4009805700fe01242b78597074a37b429c84f501520514409889909061dbc22b81ad0383094465e831d13ba276c4ec81f9040226fc4e688fd0dc21d5c4328321199101260e8861f0092022a0a2c07f0112111c402800700fa0e940098ded00ae06ac2b7859709ea14e4087876f048e02a40a2896513b6280465e8d790f6a06b410f8175113614847ff4145800e015c00980890a72111c1d28899064e37b4241876f12a6152c0ba89070a4205120d3c1a7001906ae0e8861f0116)) (q (ReplayFast.packedGroup 6 0x2154501891f1056052a049c977095218542ee80810496172409e8fb101661f3c0aa8e2705220812039c04b1132116c01f811b07ae1054194804d0ade37b462d802f090617042a9843d1682185c2328a03140210dc48f893509ee04f40398e91098e0524368842d0602083a039c62f0096226422d811b07ae020405a85c90bba14b4352901d0172068c1c6814a807f049c026856f1bda012c44c845b005e120c21e8553007e0d2c08b84590b6e06dc3c1842509be10dc242862f0bfa3af40a9403f809600bc241854b0096226406f843d007e16dc0268553019e116a01fca09112e281c4db804d0aa615bc025889908b6316c2e08093086e122c1bd81bf00e6103c6ca809d007d037e026855301cd00fe1f0803e812718bc0a085dd1e5e03640494073822e012c0968f2f07f612cc0a085e11cd2037c039412d812604ae0ad83cc822f0d2c22c87831096034c79740a78cfe116c08d841511320f5c53683a5022e24fc5018a0114120b9c49584c7112e028c05384130459048e5718232805f049c01740e780ea215201fc6af1cd606ba017c0e7005e00fc0258483009a048c3c1845b113210f46f6811b0aa60ca41eb84150c2e3a445008d0502c1048e09180e782ba00bc01f804d0096120c6d787831096015c2058d29057a0b1c07385e10bb6110c095812d17ca1fbc13b816d9682046a0aec02f007e013402580810886116c44c8ded0236154c1eb84150c2e10b450081db126a1bac27b80d9027a069a091c04d0096120c22d8899087a152c2a985b7019f033c216402f807e00bc3c1884b07aa3cbc1fd80d31bda048c05c85e115c6172c2164123809a15bc02580ef022f116c0a583a508d6246a069c527016a0106020815f0f8100be0258483009a116c44c843d0a96154c216802f0b6e033e26f820e805f01346f6803f016e1bac01740b782b604142f085db01b2110a01fc0cf0a72013422c84af016e211c421876f17aa059c02b818903061784571803f18b6116c2238805087a046c2b784150c2e165c1308a05140e13644ef89b70cd211ca05bc04d016d033e0268459069602de29c8447100a37b422b856f0aa607e2030c86b0c4e045a026c0ef0099017e0ad8a0e80af06240c185e115c602d2026c04d0c56015c02f886b0b4a1b340e686eb1281017e0938057009a154405b8ded0096226422d8057009a18ac67580610172036408d873907020f5c15e814b1e26017c48d40b7809622641d28327087a2014131845b00ae0134315800708ae06b467382cd140624ac26180f51bf2115c01a81e119ce28042e289cd18b637b419e8c0505ae077c0eb4061828202dc7984057809a0ff402b405f91fa1eb41464057809a18ac025800708b60e94131889901a6015c08d805f087a01845ca80d90e722f542058d31057a039c2d5876709c61dac3d6853102ba389a02fc04b1132116c0268263000e18ac1d280d300ae046c402805f0096397c69887890b561b641eb83270c56001c675817b0172033c14887670f5a0a341668a031402282448f8935112e0cfc1dd895d0549017e44c811b07ae0c9c241862b19d6176c05c8ae3068608cc77c891a80af18ac1628057087a01845ca812301b2033c02f84bc80af0e9422d862b0096001c091834b0c560b1444c832718b6043c2e084831bda05fc39c8bd507aa3cbc02b8e010d1a3a445018a0905ce1b4448f889701ea0c041a181710895034e193880518b6115c01a81ad19ce07841668a031402282448f889701a6020408d8e1307ae389c00d8dd505ba05240eb40d3900a115c6738a03137e06b401a81e101a62e5409184910a72299c6f640d3900a115c6738a0312560d7c0d68a01006a078421e85c5024620146738a0513be280c49589bf088e14e46f6813b047a034c06540e795c61daa02fc29b00bd015e29380e71cee033a026c0570c4e013443581178b4a187423186cc809b015c025800708b60e941318805050e226419384370c4e3a54494892b123a280c673845718f2177424180b9022e01341a141179cd2018c0c483f901be054a031c739064a018c0a940578096015c4358f27022e10bc22d83a5086e226421e818501e20fa40d541178c26097a02bc263024e012c44c83a5064e201421b844708b610bc21e8d8901e224a4496892f125605dc48e893512d2243c4a38a0300ae339c22b81171cbe1e241ea819d02360eec6e38d08822f012c44c83a5064e2014223845b18b6001c24185391bda05bc1ea844b068605b408b849d0f1905be6f6804b11320e9422d8739108e06e40b7811b01720f5c0a541b981a2056c5718f570b9106ce0c48183034f04142f0419d9e5e069c5fe8a37152602d2025c19d009506161d28437023611f421e416d8892112c0d981b8810302042ee4105816a38b42e44093908e087442540818466084c2ed40538a7207e2025c0ef02da2ce4025816d00a6189c0408093080e10241c040938e7203741aa8351040e0eb2029c437009639440b682630126014c1d2844702de037439c8bd507ee28fc0908105087a07d407881770a4e08ca082c6130bb604145718765104e071c7e481d3053105be2238a77087a07d407881770bba178435b8ae30b9d05b6049804b01b71164728409380961d1c22d80931f161e0c131816d01b615bc1d283e71f46212c03081630236082c1ea843d0aa6) (ReplayFast.packedGroup 6 0x265447689cd003a301441484d5086e07941d280f11b7a37142f8402192fe025a00ec727072e17dc023834f1ebe07b416480cd0f9e135c25383ce800710b4413801d0006116c27e802f092a241c223843d0c0616bc3c48805015e008481787090e3612dc2338e51061a012c700826102ee280c5028a0901ca26244ef889700aa174c05c8e5f07aa1134224811106d6127c21b405588ce0c342748d150fd21f5c41483728097046c4258fa307aa01f413c8e85041d008630185af0f12012c700868d04c205dc5018a05057e13244c489df07ce00842f4866d105222647008a09112e280c4ca892b123e05dc3468c5b074a001c19384df1c8203dc6b081e3051100863c4849109d613a470f8cff13de119c3b3830d2081000e21688270005007e36886d30b6226144a1891b0ba602746b0801e800701d4216802f120e111c21e86030b5e37b428d8539100a116c62d801d09fa02bc02b811b013e015470082190d1a09845018003099226fc4c485d3013a028c01088990b8602ca010c11b087a241c30182190b5e02bc7008a031312174c05180b91bda02745048897137e09842648e510042212c1ea88291c02280449a811b18b6058c1d28e9101ee079a010c3370ede21043708a230da607cc0fe802106ae0dac6a04055805e02bc27e801d088e201448385390a3637b421e8057023601ac44c801b076e04143bd877d005e02bc2238907087a015c08d845b11320f5c19486030b5e316c353898d00aa03142c0808e820b00bc0578447120e10f402b811b11320ca42d785eb076e015601780af088e241c21e80570236116c44c83d70652180c2d7898d018a20a436886d3023622641eb85af0c06027c62d83a5000e309408b863f137626144b182bb199a0154304406b805e02bc2238805120e14e428d8ded087a015c08d845b1ca204141ea8841147e1024203806b0a4e01f40248a9f04f21eb400688bb0b4628041508935027a0efa082c02f015e111c40289070a72146c6f6843d00ae1a9c42587390ede059c08a88290236119c09b845b061a16bc301809f02c60e940f581250bd61b4c36881a101961a5c5958101125224b44bc8d6f13be041433a41159052091c2d78603013e046c22d8163074a17ac36981171376250c51181f3022a07141ba8d40822f1b44369811b11fa2f5c39b85890486032c1a486b51de504561238167066e07cc0108203038a164c47984371a76240408040578c0616bc62d80571132029c700868d04c2280c15f84c9137e26244ca85c30ba6027468580b385761822053c0b3014e168c2a285fd009200341fd815b05dd015e30185af07ee04547008a03137e26242e980b91096015c1aa411587ee02cc39c85a30a8a056c09441058b2615243f540e78a4e3e8a06fc3f7049e25f439c40a78f961f2405385a30019033e11b87e88167029c2fe8060814f1f2c3e4800d02be0a84293875f1e61025e1178096813b16c42508da0812f16642c187ea80932f54024409389a602540a183bc80c3173c293852f1e5e01a408e815b0649012e3c48253109604542938f2e803b115c093801d00c220143d784fd005e116c01a84470236241c21e8d090b5e180c502809f13be012c48b84668097111c21e842d005e241c30188290e361ebc22d811b1a12280c495802f120e02bc0b183a500963a545e28b35086e155c1cd4061803a13f401780af0a72201422d80350236241c28d8ded082a299c4dd88fd19cd0076093801c80bf15042e740578ede07cc511401d805e02bc27e801d006a115c21e8805120e111c30185af013e03bc025c5af0f5e226422d8c5b000e098c1d28853064e280c5008a05141217144c4891f125626540d289df112e307c6b0841909860a240658c291ada1f9a00ec04b1e5613f401783f708b6111c21e8805035a015c3848711071210b4233819f20ae2cd400e8a0f030222ba02bc42d088e241c2d784570c06027c01a8c5b1e5602bc02b89a30d1a15dc50188fd057e267c233899502ca160c0cf8ea1086d015e01a83f707ce01343cf8a8b1862183c20782f308cd013602f83e6809700bc29c84fd015e116c6f6803508ae111c2a5843d100a241c2908c9f035a04ec2d7860307920d944e189bd070e1a5c0bc889513b6025a01cd00301c222ba017c039005e13f47c584ba807300e401784fd09760ff40304039805e13f425d8f2d085a012c241802f097613f4793844710b6116c44c8ded006a046c2a58c990652119c4a08f2702361054375803904be17fc3158613087a061434685b71dd633643d684c5047100e602b8846805f00bc170804d0ade012c44c845b005e02743c48dd108b2024c08d832907ae105401c85f9140224d41dd82790ed61d9c27187ef029e1bd425c85308073024c026802f013a374422c80390859024e026802f013a024c6e8409d885a209c22d809d02361054025889907ae0ca422b804d0ade00bc21e8553188e0db45018a01140e10dc4ca8935136e13dc1dd813d04fe0a1410481050f510276026802f1e56024e22c842d005e1e4c11240398e2a1e4c0a78a2b03ba00e442587f1058e06cc0c1817b11d21efc2e484e102261c1a039c6d103ad00fe3bd8cb8805f00fc026804b0b8237b42b780730bca00bc4158007014d00be01780730c2a012c44c845b007e046c1eb84151bda177405c80930cf2))) (q (q (ReplayFast.packedGroup 6 0xd40178907100a15bc25d854b1bda13940088a03140226544e687550eae209c483856f18b602bc21d843d0aa616bc23d85ed12a602b40f28dc48023000c25d81ad1052098c429400987ee2112001c42d1052000c7c5800310d61ef42168ded0a96115c131802f120e116c00180af00120ee40b1811b074a16bc4a988eb103223bc494891b1272244400880c11132001c1eb84c31d8627e42518e07077637546dc82831a1e2362008c5af02c6046c62d868d02ea0b6c3dc87bb069a09fc3a980270cae19bc0a3829480133c9c001c42d104e03bc00e80030012001c1ba878b03d5002600e86d9000613f4353802f015e116c4028907087a098c1d280090236058c00b8457003e38040088a031402247c49a802111320f5c00d8d17054a0eea010c47f0e3210b200fc01d0f1200bc483845b000613f4057884b07aa007c51f8899096e30943998437172e1fc431a80470242061c0c181330b9203941f4401f8b4212d403540178b5e316c67380211406280450488991256390c0d28897197e2ffc07b80f5086e0aec3c588e30abe119a004c009003e10b2004c3af074a098c0178907100a116c62d801d000613f435380af006a115c0d68ce714062804504892b132a25444e688970042226400b868d05b6292c21b878b08ce0c340b98449089e002415387570eb2205428b80110322186a010cce71412225c2d78a01034a280c495891f064e10642618ec31b12171468080f50576130447188ff0096070c689822a803f00743c48003061612d446f401787ee01341f383cd05de22bc3ce8c39053e005c29982a0803b10b4413801d0006007c01080ef06d6116c017800706ea0dcc0228635008e2f54216872700861d9c3b58c970a12138c0164043811a09d413b821102250086402801f004210f401789070b5e37b400184e709fa1a9c05780ef08b6046c45d8a09112e28144ef8a031256240c20a8c5b02c60e9416688ed0f0a3a540f186d101ea140c44e88e50086012c0eb870d061a334c36f825880970c1420b81732051008621e8ded100a007c00e80030f5a1ed43db842d0042280c0258829076e22641b5892b005e241c2d7811b08b602bc0b183a506ea0dcc02288ed008e1c9c78986d30da20234065827504423bca025c43d005e241c2d78ded015e20a44958163074a23b43c286d300c1008600e842d0f5a116c08d8415000613f47008021076e226402a8829008b0dd480c8372804320143db87b509fa116c39b821f11c6090c44f811b0202105401789070b5e37b462d801d0006139c35380af01de0e940338021128612643ee844f02e6025402281c3094202f4281882e804320143db87b509fa116c39b821f11c6046c20a8e010202185c21687ad005e241c2d78c5b0006139c35380af00b2091c18684b700aa012c0b3876f00ce26144ec8943004234542278c290c0a070a033c3a502c6046c5eb811911d61e14030c6d1019501661d2816311c623cc08d84150b5e316c3538061137626144a180670c0a179c59583ab12521b4c28189350126016c02c84a10ef6070c3728ca70405019e47985af183e08bc04a805b09421b842e986e50da6140c05f820280c30e940b1811711d5015e0f1822a80ab2f5402480671f45007e216843d00fa01540478a03123e23f444c802f120e16bc6f6880508b60ebc00e800309fa1a9c05780a70d1a0edc03080571052205436e86db04c60e941a2801f0b8e0652030c907087a16bc50083b3076e1a34501892b100a13f4057806100ee01ce41485af08b6316c13183a5098639041bc84df01ea01ca030ca03125610f422d80b309ce316c22d8805140a277c504889700c210f4501892b1402241c2d780af00e9018620e830502e61f943be806080eb0ecc22d826700f201d447f81ff045620a476183a4811f007427e89a3014e10b2030c45f019d015603e802f1bda116c00e84fd00c2280c502892b132a277c216843d00aa1a341fb880508b613f401783e70ede352c051846680fb00bc483843d0b5e37b4402845b18b60ebc00e800309fa1a9c05787b7085a029c346807d1406247c04b88990b860edc047849900ae20a440a86d10dba0e94672857f03ad023e21e8a03113224ac216845b011e02ce20c820e811f226450289df14022544501891f131210f43468805085a241c2d7845b18b6139c057808f07c60314414814a812f000c00e843d100a10b4053807d140a277c5008951140626544958989137e1a3401789070b5e37b422d8c5b075e139c27e86a7015e0fdc1f387390ede059c059808f012e1a3c1b58303086d02ce1fb843d0aba028e7aa882909aa10dc22a83a4812f059c1fb868d0b5e316c1d7808f083e1a3c21b897d01ae0e946d980f703e60d7c40a86e2811f1edc3da8101043e235c01084a10cda39d405285d480fb10b427e84951c0101d662d89bd123a0ecc2bf85031146013a035c5270ab1018602a8853081e106c06f883c80ab0fdc1f387390f22056c03082ef1b021514006401d824e10b400e84fd005e02bc22d8907035a152c21e811b0b5e3424501823f11d90076093801d005e10b40578457120e152c21e889900ae280c02a40578b5e03e202ac80509fa1254673401d885a0f9c00184fd005e116c40281ad1bda152c24a843d120e16bc22b8c5b07ee139c0578ce7067a0b945018a0108ce) (ReplayFast.packedGroup 6 0x254448e89bd0ade19fc4028597064e13d462d805b102616fc2de803f007a046c52f8395140e26dc35986ad0222191411a8345176a0ac4191403d864e13d42b7880500020fc425287390ede059c043803d092d016e2b7867f064e13d44028c5b123a25444a9805b02360e546d180e90ace140c117808680b70c9c27a856f100a316c0008441075e0fc425287390ede059c04388c70a0601bc12b805b07c9021e0448a03140a24ac4ef80ed020232f2037c50300de02ec1008344810700041f88a0f0396056c0c54033808600040c78033104e110a03ec001072611143ce84a480f300040358e5f138212e429384ce80ef1e2438c82fd06162e5c3e484b5095627bc298876a80eb00042008c67050211741e6815b141e1292039c0010802218c425406b8f120004064818e80cf000420080dd0e710186000842b18fd016612a800080af00040f8818e80ab2f54252405180020fc409c401d8cce35e404488d7003901362d886670fc1012e67387af081e08ec602404980020fc46a9800117a635f407081ba808b07fc71888491a9d010e00083f110961ce4068852d0ec203fc63f404180020fc43d1873918fe0f3402881c902ad00de28186e08067176c09185dc805f00040798bdb011500b6000886f03a2022c0a28098804f121c000401b8036015c769402597b60002010c0f51c19005e6648ce70cf2103c2e783ed20c900460868000801f322c000400d800221bc6358bdb1086322c42382cb20ca270411988ca80073d743ab400181de00040068011000600bc22d856f120e0e9433f86671d4e16c450089510c9e143c55887bf085900360008011000612ec01780af001e0084006801702da20ac00687830e5a34ac8178b970dea0b3c72284ab05c614b40ac884b0b9203ac01b86a48043000400780110f06000c25d802f015e009c00b8899000e116c1d2811b07ae00943968d2b205e2e5c37a82cf03e612ac1718d1702b2246c2e488fd0d05005e3c18e5108fe039c527400f81de37b4017890708b6004400087830e8e000c25d80af04c60e9400b8899000e0c9c010802702360f5c42a800f140628045048279123e24d444b816119e634046b08d491b7a410a013c01100021e0c06980011f3a0042010c003027d005e1d28263002200043c180030976005c08d80330a4e212c1ea801f10aa0704500401f8cf20852006c7830082034c26e8f2f079a0f4421a8293001a01a429680d0802f1e0c1f34001800600bc0b580ef08b6004400087930db2000c25d802f015e0084501891f003e046c0b180171132001c5a083d7068207cc0b4401788ae00bc4838021140602bc00f81631c86046c0008011074a282444b899512562624131800308b6316c3c984bb066e314c23381eb085a3c9465f8cfd104e124421e8553183e11542d780f5002d007e0008011074a0084501891f140200bc48380af004e22640038327085a007c1888952804f0004008879307cd00861d280030ade116c6318286803b16c460c801c803f1e4c51581f3198a1882000c42d005e000c04d802f120e0c44001800108ae152c02688271bda00bc48380030ade12ec057801f1052009a00fc43d1bda00bc483800308b612ec057801f140628044df899511da27341118829098a000c2b7802f120e1a640568c5b00220e940b18a4b06620fdc21b802108ce07bc2238dc50e3e1d6c3aa82790f5a3a240438f6f0e0d009e44c845b04c60e94003832712a623ac4a28a01130a246c6b08db503d100861cb8f44803b25442e880a50331005e15d87f50ba500462168003002211646e880271bda00840178907100a000c2b7845b00221d1c25d80170cce011200bc04d002e000c008874708b200741a5845b0976046c20a882b0155007602680271412225c50389b714062654495891f1402005c44c8ded005e241c40280030ade116c00884bb015e10ec21e8e250b5e1a6471785c3003a00b413184150086046a016c10b031a16bc49a889918b600b4021811b1c0e41a45838db90da209a2021c10b0f92057c135804a805b226462d83a5000e0c9c26f8d6107810076008845b005a103c20a801d023500b60018011005e241c00b802d009a009c5048897140622646f688050ade116c25d80af00860c14224844f07aa0f5c0d881bf023610dc2fe80830091013600180fa8043004400184591ba20082025c3d30ec602d2013c021000612ec429800308b6004422c8415004d011641389070b6215bc33f8a0112a2193c0cc8a03131215d450389b7132a281462d80af087610f415f809d036a1f346b986af0b9a0be458385831bba0bc46e288ed083a0242010cded100a000c3db8017027e00845018003085a22640178907100a12ec0578827008724ac216843d0b5e170c039402d885a20a40034021800604fc01040278696046a010c003085a116c25d801f98c2083a00ec5fd00920fec09540178022000c06d4011885a209c0088a07136e28144ef8a03132a247c4c48a01002e1b640018457035a00d40178907100a15bc22d8c5b097602bc21d843d0aa616bc23d8e2f1c4a17b400e801f041e16bc4e68c5b084a03d40d28dc50eaa205436a840d07de161415d89c901aa174c45e871303f6031a00fca07136e28144ef8597013e1f9c18a86b2803b316c482823d0fc60adc41483d90749005e0018457035a)) (q (ReplayFast.packedGroup 6 0x6a463a813d072606640248951081e3042003c54b08ae00d46f689070ade000c23380ef074a316c0578005010e20142ae84f5035a001c0048163023610841288e2905ca163c2ca8a031402003c7218dbd03ee073a004c0030aba02bc0008401001607cc183834f06aa0384618845d04fa00e4004400b801e1b8c803804a800f021c40289070ade000c23380af0002001420086670cfe33244cf83c914020c2425089cd1de20172002c0030002001400382410f1213d400c802a800f0014005856f0006119c07783a5006a115c043880509ea06b40838a0513be386418c40058016170444c80ef074a0c9c0018467000e000422084831bda004c1208563100a157427a8127096e10f41f880430b6e0aac00d80190ede2f543c880050bfe122c257815300c603640e58d531eda04d2002c6d10da6154c21e856f18b6008c27386d10da6001404489570a0600844c98995137a26d402240059406281c4df8995136e00840028044804710f42db85530ade316c2238597013e032c7068177020626541368429099a26d4740401b80020fc465b80fc8027226400184671bda07fc2b7803508ae152c04388050aba003c5378286801705ac0058907015e03bc1d2856f0006000400d8241100a13d400981d9088e01dc216401b815e000c00d811b1682021c27a401b88ae00d4005889901de0e942b7800308ce001c00e8805024e10f447b842d088e1c6400d401d800221b43c9801c801737b448380af113215bc001846701de0e9462d800100460904093880509ea10f42a984b7001610dc012805100a900962d783270cce07640188151005a35c2011c907113203bc1d28003000e021c22b854b006a119c6f681ff064e15bc62d88050aba13d40d682ab00e21f6c0078cb51af221442da85b3138a276c344804f124a2a245da80c50a01005600a8a00803b35a4000401980460002009c003008601e401f400f940628044df89cd0dc600644324003810e000c0938001001e004c22b80ef074a10b4013871b1132001c645801b864e10f448385af015e1b6462d88050ade154c21d84f514de11ec5018a0111fa296407b80f501e2390c49a81a50582199c3388673086e02e40cb811b010605f2009c00f120e02bc00186d9024e10f4402800100521e242b7855309ea10b438d882919fe34ac1d2801d0d32292c07284370162111c28381d90085003e00181270002110403582e1006a115c0d6842d01de009c1d28899000e0c9c009800f087a1a342db8447100a15bc27a84af14de165c345809f1406281450380f1125626544ef89b70fce3a046b682288027000c093806b08ae0b8422380ef085a009c00383a50e3606b401a880500020034064856f09ea041c50785971406281405b892b13be046c0408ed30fce110c11082fb073a0364106826e800710b44148ded0006009400d803508ae152c017872709ce0e942b78127087a201400081ad14de280c50089bf125626544e688650eae0064019839d008e004c317811f00f601a4248831b1aaa1ba2019c1270aa610f462d8001091610dc0788cd51b3a16ec6e281f100da077c1b08898805f0e94093843d0002241c2d780af0ade201423d824d01e2226401d84368037009439383a5000615bc00084f5003600bc1ce8047002618bc08f8bd500d2407c0a687050a1500be2b78127087a0004245843701e200bc021806d04e6046a017c127087a1a2c0bb87ad081e1084020811a8037000c27a802509ce0e9409385530ade37b421e8c5b000202bc483843b0b5e007434c8a4b0bda03d421b803b1132001c193802d0086046c63784211b9e280c50086d30da2140c495893507de23ec76988d900360b5c161402d98b620140008667005a23b46e789a11406046c1f88ca4805b3774281864f1cb6022200ec1270876241c05785530ade10f44028993132a280c637811b003a010a012c1270006154c2b78ded100a14e4223802503f2115a012c4470a720e94001856f1bda049c21e8c5b100a000427a802d021e009400980571382120c003802f0086212c39c811b0ede02a406c8c6f04e604ec2f08a0301ee03d424889bf006e099a017c10f00ae226419384830ade20142238597024e12bc29c8553087a000422085b7013e00bc0198953132626cc740822880672014093843d0a7215bc223859700ae2264193802f095e16dc04f80011bda1b4c36880cb02ee040c0c98131109500be21387b7025e0b4c16640258ade20142238597024e12bc29c85531bda10f462d8247015e241c29080250b5e076407a8043023631bc6e78a030ace259c44d8ffe805b000c0378483074a111c27a8127087a10dc0788025095e14e42b78ded1132001c0198dfb007a264a012c56f024e10f440280af120e076434c8043132a091408d40039052000c0128635005d0096001805b11320e941938483024e10f429c8025006a152c045862b0059022e6f689070a420972001c3a500b6001c0008483113221bc6f68127087a009401a84570a9606b4001800d0b6e1a346358174800710f421b80f1064e241c26a80c30b5e254c40c8e930006264c492819b084215ac5da8235054e085a043cc090001014e6f6856f100a111c0298cbd08ea276c28789cd10c9014e6f6880500a6111a037c1f10001016e000886f0a4500fe05784b6805712dc015842c807b) (q (ReplayFast.packedGroup 4 0x120c2a588050006119c22b87db1376272c01a8005035a2194602850f04f2001c2d785b100be10f2003c00308ce1f6c4dd80fd20160e94030811a800b0014003800900e615bc02c84370016154c33f801f08ea019c7d1852f0865002e00280070002002460484f5010a046c07783a514be280c4958003085a1084233816306ee2fbc1dc4009800a001c0398005000e000420080ef00060024043900d100a1574626884b074a00d422b8ded0a961ebc7d08053086e003c0058015002d003e22b800308ce046c04080a10c2a10f2005c7af0016005c0f98a01116e273422e823b0ead002622b856f01de0e940038001000a100433f8087100a13d46648fa1140610dc4ca8231050d001e00080050802001c72f8005000e241c2b7800308ce03bc1d28001006a115c004811b010e201427a8e29140a277c70c842d088e1c6449080e3104e019421e855308762cec2d7848d086d002622b8007120e15bc0028c67003a216c4028009027a003c03e8074801f199c33f81991cb63322004c001080230c40f6845d116d001e21688270aa610ec0778005120e001c00080090236000c084842d07fe119c1d28437104e123421e4009800e010c0028001000e090420084f5120e15bc05786670b6201344c28009017217441ff852a8013000433f89070cce) (ReplayFast.packedGroup 2 0x1fc0008005191600140088001000a21bc0018483000e2f6c6358467113237b4244811b03fe0ca40438805001a1f6c03889bb138a16dc47e89cb124a10f453b81ad10ca02e4602864b068e0ec442c4007800200145ed80871bda241c44c80030aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h51 h60 h61 h62 h63 h110 h122 h123
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2906,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3882,Z863,Z863⟩,Z1520,Z2224⟩,⟨⟨(R u71 Z308 71),Z3318,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,(R Z3975 u62 62),Z1017,Z1017⟩,(R u1 Z1653 1),Z2386⟩,⟨⟨Z506,Z3508,Z506,Z506⟩,⟨Z1168,Z4055,Z1168,Z1168⟩,Z1842,(R u123 Z2629 123)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1402,Z4127,Z1402,Z1402⟩,(R u71 Z2002 71),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 (R u121 Z3027 121) 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3913,Z898,Z898⟩,(R u63 Z1547 63),Z2257⟩,⟨⟨Z368,Z3372,Z368,Z368⟩,⟨(R Z1055 u69 69),Z3999,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1710,Z2419⟩,⟨⟨Z555,Z3568,Z555,Z555⟩,⟨Z1210,Z4072,Z1210,Z1210⟩,Z1881,Z2680⟩,⟨⟨(R u71 Z720 71),Z3737,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1420,(R Z4145 u62 62),Z1420,Z1420⟩,Z2048,Z2800⟩⟩,⟨⟨⟨Z162,Z3199,Z162,Z162⟩,⟨Z948,Z3932,Z948,Z948⟩,Z1587,Z2274⟩,⟨⟨Z433,Z3415,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4019,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,Z2480⟩,⟨⟨Z584,Z3613,Z584,Z584⟩,⟨Z1291,Z4090,Z1291,Z1291⟩,(R u6 Z1920 6),Z2696⟩,⟨⟨Z760,Z3780,Z760,Z760⟩,(R Z1453 u61 61),Z2117,Z2835⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u63 Z3274 63),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z3957,Z989,Z989⟩,Z1623,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z469,Z3458,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,Z2562⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,⟨(R Z1346 u59 59),Z4108,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1967 7),Z2736⟩,⟨⟨(R u1 Z806 1),Z3830,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2910,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3886,Z875,Z875⟩,Z1526,Z2230⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3984,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),(R u63 Z2390 63)⟩,⟨⟨Z521,Z3519,Z521,Z521⟩,⟨Z1176,Z4059,Z1176,Z1176⟩,Z1849,Z2647⟩,⟨⟨(R u70 Z676 70),Z3710,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1407,Z4132,Z1407,Z1407⟩,Z2011,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 (R u121 Z3040 121) 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3918,Z909,Z909⟩,(R u63 Z1553 63),Z2261⟩,⟨⟨(R u1 Z377 1),Z3378,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),(R Z4003 u51 51),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2444⟩,⟨⟨Z567,Z3574,Z567,Z567⟩,⟨(R u57 Z1223 57),Z4077,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,Z2684⟩,⟨⟨(R u71 Z727 71),Z3746,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1424,(R Z4150 u60 60),Z1424,Z1424⟩,Z2060,Z2804⟩⟩,⟨⟨⟨Z188,(R (R Z3208 u110 110) u125 125),Z188,Z188⟩,⟨Z952,Z3940,Z952,Z952⟩,Z1609,Z2285⟩,⟨⟨Z443,Z3424,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4023,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R Z2485 u110 110)⟩,⟨⟨Z599,Z3617,Z599,Z599⟩,⟨Z1295,Z4094,Z1295,Z1295⟩,(R u6 Z1925 6),Z2701⟩,⟨⟨Z775,Z3794,Z775,Z775⟩,Z1462,Z2132,Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3303,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z3961,Z994,Z994⟩,Z1629,Z2331⟩,⟨⟨Z477,Z3472,Z477,Z477⟩,⟨(R u71 Z1144 71),Z4041,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2566⟩,⟨⟨(R u6 Z635 6),Z3656,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1369 u89 89),Z4114,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1974 7),(R Z2750 u125 125)⟩,⟨⟨Z814,Z3835,Z814,Z814⟩,(R Z1507 u62 62),Z2179,Z2884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2918 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3903,Z882,Z882⟩,Z1535,Z2241⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3333,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3989,Z1037,Z1037⟩,Z1693,(R u63 Z2396 63)⟩,⟨⟨Z528,Z3540,Z528,Z528⟩,⟨Z1186,Z4064,Z1186,Z1186⟩,Z1855,Z2666⟩,⟨⟨(R u7 Z691 7),Z3716,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1412,Z4136,Z1412,Z1412⟩,Z2022,Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 Z3084 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z3922,Z926,Z926⟩,Z1565,Z2265⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4008,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2459⟩,⟨⟨Z574,Z3579,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4081,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),Z2688⟩,⟨⟨Z739,Z3758,Z739,Z739⟩,⟨Z1430,(R (R Z4155 u51 51) u60 60),Z1430,Z1430⟩,(R u57 Z2070 57),Z2809⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u63 (R (R Z3232 u59 59) u61 61) 63),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3947,Z972,Z972⟩,Z1613,(R Z2299 u61 61)⟩,⟨⟨Z453,Z3437,Z453,Z453⟩,⟨(R u7 Z1113 7),Z4027,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1772 u51 51),(R u57 Z2496 57)⟩,⟨⟨Z607,Z3623,Z607,Z607⟩,⟨(R (R Z1318 u89 89) u122 122),Z4098,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2710⟩,⟨⟨Z784,Z3808,Z784,Z784⟩,(R (R Z1479 u89 89) u125 125),Z2140,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3307,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,Z3966,Z1000,Z1000⟩,Z1636,Z2340⟩,⟨⟨Z484,Z3488,Z484,Z484⟩,⟨(R u71 Z1152 71),(R Z4046 u62 62),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1820,Z2583⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1378,Z4118,Z1378,Z1378⟩,Z1979,Z2754⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3841,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1511,(R Z2194 u59 59),Z2892⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3908,Z892,Z892⟩,Z1540,Z2253⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3341,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3995,Z1045,Z1045⟩,Z1701,Z2404⟩,⟨⟨Z550,Z3550,Z550,Z550⟩,⟨Z1196,Z4068,Z1196,Z1196⟩,Z1869,Z2676⟩,⟨⟨(R u7 Z701 7),Z3722,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1416,(R Z4141 u51 51),Z1416,Z1416⟩,Z2033,Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 Z3088 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,(R Z3927 u51 51),Z933,Z933⟩,(R Z1583 u127 127),Z2269⟩,⟨⟨Z421,Z3403,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,Z2468⟩,⟨⟨Z578,Z3596,Z578,Z578⟩,⟨Z1272,Z4085,Z1272,Z1272⟩,(R u6 Z1909 6),Z2692⟩,⟨⟨Z751,Z3763,Z751,Z751⟩,⟨Z1445,(R Z4160 u62 62),Z1445,Z1445⟩,(R u57 Z2078 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3951,Z977,Z977⟩,Z1617,Z2317⟩,⟨⟨Z460,Z3445,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4032,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1777,Z2541⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,⟨Z1322,Z4103,Z1322,Z1322⟩,(R Z1952 u110 110),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3826,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,Z2158,Z2862⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3311 u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3971,Z1004,Z1004⟩,Z1640,Z2382⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨Z1158,Z4051,Z1158,Z1158⟩,Z1836,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3671,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,Z4123,Z1386,Z1386⟩,(R u71 Z1994 71),Z2760⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,Z1516,(R u123 Z2202 123),Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2907,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3883,Z866,Z866⟩,Z1522,Z2225⟩,⟨⟨(R u71 Z309 71),Z3319,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,(R Z3976 u62 62),Z1019,Z1019⟩,(R u1 Z1656 1),Z2387⟩,⟨⟨Z507,Z3510,Z507,Z507⟩,⟨Z1170,Z4056,Z1170,Z1170⟩,Z1846,Z2639⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1403,Z4128,Z1403,Z1403⟩,(R u71 Z2003 71),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 (R u121 Z3028 121) 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z3914,Z899,Z899⟩,(R u63 Z1549 63),Z2258⟩,⟨⟨(R u1 Z370 1),Z3373,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z4000,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1715,Z2421⟩,⟨⟨Z556,Z3569,Z556,Z556⟩,⟨Z1212,Z4073,Z1212,Z1212⟩,Z1883,Z2681⟩,⟨⟨(R u71 Z721 71),Z3739,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1421,(R Z4147 u51 51),Z1421,Z1421⟩,Z2049,Z2801⟩⟩,⟨⟨⟨Z163,(R (R (R Z3205 u110 110) u122 122) u125 125),Z163,Z163⟩,⟨Z949,(R Z3933 u60 60),Z949,Z949⟩,Z1595,Z2276⟩,⟨⟨Z437,Z3417,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4020,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1745,(R Z2482 u110 110)⟩,⟨⟨Z586,Z3614,Z586,Z586⟩,⟨Z1292,Z4091,Z1292,Z1292⟩,(R u6 Z1921 6),Z2697⟩,⟨⟨Z761,Z3782,Z761,Z761⟩,(R Z1454 u61 61),Z2124,Z2836⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3284,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3958,Z990,Z990⟩,Z1625,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z472,Z3469,Z472,Z472⟩,⟨Z1132,Z4038,Z1132,Z1132⟩,Z1797,Z2563⟩,⟨⟨(R Z627 u69 69),Z3652,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1348 u59 59),Z4109,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1968 7),Z2742⟩,⟨⟨(R u1 Z808 1),Z3831,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,(R (R Z2169 u110 110) u122 122),Z2880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2911,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3897,Z876,Z876⟩,Z1528,Z2232⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3986,Z1032,Z1032⟩,(R u65 Z1673 65),(R u63 Z2392 63)⟩,⟨⟨Z525,Z3522,Z525,Z525⟩,⟨Z1178,(R Z4060 u60 60),Z1178,Z1178⟩,Z1850,Z2659⟩,⟨⟨(R Z682 u110 110),Z3712,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1408,Z4133,Z1408,Z1408⟩,Z2016,Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 (R u121 Z3041 121) 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z921 u51 51),Z3919,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1561,Z2262⟩,⟨⟨(R u1 Z379 1),Z3380,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),(R Z4004 u51 51),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2450⟩,⟨⟨Z568,Z3575,Z568,Z568⟩,⟨(R u57 Z1225 57),Z4078,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1890,Z2685⟩,⟨⟨(R u71 Z729 71),Z3749,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1425,(R Z4151 u62 62),Z1425,Z1425⟩,Z2061,Z2805⟩⟩,⟨⟨⟨Z189,(R (R (R Z3209 u110 110) u122 122) u125 125),Z189,Z189⟩,⟨Z955,Z3942,Z955,Z955⟩,Z1610,Z2287⟩,⟨⟨Z448,Z3425,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4024,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,Z2486⟩,⟨⟨(R Z601 u5 5),Z3618,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1307,Z4095,Z1307,Z1307⟩,Z1926,Z2703⟩,⟨⟨Z777,Z3801,Z777,Z777⟩,(R (R Z1476 u89 89) u125 125),Z2136,Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3304,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z996,Z3963,Z996,Z996⟩,Z1633,Z2333⟩,⟨⟨Z478,Z3479,Z478,Z478⟩,⟨(R u71 Z1146 71),(R Z4042 u51 51),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1802,Z2567⟩,⟨⟨(R u6 Z638 6),Z3658,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4115,Z1375,Z1375⟩,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3837,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,Z2183,Z2885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3904,Z884,Z884⟩,Z1537,Z2250⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3335,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3990,Z1039,Z1039⟩,Z1695,(R u63 Z2398 63)⟩,⟨⟨Z531,Z3545,Z531,Z531⟩,⟨Z1189,Z4065,Z1189,Z1189⟩,Z1860,(R (R Z2671 u51 51) u60 60)⟩,⟨⟨(R u7 Z694 7),Z3718,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,(R Z4137 u60 60),Z1413,Z1413⟩,Z2023,Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3085 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3923,Z928,Z928⟩,Z1571,Z2266⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),(R Z4009 u60 60),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2460⟩,⟨⟨Z575,Z3589,Z575,Z575⟩,⟨(R u57 Z1232 57),Z4082,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),Z2689⟩,⟨⟨Z745,Z3759,Z745,Z745⟩,⟨Z1431,(R (R Z4156 u51 51) u62 62),Z1431,Z1431⟩,(R u57 Z2072 57),Z2810⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u63 (R (R Z3233 u59 59) u61 61) 63),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3948,Z973,Z973⟩,Z1614,(R Z2300 u61 61)⟩,⟨⟨Z454,Z3439,Z454,Z454⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨Z609,Z3625,Z609,Z609⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4099 u60 60),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2716⟩,⟨⟨Z786,Z3817,Z786,Z786⟩,(R (R Z1480 u89 89) u125 125),Z2141,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3308,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,(R Z3967 u51 51),Z1001,Z1001⟩,Z1637,Z2342⟩,⟨⟨Z486,Z3489,Z486,Z486⟩,⟨(R u71 Z1153 71),Z4048,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1825,Z2586⟩,⟨⟨(R u6 Z647 6),Z3666,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1380,Z4119,Z1380,Z1380⟩,(R u71 Z1988 71),Z2756⟩,⟨⟨Z845,Z3854,Z845,Z845⟩,Z1512,(R Z2195 u59 59),Z2896⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2954 57),Z35,Z35⟩,⟨Z894,Z3909,Z894,Z894⟩,(R u63 Z1541 63),Z2254⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3351,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3996,Z1048,Z1048⟩,Z1704,Z2409⟩,⟨⟨Z551,Z3563,Z551,Z551⟩,⟨Z1200,Z4069,Z1200,Z1200⟩,(R Z1874 u5 5),Z2677⟩,⟨⟨(R u7 Z703 7),Z3724,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1417,Z4142,Z1417,Z1417⟩,Z2034,Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3095,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,(R Z3928 u51 51),Z937,Z937⟩,(R Z1584 u127 127),Z2270⟩,⟨⟨Z424,Z3405,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,Z2470⟩,⟨⟨Z579,Z3599,Z579,Z579⟩,⟨Z1275,Z4086,Z1275,Z1275⟩,(R u6 Z1912 6),Z2693⟩,⟨⟨Z752,Z3775,Z752,Z752⟩,⟨(R Z1450 u61 61),(R Z4162 u60 60),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2080 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3264,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z3953,Z980,Z980⟩,Z1618,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z463,Z3446,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4033,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1778,Z2544⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,⟨Z1328,Z4105,Z1328,Z1328⟩,Z1958,(R Z2725 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3827,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1484,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2863⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3314 u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1006,Z3972,Z1006,Z1006⟩,(R u1 Z1644 1),Z2383⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,Z1837,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3684,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1387,Z4124,Z1387,Z1387⟩,(R u71 Z1997 71),Z2765⟩,⟨⟨Z856,Z3875,Z856,Z856⟩,Z1517,Z2214,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3884,Z868,Z868⟩,Z1523,Z2227⟩,⟨⟨(R u71 Z310 71),Z3320,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3980,Z1022,Z1022⟩,(R u1 Z1659 1),(R u63 Z2388 63)⟩,⟨⟨Z510,Z3512,Z510,Z510⟩,⟨Z1172,(R Z4057 u51 51),Z1172,Z1172⟩,Z1847,(R u123 Z2640 123)⟩,⟨⟨(R u70 Z670 70),Z3707,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1404,(R Z4129 u60 60),Z1404,Z1404⟩,(R u71 Z2004 71),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 (R u121 Z3029 121) 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3916,Z900,Z900⟩,(R u63 Z1550 63),Z2259⟩,⟨⟨(R u1 Z373 1),Z3375,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,(R Z2433 u127 127)⟩,⟨⟨Z557,Z3570,Z557,Z557⟩,⟨Z1213,(R Z4074 u60 60),Z1213,Z1213⟩,Z1884,Z2682⟩,⟨⟨(R u71 Z723 71),Z3742,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1422,Z4148,Z1422,Z1422⟩,Z2054,Z2802⟩⟩,⟨⟨⟨Z164,(R (R Z3206 u122 122) u125 125),Z164,Z164⟩,⟨Z950,(R Z3934 u60 60),Z950,Z950⟩,Z1601,Z2281⟩,⟨⟨Z440,Z3420,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R Z2483 u110 110)⟩,⟨⟨Z590,Z3615,Z590,Z590⟩,⟨Z1293,Z4092,Z1293,Z1293⟩,(R u6 Z1923 6),Z2699⟩,⟨⟨Z771,Z3783,Z771,Z771⟩,Z1456,Z2126,Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3301,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z3959,Z991,Z991⟩,Z1626,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4039,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1798,Z2564⟩,⟨⟨(R Z628 u69 69),Z3653,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1355 123),(R Z4110 u60 60),(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1971 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3832,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1505 u62 62),Z2170,Z2881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2916 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z878,Z3901,Z878,Z878⟩,Z1533,Z2234⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3987,Z1034,Z1034⟩,(R u65 Z1679 65),(R u63 Z2394 63)⟩,⟨⟨Z526,Z3524,Z526,Z526⟩,⟨Z1181,(R Z4061 u62 62),Z1181,Z1181⟩,Z1851,Z2660⟩,⟨⟨Z686,Z3713,Z686,Z686⟩,⟨Z1409,(R Z4134 u51 51),Z1409,Z1409⟩,Z2017,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u123 Z3050 123) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z924 u51 51),Z3920,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1562,Z2263⟩,⟨⟨(R u1 Z382 1),Z3382,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z4006,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2456⟩,⟨⟨Z569,Z3577,Z569,Z569⟩,⟨(R u57 Z1226 57),Z4079,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1892,Z2686⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1426,(R Z4153 u51 51),Z1426,Z1426⟩,Z2062,Z2806⟩⟩,⟨⟨⟨Z190,(R (R Z3210 u110 110) u122 122),Z190,Z190⟩,⟨Z962,Z3944,Z962,Z962⟩,Z1611,Z2294⟩,⟨⟨Z450,Z3427,Z450,Z450⟩,⟨Z1105,Z4025,Z1105,Z1105⟩,Z1757,(R Z2487 u110 110)⟩,⟨⟨(R Z602 u5 5),Z3619,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,(R Z4096 u51 51),Z1312,Z1312⟩,(R u70 Z1935 70),Z2704⟩,⟨⟨Z778,Z3803,Z778,Z778⟩,(R (R Z1477 u89 89) u125 125),Z2138,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3305,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3964,Z998,Z998⟩,Z1634,Z2334⟩,⟨⟨Z480,Z3483,Z480,Z480⟩,⟨(R u71 Z1148 71),Z4044,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1810,Z2579⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1376,Z4116,Z1376,Z1376⟩,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3839,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R Z2191 u59 59),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3906,Z886,Z886⟩,(R u63 Z1538 63),Z2251⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3337,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3993,Z1041,Z1041⟩,Z1696,(R u63 Z2399 63)⟩,⟨⟨Z534,Z3546,Z534,Z534⟩,⟨Z1191,Z4066,Z1191,Z1191⟩,Z1864,Z2674⟩,⟨⟨(R u7 Z697 7),Z3719,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1414,(R Z4138 u62 62),Z1414,Z1414⟩,Z2025,Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3086 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z3924,Z929,Z929⟩,Z1572,Z2267⟩,⟨⟨(R u65 Z405 65),Z3388,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),(R Z4010 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2461⟩,⟨⟨Z576,Z3591,Z576,Z576⟩,⟨(R u57 Z1234 57),Z4083,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1904 u69 69),Z2690⟩,⟨⟨Z746,Z3760,Z746,Z746⟩,⟨Z1436,Z4158,Z1436,Z1436⟩,(R u57 Z2074 57),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u63 (R (R Z3234 u59 59) u61 61) 63),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z974,Z3949,Z974,Z974⟩,Z1615,(R Z2301 u61 61)⟩,⟨⟨Z457,Z3441,Z457,Z457⟩,⟨(R u7 Z1118 7),(R Z4029 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,(R u57 Z2505 57)⟩,⟨⟨Z610,Z3632,Z610,Z610⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4100 u62 62),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨Z789,Z3823,Z789,Z789⟩,Z1481,Z2142,Z2859⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3309,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,(R Z3968 u51 51),Z1002,Z1002⟩,Z1638,(R Z2353 u62 62)⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3668,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1381,(R Z4120 u60 60),Z1381,Z1381⟩,(R u71 Z1991 71),Z2757⟩,⟨⟨Z847,Z3861,Z847,Z847⟩,Z1513,(R Z2196 u59 59),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2955 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3910,Z896,Z896⟩,(R u63 Z1543 63),Z2255⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3352,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3997,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,Z2410⟩,⟨⟨Z553,Z3564,Z553,Z553⟩,⟨Z1202,Z4070,Z1202,Z1202⟩,(R Z1875 u5 5),Z2678⟩,⟨⟨(R u7 Z706 7),Z3733,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1418,Z4143,Z1418,Z1418⟩,Z2038,Z2796⟩⟩,⟨⟨⟨Z141,Z3097,Z141,Z141⟩,⟨Z945,Z3930,Z945,Z945⟩,(R Z1585 u127 127),Z2271⟩,⟨⟨Z425,Z3412,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4017,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,Z2471⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨Z1283,(R Z4087 u60 60),Z1283,Z1283⟩,(R u6 Z1914 6),Z2694⟩,⟨⟨Z755,Z3776,Z755,Z755⟩,⟨(R Z1451 u61 61),(R Z4163 u62 62),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2081 57),(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u63 Z3272 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3954,Z981,Z981⟩,Z1620,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z466,Z3452,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4035,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,Z2545⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,⟨(R Z1344 u59 59),Z4106,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1962 7),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3828,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2866⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3315 u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1009,(R Z3973 u60 60),Z1009,Z1009⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨Z500,Z3501,Z500,Z500⟩,⟨Z1164,Z4053,Z1164,Z1164⟩,Z1839,(R u123 Z2625 123)⟩,⟨⟨Z656,Z3686,Z656,Z656⟩,⟨Z1389,Z4125,Z1389,Z1389⟩,(R u71 Z1999 71),Z2766⟩,⟨⟨Z858,Z3880,Z858,Z858⟩,Z1518,(R Z2218 u105 105),Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2909,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3885,Z873,Z873⟩,Z1525,Z2228⟩,⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3983,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1661,Z2389⟩,⟨⟨Z512,Z3517,Z512,Z512⟩,⟨Z1174,Z4058,Z1174,Z1174⟩,Z1848,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3708,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,(R Z4130 u62 62),Z1406,Z1406⟩,Z2005,Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 (R u121 Z3039 121) 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z3917,Z903,Z903⟩,(R u63 Z1552 63),Z2260⟩,⟨⟨(R u1 Z376 1),Z3376,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z4002,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2435⟩,⟨⟨Z565,Z3572,Z565,Z565⟩,⟨(R u57 Z1220 57),(R Z4075 u62 62),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1886,Z2683⟩,⟨⟨(R u71 Z726 71),Z3743,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1423,Z4149,Z1423,Z1423⟩,Z2059,Z2803⟩⟩,⟨⟨⟨Z187,(R (R (R Z3207 u110 110) u122 122) u125 125),Z187,Z187⟩,⟨Z951,(R Z3936 u62 62),Z951,Z951⟩,Z1608,Z2283⟩,⟨⟨Z442,Z3422,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4022,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1747,(R Z2484 u110 110)⟩,⟨⟨Z596,Z3616,Z596,Z596⟩,⟨Z1294,Z4093,Z1294,Z1294⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨Z772,Z3793,Z772,Z772⟩,Z1457,Z2130,Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3302,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3960,Z992,Z992⟩,Z1628,Z2330⟩,⟨⟨Z475,Z3471,Z475,Z475⟩,⟨(R u71 Z1142 71),Z4040,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2565⟩,⟨⟨Z633,Z3654,Z633,Z633⟩,⟨Z1365,Z4113,Z1365,Z1365⟩,(R u7 Z1973 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3833,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1506 u62 62),Z2177,Z2883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2917 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3902,Z880,Z880⟩,Z1534,Z2236⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨Z1035,Z3988,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),Z2395⟩,⟨⟨Z527,Z3534,Z527,Z527⟩,⟨Z1184,Z4063,Z1184,Z1184⟩,Z1852,Z2663⟩,⟨⟨(R u7 Z688 7),Z3715,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1411,Z4135,Z1411,Z1411⟩,Z2019,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 Z3083 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3921,Z925,Z925⟩,Z1563,Z2264⟩,⟨⟨Z391,Z3384,Z391,Z391⟩,⟨(R u6 Z1073 6),Z4007,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2458⟩,⟨⟨Z570,Z3578,Z570,Z570⟩,⟨(R u57 Z1229 57),Z4080,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1895,Z2687⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1428,(R Z4154 u51 51),Z1428,Z1428⟩,(R u57 Z2067 57),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u63 Z3231 63),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z966,Z3946,Z966,Z966⟩,Z1612,(R Z2297 u61 61)⟩,⟨⟨Z451,Z3434,Z451,Z451⟩,⟨Z1110,(R Z4026 u51 51),Z1110,Z1110⟩,(R Z1769 u51 51),(R u57 Z2493 57)⟩,⟨⟨(R Z606 u5 5),Z3620,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4097,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2706⟩,⟨⟨Z781,Z3806,Z781,Z781⟩,(R Z1478 u125 125),Z2139,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3306,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3965,Z999,Z999⟩,Z1635,Z2336⟩,⟨⟨Z481,Z3486,Z481,Z481⟩,⟨(R u71 Z1150 71),(R Z4045 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1816,Z2580⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1377,(R Z4117 u51 51),Z1377,Z1377⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u65 Z830 65),Z3840,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R Z2193 u59 59),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3907,Z889,Z889⟩,Z1539,Z2252⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3339,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3994,Z1043,Z1043⟩,Z1699,(R u63 Z2401 63)⟩,⟨⟨Z538,Z3547,Z538,Z538⟩,⟨Z1194,Z4067,Z1194,Z1194⟩,Z1866,Z2675⟩,⟨⟨(R u7 Z700 7),Z3721,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,Z4140,Z1415,Z1415⟩,Z2028,Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3087 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3926,Z931,Z931⟩,(R Z1582 u127 127),Z2268⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3390,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1079,(R Z4011 u62 62),Z1079,Z1079⟩,Z1733,Z2467⟩,⟨⟨Z577,Z3593,Z577,Z577⟩,⟨Z1269,(R Z4084 u51 51),Z1269,Z1269⟩,Z1905,Z2691⟩,⟨⟨Z749,Z3762,Z749,Z749⟩,⟨Z1440,(R Z4159 u60 60),Z1440,Z1440⟩,(R u57 Z2076 57),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u63 (R Z3236 u59 59) 63),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z3950,Z975,Z975⟩,Z1616,(R Z2302 u61 61)⟩,⟨⟨Z459,Z3443,Z459,Z459⟩,⟨(R u7 Z1122 7),(R Z4030 u62 62),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1775,(R u57 Z2506 57)⟩,⟨⟨Z612,Z3633,Z612,Z612⟩,⟨(R Z1321 u122 122),Z4102,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),(R Z2722 u61 61)⟩,⟨⟨Z792,Z3824,Z792,Z792⟩,Z1482,Z2143,Z2861⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3310,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3969,Z1003,Z1003⟩,Z1639,(R Z2354 u62 62)⟩,⟨⟨Z493,Z3495,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4050,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1383,(R Z4121 u62 62),Z1383,Z1383⟩,(R u71 Z1993 71),Z2759⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,Z1514,Z2201,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2956 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3911,Z897,Z897⟩,(R u63 Z1544 63),Z2256⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3353,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3998,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,Z2412⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨Z1207,(R Z4071 u51 51),Z1207,Z1207⟩,Z1880,Z2679⟩,⟨⟨(R u71 Z714 71),Z3735,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1419,(R Z4144 u60 60),Z1419,Z1419⟩,Z2042,Z2797⟩⟩,⟨⟨⟨Z161,(R Z3104 u122 122),Z161,Z161⟩,⟨Z947,Z3931,Z947,Z947⟩,(R Z1586 u127 127),Z2273⟩,⟨⟨Z431,Z3413,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1743,Z2478⟩,⟨⟨Z583,Z3603,Z583,Z583⟩,⟨Z1290,(R Z4088 u62 62),Z1290,Z1290⟩,(R u6 Z1918 6),Z2695⟩,⟨⟨Z758,Z3778,Z758,Z758⟩,⟨(R Z1452 u61 61),(R (R Z4165 u60 60) u62 62),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2083 57),Z2833⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u63 Z3273 63),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z3956,Z988,Z988⟩,Z1622,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z468,Z3454,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4036,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1786,Z2548⟩,⟨⟨Z622,Z3645,Z622,Z622⟩,⟨(R Z1345 u59 59),(R Z4107 u51 51),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1965 7),Z2729⟩,⟨⟨(R u1 Z804 1),Z3829,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,(R (R Z2167 u105 105) u122 122),Z2869⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3317,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,(R Z3974 u60 60),Z1013,Z1013⟩,(R u1 Z1650 1),(R u63 Z2385 63)⟩,⟨⟨Z501,Z3505,Z501,Z501⟩,⟨Z1167,Z4054,Z1167,Z1167⟩,Z1841,(R u123 Z2628 123)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,(R Z4126 u51 51),Z1392,Z1392⟩,(R u71 Z2000 71),(R Z2779 u62 62)⟩,⟨⟨Z860,Z3881,Z860,Z860⟩,Z1519,Z2223,Z2905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
