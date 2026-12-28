import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2471589 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (lf 100616656707747) (lf 5033730115) (lf 7248560196)) (node (node (lf 647175) (lf 14630469639) (lf 647175) (lf 647175)) (lf 15906349229) (lf 129207314800843) (lf 1135039063399416012)) (node (node (lf 12282224791) (lf 105565196386356) (lf 12282224791) (lf 12282224791)) (lf 1499191) (lf 8855446076609906966672) (lf 2072825)) (node (lf 6375858207) (lf 68723570810909) (lf 6241869901) (lf 9482770506746634698944))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 22542538801160) (lf 5167980613) (lf 16175145129)) (node (node (lf 401425) (lf 11274616849) (lf 401425) (lf 401425)) (lf 16040468655) (lf 13758980293) (lf 140203907735787)) (node (node (lf 6789122479188201341064) (lf 138550679928886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719541) (lf 50583441014804) (lf 8389492796)) (node (lf 87045020344130017658339344) (lf 35738356211743) (lf 139103053766861) (lf 3195149))) (node (node (node (lf 1630343) (lf 12885426181) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 13893165251) (lf 495454789460115498)) (node (node (lf 10403111059) (lf 16107044881) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 7449731147) (lf 1974385)) (node (node (lf 1286173) (lf 139651399532616) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 66526963769369) (lf 69826371108926)) (node (lf 2617548835) (lf 140200551833759) (lf 53332690051161) (lf 3277079))) (node (node (node (lf 630829) (lf 17046683653) (lf 630829) (lf 630829)) (lf 7315234859) (lf 8560262138234951729288) (lf 68726792478797)) (node (node (lf 810733704834072708) (lf 131951596797976) (lf 810733704834072708) (lf 810733704834072708)) (lf 450611) (lf 53331750395977) (lf 132507057856689)) (node (node (lf 12684894365) (lf 136355548954736) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 52232909905995) (lf 141304358904033)) (node (lf 3020234789) (lf 141300197744829) (lf 123709622460577) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3342685) (lf 286739) (lf 286739)) (lf 12282306727) (lf 13356277955) (lf 7248314404)) (node (node (lf 1302673) (lf 15704342535) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 1053962173263995074) (lf 1135039063399170220)) (node (node (lf 48930482233367) (lf 128654940913716) (lf 48930482233367) (lf 48930482233367)) (lf 531454995955236886) (lf 679955) (lf 8523817079)) (node (lf 10671579287) (lf 139101174472877) (lf 68725718605853) (lf 3187075))) (node (node (node (lf 565253) (lf 139269) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 109964384813188) (lf 136905372803273)) (node (node (lf 1450129) (lf 12214255633) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 14832771277) (lf 16175194319)) (node (node (lf 7969822190145161576584) (lf 123158187999296) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719529) (lf 14497136790) (lf 17249050845)) (node (lf 106113677910169) (lf 4228309039) (lf 1008927827197264028) (lf 3326221))) (node (node (node (lf 79791760533807327459983364) (lf 14630469637) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7181033515) (lf 44535120437257) (lf 130857723322570)) (node (node (lf 1677893651) (lf 16912449553) (lf 1677893651) (lf 1677893651)) (lf 132504104607919) (lf 14027448523) (lf 62129789829200)) (node (node (lf 6241361947) (lf 136354072559706) (lf 6241361947) (lf 6241361947)) (lf 9150449853405299277976) (lf 15101272217) (lf 17181958382)) (node (lf 6644097059) (lf 1144019871287591070) (lf 53332689952801) (lf 3178785))) (node (node (node (lf 1679505) (lf 10200743943) (lf 1679505) (lf 1679505)) (lf 4094009381) (lf 58829979623499) (lf 68727060930637)) (node (node (lf 30238650343447) (lf 98967321215016) (lf 30238650343447) (lf 30238650343447)) (lf 417811) (lf 101553310987325458780586000) (lf 9445818464107210014896)) (node (node (lf 14832607389) (lf 139654620758136) (lf 14832607389) (lf 14832607389)) (lf 8389140541) (lf 423388948615217178) (lf 141304224751841)) (node (lf 99517145063587) (lf 141300197744817) (lf 1153045214430625952) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 1613893) (lf 16040648871)) (node (node (lf 1695879) (lf 16643981319) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 5436448837) (lf 62129856929839)) (node (node (lf 396334361072549896) (lf 139650057355316) (lf 396334361072549896) (lf 396334361072549896)) (lf 105015777091735) (lf 6241804309) (lf 17249018073)) (node (lf 1318945) (lf 864795044384964764) (lf 68725987057741) (lf 3260675))) (node (node (node (lf 1613957) (lf 10200743941) (lf 1613957) (lf 1613957)) (lf 101716705222821) (lf 1468216364308684806) (lf 1117024664621220008)) (node (node (lf 1812111379) (lf 13422362641) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 15906611405) (lf 17114718443)) (node (node (lf 6107160603) (lf 138551351017536) (lf 6107160603) (lf 6107160603)) (lf 136901614297257) (lf 6510288969) (lf 16980484285)) (node (lf 123705863938201) (lf 69823216672815) (lf 69825498701915) (lf 3260687))) (node (node (node (lf 7379382255801213173892) (lf 15704342533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204227498147) (lf 396360752573235208) (lf 130857655943338)) (node (node (lf 1946361877) (lf 92369177608216) (lf 1946361877) (lf 1946361877)) (lf 132504104607913) (lf 16040714443) (lf 62129655382064)) (node (node (lf 4093878293) (lf 131956428636256) (lf 4093878293) (lf 4093878293)) (lf 4228276267) (lf 136904298930377) (lf 17114710206)) (node (lf 11476967587) (lf 35738221944865) (lf 436900847076114464) (lf 3195173))) (node (node (node (lf 1417373) (lf 12080021511) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 12175328513094859710530) (lf 110016824881924623630434348)) (node (node (lf 87421443301523) (lf 119858042454056) (lf 87421443301523) (lf 87421443301523)) (lf 33538661720085) (lf 123709085573321) (lf 9445818463007429755056)) (node (lf 2214846487) (lf 8389107757) (lf 14765744282) (lf 141304224555201)) (node (lf 810742502000967812) (lf 7121298999747529801888) (lf 811075) (lf 3178813)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 5167947843) (lf 130857454583974)) (node (node (lf 927837191354318982) (lf 17046683655) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 7315497029) (lf 69826438324271)) (node (node (lf 119307280507017) (lf 123157516910646) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168982) (lf 50583441129540) (lf 1153058409375531192)) (node (lf 35736342732825) (lf 4362592311) (lf 105181121531399715726917660) (lf 3178761))) (node (node (node (lf 581639) (lf 12080021509) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 13893181639) (lf 61030076801099)) (node (node (lf 5570224147) (lf 15033171985) (lf 5570224147) (lf 5570224147)) (lf 62125695672361) (lf 5436465223) (lf 140203773485231)) (node (node (lf 120407060603027) (lf 128656283091016) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 5973286937) (lf 69826438225983)) (node (lf 8264866511433774596240) (lf 140200686117047) (lf 69825364451407) (lf 3277077))) (node (node (node (lf 630801) (lf 16643981317) (lf 630801) (lf 630801)) (lf 1417261) (lf 128107668906183) (lf 62129722712141)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 62127843434573) (lf 141303419363505)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 34088887402522) (lf 1117015867454455960) (lf 141304359002305)) (node (lf 29139809902627) (lf 35738154827808) (lf 141302345474265) (lf 3211559))) (node (node (node (lf 253969) (lf 12885426183) (lf 253969) (lf 253969)) (lf 12685025453) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 12282175639) (lf 136350717116456) (lf 12282175639) (lf 12282175639)) (lf 270245118056103956) (lf 132506252353741) (lf 811091)) (node (lf 4228112411) (lf 68723839311925) (lf 6510321755) (lf 141303419248833)) (node (lf 10846892702916925472774) (lf 9445602264933327044768) (lf 7315677253) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (lf 11342766243) (lf 5570617411) (lf 7248560164)) (node (node (lf 385055) (lf 14630838362) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 129207314768067) (lf 1135039063399415980)) (node (node (lf 6715326495144419672198) (lf 109963242962996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 8855446076609906933904) (lf 2039989)) (node (lf 10805829787) (lf 95509714830349899516968988) (lf 8389369947) (lf 9482770504547611443392))) (node (node (node (lf 73733) (lf 57349) (lf 73733) (lf 73733)) (lf 26391030841352) (lf 598085) (lf 16712016073)) (node (node (lf 663569) (lf 11275477032) (lf 663569) (lf 663569)) (lf 11745452199) (lf 14832738507) (lf 132507192090831)) (node (node (lf 7969714099905612644488) (lf 139650191573046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974313) (lf 14564253847) (lf 8389361724)) (node (lf 87046200935750735069642768) (lf 69823350956087) (lf 139103053766813) (lf 3244301))) (node (node (node (lf 1122313) (lf 12885991488) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 1630403) (lf 131407546245323)) (node (node (lf 84672462880915) (lf 16107315312) (lf 84672462880915) (lf 84672462880915)) (lf 91882494649641645491191824) (lf 6375989319) (lf 62129856946257)) (node (node (lf 2214830107) (lf 123159932829786) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 66526426767385) (lf 572022031244836926)) (node (lf 2885984291) (lf 864796144030826654) (lf 53332690051153) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 17046741118) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703013) (lf 8560262142083443769480) (lf 8389533805)) (node (node (lf 810733705035423876) (lf 136349643374616) (lf 810733705035423876) (lf 810733705035423876)) (lf 3691405347) (lf 62127843418185) (lf 132507057660081)) (node (node (lf 14832378013) (lf 138554572243056) (lf 14832378013) (lf 14832378013)) (lf 4362575925) (lf 52232909905947) (lf 141304358904001)) (node (lf 3557105701) (lf 106115691389105) (lf 1153045214430691536) (lf 3260715)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419427) (lf 13624713411) (lf 16040927431)) (node (node (lf 1433745) (lf 15704580202) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 1679437) (lf 1957999)) (node (node (lf 18143619751945) (lf 131953475846196) (lf 18143619751945) (lf 18143619751945)) (lf 531458844581478422) (lf 6107586627) (lf 8121147447)) (node (lf 12819095707) (lf 139101174472861) (lf 6510321741) (lf 3195139))) (node (node (node (lf 1122437) (lf 1187845) (lf 1122437) (lf 1122437)) (lf 128104984289447) (lf 112163408068740) (lf 136905372803241)) (node (node (lf 1712273) (lf 12215001142) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 15906513101) (lf 16175194287)) (node (node (lf 7969822190145161560200) (lf 128655746220096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719513) (lf 14497136790) (lf 17249050813)) (node (lf 123705863954585) (lf 8523341879) (lf 1135028616763637916) (lf 3162383))) (node (node (node (lf 79791760605864921497911300) (lf 14630821978) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7181000739) (lf 396360752573235268) (lf 130857723322538)) (node (node (lf 1946329107) (lf 16912621692) (lf 1946329107) (lf 1946329107)) (lf 106114751766697) (lf 14027448519) (lf 62129789829168)) (node (node (lf 2214830101) (lf 138553095848026) (lf 2214830101) (lf 2214830101)) (lf 4228358195) (lf 16711885001) (lf 140754603065534)) (node (lf 6644129827) (lf 1144019320927797406) (lf 53332555735073) (lf 3211553))) (node (node (node (lf 1286277) (lf 10201653272) (lf 1286277) (lf 1286277)) (lf 7315234853) (lf 58829979639883) (lf 68727060930605)) (node (node (lf 30238650327059) (lf 100066832859176) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939732) (lf 139654889193596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074925) (lf 423388398255423514) (lf 141304224751809)) (node (lf 99517413499043) (lf 141300197744801) (lf 1153045214162190496) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 42336097181763) (lf 15973810374)) (node (node (lf 1433759) (lf 16644104312) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 6241787981) (lf 69826572574799)) (node (node (lf 396334361072533512) (lf 105565330604086) (lf 396334361072533512) (lf 396334361072533512)) (lf 101717107859607) (lf 5570600981) (lf 17249018041)) (node (lf 35736342749209) (lf 1135012671898615964) (lf 68725987057693) (lf 3293443))) (node (node (node (lf 73735) (lf 10201636888) (lf 73735) (lf 73735)) (lf 97318121808009) (lf 1468216364241534982) (lf 1925227)) (node (node (lf 3422724115) (lf 13422960712) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 8707854109071898132676) (lf 16040943823)) (node (node (lf 6107127827) (lf 139650862661696) (lf 6107127827) (lf 6107127827)) (lf 136901614297241) (lf 8120967257) (lf 16980353213)) (node (lf 123708011454621) (lf 69823216672799) (lf 53332690034719) (lf 3293455))) (node (node (node (lf 7379454313395251101828) (lf 15704563818) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204361715875) (lf 396360752573218824) (lf 1941613)) (node (node (lf 3556974613) (lf 98966247473176) (lf 3556974613) (lf 3556974613)) (lf 7084346957107568115856) (lf 16040714439) (lf 141303419363565)) (node (node (lf 6241361941) (lf 136354475212896) (lf 6241361941) (lf 6241361941)) (lf 4228276251) (lf 123709622395033) (lf 141304359002361)) (node (lf 11476983971) (lf 35738289143856) (lf 436900846807679008) (lf 3227941))) (node (node (node (lf 1679517) (lf 12080701492) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 113813212455107) (lf 139104396091627)) (node (node (lf 10268893331) (lf 123156577386536) (lf 10268893331) (lf 10268893331)) (lf 32988906012708) (lf 132505178595529) (lf 974947)) (node (lf 4228128799) (lf 8389107741) (lf 120960977551514) (lf 141303956250849)) (node (lf 1368103) (lf 9445602264933595545776) (lf 811043) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 5167947843) (lf 15973531814)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 7315628109) (lf 13503521126143666798638)) (node (node (lf 119307817394325) (lf 128655075131446) (lf 119307817394325) (lf 119307817394325)) (lf 101167352037526) (lf 50583441129492) (lf 2072701)) (node (lf 53328528777241) (lf 4362592303) (lf 123709890977997) (lf 3211529))) (node (node (node (lf 1122439) (lf 12080685108) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 13893181639) (lf 61030076801067)) (node (node (lf 5570256915) (lf 15033573472) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 6376005711) (lf 17114718415)) (node (node (lf 120407194820755) (lf 131954818023496) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 8120901657) (lf 69826908110942)) (node (lf 8265006124671624773776) (lf 140200686117039) (lf 69825364451359) (lf 3162391))) (node (node (node (lf 237573) (lf 16644087928) (lf 237573) (lf 237573)) (lf 3288703019) (lf 128107668906181) (lf 8389501035)) (node (node (lf 99516339626131) (lf 119856968712216) (lf 99516339626131) (lf 99516339626131)) (lf 434227) (lf 53331750412361) (lf 132507191877809)) (node (node (lf 12684861595) (lf 136355146301546) (lf 12684861595) (lf 12684861595)) (lf 34088887336986) (lf 1794139) (lf 141304358969585)) (node (lf 2751766563) (lf 106115691421881) (lf 123709890961569) (lf 3227943))) (node (node (node (lf 385041) (lf 12886007872) (lf 385041) (lf 385041)) (lf 15906250925) (lf 129207314784459) (lf 139104127639725)) (node (node (lf 100615985488019) (lf 138549740404776) (lf 100615985488019) (lf 100615985488019)) (lf 32988905898004) (lf 132506252353737) (lf 811059)) (node (lf 6375596059) (lf 68723839311917) (lf 53332555817037) (lf 9482770506747171700960)) (node (lf 10846928735012546469894) (lf 9445602263833815416992) (lf 7315677221) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 5570650179) (lf 6577225764)) (node (node (lf 647199) (lf 15033171975) (lf 647199) (lf 647199)) (lf 1433647) (lf 981897982156300482) (lf 1080994218401956012)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (lf 531458844581576742) (lf 745555) (lf 2072757)) (node (lf 10805829783) (lf 106115557138605) (lf 6241869853) (lf 9482761497348356702400))) (node (node (node (lf 172037) (lf 1089543) (lf 172037) (lf 172037)) (lf 26391030824968) (lf 630853) (lf 16712016041)) (node (node (lf 1187977) (lf 12080021521) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 15906480331) (lf 132507192090799)) (node (node (lf 7969822190145161576596) (lf 109964048269376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974297) (lf 1769670) (lf 68726725247036)) (node (lf 87046201075363972919820304) (lf 69823350956079) (lf 139103322218701) (lf 3260685))) (node (node (node (lf 40134926082057) (lf 13422362629) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 1695943) (lf 131407546245291)) (node (node (lf 1220629) (lf 16643981329) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 7449731143) (lf 62129856946225)) (node (node (lf 1946378261) (lf 128657491050586) (lf 1946378261) (lf 1946378261)) (lf 9150449853405433594024) (lf 15101272265) (lf 572022031244836926)) (node (lf 3422855203) (lf 1144019871287656622) (lf 53332690051105) (lf 3195163))) (node (node (node (lf 1286289) (lf 139271) (lf 1286289) (lf 1286289)) (lf 4094042157) (lf 8560262142083443753096) (lf 7584194637)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 62128917192781) (lf 132506789224625)) (node (node (lf 12684861589) (lf 139654083887216) (lf 12684861589) (lf 12684861589)) (lf 4362575917) (lf 423388948615282762) (lf 141304358772929)) (node (lf 3557138469) (lf 141300197744825) (lf 1013430876934635680) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (lf 12282290339) (lf 13624729795) (lf 16040927399)) (node (node (lf 1695889) (lf 16107044871) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 5167996997) (lf 69826572574827)) (node (node (lf 396334361072549908) (lf 136351522422836) (lf 396334361072549908) (lf 396334361072549908)) (lf 4353710854812276670486) (lf 6107586579) (lf 8523800631)) (node (lf 12819095703) (lf 139100905971885) (lf 8389402717) (lf 3219847))) (node (node (node (lf 1220741) (lf 1089553) (lf 1220741) (lf 1220741)) (lf 128105521160359) (lf 112163609419908) (lf 132506789159081)) (node (node (lf 1204243) (lf 12885426193) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 14832738501) (lf 140203907735759)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 1622166) (lf 141304224653533)) (node (lf 123708011454623) (lf 8523341871) (lf 1135030266232406172) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 15033171973) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 3246987285079943315464) (lf 1071986469458493610)) (node (node (lf 3556941843) (lf 17046683665) (lf 3556941843) (lf 3556941843)) (lf 132503030833321) (lf 16040730831) (lf 508967238280806448)) (node (node (lf 4093911069) (lf 139652607492186) (lf 4093911069) (lf 4093911069)) (lf 4228358187) (lf 14564270233) (lf 17181958334)) (node (lf 3615787041520735256611) (lf 1581121) (lf 436900847076180048) (lf 3277089))) (node (node (node (lf 1417349) (lf 11274616839) (lf 1417349) (lf 1417349)) (lf 7315365933) (lf 58829979607107) (lf 8389501005)) (node (node (lf 10256524826167014998022) (lf 105564391079976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661834773) (lf 101553901350691461298487312) (lf 9445818464107209818288)) (node (lf 1302559) (lf 4094074909) (lf 14765744330) (lf 141304224686305)) (node (lf 99517413531813) (lf 106115557171377) (lf 9445746396616225063072) (lf 3260721)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 4899512387) (lf 15973810342)) (node (node (lf 1695903) (lf 16912449543) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 7315529805) (lf 69826572574767)) (node (node (lf 101715631349911) (lf 109963377180726) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 6241853509) (lf 16711884985)) (node (lf 53328528793625) (lf 1135011022027194524) (lf 8389369933) (lf 3326211))) (node (node (node (lf 188423) (lf 11274616837) (lf 188423) (lf 188423)) (lf 128104984289445) (lf 13490512067) (lf 61030211084387)) (node (node (lf 5570207763) (lf 14630469649) (lf 5570207763) (lf 5570207763)) (lf 62126769446959) (lf 1695823) (lf 16040943791)) (node (node (lf 10404368998033204142098) (lf 119860189937736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703145) (lf 6510288921) (lf 1153060608667254972)) (node (lf 123708011454617) (lf 106115691372719) (lf 69825498701903) (lf 3326223))) (node (node (node (lf 237585) (lf 16107044869) (lf 237585) (lf 237585)) (lf 95669055742114) (lf 128106595147973) (lf 7584194667)) (node (node (lf 3557007381) (lf 100065759117336) (lf 3557007381) (lf 3557007381)) (lf 8855234388183685070992) (lf 1071971074416656582) (lf 132507192107217)) (node (node (lf 6241624093) (lf 138553498501216) (lf 6241624093) (lf 6241624093)) (lf 279256165601591322) (lf 136904298930329) (lf 141304359002353)) (node (lf 93469629776035) (lf 35738289143840) (lf 436899747296051232) (lf 3309861))) (node (node (node (lf 1679533) (lf 12214255623) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 100615985504407) (lf 128654135607336) (lf 100615985504407) (lf 100615985504407)) (lf 32988906012692) (lf 132506252353743) (lf 974931)) (node (lf 6375612447) (lf 35738221977645) (lf 14698496154) (lf 141303956250817)) (node (lf 30239321546787) (lf 9445602264933595545760) (lf 7181459523) (lf 3162439)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 216195324652584968) (lf 565315) (lf 16712081641)) (node (node (lf 139273) (lf 10200743953) (lf 139273) (lf 139273)) (lf 11879702695) (lf 3984911095072614334532) (lf 13503584176538449985582)) (node (node (lf 101715631349897) (lf 131953610063926) (lf 101715631349897) (lf 101715631349897)) (lf 855785096552431766) (lf 48384015106068) (lf 68726792364093)) (node (lf 53330676293661) (lf 4362592287) (lf 139103322218715) (lf 3227913))) (node (node (node (lf 1237127) (lf 12214255621) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 1646791) (lf 495455339820105802)) (node (node (lf 10134659219) (lf 15704342545) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 7449747535) (lf 17114718383)) (node (node (lf 86871888846994) (lf 136352864600136) (lf 86871888846994) (lf 86871888846994)) (lf 106115288604825) (lf 66526963769417) (lf 69826908110910)) (node (lf 8265006124671490523280) (lf 140200686117023) (lf 12913153249393756454942) (lf 3211543))) (node (node (node (lf 630789) (lf 16912449541) (lf 630789) (lf 630789)) (lf 3020251173) (lf 7969930299079227113608) (lf 7315742797)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 62127843434569) (lf 141303419347177)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 32988704620570) (lf 52233044189211) (lf 141304358969569)) (node (lf 3557072931) (lf 106115691421873) (lf 123709890896033) (lf 3309863))) (node (node (node (lf 647185) (lf 13422362631) (lf 647185) (lf 647185)) (lf 12684992677) (lf 120410416439491) (lf 139104396091597)) (node (node (lf 10671546515) (lf 139649252048936) (lf 10671546515) (lf 10671546515)) (lf 12148056213) (lf 8265082710607389065360) (lf 679987)) (node (lf 4228112407) (lf 68723839311901) (lf 68725987057755) (lf 9482770506747171700928)) (node (lf 10846928735012479320070) (lf 1597507) (lf 6644342821) (lf 3195211))))) (node (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (lf 11745435815) (lf 3615931174303144902723) (lf 59380205125668)) (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 1053955576194228418) (lf 1135037413930401964)) (node (node (lf 18143619768341) (lf 123157382692916) (lf 18143619768341) (lf 18143619768341)) (lf 531458844581576726) (lf 680003) (lf 16913465524)) (node (lf 12819112095) (lf 106115557138589) (lf 68725718605901) (lf 3162371))) (node (node (node (lf 303109) (lf 1106053) (lf 303109) (lf 303109)) (lf 97318121824421) (lf 918844288368394372) (lf 15638012073)) (node (node (lf 1319057) (lf 12080783412) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 14027432133) (lf 17114734831)) (node (node (lf 7969822186296669536392) (lf 119859653066816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 1769622) (lf 17249050861)) (node (lf 123705863954589) (lf 69823350956063) (lf 139103322218653) (lf 3293453))) (node (node (node (lf 79790579942186610048679940) (lf 13422862408) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7181017131) (lf 1646665) (lf 130307900137643)) (node (node (lf 29138736029715) (lf 16644186232) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 7449862223) (lf 62129856716849)) (node (node (lf 4093878299) (lf 131956025983066) (lf 4093878299) (lf 4093878299)) (lf 9150418326558640242840) (lf 16711950553) (lf 141304358887615)) (node (lf 2886000675) (lf 1144019871287656606) (lf 53332690018337) (lf 3277083))) (node (node (node (lf 1417361) (lf 1187847) (lf 1417361) (lf 1417361)) (lf 7315267629) (lf 1663051) (lf 7584194605)) (node (node (lf 30238247673875) (lf 139648178307096) (lf 30238247673875) (lf 30238247673875)) (lf 417827) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 14832345237) (lf 138555109113976) (lf 14832345237) (lf 14832345237)) (lf 4362575901) (lf 423388948615282714) (lf 141304224751857)) (node (lf 88253503491431971867082756) (lf 106115691323553) (lf 1153045214430691488) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 12282355879) (lf 111063963566275) (lf 15637995687)) (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 7315497035) (lf 62129856929871)) (node (node (lf 396330512580509704) (lf 138550545711156) (lf 396330512580509704) (lf 396330512580509704)) (lf 105015777091751) (lf 6241804357) (lf 2039929)) (node (lf 855771900802187414) (lf 139100905971869) (lf 6510321693) (lf 3227907))) (node (node (node (lf 1351813) (lf 1187973) (lf 1351813) (lf 1351813)) (lf 128104447402121) (lf 1630279) (lf 136904835670185)) (node (node (lf 1543675923) (lf 12886089792) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 15906480325) (lf 140203907735727)) (node (node (lf 6107144219) (lf 136352327729216) (lf 6107144219) (lf 6107144219)) (lf 101717107875993) (lf 1777753) (lf 16980484317)) (node (lf 106113677893785) (lf 8523341855) (lf 53332690034767) (lf 3244303))) (node (node (node (lf 6198790635083801870468) (lf 15033475168) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361732267) (lf 396356904081195016) (lf 129758144315562)) (node (node (lf 29139004497941) (lf 17046839422) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 13893198023) (lf 62129789599792)) (node (node (lf 6241394717) (lf 128657893703776) (lf 6241394717) (lf 6241394717)) (lf 4228358171) (lf 16711884953) (lf 140754603065534)) (node (lf 11208532131) (lf 35738356162593) (lf 436900847076180000) (lf 3178789))) (node (node (node (lf 1679493) (lf 11275395112) (lf 1679493) (lf 1679493)) (lf 3984766962290204688420) (lf 12175256455500821782594) (lf 8389500973)) (node (node (lf 10256632915856606773254) (lf 109962437656616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 29140480991253) (lf 123709085573325) (lf 9445818464106941382832)) (node (lf 2214846491) (lf 8389107765) (lf 120960977551514) (lf 141304224686273)) (node (lf 774711505958748292) (lf 106115557105825) (lf 876643) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 4899512387) (lf 15570878630)) (node (node (lf 1695919) (lf 16912539772) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 6241755205) (lf 69826438324303)) (node (node (lf 119307817394327) (lf 119858981978166) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168998) (lf 6241689621) (lf 141303956185305)) (node (lf 53330676293663) (lf 1564735) (lf 8389369885) (lf 3350935))) (node (node (node (lf 319495) (lf 11275378728) (lf 319495) (lf 319495)) (lf 128105521225897) (lf 13490512067) (lf 61030211084331)) (node (node (lf 1812127763) (lf 14630920282) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 5436465227) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 8120901705) (lf 2089087)) (node (lf 7084274890716363292816) (lf 106115691372703) (lf 69825498701855) (lf 3178773))) (node (node (node (lf 368657) (lf 16107217008) (lf 368657) (lf 368657)) (lf 128654538801323) (lf 128107132035271) (lf 68727060930667)) (node (node (lf 83417800140907063963435012) (lf 105563317338136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855301943827497320592) (lf 1712209) (lf 141303419363561)) (node (node (lf 10805813403) (lf 139653010145376) (lf 10805813403) (lf 10805813403)) (lf 34088887402538) (lf 136903761928345) (lf 141304359002337)) (node (lf 1351717) (lf 35738289045536) (lf 123709890961617) (lf 3162407))) (node (node (node (lf 918828892453732484) (lf 12214919222) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 10671562903) (lf 131952670539816) (lf 10671562903) (lf 10671562903)) (lf 29140413874196) (lf 132505178579145) (lf 974899)) (node (lf 2080595991) (lf 35738221977629) (lf 1810525) (lf 141303956119745)) (node (lf 30239724216359) (lf 9445602264933595480224) (lf 7181459491) (lf 3211591)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030841380) (lf 5167980613) (lf 16175145161)) (node (node (lf 270353) (lf 10201735192) (lf 270353) (lf 270353)) (lf 12819243183) (lf 14027432139) (lf 16175194347)) (node (node (lf 119309428072601) (lf 136351656640566) (lf 119309428072601) (lf 119309428072601)) (lf 104465886920854) (lf 50583038361620) (lf 8389492828)) (node (lf 53330676293657) (lf 8523358271) (lf 123709890977949) (lf 3178765))) (node (node (node (lf 1368199) (lf 12214902838) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 13893165251) (lf 495455339820105770)) (node (node (lf 10403094675) (lf 15704662122) (lf 10403094675) (lf 10403094675)) (lf 91880723694654925561987088) (lf 6375989323) (lf 9372026984762365821102)) (node (node (lf 119857371906203) (lf 138551887888456) (lf 119857371906203) (lf 119857371906203)) (lf 136902151184553) (lf 53332287234073) (lf 69826907979838)) (node (lf 1335331) (lf 140200551833775) (lf 1843297) (lf 3227927))) (node (node (node (lf 368669) (lf 16912523388) (lf 368669) (lf 368669)) (lf 4094009387) (lf 8560226109437932765320) (lf 7315742765)) (node (node (lf 702645114753925252) (lf 128653061865496) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557187603) (lf 62128917192783) (lf 132507057856721)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 34088216248346) (lf 51133398278171) (lf 141304358969537)) (node (lf 29140078370853) (lf 106115691421857) (lf 141302345474209) (lf 3162411))) (node (node (node (lf 253959) (lf 13422878792) (lf 253959) (lf 253959)) (lf 15906218149) (lf 129206509461699) (lf 139104396091565)) (node (node (lf 12282159251) (lf 100067638165556) (lf 12282159251) (lf 12282159251)) (lf 846777897163456660) (lf 8855378520966094717072) (lf 64877763379250)) (node (lf 6375596055) (lf 68723570810925) (lf 53332555816989) (lf 9482770506747171569856)) (node (lf 96218610196643) (lf 4765294659) (lf 7315431461) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p2471589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1e05580a900d2019c35389b30d0e1baa531c26904c60f6231fc2d9060d123e320863f091e11ba528c0cf05e91e1e1b183d488b314bc52884590f0e22ba52ec2db06c60bca4d9c0ab01521d544d94787917e17bc38288a70e02231c05580a90f0e1c2438588cf1156298c30186530caa230c52e87550de1298e2f780a9014a075c0f188a3041229c23c3c8bf0bde02a40528a6303ae078c3c388a314da29c611e86210c4e230c4598a6f8caa293a536c1f3041222ac535c3990609298e2f780ab014a26a430186051166195420888c314ba1e2621e845e8f0f0b6445586fd015202940eb81e305de228c28e8209047a108c31388b28e57189c309445994a21c144538701118e22fc433882b013611641b087330e560b6c53188cf0e1217bc37f82f505e61424283851301aa07740f2800b0c021e1c32e87890f3f1e7c0314a6385b602a40538a63072e29aa531c2db0bde02a40538359025a298c535c3f905ea0bcc06981e3113e0cf44514a63877222ac2b8870b134e22da22cc8bf08b2294252ec61f0c4222cc45181e31351116652e87050e0202a4053845914c60fec3ac876f119e1a344614a638d1617bc05580a907ca1d24467868d11861bb437786530c3e298a22cc397118e02a4053899d119e0ee43ac83fb0e92116432a86a71185116646388ab0e1617bc45382db134e22dc05480a5011218f452784671166153444f80d3060a0bdc0f981d7068e08f422c85a294bb17bc38088c70152029c1fb87290ee21d643b788bb119e230c38486550d1a18f439d84670b622972534c36f0e45299e1048a3c94cb196c38f4a63949e22ca528c8cb117e196c5288a619176297e2c6871e94bb15b445b4a5b86de1c824c3c789130d294645f88cb0a8a29444594a5981a6146a52bc3b907f129561bc872294a7034c17a4a518bde196c527c4230c012936043869b0f66203c40c4a4b8dee29260698a4783c60bda522c40b094210aa521c3291483082412049c18716270251fc6ab0416185251ec329062d28ee0d985a70bcd28e63a4874d077a2662509c445142528de25880770b4e1a1a51ac443146a184c29686ab0d52040404c4a35803a110c30986170d560842519c4ad085528c635586ee945f029c05588bb0a8e17aa516c0450225168e2ba856d0a5a03042d1813c945706140c683f6931f168c4c74a2987761abc3a74a2787721d32512c43b0c25288e37c89a8944326ec41c4a1f8c3e185250ec0e5137d016e02d883c94370b441f94a1981ca285e2a689e8942b10e42954a138d52184a507c1f30c35281e106831a93eb10bc30d49f18cb621424f7c28d07ad276e0f9861490531a844cb47b590b21c0c41c870110ba0dbc013802505f5113638683a30e7d00064dd800080b7009c0128a068003276c42c844d107a1ed442080e5107227341dc88610e120e5c4f7805b10520094011800110461cfc089817f141e03bc0d287bb103e1f224d8c4bb13e1113607289ef107227d44d880250046044c0c889d9089a21324fdc33513c511360148025004611324e4c3351391113629385450a4221142bb852d0bd210bc26b844c93eb276c42c89ef0f6a21044fa885d0eb21dc4430884d0e1600940118a13022527d642089ef13ea21843b2884d13b300a401289d893eb008c01289db10b227bc08988410e1603a4072805b105200a44118a15109a06943bc87c910aa1e243d589f5133a1cec1d880870a4e130c25d854513f527d6414882313e92856011802513b621644f781130e16284e5078a1187561cfa507c029004a171429047b593de039401480250046044c0cf884d0a4e151442289ed0a591e5e04387970f691d0e3a183d70d8e174a506c36f06b1282e27385d293b727bc4ed8a0494131bf428e49db8a8e276c4264a0785b20bda502c0e50a4d27be07289ee940716d43a14a018cfa1bc24f5c67d13d527fe104861493fb1aec3a449fb889a21124fcc43d0c2526fe10489be93ef0aa404c49f58d261a5404349f38b6a174c4f8c4bd0e7527be29789e90a7221124f6c42f089d27ae33f807693d310f429547c3903e1f0a4f3c3971395279639f84c70e791eb604381350f5a1f1641087c493c70b441fc49e1864e0c624efc3690e452776240857493b700a4012870110ba27662c6852093af0ca418e49d5888614b24e9c2090635274601480251369273e16d82f6939b0c8418c49cb85c20c124e4c2d107f5271e1b18356938b120c2ba49c3867e0b4412049c1871201da4dfc323063526f62be87228fb720743ed49bb85b626e6013802505ed26de21e86168ff320743fc49b58a0a14724d9c6a70ddd26be0148023135d26c6382885c935f113c25c8452935b188c30b47e38f8e205c3f149ab85b60dbc17949a9884618124d3c5050dfd26662698998934b1af42698098934717bc32a863e9343080c3128616933f1a7c328499d8e121cf24cdc5ef0cb618f24ccc2ad0131265e3ad8748932b1ab43aa874893272374069890692e325c400549918f16002a4c1c00b03ca260a4c7c5a100ed26360eb81d493171eb43d0c0630f1a1e824c4c789019a261e3c3800a930b002c4c1c0630f0e207c3cf49818cf619e403b497f890215b24bec70d12f70eac39e49798cc625de1bc872092eb10f42924973884624da4b8c0870f1620843d6496f8f5a021a4b6c0f90a51) (ReplayFast.packedGroup 6 0x21e40780868f27203c3c947a5902e1e923cac8170f291e4640b87908fc3205c3ff47df902e1fb23c7c81d0f1d1f4e40e87d28f7f20743df479d903a1e723ebc8210ff91f4641087e08f7720843e847b3903e1f7a3d8c81f0fad1ea640f87ba810f1ecc04347a58f62021a031c7a900c51e8e3d180628f2b1e94031400b8f2a002a3c9c79300151e463c8800a8f1f1e3c0054b378bde269a51ac017146927ce38489f2963b1c2458e4b03802e2c0a51cc04114712c1e3868b3696030cac5834a298ec628a251dc7711475269602089a481db00d407642c381420b0a160c0a10581068604f81a0834b027c0d241a3813e068a15fc0a1057d079e01381e681df00d407741f9806e07e20fdc03703f507f601b81fc886700e42194431807210c2274c0a309d101260118048808f008c02344ed814613b2275c0a309d5012e011804a81af009406b4ac581562c0254dc54f15892a563aa8a9a9467189454a4503806228ca214c0ab0a05014e0188428807700ec02944fd815613f2280c0ab0a0113fe05584fe81bf00b406f40e1805a038216ac0a905a90b4e05482d2836f029c0db404f8076013a0dec0a70379014601d80508373029c0dc499980822662081c03d0205084601f821081c700b407142d781520b5a0ddc0a7037510ae018842a884f00c4213442d806210b20f8c02f03e107be01781ee964700b45914a45806229125a7c6fb05c6079c3014b4d833e0f525a5c04d02512d26222861a968f06bc1fd4b458dd213343784b4389021acc3244b41809a04aa59fc4f90bd12cf633a867700ed1eae3d580869677164c1c0872296730a6414b8304966f0ecc59ac5b70e7d2cce0a982f49663133c32447a780c6203c3d34b2f8df21802596c6570e4117862f086f096571ba425586ee965306cc1fb4b278f361e2e3c5800a964b0d8406282f4964702fc0ac80e0964315f438f4b1f8d621d4258ec5b10e7518be3178718963711fc20746838ca6192a340c68100ea1a0a3fac81f0fe92c661048316962f0b841d58358962b25f439e8b13873e244a1e3c20d063d0f161e3809307892c462c98723029a173a587c8f312a2255c15e839f07a52c362d285a700ed2c2e2bc85b1153d2c26039807507212c1e1db80f506312c161b4892a960312ac27e4af985c229aa57bc423126927de01f89f695e314c42828a968f57207c3d54ae385b60bca55dc7530e9128be15e86d08e671ccc463870111961ccc4638577157616fc5178777115e1c0c52a88a69577019403485ac8e672aec4658ae300ca01a42d685770e66230c3bc8af095c7232c39988c30aee1c7c05580a90ca61bb434f865b117d2af61cb8ace95772bdc4678abb11562af429680e515c61c245444abd8e662be44614abb8e66230c55d85270e5202ac054872f157a116255dc73311862aec57cc0ab01521ca439786ed0c161bc255dc0f90b52167439988c30e1e14942ac861f15761a7c22c4af78e66230c56d873311861a9c57b4a8b803603045454af78e66230c46585770e921e263b18af08e671e24455870b160202a40538af70a5a039439487330e0a229c16c8307072e1d341fb88cf074622ba56ac3ab15aa0e644678759115d2bde2d48b010b3a22ec57c852f15ed1e262d48b010b3a22ec57c852f0f12153407c88b30a5a139c566c42f15d51e262d48af90e1e2c042ce8559113e14bc2bb8705114e034c55385210dfa104417b878915992c0e00d8443020614b257ccaf91603232c57fc577158d2bf6211852095f70cf41f84af98b52167445d85330a4a2bde217843d1166139c575c42308952b8e1d588aa95bb0b8453f4aa58eb216ae35887488b5302ac053806500d22b742d485ab0bd61db45718aeb0ee21cb446188cf118e22bc384839f0e7a02340348aa515da1212552c68b15492bd605580a90ca6196c375869f117d2bce101861495e3277c4574aef808a0882576c4430a492bae3b485ea95d3139c2254ae78a6e1462571c7570bd52b7645b857715ba1514459850515c52b961cf873c95c714bc54b4ae18caa2a323d7c7af010d2b7e06280e502412b7603280690b512b6e3aa8ad98d4e1d2256bc759144d2b5605480a7072e0e641fc88ae95a7195c38f4ad18caa180a567c0e5060d2b360f188a295971d7c05480a707720cb41fc4ac9917e1a843764ac78cc61c7a562c0a7014a03e4199812894af02a4053875914ad2b0e273853d0b992b0616c82f2953f150454f4abf8822117255ec69f0dd92aee05580a90dde1cb43754ab98c3a1bba55bc705114d2ad605580a5087a188c2a584629567034c17b4ab18a62139c2e64aaf8e02231a556c703114d2aae0f182f2955303e41958128954f14ec52c4aa58d1a192445f4aa381f204a2550c39f0e7d2a7e0cf85ce953b0af41114a9b815602a435086730dd92a6615e86ca952f108c28c4a95815202941988a4095271a3439d4a91841a186a547c20d0c2d2a362f786029517121c2ba4a8985c20c1a543c4e70d912a1627386d0950702a4052820904712a06210860094ff0e641834a7d8cb61c8253dc443081d29e62838509130929de2f7865d084a180253ac8671056026c06480d1130929ce2f786550c01033e0cc80cf021929c61cb831e94db002c3ec878b90421e2a3c4c0ab014a189c3c4499185c20c223c6c78d083a26424c5c98b010d)) (q (ReplayFast.packedGroup 6 0x1f243f3879f0f8a2e840d081350baa0d7c27084e5038e0124161821c981b0b6c4dc8c0b16fa00cc01b822098170274050822498131bfc2f785f303fa1a6c15c821e980f1424077810c97ef2fdc602c52f0a6225d449e4bf783c62fda601c12d0ae1288e2118a230a312fde16d8bf705ed2ff61468297043d2fde462889110b2144c5c24be18a662fda3c8c7910f1e1f1c3d78135180518e616d88a1106a21b447c85330c7214cc436883511420b6c2ad81e503ba2ff45f085b70b6a1ce45f88577174215c44b7812d18070a4c1af4bf183ba2f7c16d8bf917fe0bc45f84bff8a3614845e384250f3d2f86450883510da14cc0f281dd17fa2f7c1e682db0e7e0e5c1d783ad16e62fbc0c881a101a60bd41b083f717fe1cd460086930d2e2f82600c7ab12de1e7c5d084250a412ffe4368837106a228c4508577131e17341678b6911ed2ff62998bdf0e761cf42db85b5075a2fde3d587af12de1e7c5d0841917f21e3a5f5c70117d62fdc49788ad10f221045bec53305b6078c31cc63916f92fee2998b8717be210443c88ad05b61cf458a83ad0f561ebc4b787c90f3e2e8420c8bf90f1e076417b80d311ae068407c85d50a4e13842a6892497f31424066851a8833141c20c851897ef0d8c57181e317d52fd616d82f5019a22444628b81860e2ce45c080ec97e722744348bf186b20d4c1ab4bef8f921f2c3d58ba117db26c42e64beb85b6156c450886d11da0e7c1b1873d0e7e16dc2da8bdf05ea0d641ab80cd06a52a6e4558a9b113d2fa621186088fc704d43f1824c97cf24ac346892c97cb05dc1834be384a2192a5f0c8f50ce623da5efc2db17bb0db45edc0d505e92ea600b8013007d17464b780870f42206434d866509ca1824368849705622ea42e84bd9808a088a5ebc4e117ab01142294b8f8886186a5bbc66509ca1b223d6c5ef0d322e3a25bc1e30c110d4e14987ac800f001c4888907107221c4452890f120a1c0448685330af214142d885670e7e04c41d68353096d001e0038b7712a623cc5e9c9430a0a22e4426888505b6078c37f8b8705ee17c42f985ef01aa03344a789870f3e160421285190c1214dc332893712a22f4621e861f17971a7c3094b77800e1c044aa47e18d1a25f2003c00710c2226446688fd12d62534282870112d214cc5c2400796ee2f2c00385b10fc12e862c7858b0f412e1e16d8ba0800f2ddc29980070fc314cc16d81e3170e18e617b85138df2144c30240078e7e0e7c1d683af17121cec16d85050af22f240a186ff0aca146428d85cf000e020431c848d01aa1f825e5cbcb1296259c2d8873f11360e5c1cf8bc9124224c44728bcf865a2e8a5e5cbcb0b622f325e5cbcb179b1c044a44bcb8e7e0e7c1cb870116c224bc5e48ba511c52f262bc8505177d2f1e2838509130d2f162c58baa9787181428982f696ef0b6c47d88f10e0223e42d885330a0a2dda5e0c0f902492efe29a8a58977b034c4684bbb8a1a1e3a409c7af0f7e03ba338c67100c6204a5dcc3ff0865284650888ea976f01140cf8110976b03e42934bb38bea142c37f4bb1834217525d7c36305e92eb60eb8a5c975713842e64ba983220fda5d3c8f9172a25825d2c32b174703e418c4ba186d62e7e0ef82f2973b089411181c103f92e6e4ac84e712712e661cf8926972f0acc4c54b95857a0f4a5c9c3ab060d2e4626584fc971f180c4b7865d0f412e361d783ad131509be1b082f2848f07841b282b7048e09ba5c5c4e708a12e26051809f0ba522de45b8017002600543f64b879092220445a88f1170b078c5be4b8385b61bfa137c65f04dd2e063df87ae96ff06843ca87cc8fc3068423887e10f992df616d86ff05ee2b8c2f885f301aa03341b589870f3e2dee2c58b79884a14625bac5f116e9050e28285790b9a173c4d887a50f9a06840a1856696ef21b441a88a10e121cfc1d783ad096f15e437f851b0ace15942f885f30b9a02c425b897096eb17cc4b84b738b9e27cc2c5898a96e30d8c43f4b6f87322db61b483d296d721644a98891118a258447185cf0b9a066c0ca8b6989ca137c4c54b678cb6246a5b2c04504492d8e15382ab03a92d8648f889b12d12d7e59e864896bb187c3094b5b873e0eac4894b138e7e226c5894b5596aa2d6632d895e96af226c48e8a9312352d565a8895e96a7205c5a8c5ef0c012d3e331865b12b1226e3868a108daf1b5c36e86488077029401d489785aa09ec449c2710c95223e3f6857d1041222e020803f0c35221e32488770d11220e0f189aa90ff0b6c555487b87320f4a43bc64904ea1942439c19f07b121be16c8b4e803f215c00f486b908621ca425c83f10dd209e42f886a9043213c410481f90b6207a40ec8631039205e4298816901f211c40747ff90761ffa3fec8330ff91fce41b87f28fdb212c3f64099905e026201dc02b0075013e015804e80a300ac0284049813a0122023c09d008d012e04e804a809300cc02440478066011a025c033009502664138098802f005c04c4015802a0262009c0130131007e447801e90e721ec00f486f90ee007a435c897003d2086443801e903f224c00f481d9136007a40bc88b003d203e43f801e8fff21cc00f47fd90d6007a3f9c86f003d1fb6441801e811f023c00f40418082007a01fc03f003d0246048801e807b00f400f40638fe6018a005c7f30015) (ReplayFast.packedGroup 6 0x173a3c8c39f12020eac47f879111a5308e483858d0a661c8c38f89df03920d841b883731202314c611873c903319243738a1313f2312a330c96f010e1e8440c86690cc21a6a611c68b114a21c441c8ac718aa308c4854c559446108c33681db14f21462629c6530a661634452887110720e5c1d783ad12de1e843348661092a126448589090baa14640c88c1707ee06fc16782c904aa219634f864a8beb17d4003886511e6314c47848659106001a400c3590aba1cfa238c6930e75002e238880100c621940054c538afa29a20bbc177016e04d20bec17d02e60442628c015103d2eae2c88baa96ff1e845bf896e989f0b3c3784c4d89b6174a5bfc5b5039226c42c88b7f0ba5000601280230002043a625c47b09f9312607c812697d70cac5f54c4788a622c2622c39f075a0ebc5c387a112de16d43e5896f136206842e945f5800e17d4621cc3912ad17d600385f518720b6c1b7872106ae1cf43298637048a1a2c325894e8c7718ec12642f981aa0be2620c54f176930fe16d8bdf05ea033409a45f58bea001a61ec6290e3130ee2a787188beb17d461c88f28beb0eb41d7855b1872221442688b905b60dbc5348721170e2b8c5ef82f50936076406685110f3e1e8c3c786ff0f861ecc2fa8135049a0d7261cc58d14d130de4718bed974a24ba1a5c10b039316d45f6410b8f560d2c4b74007800e0724488890f02161c044864c358bde2422619c9090d1a242a544c0d10225042e45288711072241c474853302161cf439f84c70b6e2a244808bf703b6078406582b3052e0f5c4e585c911fe30c40cf88d298631fc407c8903159a14b2609c42f0895032e29987ab12de2e8460b851b0a32109420e879f01961e2a5fbc8a510e220e45fe896f010e20645fb8c1311a6067c1ea836706ca300406485130c71304e3f88902951323a40858a8903b607846094c2b8846113a609c73f0b6e1cf4263868b114a21c441c8c1311a6106434a828d052e242c1118045184730b44814c138e7a229c41d8c23050a0a5c4e588ff065603e45808c1298471cfc2db873d098e14cc4528871107225bc5d087f1120630262118c170a312a261e688e90216156c1c1c73f0b6e1cf4263868b0a662294438883917fa25bc043838310322fdc48187f111a62a24170830503e61e32544cbfd0b6e131c2998c071846146c2c78c088fe3153429380e501f22a2447f43838a261eac4b780870fe218e43ee82e9015e02c4065830707060d62085c533121e22944388839072e0ebc1d583ad073e23fc4808ba511a630ac0858c2f83b6078420c4c2b914e20ec2da89b10e76173434586930d2e15dc48589090ce6192423d89c10e69106629987ab12de2e8420c8c170a35106606880c906971e7c20c878a82170e7c48083ab11fe0eb41d783970a66229443888390ab60d2c5d288d3021630a439d868b1856146c28e858f0846240c6048693121630b630f89f8981325bc0438c010c721f7440c82e9181130ae37c86051846143c5f64c29875a0eac1d78533114a21c441c85b51846146c28e85c50846043448180e5184f10f42964c238f5e1efc4b787c50df21bf4284860301de04340cd8c01026a09841ae410b8a66229443888390192144c31c896f0b6a27cc4d8873b02161a2c262822108a207cc481878d887a186a31cc5d10dfe1814173878c8ba317cc2f8878a86970e7c48083ab11fe0eb41d783970a66243c452887110720d841a5863911a6301c39d8c23184e146c37f85770b1e17bc39a89090ce6242c34980870ba21f7440c8c08984f1be4301860504da143c2e785cd029a26c46004c2381a2032428986ff0be617c43c589870fb21fc41c1cc230705301e29985b50f5625bc04387af0fe21f743df8c2307062e840a68151180e146a612c50901dd308e132826d183b087c30185f303f907260e48c1c9843131c408c797102216f260ec95711e630745b88928983b078c45c888505b621fc1b082f7019a034c46e8c1d0e7e1cf42638c2112322e040bf830698432c0419588bb109e03e418c831b076a304260fc9510d1a253a60ec3970756246431cc32b07e60ac410f81f301f20c720e4c0070c7223ec4b581c9139e239260bc5070a121e2a4e7c1e301a6273a5c2c64b0c2a08760e98254839323ec0e688fb03c62b8c2ad88fb0392259c1a0885d1192225410e854f0e322e142988623127d1e461a0854f182e1c6210ec55b11f607244b3836d06822174464889505b6141c284854f0e32087460b8921060a1cfc39e8b0703ea16d43c84c1781f214a4307831a843b0e5c1d58ba3124107260e481cd96e224c20e4c1e315c621744648533170e0f3444a810503c6303c1d683af17be2dcc2da896f17421eac3cf879917c20eac490832b072e0b6c1b081cd0dfe0fcc0e482b1043a146420f8048839b1be41e68b8717be041442e88c9112a0b6c6078397075e0eac1d6834d16e624842da832b01f22f8418e81f3039918e60038639182d306e1b18b4c982f23f460b870112d1306649983991245305e466889910c22df260ac0f9142d304e18d8c118a5a3036106844517512fde21189a9144618242f78ba10cce1a6a5f7c91f17d70e5c5d146398e022fac31c81e3181a2fda5b9c53317de06845b94c0f85b614cc17b80d3019a2e1c5ef89b9133a1cfc2db85b517fa2f843d5896f0f32))) (q (q (ReplayFast.packedGroup 6 0x113a591c1a10f4a1f3252cc5d30926173a4ddc04518b50fae107861a86a701142288bb908a5050e01c8033171621f2085c2db16c1001616d800512aa23cc4a9810b11361cfc1cb839f1252292448c8ba511b9042e47982db149223cc0038bd311e622e4426888505b6050c5ef8b870216078c17b80cd0a22145c37f86090be617c424d8984869f0b6c17a835906ae03340bd8352828714bc29b8975126d042e2ad88dd11e622e4426888505b6042c494876f12a2050c39e89e50d161a3434a894f102205ec0bf835f060e091448c864b07d61cb45918570828723741cb83ab174a2462085cbf9170e2f7c16d839f06c6297439e89e506ae0d640ec829302f6042a002c007000a0d3c39f83af075a0e7c4dd88a110da23c447c85050af214cc52c81429377273c39f89bb0af2163c2c58849110222d44a48533188926ee39f839f075a0ebc44d89bb12922244462891f11c6050c2988c15127926ee2998b8917e50d3e2d885b70b6a212444088b511e2252c4a48533139e2e1c5ef8bf1075a0e7c62e87a5124e2e843e6876f0342251c5b485d4800b001c2ad834f000a1cfc39d83af075a0e7c4dd88fb114220d443688ed0ede23dc349896f0f8a2e841b582db15c630fc12e835c9377273c4dd4b6186da2cca4ddc73f1136163c4dd891f16d6238a4ddc73f073e0eb41d78397113614cc5c389bb17122dcc5b08874800b15dc16d85b70b6a0014450883510da15c40968bfb11a2034c17a836b174231746304bfb90da20d445085b50b6e2fec630c73d186f0d7c1ac825f05262e844b74bfb87562fec4754005939e0012607c49b0f412fd65c38ba08b8325bc3e8824c87d703e4293854d00760faa002c5c10b86156c16d800517ea0274454889d07560c1c0728c3697eb16d42db8c0f12ce2164448891f075625f45fa836306d624bc5d0876f12de1a544b04c0f8b6a0b6c5c389bb1742303c5f6c3ab10ea3172002c5c10b8615dc5f68005013a227407c8c378a4e14b42a6842f08a222c25f6c2db11c603e42b88527025a2c8c2a6803b16d60fac4978bb186c60d621f5c0f9065604841f58ba296d70e5c1cf8bec800b162c2c785c10b6a16dc2ad82db170e26ec5d0879f0f862dac5f88039000a21a409a80f906b2149c1b1854d18c12dae1cb839f18ba2d8643c8ba510d10d3e003834f1762226c5b088eb115214cc5b58bf297630b6c2db85b51762228441a886d11f223ac29983ab12fa2fe45c089cb1672034c5df896f05ee070460b4bb1939e2ec2602c24d06bd2ec65d880a3013e231429985d4976316d42db855b1762259c42c8891123e0eac4be8bf506c60db41b5892f0ede258434a87ab16d21f240d08c050ba92ec616d853317be2ec4607cbf1006a00dc186887497e32dc46074bb1937616d42db83ab075a0e7c5ad892110ea1dbc3d58c45123a1f242728bb0869f0b6c003834f17e21cfc1d783ad073e2dac47d88a1106a21b447c88ed0a66034c3b788f717be0bd42e6836b16d12dae39f839f075a0ebc61b8967125e1dbc5c38535020a2daa61bc53518be072461b4bf18ab60b6c2db85b5139e23ec450883510da23e429980d30a422f7c17a82f706c60dac476876f11ee31a45f8873c98d316d42db83ad0e7231743d58b690f421f9c24c82bf0d99294616d836d14a1319e631835698cb0b6c523434b85b62fe45c382f703b20d2a61bc0d30a6a0b6c5c389bb05ee076420c80350066043a1a7c007069e23ec47c88d1186e2fec39f4c378a662344436883511420b6c2db85b501f2149c296854d085e23bc5fd873d186e23dc3b788ed06c62fe452e8bdf06ae070c12e8293021530de29984e70d2a1eac3cc804708a12fee1cb839f174a23b21a7c007069e1cfc1cf839717f62e2439f839f072e2fcc61b4c63848a192a5f9c73f073e0eb41d78b8717be26ec5b985cf0b9a225443c81a10ede1f2c44684e50f4117d63948570869f001c2fa834f0e7a317c5f9434f8bea0d3c62fc0a3013e17525f9cbdf0b6a16dc2ad82db18be238c4348bf9181e0d8c5f94c5f8b6a16dc16d8c5f06c60f4c1ea8359056617242ad8bf9026a1f1c3d280390066114460a887c98bf16d42db855b01f2149c296854d085e31844b38891125e24f43b789610d2a139c3d58c5e98c3303c019889510f221f43b78b8b1119303e0f18c0e869f2f7c1a74bfb8a6630da1a7cb87069e17d629785330a4e03e4471434f869e00a40128520869f0e7c1d685b50b6e17d45fd832b10d20d3c3d58b6918bf1f245d84bfb8e720e7c2da85b717f624ba2fac3970bea2e8c43445f5873e0eb41cb85b50b6e1eac3e481a10baa2da45d1834f91ca235c3b788e0800f001c2fa834f122109861b8872104c20d5a62ec3af075a25ba62dc9b1098a11425c9c2e1172531661da8c528f231cfc1d683af0e461c7c2e681c906e212544c5434f8f22241428289070b62163439f8723069e159a62bc6e70c92308e24f84fc90330da45a64791920e23a4611890d0f22206439f4c53914e004c00b80150ffd206648388e9184624342c6872306e60dc438f87910e7a241c2da85b70ca622944388839103225bc33687a090331a2c34c86951212242c30e88189897152c4ba4791873e24041d588ff065a0eb41d783970b1a229443888390e461c7c1b0837106e60fd40c887910a6a19b43d0896f0b6a) (ReplayFast.packedGroup 6 0x249446b86950a9214dc5ef880d02fe0c1c5da8912901b1e944b7880d0b7a14143d08c81883e31e62c0851898b30e7c5ad8c7f11ad30de6028c37057324bc1cf82b8986f0b6c2df8b871372294461b89e50e7a316c34a88ad10f224942a18c78986f0e7c4568879124a01142a18c59186d301616d888d10aa2304496839f06c62e1c52e82f506b20d5c4f2873d03b205ec05881450526021c3d2896f0f161f943e3824d176604d25b9c5bf180a31844978b7311ae2c4c63fc54917692dce55088ad10f2249439f889b0e760ebc1d686930f4a1f043e68b72980b2a844964aa980760b6c1e68771112a23244b38963127e2e1c6188c7b11ca06d42a48aa912420eac18389cb12fa07d44f2817f052e1a340438b810fca02dc6024c7d890211ec27f4c7b970e217446488950b7e01142a18a5118b230dc39e869518f3034c51681750f4a31b63e681a498b326c42618450986f1ce45c684e30d9212645ea4c31927e258c4b388c9112a0f3401d85bf0e7e226c39d83af075a248434987a50f821f345b988e5154706d4195854915452dce2a18a51034a2dca617c32d000d2e9e0e3824c865b15144ba42b9925e0d8c5d34007800e2df448382b908320cb43ba8901185316344ef4bcf95422402196c2b916fa244445288711072241c485832d0b6e16d45e78c1d16150d4e29f8352983b1a5439e4bcf8b6a16dc452887110720eb4585c7ab0f06164c3cf85910cd21c7a2c9c59315630dcc391432d96fa244439f8b7d12221cec5be8911075623fc1cb88e9120e0ae420c80070e361e04485832d179e234c29f87830d26139c452887110722f5456384210b262e323f8cb1117561e7a3c1c3710cd719ac390432d92061cfc1cb83ab11fe0cb439d88a710761a2c31186150c2608341078437087631b401f441985721c6c5be8911114a21c441c890711d2001c486877f0ef61b043c18ab10b6e16d420c89030a7a26743f888ff05c20c1c4e58b3901ca07d44b7852d085e2ddc02280e7089e105c3c547f18b6a16dc18083cd114a21c43f88b0b11a51fc602287f117ef0a3414b82228fe31eac3d787e70fb6307220cc90d114a21c441c890711d226745fb88ff05c2272c59c87f104c207d420c88d295631cfc3c1c6c1079a2294438890711d20ebc1d583ad11fe2ac42da87ab0f5e1f9c3ed878311a62fdc4818045183b2e741618267180f0dc43904bf7914e187c21e8a35151e14b407f87fe956324344838ab11072229429e8871162216343c84ab18e76240c396c61f0d1627e215ccb7d121e1c0415c4383833e0f5a15ccb7d121e244445288711072241c4748007121a14cc1c182b912020e7c55089e5133a16dc39688d316ee2ac447f4beb842e113a5bbc53316ed2ac607c852d085e108c5fb8c31089e172410d83d68e5b0e7c0cf8b4d07ae0d9c1b282b312de2e843d084e10ba90ae6486890711d222944388839079a1dbc48582b90b6216dc2da89051562234c3c1872d13392c2e07c8b0b178b1114296472d8ede242c34689090d16234c29988a510e220e43968481161623fc5bbc2e1060e2e0428480af016e30dc28d4b0b86562e8c1db8c589563241c273890d088e14cc08280450ab2114442fc42f0a490ae62738533178a2ac439f873b0b1e217c3498b8d05722d9413586d087072df448189110706234c3f8839f1202234c3c1c3ab17d50e0e5be890d120e24444528871107223a400383830f062404360839f1616067c5a6873f13ca26741eb836706ca16dc159841912de1e5c00482e70f8a206c09a835f04961a6a1c1c90f11d20f343b7890b183a0e0c4be8b770e7a301c15c86670d95301e2da88a510e231741d685b10b6e20e420c87a103b603446038c28870716c42da85b7114a21c441c87390d2a30bc1c14c7783b6106260ec8e90a662294438883911361cfc39d83af075a1a4c4b787af0fb6307420c8ba103b617cc2e686c30c05307615c866703c230725f5cbeb11fd217e39f873b0ba60ebc1d68693029e217a5a6c39f16992df60028c43000a25ac3808b7c98eb19943338c738f3a1e8a5bec00511fa233444c886112ae2df44b444e589ca12643644c718a9a25d25fdc5050a312c3e0ce81530b9d1dae1b781cd85b6294a002c007000a07343b58bfb12a91dae3b5876712520d8c58741cd98720732637c2b90cd61b2a61fc0a10d9d2c8e0518b6890bf2e2459185d2839b00140e6834b8e0223ea0e6c005000e1c040e6877512c60f3442e88c9112a217c2db85b506962394620854f124214944be8695170e2f7c4b78b6917422c8c21e85d50a6224fa1a5c5b50b6e1dd44b188c9112a14d41a5873d0d161a543cb87fb17ea24fc273835297eb188c4fc434b8b6a16dc3ba896310ba232444a83ad0e723174625834b127d217e3ba896310ba232444a873f11361cec1cb8921187e1a2c42f8bf5127d217e465885f0c46184c30a843708760834107882718db2ea407d831898d7305c37f4c6989ce1b3a396c6490e5a15b21a5c4e70a6a034c36782b9174217540cd834a97eb1cec3498c5d17ea2ac2630c39f18b70d8c5ca4c45899e121a61fc32d0ed624825f9cc3912a500160028bf317f7220c4794bf3987200125f8c4e50b992f4e3d9824c96d715fc5b54bb98bde256a32cc4e30cb21b225b9c045145a044406380ee96d704bc2b34b61808a)) (q (ReplayFast.packedGroup 6 0x286a037c83f00de218c386802d00560044007800d05c20eac3308801103e2e9c4198b77109e06d415c8837067a2b3c09042b9801a003c0088827174e20cc431881f0e0a1ffc5bb884f036a1dc41d582e10e1a20b441280210426078c15c8d1b05ee0c1c182851301ca07d437f8d0d0be2211c60284231446126c3044d1b8022003c006852f0a6e346a15cc011001e00343ff82b910c5346e40784fb0bd534662a4812296ef0eac386882d104a0084689873d13ca2dda5d3c011001e00344138863001e00340088705174e1ffa635c62104792e9e06983ab05c21c34416882500420bdc44d873d13ca0c1c18281c102fe2ce4073896f0ba231aa400c00d001e00443308701104d1986037883f0cc2200441d8ba7199f1c0c42d4ba7907e01bc43183ab05c21c344168825004209844ce889b13ca0c1c1828b3902fe021c3d587e5174e0dcc3cf866d193f165438f4ba786ae29f45d3480190c60044007800d193e207c1b783ab05c21c34416882514d2267444d89e51002042c1a74c9f8a8e1ddc431870d193e0044007800d067e220c3f94c9f8e3218741758ccf10c5223e016802b193d1986427806f10c620fc1d582e10e1a20b441280210b1a1c7c2c98261160e1cf44f2846f96721982200c40108dd01be037800f001a004444787ff0e921d943ac884f1872209a447c02d005e1d443a483e107ca0bfa037c011001e003468b83bd012a32bc3a687590ec6209c00f86b1002201bc4298487111e2b4a68bc6bd1a2b1aec04c488f8022003c00685770ada223a689c3af16693446008800f001a15dc2ce87ed0a0a146a501c6931405343e21e85589a1b00b401581b50aa6048a685c3d7029a0f4a684c7570e91341e0ce836707a934161b283d29a071b3c1e785d49a030ad459c86ca99ff08141da831c99fb07941ba82f299f70ec459c899c82130644072802d005614bc0848123106533e61d1830499ef33cc38f4cf5896e078c28b82f699e71bfc2fc851899e3187c4074cef83c62a32676c1e30c0533ae016802b035633a60c6812099cf06441ea4ce5978e1f3c0f34ce38c2a0a741694ce18c26185c355821099bf078c416882500422dcc66989a899bb17c42f9898699b701b4015802f047e090c14e82d699b31424283898299af00b40158c4899ab152c21e846099a717c4668c5f31309333e312834a90f70af443d4ccd8ce61922665c425083a2612664c18b0785331e0f28a8c998b18a4232438f871a0e3c03b4cc389f6118a660c4fb0bd932fe15e86ce997b0df40cc83d898b31c8438f837d06f6124c62c4cbb8c0632e637d82f2904322ec00a80131041260e0ee8982996f17cc16e86fe996b055413287a099670dbc17a4cb18d761d42657c7650e9932b60c48102995706044b74ca9860e0a541844ca784120cc411f4ca5818e0b7c17a4ca3882e2612650c015002e00f264fc1b50255311e34f86149373187c37346398146027462343ad8b721cea0fec34b10fe0e7c1d683ab0d820dac16d81e313720bdc64580cd0a2618e40fe86fe993b150c5ea4c9b859e1bb20fec5f30fb21fa40fe82c3043d32563de87cb01de0694086434b869630c464a4c9986ae325e0e1825d049932561b78c8311ed324e069810c992300ec5514c8f81a6043a641c6630e4131f624986c898f7198c3684c6184f20b52618c883069530be52988e2984b0d5c31b873c955306d45544bc18b0e16245c64aa986562f021a5c2b915520d2a5e1c2b507a52aa615c800715520b6c380854703c614945e18bed956623925e1c777036a0d042f385eb0e3212a422b84cb09fd109e22a8409084d2aa63808c6094772f0c37f4a1183c62b823e4c70112c50ae615c88a110da23dc3e488ed073e1cfc643873d13ca1a342e0c36305b629741ab835903ba07940bd85c08f930ae447b88f910da20dc41a88a3114223ec16d80070ee230bc47787c90a6e321c2118a7311ea31f447885b90b7614144b786ff0a3a03342e847c991f223dc477803b079a21b445085bf14220c0455188d10a86294439f873b190e0ebc34987ab0f5e1f243df81a50846034c0868c250a39160640184e88573001c61782b9185e00ec55482db000e0f342c08a3b12ce24fc6188c7b11ca06d42a48aa30bce17ac49084a907560c1c27f80e5099614aa51dc00714762fb449e81e31906256c2f789a89907231c42d8c7d129216ec2dc88c511222164641896f18ba3072641cb8717be2dcc3d04c7d8b3a31f42b685e908f606cc4e089810e6931f663e856c97db32145f68c82991b194c25b4c8b806600dc0f1822097db14dc0f1887f08462fb45114c8385b626e443e81e316e60bdc2898c830dfd30fe0518c3e9913029c05587330bd1321e1d68c1c990b078c6054bed86c212dc2bb86530e6928ee003873f0e761a4c01d8b8705b626e45ef81e3139e2dcc60587a1171a2fb455188688b030b6c4b089631276078c17b85810a92034c470458183c6230442a888d1476251c29b8a2313521604641c5f10be63012630c96318c224c251dca3b0b3a320c2b881ad027a03042934c838b3a179a62cc4e9186f018c403456b8ad61594099812f0b02261217cc2db06da0be2602c2db170e2f7c17b898993121e7a5b9c4250cca12da554c007185e2aa415ccb73180a30dc15c82db0b7e2e1c4dc8c5918b6279439e88ad10f2) (q (ReplayFast.packedGroup 6 0x20da6a7c4f50dcd35360cf810c9a8726c42764b9f80da01ac016802f173e350a07ac0f50131347e3b085aa8e4b19b42ca8724973f210c68f8857173e188441b4cf1905a2094010851d0a421bf45e3849b17b61e7a5cfc011001e0034678898983c620b44128021084626a451184b70df21bec2f985f1093614745ed8b9f1311347e008800f001a210c68f8b710fe5347e360806f00da00ac0178d1e9a970e5c60d4d498eaa1d326a0c00f001a00443ff8d4116f9351e41b8ca780de00ac0178625194d350e41d83938e0a0e4c17f4d4180de34f607c89d29a6f34dc036806b0e360e5269bc3610022003c0068705104e34c62c687229a3f082458c87e90471223e2a9888e999f05cc0ba873e98d704043a88a9f8c2214b241fc61b0fd70c5429647e9853e0b5a144c209047d042614a828907a501be008800f001a347c0378843153e0f54084880f199e01bc4218011001e00342a685450ffa067c42745cb85ca142437f410980de210c68f8a9f07a634dc0848d4105121fa42e584210c12070410a81f905821f6c3f547e9953e35040f9806f1086347c1e982b11a6e215c015802f056e31ac41b45cb80de210c68f8a9f07a604246a0828907aa34dc41680211a7a053c3d087e9058208545f441098022003c0068d31103e01bc4218d1f107e1c2c667852f153e0f541e98109105a209401082671a86053c24d87a30f3e1f4c2e5830b060a05c437d82e505c61e3c20b860503ce086c1598453089e12e43d545cb905a350c24d802100de210c68f8ccf0a5e2a7c1e9826707aa053c3d088050fd234dc14482c10432108c229844f0b96351625c84ec9a8701bc4218d1f0022003c0068a9f07a6099c084883b1a7a19b469a4d41907e0044007800d1a62207c3858d1f139534f6008800f001a34c440f806f1086347c41f870b199e14bc54f83d5105a209401084230a4214640a586fd0a12141c28987a3060a07043c74a9f907e0044007800d1a62207c3858ccf0a5e347c084883b00de210c416882500421c14413837d06f6350438e866d0f3e2a7c21185210a321bf42898bc703820c1254fc82d00de210c006800f0022042441d8705104e0df4010837b1a8219b43d088050e3a34c440f8ccf0a5e34dc4078d3d109e2a7c2a68832953f067c54f85d5097613aa6a0c00d001e0044084883b0e0a209c38f806f108600340078011021220ec382882706f60df441f8d31103e1c2c667852f1a3e20b441280210b1a165442787a31a7a211c69c8a4f0df617cc2f88307015e1e3a69ec545199d34de008800f001a333c69b884f1a7a15144074d3d801a003c0088d3d104e198c698881f00de210c41f8ccf0a5e347c385882d104a008469f8a4f0df617cc2f88721158e0c1c1be837b0b2a02bc4c24d3f8cc634e269ec1091a771c1441d4d398846293c37c851c9a6f0044007800d021220ec6938d358e0a209a699c0e503e60c2a693c58d158d333e084883b107e349c3858cce9a4f20fc170806f108620fc1cc8d269a630424381883a9a5f160c3914d27907e28141834d218a0a160c28d4c69857a31a25cfc375173d29b653681f899d70dd4179811584c60f4a084cd27106601bc421883f0022003c00681150a9e207c385839906c61e1c0c88108822b349c4198115181303dc2934acf8aee29520ddc6210c2904560378843107e302443183a3022a213c3868d2705b220b44128021037633ac583873f0e7a27942e28b3907aa25bc1ba8ba0837701bc421883f1812218c1d181150e1a01ac0dd8d2710660b64016802b159e048a675c70d05b220b4412852f17f22c1c39e89e517013026675883f181201bc08a806b037634bc68f8d2100de210c1bb83751a4e20cc08a884f107e0b64175882d005a00ac010870f0a660c1c0728123024215341a28847042614b421784230896113c2708c7398e6011a697c83f19d63024037811500d606ec68f8109822a213c693883f05b201bc421882d00420c1c17982f507aa0f4c0848263015e065c5d087bd01d93026385885b1a2e2aea084c115109e01bc421883f07aa065c693883305b22094016802b0022003c010800d01ca0424091854f0a9a207c423870b17f203b43de82f3060a07046044ceb8022003c006882700de210c08a884f19cf163452a4115822a218c693883319d6347c41f8ce70e16216c3ae8d170e9133ae2a4802d005606ac07b812299cf33ac41f411580de210c006800f0022045441383791a4e20cc2a4883f05b200b4015870d07460c1c0728ce7024504560378843107e045443183a30e1a33ae16c8acf19d53486380885a9a2b0a8c3254ceb9a4e20cc2a48526905f1f6c0fc41159a4e20cc2a487570e921d341568ceb105e045407b8d210bd520be2a4882f005a00ac091852b03562662675c2ad1a4e20cc6758d149a5b0de41e94bdb86ee2f6a3c3c3990f0d34ae346873c9a531cfc4f288109a4f01bc421883f05b234961b18a529a4707044c24d21899a026268fc06f10860e6441f4d1d821a06442f34d1b85b2294a57ec53915f930f63ba8c3c9a1b1a344d14b538422186a429c011001e0034429865b16a5301634b87aa8cd71c341d9830702fe1cfa1bfc37f0cd52e9e38683b301d20c1a5bbc4210926112a50dc031005613ec2a2846490030034008800f0fda14142bb8aa68cc310ec22f42b98ede) (ReplayFast.packedGroup 6 0x77416e82f68023034c523400f8c561c62006c06f0022003c006802100da20ec0158327064a207c29d87fc805701b441d80210a5e01bc016802b0022003c0068703103e14ec624883280db0084297806f0022003c006806d103e14dc29d880f106603e44f4406d9a8e0044007800d0e02220c413402f83e60812010c00d0022003c037802f004220cc19287ff065e1fcc0f1832b14ba210a018c6b10e95008601080311a750086018883b004200bc03783210132210a010c00d001e00444138247005e01bc018883b06461fcc1908843105a008453e88170bf212e465e88730e42198c33685ff00da1e8442388050e4b01145ea8d45089d01b6037802f006220ec191832100da194c33188570d3e187c67187ec89730044007800d104e00bc037803110760c8442183230fe629f440b82b1057a215c34f87210ca612e43f6880e89730044007800d104e00bc037803110760c8442183230fe60af42fc821b0bfe2f5422784b90cda091c41680210e4616342cb8c3709d917e6008800f001a209c017806f006220ec19187f314fa205c39086530cc6215c34f8725056217e430287ed0846211a3f6c02f00de00c441d83211086187c37584d709f6213c0cf858d0ba917e6008800f001a00bc037803110760c8c3f98a7d102e1c8433188570d3e1c9415886530bf21c8c2c6884f0fda0884022880f0c3e13ec37547ed83e6086430d8615085e187c22788468e4b0044007800d16ca087c40781f3143d091e008800f001a00bc037803110760c844218247104e19bc1bd8720848f0044007800d00de00bc018883b06461fcc1908843056e0264123887307a6205c4278397073e218c35887570e95198636a85e8851318844ff4031805e01bc008800f001a034c018886b065231943f9403181a60a2406986610e4a00c428e472583c61bf417b40318cc20f3401782eb020a084c1a48011001e0034211880f0c4600c40158cd48cc320dc069882d006200ac008800f0042003433082f717b60774392842508461e84407879b0c4e012c21e811308c2067c2a2884e8e4b14746788b2e8cc3034c41680210dfa14742128423083a19843cc879f00960664089428986ea079417d4205856e078410f40f588462d8204cc36310760044007800d06d234d2035c101063d00be035802f0c4e03d2017c011001e00343f98205003e0264331802d005e2b1c390836105fe1ffc67686fb19e90816008800f001a1fcc035861f013201ac016802f110620ec17f8d371436213a04cc011001e003441387050ffe0264380881f040a1ff416d80f514921fca07ac06f005600bc144409980d60264311885a813303d439288630e0a01ac38480990c4e001a04cc0f50ee20814007800d00221c143ff806f01320edc0d6831707ea0fe41b0822b10fe1fca04cc06b0a8a03d43b88011001a003c3fe87050ffe01ac0378099063203940698d111a3902663b8800f001a004438287ff00de0ed404c84f10bc61674400420580d603d4392888f04091c9656b806e840b1c1443187091a8101ae42384230022003c0068205103e03d41e6806f105a00b4010802f00d6335c3fe87ed10c61c24412885310761c1417f882706c21c8439287230cc619bc2cb8063100e350c609852490a7281464a4825884620b44128011001e00840068853104e1c143ff80d31a72148428e849b0b1e1be466c89a88fdb0044006800f0ffa01bc1dc831902021fb44278853104e1d6468b874a90a700b4008800f001a00bc2c68d3715fa0bfc06987fe8fdb01bc1dc8cae80d7211c008800f001a081440f80f500de1fb418c831701ca040407c87fd0ab216fc0358caf10c501ae21180f5079a01ac0168011001e00340178c9510761c1417f882706c204f44298cdb0e42026432982ab1a293256384842300de0c04416802101a634e4290851d021a126c37c8509199e053c4d48c9503ca1e823f6c84708460044007800d103e03d4037806b072e0ed41db83b9027a026443187090e7e336c41387050ffe337c3f685710b3a35042ac4cdf8a0a16c428e884f01a615244194cdb8022003c006885313ba1fb4653c5051907160c28c4205840a211c007800d00221c0c3ff8ca70fe6108c008800f001a187452384b7003e0354066866719bd291e0f18a470df626a2102c06f005600bc6a88847005a0044007800d005e0814641883b0e0a0bfc41383610e4229f4329881700de01b4007869f0c2a192c10782549907211c102842303c60044007800d096e181432985ef102e1a7c5e58615085e07cc225821f173f135c15886ea840b0044007800d040a007a4c4c4170be21812330c82500420b7c16e8986840b00b4008800f001a00bc2118205096e20ec38282ff104e0e4e1b08720840b108c008800f001a198c33388270e0a1ffc0f189a90df2147406680d519bd03d60168011001e003401780f5003e0814423898910760bfc38283611906209a102c8430022003c0068b9f01ea007c66d87f3087a00c4015845f09ae32fc345861281eb210c007800d00220e4c3ff836305b601bc4c4880f0cc2354c18c831716e20bd441b80d3040a03d44194d539086003c006801107261ffc1b18b9f005600bc1cb887f106e090c15883d2872701b4035802d005e0e4a330cb9f006200ac279866093132e7c421806f005600bc4c48d518512))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5414682971186292431088a3040a2ff41e98d0b03ae078c0ed8361114e0c9417f80c50e0a33645ff4813918e2ad4459852f0b5222ec384840313c21a2c18083cd0e6e067c5bb88c3149218844518045022604440578c77189a204c1d289ee989b16d46264c778b52344c45d481390ce026c4094b778b5222ec0cf840313c21a2c433809b10561a4c34a84e71a2e174c2ea861b0b6e1ce4217896f07ae0f545bb8cb4956b16a445d89e10d16219c04d882b087a27e4616854d0c36189c461889f03e6228c3498695057a0e0c102821f074e31da524c7cf08b127861e687370116022457286f70e12231c1e485a91176100c1808a9b156a22cc29f8a33114601140cf89e101ca04424f0c08b011202344f08a4918a5350633188c30c3a2bd25cbc57d14c91d9e0e781ee8b23199c3cf44038b22100c455870d0e6e16a43a1c7050e0210622c8c5a9079a1cdc05580a9119616443a186630cb6230c3b388be8e87164420188a311561c341d183cd172e22fc6a088c30e7a1cdc2d480ab01521a2c3a14d418d1a2a625cbc089011602342d488bb1156280c45b85910806228c5cb88c30e662a64345864b16d32da42b84b978b5216441e68737015602a43b3c69f0e871bac376861d0efd164646588ab0806228c38683a30b5222ec433809b1056194c38f8721160e11344f281550b2217141bd8b9707ad100e05580a90806230c6a0868b0e86231c31586ef0dd61d9c32988cb12ee2ab269bc0a9014a090c0e782408e87100c4618d410d161c3c3a14b698112019469b808b00ce0952501c5b108991f3e2d480ab01521bbc37586730efd1d0e1e687370b5202ac05486210dde1bac393877e8807084c455870d074616a445d8867013620ac5b488c71406100c2a0819f0e860f541eb8265056a1eac3d7896f0f9e1f6c6a086c510de0c1c67c80e703f217446a3c1c10c053506455870d15c9100e1d188c70e1a084c20188b3133a34fe3458d3b8c4e27e23a1c70d074616dc0cb8742880716a445d85331406139c21184530896011c3cc879b0fea10cc21185a9117614cc04d882b0be2100c4c48a4f0a3209ac5d04b6996d2227c1a1854f0e0632225b4c8ab074616a445d8867013620ac29a819f089a16d42db83d507ae099415a896f174217545b48377155934e60a783d48b0f16242c387a097831eac3c18bc1194134de00c813c9a2f07cc10488a3194f011454e4c9586fa165c391441f8b2a107c28c4c89814e0294032812b025202f407045a9991216a2429c2b510a532262a480ab014e1ccc2f24ab9815602a43538ab88b5302ac05387330b52231c2a385e48fab2ad445945a9913e14ec64487330b52232c05580a70116022404685e50a8a22cc2118d17119e1c2469a86630cda19bc4618779115e325453a89a90faa329c45b47d58b52232c0538733015617942a288b3084619b43378a750cc6219c04d882b0ae204b43ea8afd0a3a165c38e86fd0a0e14243d1878f03860d723eac5a9119616fc04d882b01a2018c3d388070faa350c5ea81e7038a1bfc28889de94eb1be42f885f314ea147269ac423149e263c390871f0c1217c42f9859504d229d268bc53b0b52232c3b08765118622bc3318d3f149e1c8438f85f10be60dec2ca8a74992b14ec433809b10560de45048a5512ee107c2cb8c949a230da439045c18976131c36445a99a2e1db44618769118e1dc44578757119e1c2405385a9015634442f2852f0a92227c2a288b30b7e219c04d882b0e4e17041b0839f190e27941ea83d302ea066415d880c9a3b120c2b64d178b5202ac05385e8845b186c309822d0c6117062d488cf0e121cd43b687711a22230c4578ae5014e16a405585e508b218cc3b888af10ce026c0458089011a131c39c86950e0a17046294d158e122b92688c771115e233c1cf8d108b5316742d44d11919e33d6384873e99e3078c6294a0994a6034c5044ced84ce0f4a671c65b0c05337e331860099b7160c38f4cd98b1a232a569c58d15a52b2605580a90ca6196c5644cd7814e0294192812899ab181437d82f6997b0b44374463d8caa18f265cc797103532ae1458c1c99431c7c391866906e61e7a64ac4150a2e0bec17a826b038a0b7c4c24c65855a0f2c04a86be989304ec2b84bbb8a162eea61bc1570279304e35484d498230b9c37f4c0d8c422ea61038614950319b45404b5f8eb227f45868a37167b0ef43a64b0d8eb229ae35e83bb0e9528de45580150026005c4254a1b8ede0b4437849eb8e7a2794667828d12dd27064988a6b1241263e29b8d38930713ec3bc85ec930300a40138608911f187c34f8bcb0c2a10dc1068040911717ec65c4873875625f4182868b141d218e16c830490b706742c785ce87b70d841cb80a9014a0f6c1dc88ab05b62b8c385830503ae078c0f982391145215e60d8ab690a70aec4c5484f88b20e3e35889f8801b00341c74847801a3282421c00d181920ee0068ba8906f00346084833801a2d7a047c00d011d00f6006803c81230034048403f801a00fa020c00d008120b60068b0c904f003459e4825801a28da40fc00d13d5200600689c08ffb00344c74077801a01da3f6c00d1301012e3cd804a8bf3003444544b98d16186a193c4bb1955091e358861a81330d7c037c1c703f101b6212841d130500b60c885e8805707840ed89848043) (ReplayFast.packedGroup 6 0x66e04c88cf0cc62b2446140318336229c23785a9117600c445981fb0c3e349c46141fb806222cc04c88cf015602944fc86a70d62230c45f8459080629ca0cdc099119e066c3588031116627e431389cf1145066e01888b30132233c05580a5117e17bc0cd88a30c4e1a1c46186550c021164201419b806222cc0f185ef0132233c05580a91422180c46186530d4e187c375406985b20c22018c19b0132233c033806903f6230c01888c7083222bc65388a30c4a0f6c465868909b622fc42bc5ef09cb108c66f44db8116019c3588b84883300c446384db0832228a26dc0a9014a019c312833f1a6e090c38181f08833273c5564417843a192a1edcaaf006316a445d81fb1186139c0cd8099119e105c20c88af0eb200c4364868b0e960e5c1dc84e48063023404580890132233c39987590e0a314c32986550e6a22fc1ed80308833026446784170b5222ec0fd88c309b6195445f86b108311396455870b1395136e2d488bb03f6230c2738099119e105c364868b08331d441cb8856882f232c0fd88c30cc634d20fdc099119e07ec46384170eaa232c20c88a30c422bd469a4419882e02644678763115e16a445d819f0eaa232c29f819b008a081408985a9117614fc433809b105603442c68c550e3d105e04c88cf0d4e16a445d853f033602ac05486ef0dda188432988a3008a08840f08a4f08462f5c53a41fb8eb62ae20cdc1fb115616a445d8419116614fc0f984e50c36185421789f30c42228c0fa81f7008a114422784db09c2105c50f819b0221287e433809b105603a40738970833716a445d853f008a219c04d882b032a066c4b787a10f16078407382e516ca043c132825b01620d724f9c419116616a445d853f1186139c0f984e5159a186a40cc5f31a8d1ef665c869c89cb02644678419116616a445d868b0d4e1ac446188bf0987139c224c6550d9107ee2d488bb083222cc04c88cf03f6231c5658a33115e228c224868b0d4e31a44614449883222cc0fd88c71466228c02285a9117614fc0f9861b0c2a10bc30e8b8b118507ee0fd808d0116022422488af03e6026446783b9062e0c844e78c528893106445981fb008a084c38785a9117614fc0f98105079a067c08880e5063e0c6c1cb834907aa0da423741fb914607cc04c88cf03f622bc1dc8a3c83f70234045808911461ef4629841911660c042d488bb0a7e07cc433809b1056067c40c831f01ca043408880cf018e27cc14a81fb0fb21f743d887db0ba21f9c2248181010e0d8c52e84c7098612ec1ec8a6308960b0427287a0889316a445d809b1056174c52c84490f46079430249f38b52306c45d48198b52352c45d47bd8132233c2d488bb03e60c8c18b8397077222bc40c846f8e0a232a20cc1f3087a026446781a1118602ac052861b0d6222fc22c8abf14e5100e208846483431a9c50f40998faa231c046808b011211bc62987090b521cdc5be8403115e16a445d87d5118e1c2420c81a1113e0234045808908de314c5288d1305b6084c433809b0f7a22ac1d5889b12fa0c1c4e585b1167225bc3d787c50fb605dc04c47bd880622bc2d488bb0faa231c38484191a260234045808908de314c16d81a1113e219c05480a50136019c415832914862a0c313862103ae07c445988c305ee26240df8c87018e25c220cc5a9117602a405285b511361cec45586931486188446141a1880622bc046808b011211bc6298a9b05b604143ea88c70e1216a445d8867013620ac20c88ab160e2ad419e88a303c60bdc06a80cd0a261bfc2e887bd0f9603b40d08ca913e625ba55ac7d5118e0234045808908de314c20188af05b61c2405480a7014a2ad40eb81e3114608e40f9830506120e5c07283f1164a048220cc46f0faa231c38485a9080622bc39b80a7014a019c032832b01f204840708019083207c45414ab585b202a405380a515820bdc1b080c507e22af40904a9b8faa2ad446348138d1625f2237c5a900d2019438285ad119622ec2c687d5118e14cc3848403115e02a4053846f11560c84409868b0e7a0e5c54d48138faa231c2d488bb0e12219c04d882b0e3e29942c98653117e1e44409864a88df16a445d87d5118e1c24689897d113616d42374a9b87e227861b0872288df0eac17085a9117616343ea88c70e12219c04d882b0e3e164c130846e8fab16a445d87011196350452f47cf965e1462201c4030f9e28cc451840306021f3c54d89e10faa1a2c2d488bb17ea22cc022842317aa113c273842f1186292630e86128fab0c042d488bb153614fc3ea48138b5222ec0458089011a16c45b488b68f9f231c4f0868b080616a445d83cd0e6e022c044808d10262ad452483a50d2a1a6414688c3117e0f5c3e7819f0c42227c45180f917fa335c6784ab58b5214cc45d4a49918e204c2d488bb0e12100c433809b073e1cfc4f285b7010e1fbc5da85270a4a227c072843d033e044445983d707aa01145bb89ef84ca0b02409c8c7080614bc55a88b31026227c07c89ef073e108c2d488bb0e12219c04d882b1492263c290851d0b1e1be439f89e5135216dc1358c009493108c2d488bb0e12100c43380a7014a026c0458089105602340628121064a0cbc62988a303c6033430289890be61cfc4f2878f0b6e1eba4f7c813113e14bc2d488bb0806278434583cd0e6e219c04d882b074a)) (q (ReplayFast.packedGroup 6 0x231a45fca1f0ca6184c5098c2d0886240c21188bf16a2242250fc0310dd21b9c16784f9105a200439a48bf806219cc32486e7093e1214400859d0e6920a638188bf1216187450f89090d3e18545e588290e22284c221852714c2194c32582a303a6314c54ac0fd011d298638188bf121620a43b989070e02297c48748298e0622fc485861d143e242434f8615152a1bbc14e88291426314a414c0310e0622fc4858a1f12121a7c30e8a950dce209c3298a6110522444380890f1536241409b8571155f15dc38f4a9b8b62241c2a381a70bd52a5638188bf1216187450f89090d3e185454a867715362ab610e899e953700c43818a1f121222fc4858675104e18745e584cb081a121454d8571026e04e46298a3f0ffd2a6e0188703117e242c50f8909104e18745e584cb0d3e167c6168ac4952b1c0c45f890b0c3a287c4848a838d3e29d630a864b0dd209c410e4a618e0622fc485861d143e242434f8a13185a29842a3871118ae1c0c380890f14c2151c4838a6f8b1a298e329871e94c3298c38188bf1216287c48488291222149c0808a6094c71c0c45f890b0c3a284c50f89090d3e1854414891118a6083c530c89b11fd29662648c22918f14642828904917f22fc4638a58917f1b045fa88bf14b31c0c3808a57958e243a45fc703143e2424380890f0aee16342c188bf120e2414240847b14b1231e3818a61122222fc380890f0b06241450f890909021a2c35a88c718a6295c4be88fe94c31c0c380890f0b1a241c3ae8749118e1d32186c3ab05c20c3252cc57109fe151c29385e50312030461b4a578e06287c4848701121e15dc2c188bf120a15c4241818902760f1c0474a3384e20b4a512c6a7132d287e62587031206108c380890f1413196c5a849f7840608fa4f9c0fd0276030a4d9c5470a49233e381800691970e5c1fc48c7855a1c0c380890f0aee160c45f890509a215c40c58c529187163453248bf8e061c0448785770b0615b448248bb8c962422459c2e111fd22be2518486915706341e148a78aea15b40ae813c914701c42d6489f818204f2439c4230a622ba2435c0310026211a433c58d0b06250a280c4c9093e1402427c0d31a9920ae3ae882b0e9920ee3298649169d20ae01885470a4e1d2429287d5831a26623c4c2ab01491cce0808526814b00c4052463d85c218f20fec2eb03f916a610985a886971cdc1a5400585d60012343c65f198d15ae282856a8c7b1c3443941fd842607f22fcc53b141116a639b8c308057009c015406d804e01b226dc2db19650d2e175834a800b1cdc00244718e121cea237c5ef0c7911663868cf8882f17bc53744038d563032193c0a3064d0f6e1948cfe843b0a8c10e4393818232b21a2c031002a004c00b886a867328940fd42658d62192a0fdc0310026005c00a85f88153082447c40a7806227da052c0151075026e1b18ac081330c841dc8316811b0eac4e5408b81f20c9418d40898e1216d4238406784d2099410f40318faa00c2032c21b08a500c6018889f118e026c38588ab0132233c03283930eb222bc0458089011a07ec018889f118e026c38588ab01f2019404c88cf0726029c052812908b21c9c033409b8132233c03283930062227c04d80a911560ce43938c8908b203e4033c08b00ce0c6418d8747082d02a604c88cf00ca0e4c3ac88af073202a20e8c1d103dd02a605488a3013600c444f80a7014a022c044808d0672314c16c81e3060e2b7c17b43398e0a0e4a054c099119e01941c98759115e026c05480a515aa0b8418281f30472075c52e8ab681370264467806507261d644578031113e16a445d80a7014a022c044808d080622ac1708399060e03941a288a30672314c1b1878705ea0674062812307b6026c459434584261c141a244038062227c0458089011a07ee192832f18a62dc4451409b918e16a445d853300ca026446783930eaa230c018809b1056108c273845303f631d402343db8132233c313884e872b198c52d43938726232c33183948727230c465840300ca02643c488ce83371484055c0c505fd0196018889f0152029c05588cb033601941ed833707260fea1edc3db115d100e2d4858d11750f6e0cd8d10872b16a453040659196066c0458089011a314c0328977115d0196046808b0112314c4658031113e019419e88831145019605480a700ce01941ca83fa8157231c433809b01160224415808d0e6602ac46183db11661c1462984031146078c5b9846f09b622ac16c8ac105ee0d8406680d50e6a194c304860306d6107466844db8062227c04c88cf0656295a237c08d011602246298b71115d100e3828031113e100c19e832f11560234045808918a622bc399806700ca11bc1c8873488df0b645ed8653175e16a445d853310ce026c41580cd08de1f3c212841d00da2b04301837519a111be06685a91176219c04d882b0b16145c304860103ca07742f8898488071c14201441984020c5a201c031113e153464440e1803203821edc8c70b5222ec29e80ab1186139c399803110ce026c0458089105602343828c530846114c0fd86530cce1cd41b0888b1352078c0ee80470f321e6c5e38ba10a3107ee211803110ce20ac52784b7131e17cc2f88047019a2c9a055c099119e02ac054808b0112023454a88bf13661a9c31086ed1146194c3828cef18a5) (ReplayFast.packedGroup 6 0x1d325e0c3bf0a252e2e15e83828b0f1c24643858717162ebe34985b908e12e2e1d78bc08b0f321c3c1873f13ca16ec3d5896f0b0e32825c2c25300292df6384899d13ca29325bbc26d19d90456134811480630b8c0fa8458801b00c400648478062211a421c031108520de0188836906700c4419401580620052009c0310025005e0188016905b00c441648278062209a51ac031146920960188824903f00c440f4a39806228e2400c03110011ff601887fc934b00c44d2404f8062013a028c03100a12666018899880ef00c403b47ed80621fb2179c2f305ee18140a884990f452dd62f78ce296e709f40f84b69806208e43ff8050965f0cbc5d14b278ec21d32592c031002e314257ac965074624b2575c5e70bd612a427f4ae9850209fc17f4ab987322ae256fc0310fda192a369c5250a5a153408146618da619823eac0310636185c3ea861495ab1344566c5750a5a15b4564c15d03b52af605e810285570aac108464f8c9e19241538254936f0a9412a400f867e1dd400748c7899e103424248bb806211ec03b859f026e15c244fc6250c291ffe31389b68e5f03fc18f45138d7a1d420edc189113d032e0ed8513099e14b407284d11052243406589110e120e5c30d81f3062a0c2c47f451383b611142898905101a076c04a85a28a27144c0ed8829121a032c4888709072e1cf439f868b0b62192448389090d1a242c2e1c44509ea304a289c1db096a20a448680cb12221c241cb88a5107221c432985130b861a2c39789050e7e16c42dd852509aa241c2a2854909ea240c469890b131e293c064869516e91cbe406872f0ad9170e414890d019624441cb899c8a2711140ed44e38ca6336a0edc8290e0e00c42e186531052243455e89030a6e032c4888709072e108c45d85190a421cf428280c50d1624140ed8c53031a062c56089f30a5a15d425187fd081a121c5f187fe83b7138c0658911105224343848397157a240c45d873f0b6e1cf434584230a6e146429085130a0e14240e485c30ca6229441c8871050a0a944b7864b0f1624240ed841711d2100c48548bb8b86194c2718829121a032c4888709072e229441c88710aee15e44828ac118a60a1415682a51176192c5d089090e7a1a5c39f85b712dd170e2718829121a2af4481853701962444384839708461f3c2bb85790e7a1cfc482868b0b862b0456580a713e9138e41487070062231c2718905120e2af4481859d15822fa45278c53014e075c2f782ad054a075448485710c96194430d87ed081a04e43ff48c789c624144838abd120620a44868653101a16745608c53014e0ab4152829f0c96242420b890b0c361db421786ed09ae2b2a406c8290e0d138e4838829121a2af448180cb12221c241cb873d101a314c0c681870a5a10bc27187071052243429b84231596231c26b86c30bd21db448544e39052243406589110e120e5c39f880d18a60634296842f120e138c2a488d30b761cf44f28505157a240c29b88a510e22b24402896f0d2a108c56585190926350a565c53715d52b26414890d157a240c41c8871131e293c06485d0901b032c4888829121a1c241cb873f0b761cf434589e50a0a2af44818537114a20e44388285054a25bc3d7879d0ff2108c28c851d0b0a203445d8be9149e07842f885d108660324023844e9177194c32f88ba9583062c2b84abd957a314c0c68c26957b0ab4154878c89c7138c6294a6d888a1492271c18d0a4d08163bc8cbc8197138c06589010eb20ef41dd8ac10e91032e2718829121a2b6c4858397107221c41028ab711fe1c2c065868b0d6224242f7865514e62a64365841d13960ad42e5881914d92ade1e083bf18a5032e2718adb1216081406589090bde1d24394841712062adc053878c956f062c1e0857111fe241455ac2e1134d032e414890d09c61d243ab89070a661ca43938397114a20e443886490c96119c12282a518a605b40c583c10ae223fc48282e10e1615e428286ff19e60d5c2b285f31a020d942e080ca840b138c56d890b072e025c35d87490e4e1d5c4838ab7040a2424324864b1686133c48286130c3615e428281d30a32108c4818627156a0842102c829121a12d4452883910e22b8420b8655120610ec309861b0c4e07cc47482bd040a2a640ed83d70d22065c0654ab58c92133c41f44e3921e2ad448584e307820ee41df8c53120234444ef86570aee24244bf85831209138e47f8ac9072e138c1de83bb18a620a4486870b139607cc5a444e3957a23fa210c4e30842112a564c2ad157a0ef4560c6bb18a52afe0da85ea957b20a44868ab5121e2404385890b072e229441c8ab986d20b844ef8d110f06272c1ac83570936052432b879f0212071c5e94ab58d4e2ad255bc9071052243429785410a7a149c4698525120603dc21c8c52956b1d243b189010ec2241c614890e953718b437848bf8bde1bfa36fc2cf07f51b6e01886df0d561aa462981ad117e0b3c36d882d0bd122fe36f86ab0d52314c0d688bf1206187c27d86f10e5e17a245fc0311052243421185370dbe1aac3548c53035a1a7c48485ef0c02194c4638735167e200236fc8bf0c3e240c36f86530ce62424530c5ef149d1b7e414890d117e187c481853708461b7c53086ed0e6a0fbc2f44a6180621cbc64d882c8dbf00c436f84f910021cd4463c5770b3a))) (q (q (ReplayFast.packedGroup 6 0x248c56d892103321a9c22f82110546110222fc70b00d61c2449186a715b624840cc81d308833444329864b16cd033e385806b0e12248c0cc86a70c42080c220845f01fa033c296445f855e184a220c199040e188450980a4868b291422f41998e121c2c03589230d4e0d140cc89190ec21d221a2c06b0e121c2c49186a7068a24643b08adb0b562484532891a868b186c035870b087a245429e86f5152d066656d858d1241033e035870b087a2454035870b0e12248c37a86f315b6248406788d50a86108c527851916ce16ac2c687611231033e035870b0dea03cc293852f0a922464211858d0a3101ae03580cf033208de22083450e921a9c11b4441803232cc22083bf078231d2220ccb30ea218443974345868a1d4412983c7055e14b21a2c3bf07821d1c6348c7503f6024422082f3862a186a11bc9fd144e1d3411b8397077e0f0455b8c6900260d143f98c5b003d08de1df83c1002d01ae067820900d60bcc104806b046e0efc63a861b077e31d4129852c8c170b1411c44418882005a188c2090ffd06ee35381ba85e72f0463442af88860102129c101182508de035831f0e5e304c0eccb8f007906fe29d853711b101ae1e0806a819f0bcc4478101019e083c4218524819f1c2417980cf12ea2502067c88f0e1203fc07c88e702020394179819912220764499870f0de6150c41b89d3088a110c435881d062e0d242018965019e06fc1888614837f06fc217854311322334430860b046e0abc129842112be0d8c3438a73194a328a4e9c2f30a4920de07f81010a4a111422188371039223e1798526908f0cbc01d8122906f00541528bad03a90bce0cc870903b20bcc37bc91112662dc447e42f38e120bcc29181991222076449986f713a60cbc3d4cd2511cd0bce0cc870912220764499852d01ca03e447382f311fa08243ff86170c36250431087a912c90bce297870905e625040698c5085e714bc3848545109e255a0ecc1d90e120bcc10488fd106e187c4a081990e1224440f186f313510766179820f106e076450980a508ff040429642f3906e076438482f308fe211c1fe86ab0c35211e0ec86a90c3511fe30d86a90d560052179c101076e0c7a0ecc709113223340cc891110c21bdc3798445088610f44a081df14ce23f40ec847f063e1cbc19580e50202211c40e88e7194e0b240df8543055e314412980c712be078c4c486870c061e3c17941df888a223a0ecc709087a25040cc8911088610bc44c88cd10c207cc107820d1086183c308881d160202b44738543008a2bbc63581d903be1dbc3bc844f08a225ac4ab84911676328a447c3b7076a26640fd48378e12259441b8709151203e408088e7111e23f41048a670ffe0ed44a08847088a1ea430d4a898e122a2447e888f181a239a447c1990e12292c48848378e12066448880ff151223f441b8a4b11cd20de07f8ad1003600641958b01106e223a606c32b0a5a110c503881c931b03e44c64ad1841e0ed43974a898652274a4c6cc1506562a8c4e9803a88ff0c6c18b8101076a11fc222886a911f0c6c07f881c8f530404654841712bd13b614f86ec882b29cc237841108ce103a1fec013002e2072188cca916c6257c0eb8ad083332f143848311087a250460688e707fa11140cc8415195a23f220ac20d064626fc0f4818d10d60a7c5b442b7822a0adc11241998e1230345e288e707fa0c44222883b126610f44a08543088610bc1cb8899119a2184385870f0dee207405680ff137e149c47e8045089e11442488559082a16fc0cc84ed18a2044406280c3025a062c63a828506b20d941e8879f0f622e720ccc199151113b602284ed07a6088c5b282691a4513b615e82b70f3e018c3d4880701de0214276431187fa1c245e28cb306222074296818d062a11fc30d8965055a32a4435895f09a2223a188c52d0e122f141fe818d062211fc4c68964996703fc296498d8de6083418d861b0d1632a44af86551346180c122898c911f103c2088a7290770edc0538321076a21ac18d447f862a329c30d43fd8e122f1460688e718ee23f4659852d01ca040407f85250e0a25ac65a81f3041e0834435881d07fa14bc5e28709181a239c44c88cd0de632e44a0854512ae230c2c6895f0e3e223c359847f107532e66288aef15020344064802a996b25ac63b88fd062e186c190868b194e32a44998965169e2a62659cc7711fa10f44a08cad808a150c2178c2a99531ad4359886a994f1aa4355886a99131bbc373827b05a531ae11184510562135c3774bc598d62f123e9c7d30f4531ae1e0810118d60c7a54fc101153d1d3e35387630e9d31de1918b1898eb110c2228013008131a610680150d762d22629c161036d2f1663483bf18a631d43a38bc503f531d66298c690e9226642964c6998a60c7c1078cb10149315e107883688e711cc26a84a7081d300e4ef83590aee300a62ac44f1a8a114a16bc241047e09dc16b4c539826314c30d8445178221aa629c0ff062a083c658884698a301140874c378c2a083c19c4c318c4e1862609c6bb0d7a21aa220c4410a59303e3c28748981b0c945d1808b01f2083c1068c0d007e0364061818b106d303607c89d4980b0cf40da812497ff0a7416a4bd78d3230121c3c62114350e161c3838500ed2f561bc8d2d07aa25dc52a826713d6053c6074bd38eae) (ReplayFast.packedGroup 6 0xf54143816f0fc5360e24b8d829b6324b41b1890a9b2f092c6cb4daf8eca2cf256ac5d90a4d2a2e2698ad4818303045458575094615c26d6c48110ed1c2e3858750910f12044434dab830e06340944da98e3e1c8c33183691259369e19a81e905fd105623d84149af30b2c1f84cd1896215b20c1c18302ae33426aec4811aba35e44bf4d5d904e3572631c3691a220d5c3298c629b4b359c4ae4da3877e1d2a6d0ccc71ace196c68888c31251367e0d985e89b1332943904d73927e35cc6c44d9d81e600f26cdc6650f3e008417b8bc70bfe14726ccc0cd00d9202637e8bda8c1725542a088e48a2f145c30041ff83fe182a2ccc063101216626cbc79f01fb2f1c07e89869b2b0a6c3764d938cfe0e2439a4821802e20826c6c33503da08e23cdc79b1b190ae61cb839f075624bc15c891e9b230d8c1e944c585b6241a15cc80106520ae225ec4c5097a2b2a540ca810df2107a6c2cc071b09363e16883350ef20e141f94a798a42146406a8a78980f19bc60340918122121a055c1d70155363602384529b170cf40da83fa9b13277c492428384a20a0a6c3c09f01420f5a6c2c5931719360e24d86009a73166c259427386fa34e439141d184e607426c0c4bf080106de0c18157036d35fe0f18b74907720ec18c4b9b92b2253c5cd86c89afb25f448e4d7b8b2e16543cf4d7982ba15d26bac17f1ae935de1b782db06ad35d60ba81109abf357c4b44d73927e35c62c689368d5b1ab43764b2580262c9265ac59b196935962a484109abb1204351864885871eac3f382c2914711f400b445580ea228a213c5331ab9102e6b284ad084e1154205857502ba076c2964c198a4a15245814b5b96b630626b7c5dd07ed35b60a8879e98e701046394d6b89ce24fa6b0cab71ac2258a6b4c58d123135864ae893f1ac225526b3c58d129d359622a840b0ad9358e32a8d618d1a2a1a6afc91f074624ba6aec537126d356e48d83a3125535664b1868d12d5355e57a891c9aab0de45964d538cb624aa6a8c20f062d353633184b69a97258c2c689509a8f32943914d458e461c7c582865713be24b26a0c39f1249053e0a783d89a6f195c3654d358366076c2b84d2d8696242a3e9c60f0a590d761ae8359052209320f3c7d303cd349649683991239348e28e81530a312916170891e817b02f401e44558a0611522b9c2f51215093e127864a88b704ec04744558856014c522845500e6116c2b981db0a51345e0d6898299ff0dbc1ae4cf9970a192a5f1c137027601dc5f1808e99e70e6449048b385b622ca678c6ab05922832677c20f063d33b64a9853511c5338e1d5892099bf246c5b38b5099b30e7c4984cd7873e24aa668c0130279331e3918a65160932e60c6886a996b167c03b4ca3812a328a656c18d0316030c0474ca586de0da448044ed855a13b2651c097079530361678c0c98e700f42954c6b8a5a14942a7839298d301ac55f8968946f25a451b88f8986730cc4884c5b921a0b6c1ac4c3180d6001a418c00110612ec616d8bb0981f025c1e14b538c4a2d4a42bc95f128225ac42b8964981b1dbc3764bad92be29cc4b249f7817e27da5afc0c1072627dc0954b3b969e1c82568c5371271115622a840900a50a0e0f58282956f2d3c55b4abf80d61c3448f4ab792ba19544b14a89855a0a943254a378b522432506c7790dd927de0ac813c92eb0b6c506484b925a242c4a88c1b11c11c2e1dc8c0e8e13116c22a85248de717bc30244b98e3e1634494445f92c629cc4ae445d921629cc484441589621922186c70d061910463bc8abe87fb00541fe40cf85a21884120406b80d61c2c067426583d227da07ec2e90dfd033e22f8411088a28dc3848923019e0ef407e82651231033e067891d0e12248c20a892108ba1d4465786b112322b4c48d445d81fa24642088265887a099448a44158e12248c5e98b5f01fa2462208c525019e2474384892308222d7c49086f308ba1054296445d8a9a139448a4415819e2474384892308222d7c490866307261c7c2bb85830ae2245a208c0fd123214942a289150e1601ac07e891904cb01ac384870b1246033c48e86f3082e293c48d86630d62342449040fd8e1601ac4ba891504ca189c4fc806b0e1625d448a843d08be1c2449186bb146e03f434582650c4e0e3c48d80cf123a1ffc1018415109503f607e852c84cb1c2c03587091246117c4ba8915087a033c48e891311d612e410881d30822194c32a826512351046385806b019e247447589130e12248c4ba8915057a10f425c81f30446010c3798a2f0d96180426b868b08221d4422e83970a9a2e2c46a44b98e1601ac067891d057a1c2449182471236195425c86ca944f0af454249d383da0bfa4bac4230e1601ac067891d122614f4273844708be22a441e870912461c3c379860114e6112c22986650cce246c21786b10c2618c43a8821312ea17542bb8579122e2b041e14975833a067c639445f8e1601ac22f87090a26248a447c663164120de393864a88bf1c24385806b12461af406782a908be1e3438787f38c62185222fc2a90e121c2c03589230d7a117c035870b0e12248c35e82a508461c2c03580cf123a1bcc3f9481d8cc634423f9ca730c021a0c48d445f922a10f461840cf8e1601ac3848923019e244c220c76315b106661548210819f033c385806b0e12)) (q (ReplayFast.packedGroup 6 0x17d471988af0a5a04b421e87051b9611745d88399055234922fac1430e9a267c221852d031217d24cfc0131c211b5e240899f1b5a1b5c6bdc21d0c2932863c18d7b1941339603589cb1cb130a60e9821098072c7c35883c103f52b8620a85ac932f01ac45f4821898624fa3c2c7510e9a1a9c3c2445d9206108c22e46598cb224aa40bc013003d203e10184d28d13108c28e42a99bd6382a152c4231279007e4108017002a203c40b84c3003d050e0a185130d7a0a944cb8abb0e920aa47268a890ca21c5c6ef84a50d12149c2b8807103b50aa60a180930d7a144c1548e5d0e92025c71987110a4d113e68889628287050c1dd85128287050c497844f0d73254c6148966889f365c0a18adb12c2256c22784171279113e04980970a261af421e82a90a5a3974719414382861ae47048751089e1d22514c2e1042d113e72686dd1511085e1b48c028287050c70486af0ea20aa41cb8e2b1452025c57080931cba38cc457852d025a10bc21e806b1b4235cc44a8921126238dc68e842305c2096c4d486ff089e27040e0821719c938f64aa894f1252196c6884e099c7a050e56d81431b2f1ae42898749054a20da570c52f084e149429384351c65050e0358093012e144c35e8b0d072e0efc1548e5d1c6622bc2968527025a10bc21e852f028623044468855125a256448e893b0bde26a417086ff14ee0d641af8507022a0d9c6cb41439bde382432c812d1cc20bac0a18417122a0b842f7865515c229dc1ac8367116229cc20e8e549cc319645d88de3882e240a32cc4171249140632c8de2868b14041a2425b86ca0f4c12d83549a0b361c4298d050f41397e1b287a09cbb006c30d840d114d396e3128ba89cb324846b489de9a8f16346a34e579706240272ac06b05c20e642e586ff060a0454015881919c9394e2f78b829c63189c7184e51949e24ea727c8b3060e248453488fe9c9b024c04b8999163d38ee71d85749c9723ec33188f69c93025424088a69c77133c20688ae96972adc38f8e3a88f30cf45a5413d80e611e4047813c9c8f06545914d1d8bde25725f1cd1d0ada15c423d8137104e2f8a722c7510e920ef43c24e43859a07b412148a3812e11142f08cb3114504ee09d88ae9c83110c7194e3f92c62b844ae4e3d8d7a144c3a483bb0f09266e71d8b3b13362c1271dc96308de257271cc91915f224a271bcbb112612bee0d48afa9c6b256c32d89669c672b2424388af00e6076a718c2070c3138be0ce83d49c5b1d440c588af0aea10343094b5381261d440c588af0aea00742068b528bc31aec2f048a3914e228c26880909c570efc3a84b3d8ebe2cf2714ce070ae92ea635a8ba8910f1acc4434e2784120cc4712c7d51631388e703840d0f11388635a86509c3f272c48e4a3f947e005214ec2a1053a185270ec96512be105c4a042a785460a9c30a4e1b91c223dc008893a9c3311144d94e1782b21ddc2a884630c5e013a70ac2af1365134626884cf152126663c480a713321852709c68d08dd010601f80410c2d38264a78e0912b1384600b80151bfd383e4a0891111fa00444734e0d8c4a081c30b4c1f983e255a705c919150e2452704c87312711e2630b87890c25381e26884cf0c25134e30a84d30c2d38163b9862b1b8d037e3b9862b01be371c0284d5b8cb6356a13fc27f03e1380e66783d49c0301cc03886889317214444488bd131537fe020803d0a592fb6487892105b22fb44874dfd8de21b9c15082d29bf7239448788fb002224fa6fcc65b121137de080886a9beb1c8c390865b1b4937ce63585749be30b1c12045358a6214d446c4def92a224dc20b894e915f15d445785709b97372c4964ded9b86242a6f5c91b0caa24726f4c4af0859379e172878e9bcb036407880c29bc7139c42986ce9bc3065c2e942b5856a1b2a6efc4551b7d33060bb8b168c5f0cfc3174c3d8aa2330206fc33f01be003a562c6ef158a1ba22abc3410aae30f2500c51105e9203e0098017002a203a27bc4f71401377606a858f0a35376e06a851a937701ac4dd4dd58e1a376a650c78319411b6e3b886da98a3150c6284b898b7e37523c8cb890f21366e3338d9a869f131c1a747ad8d2e1eb262cc0a318b126ee2a189ba9bb70e8c5ea4dd980d61bfa06fc77901bd375e03589a693d702844f546db8e0a1b6a0fec73703f921be4c0886e858702841614ce5804e339260cc44318312d7e0c48b5e9bab01ac00245a985d616a2423c8470249213e29a884e943f1de450f4d9380d618fa6c6c2cb1b19303633f8c0c99ff0b6c67f4aa98a922aa25c9c70d1725210e10788429b031dbc6c9448d891a3602200c48d0801374e2e483d69ba3027c05083d89b9f065c2e74dcd9a8224dc4928903183623626e5c9291256130c492484b873e212a5a2c6f1168a13f26e4c7c30269123e125848e9b8f15546e2c3430e311786607875082c7058c0c741598eee15541a0871881bf0b441208243039e2dcc0f883fb04fe178205fc0bf02b2037a258c0d315f905a625881690b5912c62588dc482d305a40b183fa9b8b12a43784dc38caa24226e0c96b12aa2394498890f19b2306a6dfc4b10d1136f6264849f09fd36ee21189409b732a241e44ad58ada2b54564c56d159215d26dbc3991835366606a8d989b6b0eec1de8b249b67240455988d6981f025460747e387a6) (q (ReplayFast.packedGroup 6 0x2e8a4d2c6a71859266e5028b92930b0874328497f936e1942034c035006e01a443a48d98e760a6439f48af8c3a18941a548ab867a278a453c3c1133d228e607874c9127108c46c4887882e246a29fc19f0a7e1752435c5b11541205e16d89a68fe318ac4e147b98aa218a4661478597562c4403587f116fe26ec3d545f58bea25523c1c54513d11d6e2c6896a8ea7129c5fd894a8e8f270417089208da72b143698c8881e703dc0798a3f00791cbe4a58435158d0aae15586168e53285c61680f7194d1c5e37e82f48e170c3c1cb8a5d06c60b6c0eb835705ea091406281d5195918be3bb85510c5d126645a801311990bb62828d2f0e3e1464136815109321e7c3ca87b90e16035c1768cdd0dfd1c2e0598cf68da713f403a82d28d7b168c00985908d6f0d9c72f46af9ad2248232cc40919c117de2f7892a8beb24c4490896b1406252a1f2c97307ca14622f0c91306d224822eccb671241168e5ac896a8b23252c32d89448a573484289c51d094f108c49f446f922e0e8c493446396b6272a14ec29d146111862a3852688ab19942c8444f986225a221ac867129615e44aa43e58a6a24dc29c88dc84cb0b646eb41ff8bee1bfa093c6251c4d023e7038486802b1534047833d009a049c23c80d9035207fc00a852b086a31ca0ffc08f142900560f481ff002903c66c68076811f153419e804d0c4e0f94047886b0876118c26689f8811f189c19e804d04ca1534078818d0352023c5a0843701ba118c23084a7070a35e403b43e5840e0b1412043e190ce1c8a19dc38513a601da154c1e9040208fa12dc2b307360e0a063c2df018e0bda129c4cd0bd5085e05981511309076607981d882e3149c07b899e827b1c044148c4312d50296198833f12660cec488892305b20d0c3d440918e0225aa00fc17302e20c1a009c0131056007c04886b7090204f43a44091803e16ac00f80a50122247c04880130eae1d94497896705c20e6410b4091803e02442d541cb8cee224c374418984f60a041fb4091803e0244240813d95aa004a048c01f0122029658f83bf1805024600987610eca1d5c04880a512c5024600f80130eca024409e881d122504f6009876501220cb409e88ad108224941708ca10f061ecc3318b1f072e18cc38f85770ae204b4664835f050a093464b81cb135104f61708091163e0e5c3588c628123004c1968b1f072e1d5c3b2806b124224c449f82e1138229fc0f980e5048e149c2a485d911ca15c4073812d1992096c5448653085e14dc44a885d119224c41ac8367149e1084669401f803e024454587488123007c048874d0552267a00fc01f012204f400987650ec21c6c1f0899f055206243a885270d1617642b68467133507ee3348c9e83df3164517401f8122007c3a6874905522a2c4cf401f80261d843ab8963003e25720ddc9db0609024604881438d7a1d22048c0130ec21d943ab809112b6259c4b0892f0cae344209ec0130ae238ec2ec852481232f0400987570eca1d8404840a59a4a04f2048c09100d6024c04b8013065a144c60c83971c66149c2978549106204f405288bd12362ae4495413d925a28a448e40a5965a0da432c409192c62574009801f865a105c49f40178d5e368a009c09100261ac43a4875f163e289400f8143002e332445585710a4e029438b8614814b11546ef8041843a192a00bcc0309022d0c66888868027024400980170d4e007c625868b167a372c71e8ab7089e2adc688882112b9005e3a883c1012a2d4c71640138122050c02080130ebe1d1c1f081fa8027050c4fe8017002a004c45788a7002604f424340418122050c3a687510eb61a2c35d88170026005c00a86230081007e048875315761d3435882a90376024455d86b10d161d4c4fe8adb0286004c05289ad003d06ee0488abb0d621d4c3a682a9134902460dd8253028602440f78b2507ca14b40c68b1e83df1adc0f743e584a602444a981bb12ce163458f84451b6a0f1e4ef892e84a7094c1f28acd08ea0254048895b0376259c4a983c711450f962228252878f11045698960837706ec39483c6837706ec54587490eb2168a0ddc09102862c9415487511a922584345895b12a6130c49e843d159a119c2374091837617d4545875101221c2c1dc8d5d07c3025422288a308ea2b320f7c9dd12fe392409c8ae0812306ec54587490bc21d8c2fa8091090225fc22a8dbf0c9102460dd8a8b0e9217843b1872f159a11f423a85250a5a03943a883e107ca0e5c2fa8095012215343698393157a00642b8857708aa1e1417f872b03dd1e160358e4e81231494296855901e6186c0488613040618c2397c4450375168e04a8445114611d42d147298902111456645f5837632c422286bb0a5a0bcc0dd89fd0eb2178222ec53b0a6623720ddc2530286267c1e38b1f0d62300c1cb83bd031a062c7228c2d0a5a15d42b8842f08f615dc2d6816713e60abc0dd845d1ae506ee10181ba88bb109c03585f5122623b422e89ca8beb277c67288fb08bb108c5f58a22878f050c129899f163e16ac3948ac084a7050c4cf82a904a61e143a787510d160f1c21e8acd0a5a119c0c485710aee2d2a1e3cab7078e2564530893a878f2adc6f78b9b0d922b4c6b542a9831a062c71d852c84a7050c4cf87510552094c54f852d078e1cbc15742a98ea235243a687590d16) (ReplayFast.packedGroup 6 0x34b40b4c06b12c22594386891d188205a20f8c1df076e185c18a8c5682d301ac4b0870300d625844b2816912161c3448e81271c3505a60358c4b12c104ee2df870112c6040e6a58a68818309fc0f88075168901c648083a31221006e060801b040e227a00dc62500320d0c00d8103133e04ec5098070827718941a185551b8e381c714856d159227dc2ef81248207038c00c40c1803203044ed80e38a9e3022060c01b00320d0c31280710aaa2bb42938e191c6501c600987010f0230ea00dc0190c4a05642a7800f024e312c29285270276390200cc7010032006c09382d10eea0cfc00786250a8e152c509816900a22b143f8861118d615c200dcc4b0e06049c00c862501820b1c00d80c100a201c41188019058e0b3412b810303a9030602881030e06189412080c1003a203c38a8e330a4d030607185470a4e030470a41038e06049c3128203040e006a038c703024e006431282c7020608fc101801b80261c0400d82af00e21492081c01900261c0c3128701044e227c36c871900e3151c03840198032040c38180e30a8e149c060ce190181038e380801300e336846e0401982060064381862500260cfc35f82a1104201c41218c4b00a101c619f80190e0618945b981f100e2038c4f9899903720fc2150c33f0c4a1ddc3178051024e0a841214821820618942228c4b1c3232cc09d46bf858a040c3128127003504ee009870110ae2d2438684450c261a2c4bd401b8032006c4cf8c751c0e37ca00dc01b012a04ea198c5470e310a865b98aba8207004c081801d0c4a0abc5a08e0d0c2e082457d41038c4a004c6ff880f0406268430a86bf0542024c081843d0e02004c312880f0406185435f82a10d161c0c42b80511ac2090419f882110962d2c6b341039bfe080c31285470ffe149c0288103066209025a5c4171b99212e496884b12c92d2648d891d1232358c48a4b418886184a449c70d069514d629a8bbf1126146259ec095035a2baa598c18715d52cae4948bbf11ad2c8649888e51242243c6db8954904335144b1895d10422552585cde312152c0e10187fe95f71afc04a8b0295ef24c46a3892895d3176c36f431d8b4a200208bc11706392b863818904802f26546a48017114d2b5616d88e88187030c6ff40fb85b6244201ec0fb00792b360da877907f52af604580f91602315a545c65b11e929ae035834a8dbf20b41c486de936f06d42a985ec92ff24ec49c8d411a550aae15586128b9b173c72385cc8e171dc439a412f825e0d62352c5b11525036e06d8dfe85ab0fd41fd829f05a9134e310820909a60c7c30a810113b5134e352897f130a0ca4499891104121884269870b1331261610486211c4925fe104862106461f5463b46a58c42082422186168d471a8c352899e85f71a7c5f140c78a76034c33380c70a3a17e437e8a6a818f034c01085ff018e0bec0aa8cca8f17061c0c2831e8e5f17cc0fc441b8f16106c3d046d78d662d22323c095012e0f22322c5791299139637c8505128e252c27289348a7f139c29f46438b6e2c2a289c7791b3d11761ef8c52878f0f1c4b3420b84162d8c30a422f845e14bc292440f88ba33b213ac66319b508ce3588985048d08be21e81bf837e238c29c893c8457129446386d6845316c444d413f8e3e25aa01fc705002a04fc06280d9007e08ac6ff820303d2075413a86471b7e15b42228b85181214bc2a482290a0a1cbc4a3422b888600fa114c5130a3a348457b403f827e036400a8de904521acc30d8203163600fa114c705066a08a4309861b0c4a081c115822f157a267c6d581a9077a0fec2a4877a845304fc00a8de90c86191406c82fd081e37fc10181d4827f0cd417f8233035204fc11482358d661ad44cf413f846606a40da83350e0a380419d84a515d211146d38335133e26dc35a82c5040e396c1f9877b002604fc15781d9018508ce19a87051c020cec25282ff15d200546f4897f046a089c11986170242148c095497f866a369c1f88a8b159a26dc359897e8453184c114861a936f26dc710899e959b062c6f24a8b9b4e2a2a55ec20704562bec4cf4abb95762af41f982c5044e185426986be957b061c651899895770fec1fa822718ca185255cc52d1a1e149a557c68d12c12a7e31082d104752a2e6ff82af081d1b5e3218612808301044ab86d70ca619cc4b5875b0e3d29fe24f86488daf1a7c31086d70dce01043248c2d14b11b5e310869f0dae19cc3258c4714fe01d410e4a7f8c421b5c339869f0c9619246238e0714fe010403b82cd0dd630b46114a7f80e2087236bc96b00821dfc53f86530c42255c34f8403188e184c1018b21129a1b5c4ab8b21129a267c1578aaf189129fe31082d11176010434f86eb0c26132c61684fc91771a7c03a86750dd6127c45d404192d201040358a290c421de462381f308c6248a45dca7f0c99010634f86210c2a28a445d82d1059a1a7c545867300812a2e158892312662dbc4b548bb8c421a7c3748b2b0dde13d4201899f151619dc34f865111762f2a545c6210d3e1ba433b8d7a917722ec4634a7f843a311a535c1551b3528c6598861a945308243108c4693d3078c16c8ab293c7160c4a649dd8b0625224edc6ab0d52267a4e9c68b0511270e3b8880107e910ee21d8b5c9383124c51749bb8eca29aa327c01d00ea12bc32749ad864a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c20285b1090d10161e88b9b0e362d3c30f8b7f0a7a12d4005806b01de17645888405090f1d3c2d144058cda2c1c62443d1969e187c5bf8779169e13d404a871b0b2203bc60c85c30912128c2f1852f0a0a108c64143cb89ea13542678baa825f1c6c07785d9169e194c2dd8b070b222e6c22284d480170e5c5a7862115161c6c040806b01de176436082e10cb6222445e800b139607dc0978b7d0b4504be33783970cda1c6c00983bd0b22267c25a898b06e604ba005c66f10a20e5c035871b0bb219b40b683cb00261644098808505c20d641af89cb060e1c741b981c701d605fc2b48567080a002a040c71b169e01ac07785d90cda1b041428081072e0eec2d189e505c219ac5d4805506e630940ca431380d6279439f866d0b6e0c4a040c285169e187c5bf871b0c422a2c1e680ef0cda194c1e885a30b2616f42c88487173616dc04044878126025c67884f9183238cc24385270bae15b22dec5930e360f442d182850cda16e42dd8ba90b122ac22c9c71b07a2168c23ec0ef113617621e8c74f169d020604083138b262ea20cac88916f9020629e807d010216d44d784710cde1e120bec4cf0ad903be308871b01de05f43a885a282fb0654077817d02020c7c1048a8b0c1e0c4c217861117aa310c080831f03e62d3c329871b1c6a01ac1e88b73135a07f46fc43d18a8601141118b9f08a105f618980ef032a11142178bd5169e1c6c421899f063e0a140728a3f01f218743108b731c6a2a2c2a1804500d63144228811102fa12544d883d0862703bc0ca8445085e2f545a7871b0626210c4cf831f050a039451f80f90c3a18845b98e351516150c022806b18a211444f2873f022212546ba83d182962ea2189c10118861c6c71a806b01de040418f820915162f544f281f302da0c4c58089cd16e629c46fc43139aa6331c139871d0936308a077c195088a2d3c38d839703be354c1e8899f0782168c077862115160c4c1598cc70e3a0f4a077c19503be1c6c22283d1133e0f042d1818b02020e5c221861117aa111c5a7847d0412083454580ad018603140778b9b0da618643bf40ef8202149c297816d06021c6c2df8c7f08c22dcc71a806b18a203bc3df8d2113ca1cfc40585bc88fb184430a43d1832a077c1cb86110e360a1410783bf0b461854189cb4f0e360c4c30e8e348627354c0358273198e279438e849b1c062ea20cac52d169e18441f88a8b17aa1c6c1898b9b149238d45488b5d16e6150c0ca8d53008a039408080ff0222186c1f581f3133e088c2e183d108fa34bc2c8476395222d0407f852c86271c6c1898e350c331c0c61c8df886272d3c308831307e31884104861886272f5429e81951aa62a2c29680e501f22edc5b941958c222a445ea8b4f0e3614b4072810101f203fc5b98b410512186c1f5861d151607cc1898315133e38d402284b500d6150c111810f02220ac40c8814b07f20fc43bc876306c22e6c2d18723032a126c2e28c4991b22ea2538c1e315dd184638d8b4f0d4e168c6248e3513b60404345852d0c2229c44ce4c49969e276c0808c438e0637e42308c39173530ee0228b9c97ab2f545bf4c2387a60acc5d44bd5969e187c21e8a8f184e04045ea4c058cb619b444488bd10a23612356c7630d59059e0b385ac98070cdc1c280dd19d20fd25e0c77913b6353c5e04beb877a1d3a5eac9db168203fa5e0c9db133e0b243744a3f888611140808a3f01fd07fe17181fe977f0cbc69e40f3888611140794ba98cb619bc4c544d58ef213d426a8c9b08ea2ea25d5c7791a72326c5d4c077196a144a5cdc65b129d2e162a9898296ff196c49c43b5876a0edc4cf4b738cb6237a5b7c779070a0fd41f981b3059e01da5b3c79f08aa079430447d5874a26723cdc7d5062d106e030849b0926106c25b879a96c7108c29b86f90c0a293c0f181e503ba2f1c3cc879f09361254290845301a6011a5aec54912d92d6616c866a96670b641c08b330e452d4e34f8c47039608725a5c62105a232f4375877914b12d260358cfa867316ec1d3873e853b13ec3bc829d13b60ce257dc20914ce0ca43ea41938742064c1eb4af58b6e3782564c5470eee34d42f34ac583ba27dc65b4abb836a0cac1fc4a8789ce2a1c36885c1051a1eaa412c66703c22fa2316c2d109f618b4378867f8ce619fc40f88250a250dd6333837503ca32ea52ac695074a1cf22e7c5b7199e173a50ac1510a410bb61768d2094170b7c06682f693ef1be437e8a3a93e71f740fc441b8ba2180c30081dd08350d3e5ef834e842f009410b497b8e1a0c12231c30108c5196600e865885731c0415c475b8a6e1d6a119c6b10465227e29e8a0a90971ac432440ff81fe37fa06cc0d91bfd02b60568dfe904314ec407c0d30a390c2e035830a8ebb15e46e7475b8a0a320238acc0500751b6609d88e08d7f06cc2f3407180e223fa317c505124d12e668884b88bbf1d6c4ab45559752155209cc1391bfd15564cf86b30671152e2a28a148a1f1c1448542af8dfa0a86299851a84ff1be438f850f0c0108ce43b823284af0b6437f413b8e02312c09d893b04ae16ac4ac8ab714c1095e381890b12c604ec00989470ebe1d744968951046315f452a413b8e06242c12b82310c4a04ec0ac895084af310448e890b12ca05a4460888d10aa24b457a870117aa258a118c965044f) (ReplayFast.packedGroup 6 0x35dc122855710ca002a2abc2db06de25e42a8ca530db1140e3108cbc89b729a42c688b90a06231426d80d3113a0bac09d8883114104ee3128e0502b204ec3318d888a070dbc16d8a01098b296c03582db0dfe0dbc44544af8a662fe428c8ddd199512b62bb8703002624443808a6912d511962bb8722889f024422744638e0a244209fc96512d6198c2ef813e853b0a744b589330bbe277a14ec705053910ae2d9875c881317cc60843ad89be0cce3478448853b255c488844f01f624cc1b18a5311ce0bd4066893312d22f7c52e853304260d8c0358965119a218444c837503ba01b45d6829d0aee162c5d086450f3e1f6466e86010ca60ccc204832f07591026109893316320eb64918463021207e2199cac11b710a763e7866514f1054607c831f041e267c2a48732829b05340a88112823b23c42d4890481e7160c4a24091827a02444b28c4b0a8e187438185251c1e03cc2934091875a0242027c6230aa2047427d85571c2e013c14e843708ca140c68b41958eee001a08ec6290ee613ec256811d00ea12bc6fe411d895a06542a886290ee61c641998c3d023a1ee4204842a866712b42a886290ee61c640ca83330cb2140a256c1950aa218a43b9871909f6331408e85ea832b13ec3b986290aa2013c3dc84650812065421543d187a21a2c4fc83d1098a1c0434584ad10ae1d7c51c8612898b131425687011052159c4af89331aaa25aa2b3c3d10ace1a2c2b4c613088a149c3a8818d1331159e3458bf5095a1c04388874910ad1316381870112c6242c3b586d8895b131425687c8898b1a34380895d095b1cdc3818c330016296a1ffc9470d1a25121e8c701095a0ffc256801307a2356431284c487a312b431186250ace253c2b488df0026257c63f891b0e060f422b4c939084623d4022853913da26ca2b3c95d156e16fc6b3871e895b12b44ae894504ea2562256cab70c4612b468e8a4f127d1356381890e895b12b44158ab70c46297c6f744ad8c4a12b4262c68d11ee35fc26244ad8c4a23f44b28a110959133e493857d12611316381890a895b1c0c61943ff8c46004c00d88fd0e0236ec38183fe891324644ab8c1f12f9121e534882888fb151c381854f0032163447984c5120e0dbc555401990ce15dc00c847c85f7189472d869f14262f8c4cf40198c4a100c509801905f6267a23ec71b1a960eb61ca88288707189c520435395760fd413c8bff062d0ade19c87ab17ae0eb2153c62713fd064e1538a330dd501c633386028063064c018890f194a34ba018c8d311fe24044748031121601c415b890707322e2a15bc0cb17a501c64808829121a00c448588e9032601ac46988ff122201c423e82b70d16241c1a98903008a2a740f987f286a710f43c18d330c3500c60c98829121a23a456d891108fa23fc0358901122200c403886c1114a20e443889e50672118c14b87af16fa2eec4598996856f280c48041939052243447f8905002601c403581930a4e03944598306832723a4414890d12022414009891111fe11f4345807111a62294438852f056e18cc1a98903008a064c243819f0706044462682b301d22932243c905121a004c488806b11fe229443888b3179e2ce45d38c20832724044828013122201ac4528871057a2e2c3498695032620445e74353985a15144858b8b120d0ade297890d120a004c488806b11d2229441c887112121a6434b84871206011439f82b71aea2f5c3cb88110ff6067c1a9811307aa13846b64487802624340358545000d11f639b80711339102e4b18d0d12b90ffe4b589111a9a25921e8c89310190f2e04a8b308783160c48b42ad855a32e2189c3bf07820c2e35d899e85db034c46d42e5876a2e8a113c737044d09ce2c182ec84330e9c59a419589f212b42f1412f89f62a6a077c4f50d59020638688ce80171c6c07785d9169e04bc5a7871b001638d430e80ef0bb202042d1870d07561c0c6fc861503e6218a040c71b001638d404086191735020638d800b105638d2005c00b0e3602042d1871b002616442c18cc68103002c6a980ef1ab609cc00580ef1ab601ac33689e5010201e403d8ba88103002c0778d5b1aa606545bb8080832b002c0778d5b133a1a2c5a78c2d0a6e2dfa040c71b01de1764202871b01de17640058d53089a01ac6ad89e501022e6c4f8866d169e1b045d48ccf02fe19ac1eb830b05ca0b8c0ca832d16fd065601b806b0f3e1e843d88987100a07e46a1821908a20ffc22940818e36002c2df8cc7010215f435e412f8d4e204c2d1400b801605b438d80ef0bb22d3c360865b111222f45f585a3080a0eac5be400b969e1c6c22085a30e3603bc2ec8653169e002c5e08b9b025e08a42c8412f8ca62d3c0058bc10e36004c2d180818e3603bc2ec82e107562e6c5a4831280171c6c07785d9169e1b0432980810016004c20585a3080a0f4432d88bd08fa276c4cf84b5025e0f2c0ca8c05173511f632d88bd0e3603bc2ec8b4f0016004c2d184050d8205b41d5819487a31c6c07785d90016004c44d85a28017002c5a7871b090e0f4438d847c87a302041e8899f02da1c6c2c8800b169e1884545861f16fe03bc2ec866d0e9e168c2d885b917361de40d6840517522ccc2c48df90e460d840a6815107ee0fd437283370bd62dcc2978a2c880b0b845a443d18e3616440058b4f07a2)) (q (ReplayFast.packedGroup 6 0x59a050c701013e25f4490409f820620a204ac70300321894625805100fa01642228e5b133e049c03c87011052110c19f8393152a15c41018577047e075c5348bec80fb037c04a407980f201ee0d685470eee2baa03cc701105210d4272853507c90166312870100ae049c41480911cb6268430b861303e61acc4cf85250a8e016416d807b06de01e203dc2db07c201e6671897b124101662968393138a2a5200cc0590a4a151c2a7801880b3016472d862508861114625899f00a201e400c854708c22a540c2820315d61c4c16b4019824e1c0438188291642006453440799cb6267c093870100ae189434f8c4704062a54230807905f6116c1e2841502c616b203cc701152a118421a84870be9016602b8e5b0c4a0d0c02c86150406038c63a40598d3e1acc4cf87010a9e03dc38c84610f01015e31286b10b561c442b440558b2a2de200ac055002a231408988a100b222e42a3812711521c3438188a500ae232439b80790aee160c45a852701ca2b245ad863e80f3005446281131142189402c88b90e06229402b88c900f60cb444e8079116101ee00a88c502b205e4456405980ae232400a88c50b7e073c02c4079802a2314258882880b3015c4648015118a044c4508059115a16340078ac71181016602b88c9002a23143818ce71149015e00a84c480ab005446284ad119a00544628a251182005446288cd02262284312805500ae27e445840578932005446288cd105622e42be809f014614c42ea4055814201f403d807900b2015405180570d161ac44c586570d9906ae3bc83f70dde06b428a4015857e23040d581f3002a22a4035851715f222b228bc1ab03e60054454806b011a272c46683970e9d0afe61f868b057e01ac00a88a9035607cc04688cc857f06ac0f98015115201ac4f3875083570afc0d5451589ea267a15fc1130ffe228200ac515115a005415f88a48a2b044c450832916320ee446683b5072e01ac08988a10142028c104809d118230fc3688d2b0d16194c51888bc813b0ca44c240158226228428b809d0a2a22b400a85671161145604e80a1013e14541eb409d913a145c08988a1013a027c50e81108acf0274051842308a5145e28b853b1139145e63f8533117114561cb89ac89b71de4168873d072e27ec1f981ad06c21a8c0058720857f0d8c6e8411389b6044c15f44ad8e0223220bcc3791ba1044e08987031189044e02b805900f201ec03e805502f21c14464800b022603144c588c3131e22e419688b0822714542b3889d095a015c03e805900f6015403c81791316027404f811300160cc42f785168acf015c03e805900f6015403c81791316159c45683370e0a0bfc464836114f9159e0bc85151ba2361c1b082ff064a0cc4454858307461262256c179095a145638288c8895b015c03e805900f6015403c898b00162d4428a8a648663002c38f41cf8a5e22e423e8c5e82f30cc446480a10146073c050809d02f212b226dc1d71815131638088c4895b088c0f98c4689371a7c3398a7482f305e4198c705057f321445241798142028c46481790c3e073e63d88c082f305e446281ab916214dc211863882f320a430e86230e02230445888c90cc6108c25b4151820232a20a4c61b19520c6a09eccab057d01060488040827706b42ee86a31419042e19b8acc818314cc4ab40bb83b62732052c2cb00ed024609e8701012225942a380ba81231c0c488896b027a0244312897912661ddc2a380a5012102ee09e80910ee60cc204ac33f0eea0b4431587f10e06090c0e780c0810713140818083095a25a2041c4ad0206020c52d836f0e46126c4d5826b004e136c16d8891125e0e7c6bb8975038605243cf85fb02760254081839512c213144ed8c690b121d8c4218614812b040c1b782db185e040c5f980951356040c262808314b60dbc391892f073e35dc4ba81490bf6070c44880bb02f2054463440bb898a020c0d583c5031a0dbc16d82f5018a15243c18846810712b44d5836f0e46042c05d8d770386078c041455f83e22e920bcc9ab004e296c1b78723093609ac26d879f05b604ee5e386fe8107296c1b78723093626ac135802709b61e8c081839512c222440eb84c505b623e42fd85930276020c37f40bb8ace12b408183ab123e0cac1d58bee810726ac52d826b06de1c8c24d84db004e1e9c3f287950f8e0b6c53e835d017604d404181790abd164e634832904122a7a2b3c4ad0acd142e01387950f4617ec3e3878f0dfe142c09a4589820626ac0f1862111f1159e081836f05b630ba2abc121024a154c01d413b86de1c8c52d82db0276155a2afcc971aed155e2fd86fe8aa31d942d544c586de1c8c009810313ba12b6262836f0e460b6c50043fd912221644b8417d8026162209dc55f1776070c67f41038276040c1b7817d1a5e2532198c62b014b029438c417d82761c6c41585668277040c009813b0026024400d8e5b0c4a12b434f8bcb02fa2f8c1fe413b872a2592081c33102760e54081877506620e542a881038e36040a2a8c2db06de0e542a8833106de1c6c52d8df50ca62a0a198c13b0eee0dbc16d8557072a0cc42a8c61d0aa1155e19f83410b2504ee2ab836f0e360b6c1758af705ea220c06988ed0276235a2c9c36f05b60bd44418bbc8b230b6c52988da8b131c6c2b3c43514d1155e4bb839f0ca6) (ReplayFast.packedGroup 6 0x1fba28fc33d168d135619084f909ea0ed45b7447d89f6260c1facc0d105907d604681f500f50d061d1863a860f242406988de84ef02bc18341bd8c9628cc37641958052009428f415f8f8a080a093c15f037900666258018809f255421a8af0803300640938703188237ea00cc04f0a9e0062027c27712d62484386804f08fa23ea027c8290426006413b896b12421c345b8893106820bac0ca88af0e31006e1fa81a28033135449088e513d223ec02780190035013e49f88e501a609dc29c84a7136a013a23ec82905b2006400d8d1d134e013a21fc4ad01c50fd60b187cc80c7018c40343d1854630a213bcc4b04ed0dbe63083f484ef24fc41589550a62004c21a87528443033406a8220846308c44f9424195961b0c527423f94a2236a0acc43f1635020611f82770481003e00788f10e06241438088831295013e040894301221c3c1b78947179a1dcc4a5804f124e2e641b48703120a25dc1e9865300160ac40ac404f95c20dbc4a38081009e250a1b7c703120a0e5431c894a82b3187434f86e8809f003c478804f0c3a24d40ac801111b50cfe3498202810316fc19f89170122003c040433f801e23c462088db139e20a2007c70106de252c21a8625001e0cfc3bb847d0e31003e1b784351056003c048812707a1003e1b7894b08fa1c0c482836f086a20ac048894b024e003c48b8555124d11be638893487a3006448b846f07a21c3439e436f90521c044a5836f0e021c8c4a543b18762307231dc70d10c518e63878bcc8aab21242aa462b8eb227f46da874c8c530324015462390021c2a30cc67d0e6914060ce81970a01185e3eb8202877f0efc453458182f21602308c2bd11d1183e44f8a850beb065c28b45d986be097c1ac45d187a22abc4ad45cd84a201da2dec223039d0dde1bb8e2e84430884071450b884626a4300826b03cd01660bc80e2806700cc02c40158066005428543fd802a0ff2257c033002a12ba2d6c033002a2d8a20dc033002a106a139c033002a09ca2d1c01516cd166601980151a510ade0198015056d164e0198015150d162600a86b6818f00cc00a80c688ab005422a4587806617322b5c033002a190a10bc033002a085a2b4c01500661ef22b3c033002a332a2aac033002a37520f3c01503cd154e0198d048a8f00546504501806600542804535802a19c228bc033002a214a07ec03301f9145600a80331b3113f600a8598858700cc16144e5802a00cc40844c7802a00cc53c44c5802a00cc5be44b180663372256c033002a2f5a24cc0150066161a243c033177511de01989ea805700cc00a802a80db00cc00a806c864f00cc1934461806600542b544158066305a208c033178d0fb600a8ba087cb005401987ac87c300cc2e8434f802a00cc1a74343806600545f042fb802a00cc60042d78066005462e42d5802a00cc5c642bf80662c8a150c0330f2109ee0198015170108c60198792844700cc3c742218066261a101c033002a25ba0e7c033002a1eba0bcc01500661eaa0b3c033002a1e5a0b1c033002a1e92043c033002a021a092c0150f29018e00a8062822700543d14103802a1e82071c0150f3d03861988d1d094e181206fc2e1017314144cb40a38c4e155203fc0d91b3a049203dc015006601ac170897d11360eac5c98b490cd6131c5c08087017202dc3f286ff162e0d7c12f863a80f30d5c1af814702ed01a62828579054100e61fd827b05a900de2a984fb082100d60da8b84806701ec4368069113200dc01a803310fa0c4403f403380f2224429b8033007230aa03fc30d10e901f64ed8c3680f701f400a807b10ea00cc01b822103ae088c131807900fe00d441180a310f20c843828895157a08bc434810f0222034406282ff06c20e14391848b0b1a1e5463640a380d22264019803700f2224401c8a9d073e22344ce868b185a038204ac59513bd01ee01b8069113200d4186406980d221c404a887d065a221400988810146187c446888f00f5028e19680df110902560348871012a004c440850500f202844484069814601e4448806b05d608dc03440a381c6221400988810af201e444880a310e214140358aa710d22efc03440e380f222440198039065a038643e85371855028e05180e1065a2212070c0a30c4e037e1c78889002622043828b971129028e04a80131102141403c889110fa028629b8a96812b004c440858300f71c1444a407980f221a4625887d006600d438188710a72323a03cc0790a9e1c0c438807b191621b203dc6251b8901e6380889500f622343ba870310f221c403c8881012a21b400d8acf05f50256381807d991621c203cc0790462221203dc8950cc601e452f888480f31dcc3b48777111a225443c89790e0621c202cc2e31bcd015e3b7867300ae1a7c32480590e6a128c03c8b430ffa167427e8c9a80f319cc34f86490ede016439a84a30e02015c5a588f90c9624f4382890d118e186c00881d30546238c1088b01164a132464d821c80b3015c34f86730c922d2c01d870111f2192c49e876f0e0a24344008389071611dc24f86ed05920fb41f7801104aa267c47180e101ee048202bc76f0c3e126a00cce5b0032153c292844502e100663128c4b0032049c381870100ae024472d805100b2110c222899f00fa01e403d809501421a2c30a820308b615d42b880c308f6))) (q (q (ReplayFast.packedGroup 6 0x180a150c2251296057c3b8874b12990a1e112894b0ee21b040af800f129202c448285bf00d61d244a6811d05b60854052807300ea169433c8adf0e6a091410e8361147a245c1d58356842b0ca419e821484ff003c4a4806b109211c44ce8c7d04fe32ac365427f82060c9c36441c3895629fa052c7711002270c1f981b30149057e058890502be0de20e0c8490931057e0e0815f0386251c50683f5045b144c40f41c382be070c4a68397045a003c4a480b10ee209ac360806b1a562514138882d10ee0474463861b0c7a082448b42718ee21cd42f481b30fd909ae007894900d601cc2d287350fda34ac4a2422d8ee220041ef85a50bd1057e0e1894d03820e5c007894901622414035822d076a245c16c826b06c2200427c894705ea2c5c3358c8713ca364c0a2815f02ed09ae3b8827f04d609c44a3427f8b4a12ac39a4271816224143b884fb126a03cc50f87350aee003c4a485370c4223c40f18a2284d71b0427f80b1120a0b64007894900d60c140f9861508ae186a116c771001e252403584f509e2132426584ef128e2004695894510ee01dc0d9822d07f5070e3b2874883830fa43a4894d0382135c1ee83e9016224140e186e50dc6287c1bc41c38562251c36886cf0ca6198c1ff894b0e6a192c138882c83830f9c14f83e9072e02c40e0894704d6070c4a5426b84d61d244a6426b928e003c4a4806b1a56251444b82cb105a17a2112c0b103870e5448241c187ce0f8c1f480b1120a17ac2f48ae906f10496007894900d6279a084c5ef021102c6058810b847e2532084c00b149d02c605889470ef20894007894900d6042c48b84d503820b440848124838308940858917016216fc0e0832d1269070609a8abd11b623c4424842303822a0428e8d230e4a03240d2c803100a12c40818a4f04d61812085c8130215042619a8108821702c44a382250b7e069413f810b038509fe1b083850e4213e43298a0c834b0694058894705a20a1c01d82c9059e1de42df84f509f2267c03b81ad1806070a0d2c0b1128e0a1c49a82d111e20ac40078949044a09fc3bc83cd0b7e01ac4248d6511b6150c5b2804517b207dc2cc8303022231440c8814b0bd206940f085770f961c7c3368102850f02c4616894684ff003c4a4806b07661cfc0bf8b92816309fc48b800f12920894058894d00d621241d582e113ca19ac0b7427f801e252411280b1129a01ac13f899d0e7e1a2c143832d126a077c63b89ad11e2236c022822f1ae9077e0ef883e850f02c44a68225001e252413f806b190e16fc2cc427f8642003c4a4806b10920e5c1d78d51139a05bc25a8df6847f1d944dd8daf01fb0c2c3a440b1844a02c42a889448163003c4a4806b10922cb453985ef16ea29940aa82691b06038c058841d05ce03f2112c7051295085648b81c3801e252403584050a9d070609a800f1292070c0e083b9129907061cb8045001e252403581c11aea1cfa0e1c321062e27340f980e515de31440eb80c50a22278417f41c1808a003c4a485090a0e1bf41e6806b10920e5c4f2899d02de2fdc13081cf0586088c5b281c117b1008e2118663004618220b7cc870a8d04d600789490a6e14ec49a8c7111b5049631086ee82131a2c26d4107905e073a05ac81905c60c12058c663001e252403585ef04fe1bfa00ac3cd0106252c0588397173225345e982db06c6041c1e680b1173225341cc891707360e741cb82f514ba21244a18015079e0aec3a8868b021202d427382bf126a305411f40b5816a1b22084c943001e252429e8108816b003c4a4806b0baa17ec28886fe802b250c1b18107079a02c45cc894d072e0f6400a85c70b8a17243a8868b1a0500564a180b10732245c1cd839d001e252416d836305ea2974083806b109207740f2812502960f3c15f86d108aa19942fd87b30dfe19541ae80b5002904964a1800f1292212444f81250213042449a4125961e0892084c943001e25242a08c1511b502c61b183d505b60bd40a5810707a633ac52e884906ae2ec40e1816f01620a1c3f181350f8e04940b184d90665041e1b1800f12920f340358107129a2e64572834f1541041e4a3836305b6003c4a4806b05e20a8448b8399029e297417a8af915ba33ac1e98109042a02bc08382c085430a841bcc08312950bc6041894b0f0e0a8448b42c181da0b043ef87c0854335244ca83be8047198c007894904fe075c4248537083e1c84211898f149e0d8413485191a46031417885f30be224140f3802b05fe008c0648927066e236a14cc51d1a46035a14ac69f0dd5089615f85d283471d540d141ef96220a820d1c6a10e9105ce2c188490b2a040a0a7c3a1003e0f52078c4f509f21de46c783851392061c0d980a701e103ce329867314c22512042c5450c39008e15e8b6d057a053c11280230b1a02146378cbf1532040c38e87cb07b205cc0d180f3100a0c9c25d829517b213a2079c2bd029e021469b80f308e2278c1cb8b1e829f0df40a7408585320e5c11282bd00461634312808502e60e841ec83c10e3a0dec1bc81ef01c61ec431c80450aaa160c4d689048c730af45ce42258cd22702011c023004e0892312c299072e18942a3c1790a8d1896349868f13c62c7c079461d887a187c5478aed01fe14a22aac58311b512661ca84991209153e46d83ab05c22e9c2cc4539810e) (ReplayFast.packedGroup 6 0x357a142c019157d09fe00c8c6884f7006462d4277803228da054c019015109ae00c834884c300643be422b803223e210ec01912a5085e00c892e842b00644ad421180320d1a0fec019123d074e00c8960839b00643bd41c180321dfa0d9c0190e0d068e00c89668343006449e4191803215620c4c0191219061600c88e282fb0064318415f847a0cf402840758202281a032c0190d710156487857d120d004e0af884b0d42192c0098055043a0a8c0e98075118e2f2c3108065042105ce0098005194a26f40be890680cb1fac3a840558346347c02a81a102e6004c032417380260014027893e82bf004c33b85ab0dba08ac5568c4681b7006406d870680ab00640d18055088224ba02ac44100d6347c00989291262133c31784090a661464698851b00aa33dc20e8371042d053e0698068827b059c40d41358a76146428d80d10acd04961b783f8813f24245b888f480331c0404f80188233004c002410b833a17d200dcd0b07ae279419c801a821315e449440fd899a1792067c185037102460488968812b1a4415a4017816609da004c06b13ca0b8403d800904f5003e2f88432800b003c4828705002e001404a40b78df217f428e40158872267a007c10b000b00144a5801502bd0016079894d000a003c44d8916801f003c4a4801501e62534002801700d6001c007894900d60c4410489350e7e033c05b805102322ed2067c017128602941948209128a033c4a383ff098501be0378078800b04d400b80f3128625342da85b7000a25140078949002a241403588490bde03f448b82d916921bfc101841503ba00844d4846f05d903f60078949002a241400b894300d621242f780fd11e20c4449a8bdf0b5a2e0a07ec5ef00d6078c4fb860514162b143438ddd0acd03ce3ac8b0d01f900160078949002a241400b806b154a25340798917014a0012079c015120a0b64319800f1292005c4a1894d0b6e0eac31e8b49085e10f426288731269029610486d7076a299a04cca510b590056382894b002a245c079809901e6251400a8917163e0ef409283bb03e61b5c4cf4099814a253200ac705002a253404c8947002e250c0078949129602240358849086a04d42e7816e81330c040798945002e003c55e8bd1013215640848524823b10f431e410d895a25f207ec74d077a03f2084c321088a110c106820f18ea00f441d40f38c661c1400b894b10ce0cc204cc917064202644a6800f129203cc1da839706362674345844505e503ce1908316816f0e5c007894900d6275c4e688f103fa2412052c2e10756003c4a480171286212444d85b70b6a2d242b584c4802b029456b8927002a1c1448240a5802e252c4a180a507722c7c3a7894515a6251a052c017012b252c4938065886a277a00bc0a5124e005c084402d8a6e108c2d688210a3a2b9c066841b09f9008e66783d6802f0cb449a87051296008c0528927002e251c04a891700ca25341b4876113be15dc05b8397077e0f5427a802c816f251c0328b271299019600b80a5124e003c64a894900d62e641b480b6802f252c04a8917128e1db400b894d014a2e6404a8917128e1db400b894d001e16fc4a4806b133a1a2c0868599199e025448b89470eda02940078949124e021449a853701e60f5c1ea82b106c21bb4374873509ae18842bb88f11446108c032410d812a245c34589470eda005c4a680a5050a1a644a28673145233340de84f909ea231c23f88b6812b043404a8904816f0f5439083d30e462ddc0b98476812b003c4a480a5124e01ac42487051296325404a836907320b8456e826106b2053c07180b71b910436052810b802a249a084c015120902c60358aa0814b042c08480b1014a252c4a3800f03822522052c13d016224143b880a5036a236c086873506c20732086c00f129202c448280a5036a236c0c885db05da14ec502810c814b04240078949016201ac08e8771001e2524052868b00d60624416838905960fdc1cb873c83131dc40848947001e2524052868b0b7e17a426b82150d9e267415888ca827b194c135894b0212251c0078949014a1a2c0588905079a01ac0c481b30fda25145088a931a561a1c36585c103020a2c29c813c8313194c135894b0ee204244a380a50d1606242f484d70d9106263b88109128e003c4a4806b0b4e20b43f68189128a0e5c695426b8212251c052868b0162241438f837f0e420e0413f4109814a1de408486d5050e252c13585770bd206b44ed42878daa19fa135ca6302130a1c0588905021224d427d877904d61cd44db83610b2109ae084893509f61de441682cf0c3e1bc2084c0a50d3e2514084894b0ef202c448282c10e6a188c1b084f9070e09aa160c00f129201ac4248577105a096429b8423158a29dc26342bf8ef22cfc3114109814a1a7c084894485430b645a440a5814a0a1e4a580b102bf020c48240a582be0294116894684d721fc478422d8ef208b440085a509f219f42f483ef0dd908b63bc8225045a207c3718b28845b13e43bc8a1f0c461b946b742258ef20fd41168734814b0a1c4a280b1120a029450888f0814b08944a5815f014a2f4c4a640a5814a16fc10a40a58162241416d8287128a08944a587710d82057c00789491092029424582a107fe0afc224847106c20dac1b684bb05aa09aa15fc9450bde195453982f50a2a)) (q (ReplayFast.packedGroup 6 0xdfc324412f86fe001207ec5e509fe132407e864c822f0de4002410b8ee220b42f640a98ede0b4450d867d103e200428f400d801a042a04bc5850a31024e6a88df70631003600682b08107267c4ed83ea801b08b432980730eda1cd41b08083001a09f41c68279031221fc11580a9025e188411d823d065e0142006c653045a01cc3b680810e6a025c0418361012613e403b800d02b605840b2818905b6045c0d3826b955608aa0d3c189034e2c641568288834f0b6c13d411783120b6c27d81a1022e069c18d826b04f70cbc529818484d700ec68c826a834f06240548209061e155c08fc0110309045e18f820f031e267a049c653045a01cc3b6808301261bb437889db0c1a1e2c2f440938ca601cc040876d045a1cd404b808301260b1c4cf81010bd226fc0d383908127194c03980810eda08b439a808305a6024c276820f0bd2178c629811f022d025e04b84f50d521bb437382790c420b4a116c08300e60ac40bbc3830a0a15dc04282a518fe06fc28c40818102194c039877902ee1cd41584177810201cc1588177035a17744ed822482ef01cc158882d059e020c040877907ee05dc1da418387020e1c03b4081810201cc18e82b0810301cc32982b1057e06b40da808113b608b20bbc07309ea1aa41fa82b0828f13d42f4408381060ac2098c52f181206fa077c0050742056c0ed852d01ab10346224083810601cc085877905ce07f410a865301aa0e0c39a8623057e00141d083df06fa060c355822c81ab03bc06a410d888209fa077c3970756352404840d58cbe19743da865301aa0d7c1ab814702620d8407180ef021a0242077c7790e6a20b416780ef054632ba06ac0d50882024206ac63712f9020e08583cf0312035404181a281ab085c1e7818906c607f4173821507b2046413f865d0cbe035417a818881ab06241b183990f6a035407187c315ba05dc13d43d9879e062428281fd0586095c56d827e879f1c1415842ab85561e24080833a811f0bb41d084a3011d057e168815f153d0f3613f828b0e790f1e60d8bbf03090f061cf821683df16c40f743bb88ce00121b6c73d0d3208644f2820286130864256873c8573034c5ed8ab30042038c2ff84110a39092610e82b50a621ca40d041c5843a0614171819d81ca213a039c215038a024408582b10cbe19742f7821d033a0ae42d885b70b6a1c140c48073031208543da824906ae0c241b6843e8493062410a87b50492080c5ee810280e70eac03981fc86130d7c320812d08ce0bb215cc2150562042c0e2819d032e0ae404883090d1617bc329807305f208fc11581e3185a0a943024309857202440398741012101ce1cf8217072e01cc1158ba5139e061217cc21d042e306c5b88185177e08aa15cc0910cbe1974329827f03fa0eac38282b90c6e1d1215cc18903fa0eac3da82210e8a1a2c34b8699047e08ac0f182f90206080c5f2835e847f1dbc281407386520b443b7839705720fe40398b2f063204040dc419d85b6065e382818880b306740cb8058846f0d841ad41c585622b6c085419f91c2067c4a8410b842a19540e9405580aa241c085890b0ec22b62085c10b00aa241c48486c1065a2c2a085c23f120201544838095103a243a04ac7570b55015604a8903021608fc0c4862700aa01ac21e823711fe00c450b817381ca03dc1848c13141d042e04a890300aa06240358119071e30d44d34095847e16fc0b9809515b6242a04ac3c11212062402a823f120204640e281890a7a139c41c85b30b5e0f1c5428a270b2602543cc81cf0ff20eec29f810b008e11a424e8451082610ca1ddc57b07750f1e2d784e7031214f403588390a0a15e437f85d50c6a14021e0c0cb163d07162bc8ac280ab16fc1e3890b0232071402a8a56838b071435883c1120616ac1c7843d0c4e091c11b83d1106d0f061818118838b0f1c1e0823f12020464484890b1b86062404a86fb0c06071441c83cc821714f4273810b15090f3653982e90a66107421585bc878f2b6c08c8579047e24044ef890e82e705cc48743c18dfa04642d783c11216004c484846b078d0f0626f81190b5e1bf437d823f12020f3430186d1145e1b240e282bb098215946c183c0879b046436085af0dfa194c6f6884b08ce0f1e2bc8564878315fc01343bf802e088a1dec57901410eee2bf85168217042c2ea423f888208fc4858907023203cc447890e86df08343cd405d80ba0dba1dcc5050a550ece2ad8484800b15b400243a18ae200121cec45b000904e609c8004826f04dc00243958b4200121c3c59f00090e0e2ce80048703166c002437f890200121bec47500090dee241800486f311ec0024371803a110c155436f892e106a027c55b009d0d7637a89f686930a145ab4221850a2c4a012c0250441079e3b886de805300a42b34027804e079a1a3c28516290cf63138afa811b1c34046433b864220ea154c32305510cce3b8862c864f1aa421d43178942193a185c33506750c0e2bc8af085e7182c0d14041802601020c3cad1042902060c3845c809b0134313808085e315bc00242ed8aea0012040c209070602043f48b1880330064315429d80320a72173c01914890b8e00c8ab8859300641fe42c380322ee2160c019078d08be00c822e837f00640df42b58032103a152c01905490ac600c8e34854700646da428b8032) (q (ReplayFast.packedGroup 6 0x1a642568dd9039e080c17482230b1210741e98d2316a2099c07140838eda1c141c18107073231fc1d080d5036e14b40a38101010502ce282806b121230d4474890314ee0adc37f84230a6e1a243db88031a4602cc39280d681f700040a5828b01f607f4382818905b205b638281890ce6085c34f864b048a271a07dc14b058609fc00082e7134e03ea0a5c00102961c14339863304fe1db434f8bd10c962d6c1228b530c420f4430d842f0dee05b4480892511da108c0f1835d196e291c4c484b7170e2b2c24a802482db22cc360835706be0d1c11089e506c605ec09e8b4911fd05a65a484c482972d6c13f800101f6052c491895f0a0a0b8445f414b81f61c14459814b0172246a0a5c8b30d8219ac5a484c5029624040abc5051ca5052e19c8ab50df62d242f784c481f71db4382838307320e8408380d501f61492083cb090c3103ee2968549072503ae1968915123623fc21185ef0a0a14dc28e860505de375a065c363069d02be1eb89ef07a9025e31382090f35011e1bc84b280030cb4000401f8d1a345200dc6c914e626c42128580800717c401240018002024410b839f00020a940e981a1042e05a438281890036007c001852f037e29b41b182db02e21ad4633402d8312008e1b182db04d5007e1c183a1025a2ec200dc001042e1c1415281d3034205a433d87ed105a006c001852f037e29b40d881a70bc9006e0b4867b105a1fb41d0812f0e4e055c1164003831216fc282800318fe003e40781848007062428280910f6a09fc0fe82d90006180422685190cce19942dd85b90b0a0ae428b8a550035000e2f985f10006279452a83390c7e291c05782c88007279452a8339020e0d02000c00316b600040074003800236ec4b289411266000c011853710c201ac1708af9005a0f7c282801f0d12348c2048dd9002e17c4258823108aa3402016c06b15ba039457c82e10a6e21841c183a10a5a149c096842f0a920d641af8acb0842239c2c4828f09ba03a4101400382d200044b289411266218431980030047248c007c9330e0a31fc48880fb0f51000e25e868b00d60b8457c8add167207cc34e85690c362054075842f07c20902000c001124a24b429b884100d6108c0018b5b190e0ebc016873b00460f7c28285b91a4605e400782d4805b0ebc035892d190e0e5c211853710821a4c0bc802307be141404b82d50b4620944808c7711d9008e21188410b7e1c6c63f870511ae24042fc8bdf06d600b2007c4550d96098c5f44003925a108c29b884100d626744f2873f0d2a000c00783df0a0a16ec0508d2302f2157407184550b4620945278be9047a1bec12e8354801f01ac39f85bf0b3231fc0bf81750e0a235c6498900800701ac39f89e5084614dc420891305c2000c1ef85050b76028469181790aba17640714003922601ac2df859916b21c144804001873e34541e781690d1601ac0a5816d06720e0c1cc83a1025e0de409684ff133e000463f81b70bca0fac5d885230e0a032c6774001844205fc0008b931229000629b806b199e1a4c00083d700061fdc3fa802280071b1c3628acb001e293a000c003107a000403d40238f3201ac01184230a6e1b1c36282bd08a6293c4c7804701920f820a5c6950d2609ec1ee817900d616fc18288450b32052c1f1cc7f037d052e28283df0b12154c1ea85850296146a1efc505084a31e21eec6930d2a073c3ed827b02f21a2c2df806b060a245417085990a0a06ea182c53708460c1428289d10eb6348c0818455022a2fa21ecc20902f90c16035859883871fb40e141bb860a1bfc0dd872f042605f21e7c1690c6608e403589e515ca33d41e4813d02ea0f543828db0879301ac572828d1b22143a0fbc93b00d60a3459c8d0b0df61bf4050893b10aa26a47288d83022a14d209ec13d0d3505a62df816912be24e44ac818719ae0854035892b14aa214421181f7079223d415e802307350f26211821500d61cf4345892b10a208241cd8ccf07ae1b1c4fa8aca873701ac4f28a550b32080c282875b1a46154a0fbc21500d6279439e885112362e4c170866b0012166410180e70a0a0f846ec401f80d62be417082bd197e21ec0fb83d709ba162400f820282d305a41cd800d058d0e6e0358e1d082e25fa0b4c1d302d225944968855127608e429b8cf5084617bc7288a7715ca197c34c839b0a0a0adc69180e287372b942df859902f62ec43828c3287330e0c0024391922a221c48e438d87362f0a197c06b117e253a14fc29f12510136197804c826704cc118429f873e255a11cc39f12c9080660f8ae483d307a41008419063608e40c6829f07910cfe2d98202863f0c1c28e430f91c229cc46f42c794c206820bbc1770e6e09fc1c1850505ce18cc16186fe8563068c034895485470e040c18385059e19dc09d83fa83531b8436e83f2831706a416886f1168a22ac254818b05e10a561bd864885032f2c45d8b91052908ee0d4823a84fb15240b8427b8d2a0cfa0adc6b302b5070e0e1864884f31dc46c58735059620b20e1c37900ed042e0e1810a84d31dc41c18734847b180430485f304d2009a0b0c2d1103e1dbc0b04165836a15240b2867b047905960da86810ee2059434284ab021508f6416877102161afc2558076847703dc2a68478845b17a40d3c4ab09fd059616582811b1505861c5851e82b7) (ReplayFast.packedGroup 6 0xb7c014851d05de1bca013c5ef0cbe00ca00bc027001e000400b84d3005b1c142274017804e00044ab853312be17bc499886100d6003c49182e10dfe1c1448880170b5a250421e87290a5a0674473402780b200b449580011252009c035873b11b21a5c0174059804e0882019c1e10c0500b60588027805a16c4000894f125201ac0078ae50b6214142f789290b7616e403586c10e721a642568167039e1edc40187fb0066246412b8026806724a401982b5182a109a019c84d01ad009e42685050bde01ac37f81ff0b9600cc20e846d080e10c429b875b13520a64691805b0e4a009a016c02d0b6a01ac0008059108224ac2f7870500ba1cf472b82d70a0e10543eb848e80bb240449585ef108216dc2da806b0e721a640b182030f8201744898e5717120b6c20a8bbf03ba36ca02ec06b1b26172c072805d01d90166035805915c902ce53b80b280b300b42db85b5001e1b0400087390e0a016409e8909051a364202cc5330e7216dc2da806b0d3212b41b680cb00b203ee5df800680b317bc360883100b1032e2f785330d8200c402c406197260024072805d820a0b8a02cc80314ee016c1f680e30222016427583d50846285202dc65f022a180a016c001125201ac3828907053e032c572401f872a045a007c705003e003c0008217053a00b4000800f07820a72016c21d0e7a0a140c48c1b030a2efc016401f8e0a000414e800f0312085c00f800f00020a7410b839f001e085c000829d089a07f4007800105f1007e0c481d30d2608743da85b70e7209ec1b183d307aa0ddc2a986c50b8e171421287ce802f20246ee400f80020a7402d847100020a7402e800f125a005c38285b500d6321c00f405b802e0174000800f125a0a743498695005f1c1400fc901108201ac6898b8905b62f7c5628bbf068607946d9401780020a741a3800f12260174000892d10820a74382890111360b6434a86930d1601ac2db873904f6021c5628d930fba105407281bb142e0b8a007c06b00020a74572805d002e000414e801f0e0a1a543498533001e199c33286c315ea09ec5108110801f1a54349868b0a66260402d885b19ea0e9c0bc800f01f60184307890306221e3401788e880b7260429985b70e7209ec007805b0576374c368405b93020fb43e78423084a240c08183110c22342a00fc01700020a7402e8533003e20f4382800f11fd007e34a869307461c1400f86670cca1b141eb80590063016c41c401f874601ac4c080b5003e1a2c299800f120610f439585250a9a00c2088c05907da175200fc6950d26139c29e8a27150a2bd415d827b010e1eec3ee886f03f2116200bc06b00020a74572805d00d6007c3198001053a1a2c00b8111127612f410c813d074a0f22088c78d13f210f4107820d0a5a1c2408080ff02b2267a083c1e50049005e000805d0a661a2c42a801f00d618cc14e871b1aae247408381f3052e186c3c6842f12762b2c25e801709c204f45bb85b710b614d2083cd571c3d005e3458855088e07dc00b405d80020a7402e829f13390176345800112a224a4083811112e6109c49b805d0d86112c217861b07b2184a088c78d054e07cc47982bd043e078c382890680bb14dc21187cf149e263c38286f90df617cc2f88153120e33f44108025019a0172083c00112a20a7434a868b1252213403589190746041c0f9861b0f1a10bc49b8acb0d86005a083c0011c71005e0358447131e293c00b86f90df60f843ec81ba81f7216c071858b17e1007e00f81d3042a000410e829d0ba2130c0d08217079a0e7c60a81851836065a077c533125102be0778a72803f00040578001053a041c03582010112086452a82030fa2007c07d40af853a041c035895110aa256411c80af0cba197c572830906da18dc071858907da0d5c1ad8145055d041e035884112522f9c495892d075a268c6898c870e7a0d441258203082a265a07dccd702f61c1448440ef8802384a057c29d00d625444ac82390a6608644ce83090fce1a642f7885512a2394421e85250a5a153407288e1033e2d341eb80af02220d9c1b2821b07c9020e48486a5120d003e1ba806b14aa08640448ac504060d0c20a8ddc800300040418091001e1c140c48217073e0b6c0b6400f801e020c00080fb010a06fc3828bbf031204b4115400f8106000407d80ef0a0a041c04281a1025a108c1158bbf001d041e041819681df020c0488001042a05dc10b80fb0eda1c140c48107074231fc5b880ef036e08ac39a8661051104b65b882168107051c09685370002020c38280fb0eda28a424d861f120624945b888ee82f70b6c1b18c9914b904b600080fb01061c1433986330eda1b0438d869f1452192c24d82450c3e04b4420890111da24945ef81e3170e00445f48a231416017429a412d8002020c38286730c6601ac07d876d0d820e7c57289e5025a0ce409e828d052e3644474890318fe2f64469412d87060e8439a812d046d05c653b868717be052e20880e28107020c0a3c93301f6000426988fd16e2118a068c1e30a0a17bc4cb82dd05be1a1c302809f005102ce34380e2813f14142c28dda810703ec00080830e0a027c49589010bde0b6c6eb409f810a1b042df80d10a0a01ac572809f0bde1a645c180b281a30e7c4e9899c80c7034403140d78a0a01ac19c83df00d610244f2899d0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x1664308dbb128216b44104031803e239c488801b1792255a004c91d160e35f41d5800880430ed4049401f8e0a0084113802100de2564485801b12a2007c188803080431c14010401581f2016411d83db002901662a6896c8043008400f801b00d603ea010c01b00b2008415a806b0112321c68982030fae020c0358d130112321c5108bdf013600bc46f408380d6242404180ae80430ad4426894f0042241a04dc2db17be034c529836b05f502661a68d2a80df007c030c0a50001016600f801b00d600040528006803f006c00f891d12a2226c2db804c803f1c1400f402197be00ba00fc01b003e04144598a2100b201ac01088ff17be321c6898089158a0d0c1b581e515c5008600d806b000e006c00f810511660164114821300d602241d8866b0406073c3e287db0041016648c866b00870eac004897c806314cc42a806b127600bc562868714ee108c2c784c6803f007c00d87051861007e382801e804302345c982e1075601ba00fc01f003600c40308349091216dc2da85b1008601ac48e8959121623842f782d901a61bfc150802100b1010e15a8627087a0b8c072839305da119c1a280431c26237c183810e80c3006c00f806100db2c0c61380a307262a541bd82ec80c301ac03085b100d9018615a850500c101b669f873a80c3246446e890713260b6455980b71bb1007e382801e80ab0dec53d401f80360ad4018806b003e344c02688ff11aa2454069868917be16b2026c97d0756018200fc2b512a2237449b8973120e264c29080c7131d006e00f801b0a76239c29b802d98e2250200fc01f00021dc4016804d036a0cac55180f90076152c1da8352809b08bc00d402d80360c441f1401f803601ac00f80250a7614dc282840900f623546388914803f006c382852f00d622cc00f853b0a0a22fc204807b1235007e000877107060e6429285e3093e035200dc02d0002006c382801f131a02941968e0e803f00b400d80250e0a244404f83df12460b64282896510c201ac37f801f006701b428e402d80360004382806b005a2634052832d02fa00cc217834b11a623a407a890280671d8c0a8852c805b0094382806b144200b45d7850507be0134562809f00aa17c464385a9006601cc196891480e7108c344806d8b4603342584033811a00cc118405591661bfa026c705144201ac47f83b100aa19ac6ec82030be6013202ac705116501361f080339726039c03d402d804a141448e80010e0a242c0168d9301ca1e0c49d84230a3a031406988e1036a152438a8122805b0eac48e402580020e0c1cc805506f20cb427f880104e1006e012801b005a1c1401985050706013463f832d10a2242446f8099127100ce0008069121201b4019893880db108c344831f018a2aa2034c06b0d1a34ac4d18351132d00b600d895910aa16fc38d8705121600b42828c7f065a238449d80d314ee1a1c57e871702aa13f200dc01b004b2eb400fc32d1b75006e01285bf00361bf4282832d003e0e4200dc0250e0a16fc45989971212246c5ac801f175e16fc0358c87039e006c1d58b9312fa1f6c17080e50d161e0c0dd401b80d6246c6f588870d1a006a012c06b10aa24744ac870512160b644cb8507065a24ec2118ac514ee1a1c20884c7004a02cc0aa857280ab0e0c097402d921600b44ac404d8776384a019c001067a29aa016c2db132d005e00b8000804709bc39a401f80d6321c33583ab0b31005e00f83a10c4604dc3f64001802e00b4000821d056a14c463881a08003000400b802d0e0a015456d8119043a15e42828217013e2f241818bf90a3206140d08033009a008a019c06d013607f2016c001178a1c1400b8001005a01a4019805505b2109c15a852f00d610f40b9852880d30464282801300aa0464034892902120c0c5958c71124901a6018806b196e01a437f82d9123224742bc8375095d01a637d806b07be33f465b85f1004a02dc17b402d802e01a40198017056a109c01680ee80d3000408c8705002e0154282806b013e01cc37f85f70a0a01ac37f85f30be20cbc1ef8cfd004a01a2039c03105b200bc48d40178002005c000809500e60b0c00680010eae2f4c4518749055a1e0c52781a080e7000400b8001012a1c144598bd3181e01540358757023214143a4814315b60ab41e187830796152437f85f706c6297417a8a530a2a0c3a00ecc0f033200741d940418b5e0cfa016c06b14322b7200bcd0906262f4a007c2e1071a21ec09983588003005c007802d042e0004382818906c6010202ecbd10341010616d8a2904d50006382827f001e005c33980010d3e2f44325864914b2001c310840315e61bac1668254805b003c00b802d00d600045148742806714cc48c402d8066005c0078001008200b202cc415040500ce0008705001e005c33986330d821a7c325824516b60d1c11080331252244c2db8060806722cc0358347006608642628b39051a364447f4033938e241a00bc017001e0004124801705860854007800100e6085c01986f50e0a01640c48091043a0e7c1e3800680b306241458091043a085c0e28729054a01640ee860680b31bd43da841506d900ce00b8215001e0004039809100b20a143828189006606140698a4b0a3a08ac18882a480b3005c161870517060622019c729058d00be05986870bde01ac56284110dfe) (ReplayFast.packedGroup 6 0x472540c1800238fa05bc0011b4902ce0008d4a8163000422f40af80022ada054c00119c5028e0008cd8813f00043a3409b8002217204bc00104c10256000895c811f00040e6408580020702041c0011241020600081a280e70004498406f80022392034c00112c5018e000895480c300044b54059800224fa02bc0010d01012e00088fa806b0004360895d08be102c7098a931a560a4425f848d0302185a019c00100d625747098a930ac201a2016c65300161a7c3258649005a187c52c8d95037900b632581cb0dd20a6c16940298ca60a0400540258c42194c005869f0409008e000806b0672217429a80e3095a1f5415b401f875619ac0b4401789f6187c0c9401589f626e2008c06b04e5001e00081b280070b443108a4280031c1400080f3000601ac0c4800703a600941158011003e005a008c00304fe01ac0088185131a0002008c00300d606240128a4b0455001e382800100060434003832b01f22c040194007800601ac0c2800300d60624012822b000e08740008057021a2f2400880310341001e001806b0312000408680250456021401d81a11546047a001c705000600540038023012a00b2013c6b5049d008e0018015031200540e980250456005e5088214800700040038771004a000c339801700ae008c4748ad50a0a00a42bb831d105a2a9c167802711a100a600380170a0a000433987710e6a188c1b0848b158a2e0c57182f50be2041a011c0230005009e09d83f7151200d2011c001000e19cc2a88771004a009c011831d105a0b3c09d83fb07ee2a240258001105a0b3c18e87710ce604ec1fb8029076e175c35182248047000416d81e30ce61dc4011404b994609f4108402980021dc42f584f50769009e36d80008007000c1618027000e01bc4ed8215001a30b41634027902e0622001c025000623d441a88e90bde2b140b88b828007000c0038001004e24245628bdf03c62e1c5718a0b06c200a46468268804f17bc02582db03c628ea001c025004e000c47a807311d100d600081b50ee2152413e84f504a60892001c007004e016418088b301be2424001852f006a061a001c1e30a0a2b145c183df170e000c17b4035800206d43b8803509f6187c23e882d050e313a02cc059121227a446f4059860222cc59b4027800e00940008027036a018402c88ea80c3001c0008027036a0094030805912350186013800700c2055c00081b511fe0cac29b81e7006a240a030c0d1000206d401288ff00b30cac0f380351921009e012802711ea17bc2828ad51bb1009e0138909139e237a013c02702ae234a013c6c1000e16fc19680268097000436d8006804f06fc0138a2101a2240c2828a770846011462a80630a39001e382800680330ad46388426800f012c00c80068097005456d8007804a001a019cc57063500c6193861f087a1e2451a8a8f073a023a016c02504ed005e0008673070609a46c0801707161a8c0e1401980320002012c025005a0004168810d0c420c44025402d8e0a00c4012862100020b443b7802d18e210f427b88010066276c3778e3109e6267a019ca2b05c500b60188033000200941688621009600b4079876f00b20584054823f14b222cc34589db03160184488895f124601ce2f7826480c3141445f8b1d129d0166213800105a21884025802d03220164016806080b3141402c8073120e0ef4481407384ca24640a788d48067000401282d10c42012c01680f301220a9404082c303fa0eac01940618c42149422182e30726023a018c0310002009416886210666012c01682130806284c4cf813104fa0184037c001035a0e0c1d082bf026e207a030c50500b201840378903122a0b646ec406f8a0a108c07581ff14ee274428c82650b0a142a030c91b04ca242202cc5ef1272108c18f4031800200941688621066600c4025c329177e01445204031806207f2019c621139607cc30381d702bd00c600080f301220094016821502ee188416884031426267c0d682bf050e1cc430a81ab03e6279a016c0010ede1a7c3398502804b1c140168031004a00041968771036a05942a48279167a20041c482350215009600a802d00620cb40c48025054a14140c281bf101d00c600a802d042a074c196802f882e0682016c00101e600540e98091003e174410a821d09860684188801503a6024400f85d1042a087426181a103120054048821d03a631c40c28bc905c60e4c17684671c25007e00f8015031200b40178015045600040188c1502fa157a018c01514960612017c01504ed00b600a801f04fe09da00fc001014a00540c4801503fa0b6413f821d03a61ed400f8c7103420a942988ac5005a2f7c37c841108aa1802016c6ff16f63774019401f802a09fc10e87b5030a0ad40698bc900da06841528ac519aa2bf428e8bdf03ca162c0a54015802a03cc000401b866e06bc06e812a802b1c1400f891112ca0004016801b005e257c5d68a111b76005447e401b8036007c48888e7005a00042278a510652025c02c402f803e006c0168061089d00b600f802d005e31c470e402f803e2444016895f12ca006c32a8a8d03ba2844491895710c2239c2a084171a3600bc6ee814d082a012a016c01b003e00c406089651222248c16c895710c22f7c01685ad1bb22dec0394031803e006c2278031003e239c4888a5100da)) (q (ReplayFast.packedGroup 6 0x16429b80d300c201ac0318d130072016402980f900de01440c880030096217c5b0403f80120cb4030806b00c6344c0988039809a020a016c11f010500460da8549008e17946de82f08013004408c8009027500ae286802a8023002401c802d0012002c38f858300d6004400480391c3a0264005871f0aee001c2df8e1d023e0e44190803f02fa0dbc029810101fe388c0024053800e0c8418d89cd0a5a0edc421403f800e31dc1cb810d03bd00460048039002200b60058721160a0da453089248023002419885830072002401f83310aee00442df8019005900fe6dd8b54805b002401c811f122a108c66f4019800e1de419084d50bd206b44ed81df01262dbc1be85c28023002c6b88a61016d00260048011007201ac2c189df180e210449281150a6e09ca008c03900220024016817d006e006435880cf0c2900660088039005a05f400c8037800e0c841b781f1139a024c07f86b3168100b601c80110012029400c85510216336c181812880330024319827500322592008c00909c600242208039005a004431985050b0600dc0508940806f160c28286c1006e007c1178a97122900b6003869f00120c84008877909aa326c67886490c96095403a84d119f1004601c842719b6160c391826d0a0a065408a8010801300b401c80091b5215dc08c809700ae0e840028dbd0bd2178c2a481b68033007c48e4009800e00b401c80190ca603b438f8577007e002409783a100a6076c19d4009800e00b401c81190032194c38f85771bd2015401f817d00120c84095831906de03fa01fc0070ca61c7c2bb872106c203b401f83a1022e02fc1854019823200b401c80e9003200242df8053074215dc056811f158e2592029c5bf00760464023822f072614b421780f5023e0442023c007066e15240da8b5f0085002601c806b01d602cc0048105019a07d41d5807b018e02d200cc00701d204640168039066a01f402385770e460d840048381070e060c18580a7059607b414180bd00a22da43e98242801300e438f806b01d600640598129020a0024689808913b205ba023c05302b6011c09983a1022e08d4042864a816703ac06d8191133602b638f86631239011e0ad804704fa15240da83a1022e1ad404280fc808f001c08c808f0852011c1c280a70a3e06bc06e82c502d604dc4cf40a7800e0e1403b830b05960a0c06c407d80aa0c5c216402d80fa1a7c36081190c6600b405686530e42034468880a6815b0464319815b0c92192c1bc8085074215dc39189df01a2029e00f8932805b01f40598039005a31fc11780a70ca6209c6888141124a235c4768a81027a293a053c07d016600e40168c7f045e1a7c0ad86490c960a541bc8085074215dc0c187230e3e277c128866d06e6249447680ad14460284283802a810b0a540428077049e09441ce899e810b0a5409b8cf9027100b608c8085005a12e2045c007135a022c10680a701b232b2059c07d023228a41e286210d3e184c5a0840315e631d454a839d0a4e063c06183a10236176c093407d807201f408c8633016604d432988270e3e05040718123128223f44738a4f0b2a04f64c78be90be218a2091c5770d82036c00f891511d62354289842309ae3272071c6c1023218cc09180e3003e033209ac07d0d3e1b0408c86330c92192c14a837903a20f4430d842f01f608bc07a801f0223250447e8dbb16c2239a00fc2e1003d03ee0038385066e0bfc06c80dd0b9903d648a88eb01ea235206dc0cd0322266a059c007064203a432986750e3e0e142bb812b0352284c049407d8d3e18842018af317962d0463a8a95073a030c17680db01f500763588119087a2f1469d878d04660f443258b1f094a0072036cc7100d900e603e8039065a36a402bc4b90cc602ca01cc039178a046421e8057027604643588247019f336c1e8868280af0464313838f027500e608884e3022201f402b803918e204d201cc07d022203b4329871f0aee1c841b0813d000e0cf4190832d011e04ac01c80cf139904f60038321025e0b9209dc58306610446035807d02220cb4075809986622cec0598d6701323432088cc71022204d6196822f00fa20c403580eb087a18f46b48919123a173c0e4816e8267001c1d08005017e04dc1bc830a822331c4117883101d201f4035832d01d6336c088812881d3001c190815b0041005e34f80170c9501f619689a500fa2f446d0407d826231c45e883310016038c6b48b93026603a4026403d800e187c190836f17960c9c03e8437007a0cea098c0070c3e0c841b7843d062204c2018cbd1006104ce52f88dc8263001c50982aa8253198c4a8410b9276223c49b4043800e06d419b8549025100de0358107020a00dc0218915107a042a096c597156104ae09783b4823f0eac170806b11362d244f2811e8247001c3bc81b5066e152415185e6823f19ac27241158a7601ac28285831a4210240648134822315f40f7410f85d6001a024c5370a760122083c3af020d0436345899c821714dc0084109840e37c2083c5bb0e7d03ee4138b4a80530b44310802880030004158406580020192079c00119e503be00082f281b7000406d404f8002013a076c0011c0103ae000813e81c3000407040e38002177a06fc0010581035600083b881a7000425340d180021782066c0010d5d032e0008d1c818f) (ReplayFast.packedGroup 5 0x1ac4d3811901961544027401d8a6e016200cc009000601a40008bc501060b8408c806b0032012c00f8073003a03cc5ca82bd012a02bc06080b106ce1b444cb8bb3092200aa00fc119001201ac638806f0a0a10f404182e10232026c37f8409019617c42a886b10f1a08cc03181f307a2119c4c889cb0c96039c1d480ed094a0f8403b804104b2118200cc1190c4e0e3c05c8094800700240008bc500d6046400980cb156a020a000c009000601a40008061013601ac6438019010602a417087e1113625f40468b930cd627943458163010e073c3e387dd0fca007c0dd8563090e071c1af401f85c201e40e3824d04be017c660401980d60024030800300d2000402c8c87060200645d78107010e1f74016807310d62b94031868b003e31fc025806f057a30ea016c00900c2000c0348001003200cc011c037014a05f200cc009000601a4000805900c2026c035803501a614dc00c807301462b94550868b003e012c0be82bd0c260f5c217817510e60e6a00fc007064608244df8bbf171e01440f480fe8033001c29b832101d2194c0768be9131e1f3c0eb80c50aee0bfc1c28379025602ec17840018012018400f80190012000c03480610622012c0358c87175e041c101850501360cb460a8063000203bc03785b10af22dac064858707c2078403840198012018400c801f823a020a00cc009000601a40358061190e026c18083110096006403980a315420af45ca89e507ae342c0ba8087039e080c0bc87dd0f3a162422a8b9d084a28bc02484930f9d0066034806b00c200d407480ed000e0c84188843d065a014c60a80190292023c18a81b9041e049200cc43d08fd000e360800900c2026c035800300e6028c00c805915ca2a8434580d30a6e00b43ad81070a0a035c0508d23003e13142ae8083052e0a34149828907a60d7c02580670df6008c527402d8012000c03980610146006402c80d30a6e00e42df802d0012000c03980610146006402c80d30a6e00e40358aa115ca001c2df868b00b231fc0378051007e012c310832307e231dc4df81090552063463a403f808a35d45fb8598807301ac030809b00c60864683804d010600e404a80cb06da29dc02d81028073001c035821915422b9436086331452131402582b317fa096c1e983d703ae01bc1b085c5064a066a00cc009000601cc030806b0e5a2b92001c0090d82018401f80590032013c282800301060b844cb801e8007016406985370a0a348c06a83030eb6263406980590d82026c03780510192000c02581a50e49006602c853701a6018401c85bf005a001c3bc832100320a8c2bb838101c214841c280aa8073))) (q (q (ReplayFast.packedGroup 4 0x40c283930a5a10bc5b0401d865a004402887790c420074168803f00661bc4377818313b606b433040118ef2005c0da85491aca179c27c8183005a0b3c5664007800200ac0038191023200140fe899b0121001e0228001002e00ac15280290076282410a869f003e186c5c780110042001c0d785230241008634f88271066192c1bc81d101f5004634f8021002200d441981d506f203ea00fc69f002e00141e886510c960de44138677005a00843b3801e80530114000821d005600a452f402b808a000410e858d17a20cc2002c02b000a0004022821d00620a94504821514de03a2018c09d0061011e02180e5061901160008080803700ac00240078036001a020c10f047900fe0788006807301fc00340378506001a01ac0d9000d00ce7218006805b0e14003402b8642001a010c0dd000d007e17f8006803b0cd40034019864a001a00bc337000d004617e80068017194c00b800a801f001c2a480110a4a060c22281eb041609f2004cba30c8e03e44ea808a800b001c01086a9088a2a4402981df01fe11cc5b7400385da00140ae88328003002400080030032007402c8bc501060b8408c806b003e01cc04f80f30a0a2f14041806900d601cc0f982e10232026c37f8409019617c4007824706ce0d94217842102260efc344401f8232) (ReplayFast.packedGroup 3 0x9434f86530ef2005401d8013012200140fe8043008e03dc0f986d719f20762004c001001a000c10e830300b90016022800319b601140008005042e00345e28a2900ca002c1528009008a000c2c18011845e2fea004c019001100160228005000f336c00140058002003401e81a10006006c181821c80070004003832d0342001410b801d008a0da468880450d3e000c1bc837f0ca6192c04284650741001e000800500ca085a002c001000e0cb40d08005054a004400ec215001a2982008c001003a08ac008822f065a068434f800306fe0dec1bc802d003e0e840c182cf0cee009c01b8a0d133e175c54a8526803f)) (q (ReplayFast.packedGroup 2 0x207410b4009800a01140008663065a297c10e4007808a00240038cda8013002400082a5000a0114003821303f604b4020872080130c440364007800a198c0224005800600040e940038002011400280030b06037a002c045000e0004022800d0d3e194c0048779002a0a94001858300220114000800d0012) (q (ReplayFast.packedGroup 1 0x2400280450002002c0008003000a01140d08d27043a001c0be803b054a08ac0118371001a06fc00f8aff074100360018549036a005c00780388017) (ReplayFast.packedGroup 0 0x1000a000c004802e8007000c000821480070114002866319b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471589 : (runProg 6 (evenMask 217) (s2471589,get4 s2471589 0) p2471589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h29 h42 h50 h52 h61 h64 h107 h111 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471589 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u1 Z1647 1),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z294 7),Z3961,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1103 70),Z1892,(R Z2800 u114 114)⟩,⟨⟨(R u107 Z519 107),Z4050,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1322,Z2061,(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u7 Z706 7),Z1500,(R u42 Z2334 42),Z3314⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,(R (R (R Z975 u28 28) u52 52) u148 148),(R u50 Z1705 50),(R u115 Z2680 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3981,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1146 71),(R u70 Z1938 70),Z2834⟩,⟨⟨Z574,Z4075,Z574,Z574⟩,Z1402,(R (R (R u42 Z2143 42) u58 58) u170 170),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z760,Z1540,Z2363,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3913,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1002,(R u115 Z1784 115),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z405 65),Z4007,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1186,(R u7 Z1974 7),Z2859⟩,⟨⟨Z633,Z4112,Z633,Z633⟩,Z1420,Z2242,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u1 Z795 1),Z1579,Z2436,Z3427⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3937,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1067 6),Z1849,Z2761⟩,⟨⟨(R Z472 u106 106),Z4028,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 (R u29 Z1229 29) 57),Z2022,Z2898⟩,⟨⟨(R u70 Z673 70),Z4162,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2287,Z3298⟩,⟨(R u50 Z858 50),Z1617,Z2479,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3749,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u115 Z933 115),(R u65 Z1670 65),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z301 71),Z3969,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),(R Z1903 u69 69),(R Z2805 u114 114)⟩,⟨⟨Z534,Z4058,Z534,Z534⟩,(R (R Z1346 u28 28) u155 155),(R u57 (R u42 Z2074 42) 57),(R u57 Z3000 57)⟩,⟨(R u71 Z723 71),Z1522,Z2339,Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3899,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,(R (R Z1743 u106 106) u114 114),Z2690⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3985,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R u70 Z1946 70),(R u115 Z2838 115)⟩,⟨⟨Z578,Z4094,Z578,Z578⟩,Z1406,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u122 Z3196 122)⟩,⟨Z771,(R u29 Z1545 29),(R Z2377 u106 106),Z3380⟩⟩,⟨⟨⟨Z163,Z3921,Z163,Z163⟩,(R u29 Z1019 29),Z1812,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u42 Z425 42),Z4011,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1198,(R u71 Z1988 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z642 6),Z4137,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1427,(R u107 Z2256 107),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R u1 Z808 1),(R Z1584 u93 93),Z2444,Z3469⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3943,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1074 6),Z1860,Z2767⟩,⟨⟨Z480,Z4032,Z480,Z480⟩,(R u57 (R u29 Z1235 29) 57),Z2033,Z2907⟩,⟨⟨(R u70 Z679 70),Z4166,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u29 Z1485 29),(R (R Z2300 u61 61) u173 173),Z3302⟩,⟨Z873,Z1622,(R Z2485 u111 111),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,Z1693,(R u115 Z2639 115)⟩,⟨⟨(R u71 Z310 71),Z3973,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),(R u6 Z1918 6),Z2810⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z4062,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,Z1354,(R u42 Z2124 42),(R u122 Z3090 122)⟩,⟨Z739,(R Z1528 u93 93),Z2343,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3903,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z988,(R (R Z1771 u43 43) u51 51),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z373 1),Z3991,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u70 Z1951 70),(R u115 Z2843 115)⟩,⟨⟨(R u29 Z596 29),Z4100,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1410,(R u42 Z2234 42),(R u122 Z3202 122)⟩,⟨Z778,Z1552,Z2385,Z3386⟩⟩,⟨⟨⟨Z189,Z3929,Z189,Z189⟩,Z1037,(R (R Z1824 u52 52) u164 164),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u42 Z434 42),Z4015,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1207,(R u71 Z2000 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z650 6),Z4143,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u29 Z1439 29),Z2266,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u65 Z824 65),Z1601,(R (R Z2459 u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3947,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R Z1875 u5 5),Z2777⟩,⟨⟨Z501,Z4039,Z501,Z501⟩,Z1286,Z2042,Z2911⟩,⟨(R u7 Z691 7),(R u29 Z1490 29),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3306⟩,⟨(R Z896 u114 114),Z1634,(R u57 (R u50 Z2496 50) 57),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,Z957,(R u42 Z1698 42),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3977,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R u6 Z1924 6),Z2821⟩,⟨⟨Z562,Z4069,Z562,Z562⟩,(R (R Z1371 u89 89) u123 123),(R (R (R u42 Z2138 42) u58 58) u170 170),(R Z3103 u123 123)⟩,⟨Z751,(R u29 Z1535 29),Z2353,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,(R u107 Z1777 107),Z2712⟩,⟨⟨(R u1 Z383 1),Z3999,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1176,(R u7 Z1965 7),Z2847⟩,⟨⟨Z613,Z4108,Z613,Z613⟩,Z1415,(R u42 Z2238 42),Z3231⟩,⟨Z787,Z1567,Z2396,Z3417⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3933,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1057,Z1833,Z2756⟩,⟨⟨Z450,Z4020,Z450,Z450⟩,(R u57 Z1220 57),Z2014,Z2894⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u29 Z1451 29) u61 61) u157 157),(R Z2275 u106 106),Z3294⟩,⟨Z847,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2473,Z3500⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3953,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1097 70),Z1883,Z2787⟩,⟨⟨(R u107 Z510 107),Z4045,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1294 u58 58) u154 154),Z2051,(R u57 Z2926 57)⟩,⟨(R u7 Z700 7),Z1494,(R u42 Z2330 42),Z3310⟩,⟨(R Z921 u51 51),Z1638,(R u50 Z2547 50),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u115 Z928 115),(R u1 Z1655 1),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z295 7),Z3962,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,Z1895,(R Z2801 u114 114)⟩,⟨⟨Z521,Z4051,Z521,Z521⟩,Z1339,Z2062,(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u71 Z714 71),Z1507,(R u42 Z2335 42),Z3315⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3895,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),(R u50 (R u42 Z1707 42) 50),(R u115 Z2681 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3982,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),(R u70 Z1940 70),Z2835⟩,⟨⟨Z575,Z4076,Z575,Z575⟩,Z1403,(R u107 Z2205 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z761,Z1541,Z2365,Z3375⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,Z1003,(R u115 (R u107 Z1786 107) 115),Z2729⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4008,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1187,(R u7 Z1976 7),Z2862⟩,⟨⟨(R u6 Z635 6),Z4132,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,Z2243,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z798 1),(R Z1581 u93 93),Z2437,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3938,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1069 6),Z1850,(R u50 Z2764 50)⟩,⟨⟨(R Z473 u106 106),Z4029,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u57 Z1231 57),Z2023,Z2901⟩,⟨⟨(R u70 Z674 70),Z4163,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u29 Z1482 29),Z2289,Z3299⟩,⟨(R u50 Z860 50),Z1618,(R Z2482 u111 111),Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3753,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u115 Z937 115),(R u65 Z1673 65),(R u115 Z2626 115)⟩,⟨⟨(R u71 Z302 71),Z3970,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),Z1905,Z2806⟩,⟨⟨Z538,Z4059,Z538,Z538⟩,(R (R Z1347 u28 28) u155 155),(R u57 Z2081 57),(R u57 Z3003 57)⟩,⟨(R u71 Z726 71),Z1523,(R u42 Z2340 42),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3900,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z984,(R (R Z1744 u106 106) u114 114),Z2691⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3986,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R u70 Z1947 70),(R u115 Z2839 115)⟩,⟨⟨Z579,Z4097,Z579,Z579⟩,Z1407,(R (R (R u107 Z2221 107) u111 111) u123 123),(R u122 Z3197 122)⟩,⟨Z772,(R u29 Z1547 29),(R Z2380 u106 106),Z3382⟩⟩,⟨⟨⟨Z164,Z3922,Z164,Z164⟩,(R u29 Z1022 29),(R (R Z1820 u52 52) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u42 Z428 42),Z4012,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1200,(R u71 Z1991 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z644 6),Z4138,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u29 Z1429 29),(R u107 Z2257 107),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z811 1),(R Z1586 u93 93),Z2450,Z3470⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3944,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1076 6),Z1866,Z2768⟩,⟨⟨Z486,Z4033,Z486,Z486⟩,Z1269,Z2034,Z2908⟩,⟨⟨Z682,Z4167,Z682,Z682⟩,(R u29 Z1486 29),(R (R Z2302 u61 61) u173 173),Z3303⟩,⟨Z876,Z1623,(R Z2486 u111 111),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1694,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨(R u71 Z311 71),Z3974,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),(R u6 Z1920 6),Z2814⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z4064,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,Z1356,(R u42 Z2126 42),(R u122 Z3091 122)⟩,⟨Z745,(R Z1531 u93 93),Z2345,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z989,(R (R Z1772 u43 43) u51 51),Z2700⟩,⟨⟨(R u1 Z376 1),Z3992,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1168,Z1952,(R u115 Z2844 115)⟩,⟨⟨(R u29 Z599 29),Z4101,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1411,(R u42 Z2235 42),(R u122 Z3203 122)⟩,⟨Z781,Z1553,Z2386,Z3388⟩⟩,⟨⟨⟨Z190,Z3930,Z190,Z190⟩,Z1043,(R (R Z1825 u52 52) u164 164),Z2753⟩,⟨⟨(R u42 Z437 42),Z4016,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1210,(R u71 Z2003 71),Z2887⟩,⟨⟨(R u6 Z651 6),Z4144,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u29 Z1440 29),Z2267,Z3291⟩,⟨(R u65 Z830 65),(R (R (R Z1609 u28 28) u64 64) u160 160),(R (R Z2460 u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3948,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1879,Z2781⟩,⟨⟨(R u107 Z504 107),Z4040,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2043,(R u57 Z2920 57)⟩,⟨(R u7 Z694 7),(R u29 Z1491 29),(R (R Z2327 u105 105) u125 125),Z3307⟩,⟨Z898,Z1635,(R u57 (R u50 Z2497 50) 57),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,(R u50 Z1699 50),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z315,Z3978,Z315,Z315⟩,(R u71 Z1139 71),(R u6 Z1925 6),(R Z2829 u51 51)⟩,⟨⟨Z566,Z4072,Z566,Z566⟩,(R (R Z1372 u89 89) u123 123),(R (R (R u42 Z2140 42) u58 58) u170 170),Z3158⟩,⟨Z752,(R u29 Z1536 29),Z2357,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R u115 Z1778 115),Z2713⟩,⟨⟨(R u1 Z386 1),Z4000,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1178,(R u7 Z1967 7),(R u115 Z2849 115)⟩,⟨⟨Z619,Z4109,Z619,Z619⟩,Z1416,(R u42 Z2239 42),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z789,Z1569,Z2398,Z3422⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3934,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1060 6),Z1839,(R u50 Z2758 50)⟩,⟨⟨Z453,Z4023,Z453,Z453⟩,(R u57 (R u29 Z1223 29) 57),Z2016,Z2895⟩,⟨⟨(R u70 Z667 70),Z4159,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R u29 Z1452 29) u61 61) u157 157),Z2276,Z3295⟩,⟨(R u50 Z849 50),Z1614,Z2474,Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3954,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1099 70),Z1886,Z2788⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2054,(R u57 Z2927 57)⟩,⟨(R u7 Z701 7),Z1496,Z2331,Z3311⟩,⟨(R Z923 u51 51),Z1639,(R u50 Z2548 50),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,Z929,(R u1 Z1658 1),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z296 7),Z3963,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R Z1900 u69 69),(R Z2802 u114 114)⟩,⟨⟨Z527,Z4054,Z527,Z527⟩,(R (R Z1344 u28 28) u155 155),(R u57 (R u42 Z2070 42) 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u71 Z717 71),Z1518,(R u42 Z2336 42),Z3316⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3897,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),(R u50 (R u42 Z1710 42) 50),(R u115 Z2682 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3983,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2836⟩,⟨⟨Z576,Z4090,Z576,Z576⟩,Z1404,(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z763,Z1543,Z2369,Z3376⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,Z1004,(R u115 (R u107 Z1789 107) 115),Z2730⟩,⟨⟨Z421,Z4009,Z421,Z421⟩,Z1194,(R u7 Z1977 7),Z2863⟩,⟨⟨(R u6 Z638 6),Z4135,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1423,(R u107 Z2254 107),(R (R Z3237 u61 61) u191 191)⟩,⟨(R u1 Z800 1),(R Z1582 u93 93),Z2439,Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3939,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1071 6),Z1851,(R u50 Z2765 50)⟩,⟨⟨Z474,Z4030,Z474,Z474⟩,(R u57 Z1232 57),Z2025,Z2904⟩,⟨⟨(R u70 Z676 70),Z4164,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u29 Z1483 29),(R (R Z2297 u61 61) u173 173),Z3300⟩,⟨(R u50 Z863 50),Z1620,(R Z2483 u111 111),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u115 Z939 115),(R u65 Z1679 65),(R u115 Z2627 115)⟩,⟨⟨(R u71 Z303 71),Z3971,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2808⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z4060,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,(R Z1348 u155 155),(R u57 Z2083 57),(R u57 Z3012 57)⟩,⟨(R u71 Z729 71),Z1525,(R u42 Z2341 42),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3901,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z986,(R (R Z1745 u106 106) u114 114),Z2692⟩,⟨⟨Z368,Z3989,Z368,Z368⟩,(R u71 Z1156 71),(R u70 Z1949 70),Z2840⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,Z1408,(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123),Z3198⟩,⟨Z775,(R u29 Z1549 29),(R Z2381 u106 106),Z3384⟩⟩,⟨⟨⟨Z187,Z3923,Z187,Z187⟩,(R Z1027 u5 5),(R Z1821 u164 164),(R Z2750 u125 125)⟩,⟨⟨(R u42 Z431 42),Z4013,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1202,(R u71 Z1994 71),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u6 Z647 6),Z4139,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u29 Z1430 29),(R u107 Z2258 107),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨(R Z814 u145 145),Z1587,(R (R Z2456 u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3945,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1077 6),Z1869,(R u50 Z2770 50)⟩,⟨⟨(R Z496 u43 43),Z4035,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1275,Z2035,Z2909⟩,⟨Z686,(R u29 Z1487 29),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3304⟩,⟨Z882,Z1624,Z2487,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R u42 Z1695 42),(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3975,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R u6 Z1921 6),Z2815⟩,⟨⟨Z559,Z4065,Z559,Z559⟩,Z1365,(R u42 Z2128 42),(R u122 Z3094 122)⟩,⟨Z746,(R Z1532 u93 93),(R u42 Z2346 42),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z990,(R u107 Z1774 107),Z2701⟩,⟨⟨(R u1 Z377 1),Z3997,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1172,Z1958,(R u115 Z2845 115)⟩,⟨⟨(R Z602 u5 5),Z4104,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1412,(R u42 Z2236 42),(R Z3208 u125 125)⟩,⟨Z784,Z1565,Z2390,Z3390⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3931,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1051 u69 69) u93 93),Z1828,(R u50 Z2754 50)⟩,⟨⟨(R u42 Z440 42),Z4017,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1212,(R Z2005 u111 111),Z2888⟩,⟨⟨(R u6 Z653 6),Z4145,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u29 Z1449 29) u157 157),Z2268,Z3292⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z1610 u28 28) u64 64) u160 160),(R (R Z2461 u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3949,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),Z1880,Z2782⟩,⟨⟨Z506,Z4043,Z506,Z506⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),Z2045,(R u57 Z2921 57)⟩,⟨(R u7 Z695 7),Z1492,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3308⟩,⟨Z900,Z1636,(R u57 Z2505 57),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z972 u28 28) u148 148),(R u50 (R u42 Z1701 42) 50),(R u115 Z2678 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3979,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),(R Z1926 u166 166),(R Z2832 u51 51)⟩,⟨⟨Z570,Z4073,Z570,Z570⟩,(R Z1373 u123 123),(R (R (R u42 Z2141 42) u58 58) u170 170),Z3178⟩,⟨Z755,(R u29 Z1537 29),Z2358,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,(R u115 (R u107 Z1780 107) 115),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u65 Z396 65),Z4005,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1181,(R u7 Z1968 7),(R u115 Z2850 115)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4110,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1418,Z2240,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z791,Z1570,(R Z2404 u43 43),Z3424⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3935,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1063 6),Z1847,(R u50 Z2759 50)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R u57 Z1225 57),Z2017,Z2896⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R u29 Z1453 29) u61 61) u157 157),Z2280,Z3296⟩,⟨(R u50 Z854 50),Z1615,Z2476,Z3505⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3955,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),Z1889,Z2793⟩,⟨⟨(R u107 Z513 107),Z4047,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u122 Z1315 122),Z2059,(R u57 Z2928 57)⟩,⟨(R u7 Z703 7),Z1497,Z2332,Z3312⟩,⟨(R Z924 u51 51),Z1640,(R u50 Z2551 50),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u115 Z931 115),(R Z1661 u161 161),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3964,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1113 7),(R Z1901 u69 69),(R Z2804 u114 114)⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,(R (R Z1345 u28 28) u155 155),(R u57 (R u42 Z2072 42) 57),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨(R u71 Z720 71),Z1519,Z2337,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3898,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z978,(R Z1742 u114 114),(R u115 Z2683 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3984,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),(R u70 Z1944 70),(R u115 Z2837 115)⟩,⟨⟨Z577,Z4093,Z577,Z577⟩,Z1405,(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123),(R u122 Z3195 122)⟩,⟨Z769,Z1544,Z2371,Z3378⟩⟩,⟨⟨⟨Z162,Z3916,Z162,Z162⟩,(R u29 Z1013 29),Z1799,Z2736⟩,⟨⟨Z424,Z4010,Z424,Z424⟩,Z1196,(R u7 Z1978 7),Z2869⟩,⟨⟨(R u6 Z641 6),Z4136,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1425,(R u107 Z2255 107),Z3246⟩,⟨(R u1 Z804 1),(R Z1583 u93 93),Z2442,Z3446⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3940,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1073 6),Z1852,(R u50 Z2766 50)⟩,⟨⟨Z477,Z4031,Z477,Z477⟩,(R u57 (R u29 Z1234 29) 57),Z2028,Z2906⟩,⟨⟨(R u70 Z677 70),Z4165,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u29 Z1484 29),(R (R Z2299 u61 61) u173 173),Z3301⟩,⟨Z866,Z1621,(R Z2484 u111 111),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u115 Z942 115),(R (R Z1687 u105 105) u113 113),(R u115 Z2630 115)⟩,⟨⟨(R u71 Z308 71),Z3972,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),(R u6 Z1915 6),Z2809⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z4061,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,Z1353,(R u42 Z2122 42),Z3052⟩,⟨(R Z735 u111 111),Z1526,(R u42 Z2342 42),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z987,Z1746,Z2693⟩,⟨⟨(R u1 Z370 1),Z3990,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R u70 Z1950 70),Z2841⟩,⟨⟨(R u29 Z590 29),Z4099,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1409,Z2223,(R u122 Z3201 122)⟩,⟨Z777,(R u29 Z1550 29),Z2384,Z3385⟩⟩,⟨⟨⟨Z188,Z3924,Z188,Z188⟩,Z1034,(R (R Z1823 u52 52) u164 164),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z433,Z4014,Z433,Z433⟩,Z1204,(R u71 Z1997 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z648 6),Z4142,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u29 Z1431 29),(R u107 Z2259 107),(R (R Z3262 u111 111) u123 123)⟩,⟨(R u65 Z821 65),Z1595,(R (R Z2458 u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3946,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1079 u150 150),(R Z1874 u5 5),(R u50 Z2771 50)⟩,⟨⟨(R Z500 u43 43),Z4036,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1277,Z2039,Z2910⟩,⟨(R u7 Z688 7),(R u29 Z1488 29),(R (R Z2324 u105 105) u111 111),Z3305⟩,⟨(R Z894 u114 114),Z1627,(R u57 (R u50 Z2493 50) 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,(R u50 Z1696 50),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3976,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2820⟩,⟨⟨Z560,Z4068,Z560,Z560⟩,(R (R Z1370 u89 89) u123 123),(R u42 Z2135 42),Z3095⟩,⟨Z749,Z1534,(R u42 Z2348 42),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z995,(R u115 Z1775 115),Z2704⟩,⟨⟨(R u1 Z379 1),Z3998,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1174,(R u7 Z1962 7),Z2846⟩,⟨⟨Z610,Z4105,Z610,Z610⟩,Z1413,(R u42 Z2237 42),Z3211⟩,⟨Z786,Z1566,Z2392,Z3412⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3932,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1054 u69 69) u93 93),Z1831,Z2755⟩,⟨⟨Z442,Z4019,Z442,Z442⟩,Z1213,Z2011,Z2890⟩,⟨⟨(R u70 Z661 70),Z4146,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u29 Z1450 29) u61 61) u157 157),Z2269,Z3293⟩,⟨Z845,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2472,Z3498⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3950,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),Z1881,Z2783⟩,⟨⟨(R u107 Z507 107),Z4044,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2049,(R u57 Z2922 57)⟩,⟨(R u7 Z697 7),Z1493,Z2329,Z3309⟩,⟨Z903,Z1637,(R u57 Z2506 57),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),(R u42 Z1704 42),(R u115 Z2679 115)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3980,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),(R u70 Z1935 70),(R u115 Z2833 115)⟩,⟨⟨Z572,Z4074,Z572,Z572⟩,(R (R Z1374 u89 89) u123 123),(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z758,(R u29 Z1538 29),Z2359,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1001,(R u107 Z1783 107),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u65 Z399 65),Z4006,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1184,(R u7 Z1973 7),Z2856⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4111,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1419,Z2241,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z792,Z1578,Z2435,Z3425⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3936,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1065 6),Z1848,(R u50 Z2760 50)⟩,⟨⟨(R Z469 u106 106),Z4027,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1226 57),Z2019,Z2897⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R u29 Z1454 29) u61 61) u157 157),Z2283,Z3297⟩,⟨Z856,Z1616,Z2477,Z3517⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3956,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1102 70),Z1890,Z2794⟩,⟨⟨(R u107 Z516 107),Z4048,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1316 u89 89),Z2060,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨(R u7 Z704 7),Z1499,Z2333,Z3313⟩,⟨Z925,(R u1 Z1644 1),(R u50 Z2560 50),Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471589 ok2471589)
