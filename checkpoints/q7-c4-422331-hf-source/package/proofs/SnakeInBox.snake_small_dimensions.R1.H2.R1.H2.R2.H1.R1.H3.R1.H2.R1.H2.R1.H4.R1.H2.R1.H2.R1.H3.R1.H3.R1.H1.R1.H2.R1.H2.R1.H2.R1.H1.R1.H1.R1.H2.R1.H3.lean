import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 548899) (lf 95509714816837451367415836) (lf 140203907735783) (lf 327687)) (node (lf 1543675923) (lf 14832738507) (lf 2089087) (lf 102264782405656)) (node (lf 53328528777241) (lf 136904298930329) (lf 3424553) (lf 131954818023496)) (node (lf 11745452199) (lf 1071984270166769830) (lf 3342703) (lf 11745452199))) (node (node (lf 581639) (lf 1441185969646010400) (lf 1657386792662171728) (lf 15301927012)) (node (lf 47832447049751) (lf 14966989007) (lf 141304224751857) (lf 15301640232)) (node (lf 55528894308389) (lf 1135030266232406172) (lf 3375425) (lf 15704342618)) (node (lf 1507509) (lf 131407546245323) (lf 3187075) (lf 1507509))) (node (node (lf 1417361) (lf 56630687883331) (lf 25233924184) (lf 1187880)) (node (lf 10604478619) (lf 8855378520966094717072) (lf 3482023) (lf 136351522422836)) (node (lf 126455515504774) (lf 1843297) (lf 3539273) (lf 138553766936676)) (node (lf 8120639543) (lf 132507057873125) (lf 12080021509) (lf 8120639543))) (node (node (lf 1302663) (lf 128106595147973) (lf 1024059) (lf 15302008932)) (node (lf 2214846487) (lf 53332287348809) (lf 3178773) (lf 12482953274)) (node (lf 1417261) (lf 195720318328900) (lf 3490145) (lf 139654889193596)) (node (lf 16644513944) (lf 9298240007368015970476) (lf 15436128358) (lf 16644513944)))) (node (node (node (lf 10872733828) (lf 4228341791) (lf 140203773485287) (lf 442375)) (node (lf 10182728842672787832836) (lf 15906513101) (lf 140203773386943) (lf 126454038577176)) (node (lf 725166411895472272) (lf 53332555817037) (lf 3375413) (lf 737366)) (node (lf 16040583343) (lf 136904835916005) (lf 3457393) (lf 16040583343))) (node (node (lf 1630343) (lf 5033746499) (lf 1657386792527724592) (lf 15704580202)) (node (lf 31338296188937) (lf 14966972615) (lf 1157564759124345056) (lf 16912449576)) (node (lf 1368103) (lf 53332690001999) (lf 3522881) (lf 17046683738)) (node (lf 34638307581975) (lf 129758144315562) (lf 3441021) (lf 34638307581975))) (node (node (lf 1679493) (lf 113263121064070) (lf 206716306915384) (lf 1187894)) (node (lf 4093911069) (lf 1810629) (lf 3178761) (lf 13422362678)) (node (lf 10920724715757726105608) (lf 12986944728738600452128) (lf 3424599) (lf 136354877866086)) (node (lf 3825639449) (lf 130307900350669) (lf 12482723845) (lf 3825639449))) (node (node (lf 1695903) (lf 8560262138234951729288) (lf 876635) (lf 15704662122)) (node (lf 6375858207) (lf 48934106505241) (lf 3408153) (lf 126456320278586)) (node (lf 7315365933) (lf 129757943210180) (lf 3391845) (lf 7315365933)) (node (lf 12752216218) (lf 62129856929895) (lf 16107217008) (lf 12752216218)))) (node (node (node (lf 303109) (lf 8523341879) (lf 140203773485231) (lf 13422878792)) (node (lf 810733705035423876) (lf 5436465223) (lf 1153061708313116862) (lf 139648178307096)) (node (lf 2617548835) (lf 68725987057693) (lf 3522869) (lf 15704342614)) (node (lf 7583703081) (lf 136904835915977) (lf 3252619) (lf 7583703081))) (node (node (lf 79791760533807327459983364) (lf 11953832472922519257092) (lf 141303419347177) (lf 16644104312)) (node (lf 84628054252200188107194376) (lf 53331750412361) (lf 3187075) (lf 109963242962996)) (node (lf 56628003282983) (lf 52232909938767) (lf 3342661) (lf 131956428636256)) (node (lf 11437260579666835849238) (lf 68727060930667) (lf 1089543) (lf 11437260579666835849238))) (node (node (lf 253969) (lf 40136939708425) (lf 136904835801273) (lf 13422960712)) (node (lf 6241624093) (lf 52232641372183) (lf 3178765) (lf 15301640246)) (node (lf 129204227498147) (lf 123709890896033) (lf 3391835) (lf 136355146301546)) (node (lf 66524279119897) (lf 139104396091621) (lf 1089622) (lf 66524279119897))) (node (node (lf 139273) (lf 129206509478091) (lf 8389369917) (lf 16644186232)) (node (lf 10671579287) (lf 66526963769369) (lf 3522841) (lf 138550948364346)) (node (lf 129754184655018) (lf 129757943210180) (lf 3359079) (lf 129754184655018)) (node (lf 4094124077) (lf 69826572574823) (lf 16912523388) (lf 4094124077)))) (node (node (node (lf 1613957) (lf 139650795946142) (lf 9372026984762097385646) (lf 1106010)) (node (lf 30238650343447) (lf 6375989319) (lf 141304359002337) (lf 13422362664)) (node (lf 55528088969251) (lf 139103322218701) (lf 3506487) (lf 17046683734)) (node (lf 33538661720085) (lf 136905372803273) (lf 3449251) (lf 33538661720085))) (node (node (lf 237585) (lf 1630279) (lf 9445818464107209818288) (lf 17046757502)) (node (lf 7969822186296669536392) (lf 62127843418185) (lf 3326211) (lf 125356405981236)) (node (lf 56628540203047) (lf 140202833862863) (lf 3375433) (lf 126459138850916)) (node (lf 31339772813337) (lf 62129722662957) (lf 10200743941) (lf 31339772813337))) (node (node (lf 9961593105864873607174) (lf 12101460473106039095364) (lf 136904768684216) (lf 1187930)) (node (lf 14832345243) (lf 1540279456911376406) (lf 3293453) (lf 16643981366)) (node (lf 129205167055019) (lf 9445746397715736690848) (lf 3342687) (lf 138554572243056)) (node (lf 66524279021593) (lf 139104396091565) (lf 15033475168) (lf 66524279021593))) (node (node (lf 1187977) (lf 6241755205) (lf 17181941996) (lf 17046839422)) (node (lf 14966579351) (lf 16711885001) (lf 3227941) (lf 123158724870216)) (node (lf 7449468967) (lf 196819494158374) (lf 3506535) (lf 7449468967)) (node (lf 4094074909) (lf 69826438324327) (lf 1105937) (lf 4094074909))))) (node (node (node (node (lf 9518817198302440767492) (lf 1564735) (lf 132507192058031) (lf 1105960)) (node (lf 1812127763) (lf 15906480331) (lf 69826438225983) (lf 109961363914776)) (node (lf 6509830173) (lf 136903761928345) (lf 3457321) (lf 136352864600136)) (node (lf 12819226795) (lf 127558852591782) (lf 3375473) (lf 12819226795))) (node (node (lf 1122439) (lf 1441185969377509408) (lf 1657386792662171696) (lf 15435874311)) (node (lf 10201784454) (lf 13893198023) (lf 141304224751841) (lf 15704342568)) (node (lf 55528894341157) (lf 1826911) (lf 3408193) (lf 16107044954)) (node (lf 12349513876) (lf 131407546245291) (lf 3219847) (lf 12349513876))) (node (node (lf 1679505) (lf 56630687948871) (lf 25233924152) (lf 12080021521)) (node (lf 12483526811) (lf 8855446076609906966672) (lf 3514795) (lf 138550545711156)) (node (lf 26940786663461) (lf 53332555735073) (lf 3391821) (lf 139653278580836)) (node (lf 66524279136297) (lf 139104396091627) (lf 12080685108) (lf 66524279136297))) (node (node (lf 1433735) (lf 128107668906183) (lf 1040491) (lf 15435874321)) (node (lf 4228128799) (lf 66526963769431) (lf 3227925) (lf 12482986042)) (node (lf 3288703013) (lf 195720318328868) (lf 3514795) (lf 3288703013)) (node (lf 1531963) (lf 9298226494919463764140) (lf 15704342533) (lf 1531963)))) (node (node (node (lf 1089541) (lf 8523341883) (lf 131407411994831) (lf 1105974)) (node (lf 10537345173) (lf 15906480325) (lf 140754603065566) (lf 128653061865496)) (node (lf 1008894837821505680) (lf 68725987057755) (lf 3391797) (lf 15033172054)) (node (lf 7583703087) (lf 128108608659657) (lf 3482023) (lf 7583703087))) (node (node (lf 1122313) (lf 1613893) (lf 132507192107241) (lf 16107044871)) (node (lf 84628054252200188107210772) (lf 16040714439) (lf 1157564758855909600) (lf 17046683688)) (node (lf 30239321546787) (lf 69825498701911) (lf 3547567) (lf 125359358771296)) (node (lf 1396149973103861798) (lf 130857655943338) (lf 3359103) (lf 1396149973103861798))) (node (node (lf 1417373) (lf 126457663250566) (lf 141303956185305) (lf 12482723857)) (node (lf 6241394717) (lf 1613973) (lf 3227913) (lf 704566)) (node (lf 10920724719606218145800) (lf 12986944728738332016672) (lf 3473751) (lf 138553901154406)) (node (lf 8120639541) (lf 130307900350637) (lf 12483338298) (lf 8120639541))) (node (node (lf 1695919) (lf 8560262142083443769480) (lf 876603) (lf 16107044881)) (node (lf 10805829787) (lf 66526426882073) (lf 3424537) (lf 128655343566906)) (node (lf 11879686315) (lf 15839592677) (lf 3424613) (lf 11879686315)) (node (lf 12550750362) (lf 69826572574827) (lf 16643981317) (lf 12550750362)))) (node (node (node (lf 565253) (lf 140200551866543) (lf 140203773452495) (lf 704519)) (node (lf 1237015) (lf 6376005711) (lf 140203706269886) (lf 12080021544)) (node (lf 11476983971) (lf 12839366271999406604316) (lf 3359031) (lf 16107044950)) (node (lf 97318457409680) (lf 136905372803301) (lf 3375481) (lf 97318457409680))) (node (node (lf 79791760605864921497911300) (lf 15369576645) (lf 9445818464107210014928) (lf 16912449543)) (node (lf 6789122479188201341064) (lf 62127843434569) (lf 3195139) (lf 12080300084)) (node (lf 56628540153895) (lf 69825364451415) (lf 3162439) (lf 136354475212896)) (node (lf 1515577) (lf 68726792478821) (lf 1187845) (lf 1515577))) (node (node (lf 385041) (lf 44535120453641) (lf 140754200363224) (lf 704529)) (node (lf 85837127663781805736280084) (lf 1540282755513507910) (lf 3195149) (lf 15435874358)) (node (lf 129205167038635) (lf 9445746397716005191888) (lf 3195229) (lf 138554169589866)) (node (lf 3825541145) (lf 132507057823949) (lf 737285) (lf 3825541145))) (node (node (lf 270353) (lf 13826097355) (lf 1711436585126035516) (lf 16912449553)) (node (lf 12819095707) (lf 15101272265) (lf 3391773) (lf 139650460008506)) (node (lf 3288719399) (lf 1892455) (lf 3408231) (lf 3288719399)) (node (lf 4094124061) (lf 62129856897103) (lf 17046683653) (lf 4094124061)))) (node (node (node (lf 73735) (lf 4228358193) (lf 1974385) (lf 15033171975)) (node (lf 47830836387863) (lf 7449731143) (lf 141304358969585) (lf 704552)) (node (lf 55528357404707) (lf 139103322218653) (lf 3522871) (lf 15033172058)) (node (lf 1387141674337476644) (lf 1080992019110461640) (lf 3473785) (lf 1387141674337476644))) (node (node (lf 368657) (lf 47833655337027) (lf 9445818464106941382832) (lf 10200743953)) (node (lf 7969822190145161576584) (lf 62128917192781) (lf 3350935) (lf 126455917625396)) (node (lf 88859811084653856798556166) (lf 140202833862815) (lf 3424585) (lf 128658162139236)) (node (lf 66524279136309) (lf 68727060930605) (lf 10201636888) (lf 66524279136309))) (node (node (lf 1302673) (lf 12101460469257547055112) (lf 1040509) (lf 15033171985)) (node (lf 10805813397) (lf 12617996333166656798742) (lf 3162383) (lf 16912449590)) (node (lf 129205167022243) (lf 9445746396616225063072) (lf 3375457) (lf 139654083887216)) (node (lf 136901614280857) (lf 139104127590605) (lf 15301640197) (lf 136901614280857))) (node (node (lf 1319057) (lf 7315628109) (lf 17181941980) (lf 10200875032)) (node (lf 14966841503) (lf 14564270233) (lf 3162407) (lf 125357748158536)) (node (lf 7449600047) (lf 1612349146650951718) (lf 3539303) (lf 7449600047)) (node (lf 8389107765) (lf 110621361574202983892762670) (lf 1187975) (lf 8389107765))))) (node (node (node (node (lf 1335429) (lf 4228341815) (lf 140203907735759) (lf 12080021511)) (node (lf 1220629) (lf 14027432133) (lf 1720444884026638398) (lf 10201284632)) (node (lf 6509830169) (lf 12765570287955624935450) (lf 3506473) (lf 138551887888456)) (node (lf 12819226791) (lf 130857387475110) (lf 3408241) (lf 12819226791))) (node (node (lf 1237127) (lf 1441184869865881632) (lf 13577312605488510795824) (lf 15436144742)) (node (lf 10604437638) (lf 14966972619) (lf 141304224686305) (lf 16107044904)) (node (lf 88253503491431971867082756) (lf 53332690034775) (lf 3440961) (lf 16643981402)) (node (lf 12349513876) (lf 130857723322570) (lf 3391869) (lf 12349513876))) (node (node (lf 1286277) (lf 98531217785703672605851654) (lf 206716306915384) (lf 12080783412)) (node (lf 12483543195) (lf 1810649) (lf 3547567) (lf 139650057355316)) (node (lf 89462576903014139050622984) (lf 12986944728738600517712) (lf 3359063) (lf 128658296356966)) (node (lf 66524279136281) (lf 132507057873069) (lf 442373) (lf 66524279136281))) (node (node (lf 1695879) (lf 7969930299079227113608) (lf 1040475) (lf 15436226662)) (node (lf 4228112407) (lf 53332287348761) (lf 3277077) (lf 123157785346106)) (node (lf 4094042157) (lf 1603340847750348836) (lf 3539297) (lf 4094042157)) (node (lf 104466155389082) (lf 9298240007367613317292) (lf 15704563818) (lf 104466155389082)))) (node (node (node (lf 73733) (lf 4228309039) (lf 131407411994799) (lf 12483354682)) (node (lf 12147957909) (lf 15906611405) (lf 140754603065534) (lf 131951596797976)) (node (lf 1008894837821472912) (lf 53332555816989) (lf 3424565) (lf 15301640278)) (node (lf 3288703017) (lf 136905372803303) (lf 3506545) (lf 3288703017))) (node (node (lf 40134926082057) (lf 55530236715075) (lf 141303419363561) (lf 16107233392)) (node (lf 84628054252196339615170568) (lf 16040845519) (lf 1157563659344281824) (lf 12080037940)) (node (lf 56627600613411) (lf 53332690001951) (lf 3178821) (lf 126458870415456)) (node (lf 1396149973103861782) (lf 1941613) (lf 3383707) (lf 1396149973103861782))) (node (node (lf 1679517) (lf 1646665) (lf 141303956185273) (lf 12483436602)) (node (lf 4093878293) (lf 14832672917) (lf 3260681) (lf 737334)) (node (lf 10920724719606218129416) (lf 12986944727638820388896) (lf 3490135) (lf 139653412798566)) (node (lf 31339638497305) (lf 139104127639757) (lf 13422862408) (lf 31339638497305))) (node (node (lf 927837191354318982) (lf 8560262142083443753096) (lf 745531) (lf 16107315312)) (node (lf 12819112095) (lf 66526963769417) (lf 3473689) (lf 131953878499386)) (node (lf 15906218155) (lf 15571132612) (lf 3457381) (lf 15906218155)) (node (lf 104466155389082) (lf 62129856929871) (lf 16644087928) (lf 104466155389082)))) (node (node (node (lf 1122437) (lf 140200551866527) (lf 140203773452463) (lf 1106006)) (node (lf 30238247673875) (lf 7449747535) (lf 141304359002361) (lf 442408)) (node (lf 11409866915) (lf 16980386013) (lf 3424567) (lf 16643981398)) (node (lf 131953275027600) (lf 132506789388489) (lf 3408249) (lf 131953275027600))) (node (node (lf 684626317392527492) (lf 15369609413) (lf 9445818464107210014896) (lf 16912539772)) (node (lf 7969714099905612644488) (lf 62128917192783) (lf 3219847) (lf 12080332852)) (node (lf 56628003266595) (lf 52232909938719) (lf 3211591) (lf 138553498501216)) (node (lf 3825655861) (lf 68727060930661) (lf 1089553) (lf 3825655861))) (node (node (lf 647185) (lf 44535120437257) (lf 140754200363192) (lf 1187926)) (node (lf 10805813403) (lf 12617996333166656798742) (lf 3244301) (lf 15704342582)) (node (lf 102816082649251) (lf 8302034753247350751392) (lf 3277149) (lf 139653681234026)) (node (lf 8120639529) (lf 132507057823917) (lf 1089626) (lf 8120639529))) (node (node (lf 401425) (lf 5436448837) (lf 141304224653533) (lf 16912621692)) (node (lf 14966579355) (lf 16711950553) (lf 3178789) (lf 13422477384)) (node (lf 4228259887) (lf 196819964190790) (lf 3424615) (lf 4228259887)) (node (lf 8389107771) (lf 62129856897071) (lf 17046741118) (lf 8389107771)))) (node (node (node (lf 188423) (lf 4228259873) (lf 62129856946257) (lf 15033491552)) (node (lf 47832447000599) (lf 7449862223) (lf 141304358969569) (lf 737320)) (node (lf 29140078370853) (lf 16980353229) (lf 3277117) (lf 15301640282)) (node (lf 1387141674337476628) (lf 1117024664621449416) (lf 3506553) (lf 1387141674337476628))) (node (node (lf 630801) (lf 47834058006599) (lf 9445818463007429755056) (lf 10201735192)) (node (lf 7969822190145161560200) (lf 62128917192777) (lf 3416479) (lf 128654940913716)) (node (lf 127005338427555) (lf 123160269275294) (lf 3457353) (lf 131956697071716)) (node (lf 3825655849) (lf 68726792429613) (lf 327685) (lf 3825655849))) (node (node (lf 1433745) (lf 12101460473106039095304) (lf 1024107) (lf 15033573472)) (node (lf 14832378013) (lf 1540282755446259734) (lf 3211535) (lf 17046683702)) (node (lf 837765199746654370) (lf 1876069) (lf 3440993) (lf 138555109113976)) (node (lf 12416614552) (lf 139104127590573) (lf 15301910628) (lf 12416614552))) (node (node (lf 1450129) (lf 100344827939109294114947140) (lf 16980476124) (lf 98966247473176)) (node (lf 1318945) (lf 16711884953) (lf 3375401) (lf 126457259802696)) (node (lf 11879702699) (lf 130857454854342) (lf 3309933) (lf 11879702699)) (node (lf 8389107757) (lf 132507192090855) (lf 10200743943) (lf 8389107757))))) (node (node (node (node (lf 1335431) (lf 4228341807) (lf 140203907735727) (lf 12080701492)) (node (lf 29138736029715) (lf 14832771277) (lf 141304358887647) (lf 123155503644696)) (node (lf 123705863938201) (lf 1810525) (lf 3522857) (lf 139651399532616)) (node (lf 16040452263) (lf 132506789404901) (lf 3441009) (lf 16040452263))) (node (node (lf 1368199) (lf 4765294659) (lf 1657386792661942320) (lf 15704342535)) (node (lf 1253401) (lf 16040714443) (lf 141303956250849) (lf 16643981352)) (node (lf 88255274378863047984037892) (lf 69825498701915) (lf 3473729) (lf 16912449626)) (node (lf 1482900) (lf 130857723322538) (lf 3416479) (lf 1482900))) (node (node (lf 1417349) (lf 127007486189767) (lf 206716306915384) (lf 442385)) (node (lf 1286173) (lf 1777813) (lf 3383707) (lf 12482723894)) (node (lf 10920724719606218145828) (lf 12986944728738600517664) (lf 3408215) (lf 131956831289446)) (node (lf 3825639465) (lf 139104127639781) (lf 1089590) (lf 3825639465))) (node (node (lf 1433759) (lf 8560226109437932765320) (lf 1040443) (lf 15704342545)) (node (lf 6375596055) (lf 66526426882121) (lf 3375385) (lf 125356808634426)) (node (lf 4094009381) (lf 195719848296484) (lf 3375461) (lf 4094009381)) (node (lf 12752216234) (lf 1957999) (lf 16107044869) (lf 12752216234)))) (node (node (node (lf 172037) (lf 4228309023) (lf 140203773485263) (lf 13422362631)) (node (lf 12147990677) (lf 1695823) (lf 140754602934462) (lf 138548666662936)) (node (lf 1335331) (lf 68725987057741) (lf 3473717) (lf 15435874390)) (node (lf 7583703085) (lf 132506789404873) (lf 3539313) (lf 7583703085))) (node (node (lf 79790579942186610048679940) (lf 55530505183301) (lf 132507192074449) (lf 16643981319)) (node (lf 84628054252200188107210760) (lf 1712209) (lf 3162371) (lf 102266661453876)) (node (lf 30239724216359) (lf 69825498701903) (lf 3195205) (lf 128657893703776)) (node (lf 1396146674501730326) (lf 62129722712165) (lf 1105925) (lf 1396146674501730326))) (node (node (lf 918828892453732484) (lf 44535120453701) (lf 141303956054201) (lf 13422362641)) (node (lf 6241361941) (lf 120960776175764) (lf 3326217) (lf 15033172022)) (node (lf 102815948431523) (lf 141302345490649) (lf 3539287) (lf 131957099724906)) (node (lf 66524279119913) (lf 139104127639725) (lf 704517) (lf 66524279119913))) (node (node (lf 1187857) (lf 1663051) (lf 2072701) (lf 16643981329)) (node (lf 14966595743) (lf 53332287234073) (lf 3490073) (lf 136351925076026)) (node (lf 15906250925) (lf 15839568068) (lf 3539301) (lf 15906250925)) (node (lf 4094124085) (lf 62129856929839) (lf 16912449541) (lf 4094124085)))) (node (node (node (lf 1220741) (lf 105015844126878) (lf 8855513644349823500462) (lf 737287)) (node (lf 47830433718291) (lf 5302214727) (lf 141304359002353) (lf 12482723880)) (node (lf 29139809902627) (lf 15101304989) (lf 3473719) (lf 16912449622)) (node (lf 1482805) (lf 136904835899593) (lf 3424633) (lf 1482805))) (node (node (lf 900799099506311300) (lf 1026932878649892996) (lf 8892402629997261095088) (lf 17046683655)) (node (lf 7969822190145161576596) (lf 53331750395977) (lf 3227907) (lf 123157382692916)) (node (lf 56628540137507) (lf 105785658228184424664121374) (lf 3342663) (lf 139653010145376)) (node (lf 31339772813353) (lf 62129722662989) (lf 1187973) (lf 31339772813353))) (node (node (lf 647215) (lf 48933166948361) (lf 140754200232120) (lf 737297)) (node (lf 10537361557) (lf 1540282755513507862) (lf 3260685) (lf 16107044918)) (node (lf 129204361715875) (lf 9445746397716005191840) (lf 3318163) (lf 136355548954736)) (node (lf 8120639513) (lf 139104396091597) (lf 15033171973) (lf 8120639513))) (node (node (lf 663569) (lf 6241787981) (lf 140754468831452) (lf 17046683665)) (node (lf 12819095703) (lf 15101272217) (lf 3195173) (lf 13422510152)) (node (lf 4228243495) (lf 196819964190758) (lf 3457383) (lf 4228243495)) (node (lf 4094074925) (lf 69826572574799) (lf 1187847) (lf 4094074925)))) (node (node (node (lf 319495) (lf 1441185969646010416) (lf 62129856716849) (lf 15301640199)) (node (lf 47832446984211) (lf 14027448519) (lf 141304358904033) (lf 15033172008)) (node (lf 55528357437477) (lf 16980353181) (lf 3350935) (lf 15435874394)) (node (lf 1387139475112755220) (lf 1925227) (lf 3539321) (lf 1387139475112755220))) (node (node (lf 9887797121271134814212) (lf 56630687899719) (lf 2039929) (lf 327697)) (node (lf 1269787) (lf 132506252353737) (lf 3449251) (lf 131953475846196)) (node (lf 95668720124038) (lf 139652943691934) (lf 3490121) (lf 136354743648356)) (node (lf 3825655833) (lf 110016824868412175078228012) (lf 1089576) (lf 3825655833))) (node (node (lf 1695889) (lf 12101460473106039078920) (lf 1024091) (lf 15301640209)) (node (lf 990879889489084564) (lf 1777753) (lf 3326223) (lf 109963645616186)) (node (lf 1053937981860438178) (lf 59930162274341) (lf 3473761) (lf 139654620758136)) (node (lf 16644513972) (lf 8855504637150434525356) (lf 15435874309) (lf 16644513972))) (node (node (lf 1712273) (lf 13758980293) (lf 140754468831452) (lf 10200989720)) (node (lf 6509830175) (lf 136904298930377) (lf 3408169) (lf 128656283091016)) (node (lf 12819243183) (lf 130857454854310) (lf 3285391) (lf 12819243183)) (node (lf 8389107741) (lf 140203907735787) (lf 10201653272) (lf 8389107741))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20dc169485585c61952429c65910a60ffc42048538cb221462348668909f0f44294484d875e0d8a425c09d037e201c1088811035902b633483af015a0d8a3ffc3e708021ffa424c23f05b1211e1c38368908b09740168640908708fc2bbc2d30a96162c2bb83748ad3164c2d68545064a15a2420c4650cf107460e88446897f12fc22445618ac61582415c07b00f2076c17e882a907f08fc16984c18a9613042bb8378907b04144038837068d20a641480b4898f131c2214831906220ee33a883988be196241bc7cb0ab520d62bb84c10a2e06aa419c1c1088510e633483ff087120c602f805b062a0cf2417c45b0cf120b62d685829057023405e4829859a0992413c3e906e920961768823097e1102411c2bd05da0d1240fc203103e108a410c3ad08f1207e1f3848c901f0bc440741e183be02340f0481d82420d8a40dc38d08752066320881782660dda40ac2bd068914562cc8514902716642ba48118a9a158c28c480f83ae20360828445068e12fe25f8596901706440a548098f96164a403c09d05ad201603f807d07fe0f0c21c48038322108a400c66908ba19d23ffc7ed0cc91ff63c783628ff71fec33445698ad20b5a3f2c1050fc91fee23186788a53125c23c44c5898a14a2277c2fd0c7912f615e8428815b0b7c05684bd0b2a111c263c1c10c91130e1fc8376815b19040908645015a0f8e2b6863c815b19040908645034e0f8c33882df0caa190426381b3088e167426184ef010a02b42b4c09d0c9102b60d982df015a02ac016865105e6041432e4513875a11f2268c13306f1131e3208121087b068432243e38c820484322856907c610f40d044518a2616b4273443d8cd2113c228836100fe01f41d683af08790f8e1f182f90ca10f8e32a8641024219141ae82df00fa0bd417e865d0c7a00b43fd866d034206cc227845107c6192404e8105015e139c2638513035e06b409982110cca134433c47fb8c820bf431e802d05ea197432a835f0242191416f82bd034204140d98649013a064405784290f671ecc27547f9875e0d82259c5a30965134e26980588fef059c0b182248fe708fc15e84210b061dae2d6876a8fe303fc10782228fd707bc11047a3839607bc0cd44d180fe01f424b87a28963134401f44af896212ba3ddc23f05a510f621e866c8b7b1edc1b1450b88f611e418f83d68807100c21d43e38082010c03f83e3087906a60d4850a8a230e3c1bf44df8a22137c22145b9839611121a8c351059d14f62c5853c828b16e40a285bd038617122f9c011001e1eec22245b98b7217040a28011001e1eec22145cf82520e122dcc5cf0b7215b604681a6889708cc16741458fd617ac2e785b9028a0044007844b05fa15b42f3c1db08ad112e17e8452828b17ac008800f028a112c2b6c5c1033e142c2b6850e889717ac22581448adb12f426084ff0ada1fc42f387f30b7905162f585cf0b721fd42f585cf0b720044007800d03b617042e285bd033e142c25e84ff0a4605142f9845b0bde12843f385e68fd717140de85bc8f9b0ffc3cb41a98b4e13fa0a2c011001a126c2f38191028a06a424a87eb043d15262cc85488f9716b42a2444b889617142e785b903b6024c2d985af001616f404680b9006e0e443e687ca8feb0bf422c47f3802200343f3c19102991f2e1cb87e70f951fc61c987ae8fcf1f9c2ed47ef862a11ea3f6c23f06e91fae0fd85ee89bf13142cf44bb80b212ec26f47e98446107c1a547e5857a0d2a3d7c7e50bb5173e3d785ce8fcf1f8c3f24507898a141a280c5990a010cbe19784848fcb004c008836687b308cc1b443d787ae0f623f1c7d709fd1f86209848a8fbf061403644bf897e15723eec38d08a51f6e3ec85228f97004400687ca8fb3169c28547d78b4e15a21ecc3d9009d1f563b684fc8fa7158c27747d184660db2290c5130b5a14823e7c5970b3214923e6c1330bbd1f2e0a485bc8f93166c3e3c78706ed140e26085028f8b0c5424c847a8f870f7402747c1880212322d2c5a70b491ec63d885028f7f0f9c1bf47bd898a14423ddc5950b4e142c0cf47b98946115a3dbc7810a1d1ea63d4825a8b5716b42d547b58b2e1ece2cc85868f63162c2cd47af813a17123d6c23304d91eae1c484528a7f130c29f47a98a7a13042cd84488f4f0f1c23c47a585f2114a198c33104860b4a3d1c40108751e363c6850a8f43129c229479f8b5a15c20d1c08d03b6068a3cec49d0602115a1eac36d06d60a2c1ea804e8f330aac3cc479b82b60eaa3ccc18900d91e5e24d848a8eef1ddc39784690e351e561f4872c8f2706d40c8813302420ddc3c8c1470ae216b427e478f8ad21e362d385948f0b028404f87848f1706ac1bb87898a2e1e1e2c585768f0b04dc09c87678ece000a3c1c45f0e351dde3bb815b0c3b18742ec80088f0313042b6477f813a06b23bec13303551dee18e804e8eef07ac3bb87330bb2187400481e704061b3c0e084430b26131c289877989ba06aa3bbc1e701e61c6c060846508be036439b87350eeb125423d44dd82520452269c4dd096b00fc25a84d28ee70fa41bb44af895e000a3b8c003007e12bc2d084d08edf06ac2c9876d8b5a144a3b5c57106e91da61e783cd009d1d9e02c84b30b4613723b2c4dd00b1069604681a48deb1d9438582ed0de91d9617182e70df11d8e0e081cb0d59) (q (ReplayFast.packedGroup 6 0x1c2d745b98b72171215bc30f056d228e04082d69143097c327489f822e1dc2041c08305ad0a6e14d82d2913b0c1c23d489b82661ab20aec11302b9226603880750299225e18187c684fb0edc15d827c912b00b412f44df89be066a449c12106c9198e331862309a5224608280ae91130fa44014131870e2222096c131025a1d9a447c309056d22363b18442856f0adc1a2488b8396110a444c3d106d5221e0c8821e910b04740cd48838a6614b2440c1910bb9130e09984c290ff1d3c15e86fe90fb08ac1b6487b878e0daa43cc39306d521de0c881c7043d0aae155824890eb0e241be4873832212f2438c763088911561c6845490df1da423c486d857a09723e3c39108a5196603b80730695175632c80070a8514de0c885d4852f119c23687288007008414b8245000614da3ccc1330f8d1e5635a83250d6517c60f785f08d2b119c23286e28cff19fc34a871b06661c2a34ac32706561c2233fc7370e320c94394463985760ad42694635813a0b6a0e2c1c50d2a076433f41c5838a070c33d40f581ea030209ec13d070918c6230845d0dd518b622f845d0e4118a615e802d04b91896355874d09a21b72216c42d08620e9207cc0f9014918863ca872e806f01e401b46198c321a540df867a8c33074c0de867e8c2b1a1404e86cc8c23017c02d833c8c1b117c23086e282d705ac1d3460b8c3a0b8c2e546078a860c2c30e46038052009c1c245ff874a17841f245fb85f217e61c884588be3071c090819a8bdb08140de821e8bcb0be41cb84588bc30e940b683aa8bbb04140e982248bab08140de813303561486290821e801317a400445cb8ba2180a2dfc5c70bfd16de2f885fa8b5f17b42fc45a78bea16ba2d1c5e50b4d16862e685a28b23170c2d0457f8b7616422b1c5e10afd154e2ee85628aa316fc2a9454d8b9615422a1c5d50a9914ae2db85428a3f16d42954023802a008a036c00b0a3d00de00a8036806b005401a403180e200c2017c071005d00ce03880328063006c018402f803600ba019c01b0065001e003806c801318b400446038c2a00222ffc60b001117ee31a80088bf318c400445af8c7200222d3c6290011168e30880088b43181c00445918bfe00222bfc6250011158e31080088aa7180c00445518c1a00222a6c6190011150e2fd80088a5717e4004406380c60022030c061001100a60148008804f009c00440238046002228fc5af001101960328008804b009400440038a3e000a267c51f099d12e62bf84b8899b15fc26644b78b2212da27cc59109f1138e2c884e28997164426544fb8b46154a27bc5a309ed13ce2d084fa84fb169c13e40d38b4e034a278c5a70aa1135e29584f089ab158c2a6427d8a8609f2069c4f301a500fe26a803e8973135c01f40038972000a25bc4b700051e1600e87848be70fa43f645b9837617ca044c2e30b71003e0078088824b004409241278022049a09dc01f0275091601082448463004c1184031801a00c2017c00d005d00ce0068032849700a412542498052092201bc023006d0b0e03f82c2858301fc1604091802e02420c9c07d0325065603e8194821301ec084410d80f6043201ac023006916660148798814700940514141804e050209fc027027d029601280a4821701ec0854237803208da2c5c2eb100d072608281c90441143609482390705136e2cc850c80b3136c02c455782da057a0bcc17b02f206aa26cc03f0aae13622c4c5890b16157a0dcc09d037206bc40882da896712cc001417582ea05cc0d5452f8b4614ba435c307068d21a609b837690cf056c0f3482d884215c6416857090cb0eb421445338b4214ca431c09d05d20b623bdc31f0ef50c6618c831b009d218614882d290bf06f442ec20503551e2e099878a906b04cc41a83748fbf009c3ef485b880e084c24648518242214440e44db8b42136a428c7b70335211639282f90ded206640c82d29083125424548318936114a414c3ad104b06442144821876a0d82402c191084d14ee2cc853b108916b60ad81ea8b2f0be42cb456b8812122a2b4c5990ad513ae2cc84ea8a8b166429d451b8a56146a162c3e90cd102a6162865900fe01ec03c830710760c5432e80a90ce220143368655064a0b8c41284410ad219442c9863d0b5a151416982d70472024c41448198f0e152a402c83b0857196421584650cf22014428442b9076125c42940a9907602a416288311082202433c84530916206421584789033122c42d83e71042199433685758c8215d42cc8587100515d62ba88190c91216e020804308120f7c23c48419076196424a8840902b0b8440a485980fe01f41d683b3086e0ff433440a9815220ea2cbc3970b2d214e33c880988ca19623d6c8090891165e03f80790f5902f62cc859703aa1122054c0a90cb202f442844198b16162212cc2e1047e0af412c40bd80be010c1e38273074902a6162805d00be214c0548671017a0b3420c838906d50b3624a8478817b017402f8475078e1eac20b40a990a619b41f382c50cb220c403f807b00f2017402f830710b20eb423a83c706b2105c32e80a9017a19441c5826c817b0af421085890b16157c41183250ca902a603d8079060e08ac11982cd0ca20bb415e84210b0e16242cc858b0a76165c2af825f08920d3405481b3017a18f212ac25502992166164836e90af) (ReplayFast.packedGroup 6 0xa7625d8559066d0a6e14e829a8fcf00b40e987e685270a4c14e84209087207c24c8852903f02a423d480d903e087a3fec39d06f91fe604e865487670ecc1b147eb876a19b23e1c1330c911e3e22f85d48ef72074320443980fe01f41d683b3087115d62ba86648ee3072c3fe86408ed30f9c2048423076219a2301c4650ba917d6125826a8bd304842de85f08bb3056c1d44581897616022e8c1db0069173e0c884430f6a108a2e6c2e910850c6e23d831b07ae11e22e3c2bf05e60d4a1b2c649000e16fa009c6f110ba1b6a008c01300220d922e1c4430f1e1fe22ddc1ab07ce173a2dac08f018115fe31e80070afd16c60da81aa8a630fa435e44cf899e06ac0d68133013a1a22296c6930d761ab435f85370d5d133e3be870e85a3063c2694251844e0b4a019c05d00b6017c16983250ba9009617884490b3e131408287f70b3a15842c987cb0bee01bc02e805b0b66017c11380250a5617540878325101a228c45a8770804b089c17884490b3a1f4c08285f70b6602ac05882d1012e09444068279046214b429884af099e04640194005800a00922d7c0050f850f2e00283ca8a8700144374063800a018a030c00500c101960028064804f00140134029800a00a228ec0050c05142e002877a8633001418c44e5800a142a1ebc00507ad0f5600283d4809f001402744e1800a1da226fc1b710a11336145823688e723342cd427f84fe09ca206c3b506c50a6606c80c083d306ec26f41d1811e069a0c6c49908ed05de0fd847282eb0b6414c82d682c70274055415f8732047e17f845281f3103447f40f588121232075c32505a5021e0c6811f028d011e17a849d08ad006619282d6802f05dc0b9821e801712843ee4005800a170c00b81a6800b002c2fa800508ca150a007c191057a109a005c00f001616ec17e8018808b0bf405a402f83ee221200ac1f70336058c10f400f832e077c0178203001e00142e385d1008e17642d782e3036a11142c987cb05ae0c942a1400f808e0014007854d001616ec0228017002a024c059810b01d607a2017c5c70ba2011c2ec80050b5e0b8c0da84450b3e13142c9876d001616ec0cb8045002e00540d6809303be02cc07e810b01da03ac043400f8b8e174402385d9001616ec0da85b50b62001410281ef01ea0b7c17e82fb0b5e173422281d10b2a166c2c9859f020603fc3ec853d0eda13140cd819d035606b410f8081028605d400784e109ca0164266802f114d03d600285d1008e176400c85af05c603d200cc047001616ec0228017002a006424a8863016a029407c80f7091d03d60f785c7040a002c2dd81b5002e005422281d10b2603f43b680f50169021e2e3800502be021a26dc8bb005d0ca60c48218864306d410780a10359047608e889e83a311143e7822082bf06d410287ea81eb171c0da80050126029407881ad01ee0814043c1e90a99011e00585bb000a2314190400b800a150c23285f50016176400287c508be16da005c0050b8e002c2d782f103a2164c3e580050a861744192858a8017171c07a82110bea171c07a820f041a001402385b703f614742ec8105036a006416f82f90ba21734005855d010e0d341a3845d057a0c8c2d187cd0bd1021e0028606801702742da85b10016136c28a8549010e066c0d788e1022212cc1948765047a18d207ac005008e16dc0fd851d0bb204142e381b50442149428a877f0ba1011e00285cb0a3a176408285c7036a011c022800505ca02742a1832510960b5c2fa854f0a92125428d855d035a080c102848f091a153415680f5067a07b4033815f074621ac23b451d920e0014190c5b708be150a024c3b508e500660228049064200620dcc133047e06e225cc4b90a39231617b88c4920f0bd446249058eda06ba481c13303861f263e48442865f0fdc19749018446032410f4179831605e42114815864a205247fc159074d23e610881aa8ffb04843fe844290c7218c47c810a91fb06440a345ed832217b242bc857102923ee1da800891f303b4247486381de042a0fec3bd03fa11ca091c12306c50f2e1e583c9009d087626082d8836304cc04e823f005a218c2a5854f0a06135c28d814b015e08740d848f78482090c3b348f5857e09aa428c1fb10a123ce0fa853691e310843da844291df04842b448ed900623ae3eb858491d306b4471820f00b115a62b4836291cf1ddc23686e48c3b1974003861c91cb008425a829901d21d92471c1ad02ee06ba470c23b05b1021e043819c804b001c0124019802e00641674847846a211a450c07700e2228246fc4a508f5237618a87268f1b1e340ce48db815e236626b854e91af0ed421448d5876a1082469c2a30491234618d847a909b048442648cf855e0d62466c4190841232e0908148919301dc03a84268f870f6c3e148c79132048432f48c5802e006418a82ce8ee309e43b848c384660e2c1b648c1871a116245fc1d3020a088a45ec27f046d22ee265803e917313142b248b784760b4a45ac103019e0d1a459c0770c7117e618185f890ef07bc43b48b187820da2271c4e3001d22be17082bd102a032c1a540d7869609dc1a3409181ae0242436c021003621b430748ad82661dbc22148ab878e11f2454c3c706dd164632280070b21229e158823d04b90ca607483290ec9155618984b90aa9229600385508b8b))) (q (q (ReplayFast.packedGroup 6 0x1e601280070ac5017e01280070a39010e01287de8083001c01340258c8200940de8648804b009403c8042804b0094330804100bd01e60208651004a19840b485970ce1010e012866100821944119867106de009433080410ca208cc03c866d06da0e2c22486410cca166c0c88419075a01ec162842280830094330804100f2010c43c867080ff07ec03ec1b50335010e32a80430cea20bc0208079004a198403f807d098e166c3c38095086e0e1c332823f06f2131c2cd8787004a1984020807d00f201fc04a84370c820e1c3e18664812b1ffc02040438856010602088390cea02a423e40418cda0eb402086710ab2197417680950c810106020804300f60f8405984950ff502ce0548041008601ec23d83e0815b1ed42244095812a02f42c340958ab221cc32e407b804a19841e3883a80f3009433083d11075017e2cb865080bb059c0b2814680b704a43df403387121162012c05d00b6017c012863d006601e4415859100f602542d4407b80be017402d80250c7a00cc4158591101219e403d84950cea01e40568176812b23bc320407b80be017402d80e70b22207c33a80790066009431e807b08ae07a40d981fb0c82191409085bc80f700cc01284ee80f302a41d68079012a1da203cc033101219e424a849b0fd619d2019c0330c9101be1718018806700cc21e86410ce2070401984c70b2a1f64012863d00f601e402d8121033e021405280b2806719c44048679019a00cc26385930eda125c33680a90366077c3268649040a06ac32086490366167c262859b0832156432e85f700de16cc2f68191025e07c40f987f108fa18e441441df8c92078c0d98671101219e40668033098e167c262859b0a06106424b866d06ba02a401285590cba17dc03780410086077c320847d03220eb41ef8429084612f41cf829505761fc4116853b00b204cc2648031029508b64048679019a00cc24b866d0322167c262859b0a0611bc03785b3041a04bc10f8901010e080625c820083bf065c0ef41e980f601e402d80a5016900ce073867500ba016c02f859103f619c43208121006505ee0ad83a6819b19c440f80e7019905a62ac88550cb9039e01283e2819b19d404a805d00b6017c3b885908133166c2214025804a20ea04ac8090cf20ed421c866c804b02a423d80250f02166c40486790ab2197441d84950ce20bc4220403383d21922012c8090cf200cc33680250cea02542ac865d00ba016c02f86550c22175419287cd0616203c3384095804a2002019c09500be092c2ac80950cca009433a83b506c200cc20d84ad0caa08ac02e805b00be026432085590cba0b9403f807903a6068422682670c9206c43284033806619c42ac865d004a19d417884410b3e13142ce85610b261db42cd84190b2a16941da840d0bee01bc2d9810503ae1fdc056880f00920d3414981ff0c9205e445982bb0962039c47440ad8ab2197402e805b00be0c2c2ea4033901219e404a8665004a19d41da83610456156432e807f00f219040c886490266033432882f904ca15d411c83e706f212342bd8203098a22fa012c025006619c204cc77b0b2100ce404867901521dd2012c1d70ab2197417884410b261f2c054851306c60d8401985590cba009432a4095813219c404a8649037e1fe405689050b2502b60df85590c6a197204cc0ad0ca20d74404867900ba0104021839101320be4229849507ca05a420483a706fe14ac0ae4169901219e4056865107220be42298495100102b604a80ad0cda1904066c5590cba041415e82ef00de16cc0e9802d032215140a585050a0614043e9853f0a4e161c058889504ba177445f8429084e0334117816902f62392095c7f706c502b605688090cf2125c33a840108c21174326852b0cd102b640486790802202433c855900b6017c19e848a8133126c19b40958c9206fc2ac865d015a194417781290a220e141bf8239059a0e343208671025604bc01684470b36167429e87d304ba096c158822d112217dc03785b3013202543b340338ab200cc32e42cd825214441bf80ad06ba0b341ce411182220d8a29dc5f700de0fee2c083fa859b19b429d8587015a21ac4048679075a2164166867490d719042ac865d10e6194229dc5590cba02b432882bd025214441c2823905de14ea288c8090cf2192405686510ab219741f38401081219b433482bd075e108428885868ed311dc33a45118ab21974177805d00b6017c2a48655013a00642ea40ad8c9204a42ac865d037e1fe405685190a3613542cf86350ce20e4432a838305ca144231ac2f1089102b60df80ac8a2308e416c8654815b04a440486790a2219b42ac865d035a080c3b4867105e211242c987cb0c6a156432e84490b261f2c2ca87d700fe01e433480ad0b8608ac1328239006700cc32a4769901219e4288866d00fe01e417c839108a609b41bf84950456190433a8191076a0d8447587688c6b10242498385064608e431a86548a2310042884237846e0b3a2a2c02d03a604140c882bd069615742af85010a8a10640a6889506be12f242cc3b50cda0e3442c486383aa110a429c3b9096121460de878b84221e2a421c3c308f9206e1e184768c8b02140ce808d0c891566421883a8a57017c02182730f3614aa25dc0e505ad0b460c582d087770eec0c78422866f01fc03e84011035) (ReplayFast.packedGroup 6 0xe061c68380914b128c229438188020e02451c6a90e0a1cd41de868e8bf3076c2fc489f85520ab41be451d8d9e16c435b4383829e07aa021c167008614741bf4027804e00a41c14887832214820b3c38302ce0df2428c2a705460df23cec1db0f390d6607683588f331e6428b44c38b2212e403c83650986168a333c15307960ea2180c3010736114a313c7170e961c1434786a902ba1b6a269c5e30c4e199c269461f8bb6187c32f84d287f31bf41fc869910a21b22142c26b04d20a1416148858d2e2144363400d801a0d2a439c72f0e9e1bfc34583bd0d4521be0da81bd0d2521ae0da81ac905b15c431843d580960f52314c23f0c51040608083468be70fa415e882d0be5217e0c5842288a304140df883908a2058a42cc807102220e2268c4d10e2d215e4018571102d215617f839708a51ede3a183c70ea9168600385a08b9f0a2416141238772048a2a2c1d50b9d0ef617785448497128c3f7400d80e6003202fc409093a122c19c848d01f6010c1c2805f03060eac3208283066d0046008824a82570ef4095452d85c2215a290c1b50a41136e01187b6818714b406144c3838e130a006c00d09b510ae172842a8a230b842884135896a12c43b28135095d0cb619680ff068d04d61fa813506ed212e1f987648ed304e41bb46d38ed21b4a424c3ad084120e60df883884531cdc34f872f04521b3a2c1c76b0b06109a290c5210b61195632a86f0851b0a341f247b7805201943db4847800e00221fcc6ff07f21c1a268c6f10e0a1aa426886da90770f741b7477f8e221dfc34547138e1e0fa43894839840a1dfa13dc27904f5019e0348067082d10ee101843a905f1e642cd4789800e23ec2a944d1847e1ef43c484d08a530f0c294482b800e154a0b9c78708320fd41bb817308450bc635b82f10cf91ede1618264837706ec0d6414d86ce1edc03e403180620532414c07300ea088a410c29106e909ee13d8360903f008400f8378876704841d948098e0a08fc38b44c38266130c3c488f89003056c08a47ff800e0b1417385a08ff71a6c38788170d951fb610286e686a70d4c3f647f98936216a3fbc49b07fe12323f5c2a9055a0e123efc7190dba057434846618cc21aa23edc15b03d91f3e387869b0e2208a436547c387e221423dfc7bf0ec106e638087130d7e1a3417481b88f7f1bcc3a6875b0d5623cc36e47bd8266217a3c6c1f503f61aba3bdc2970de5032e06582248ef311843b047718d52070c36d47698e1e201c34447678e22201c34546f5847e134233cc6c90f761b4a32cc6590cb513e627c81248ceb1e34221467182d219b622d85cc8cd305a4003855310420022332c1510751198e38b874b0f761c12330c1210d850fae33083f107d61d12330c74707f21d3a0efc1df0d8519760e188ac83af0624245412783ae049a32ac1ef0de21b6c3a587590a6e1aa2328c73505c61c5a326c7310e5a1cbc36786310d3d19261b086d083d307a4357426184c20922318c1330ee5072e0e581b50db111ae31886f108d61d4a0dcc7470d4a1c0436b868d03721c4a322c213042a001a0e2c1c5088519060c48183074d18f637a87030e2a0b84399463980d601a410b46358e821d2c35486db087a1b0a066c0cd0e3118463a684630e8917de3a3823f0e010336383875b0eaa1d3406686908bbf06ec1b245d1830a0862078c0f10149052609081c70291173600385a68b970c9417182d28b8b102424940ad83aa064405644db8206041426d422d845a088a056c2ed015a12f221dc1d5110d037e04580de886721341d788ec82df10ec219816f032513e627c803e858b001c2e541f383e622ca093c2f10b2e1f3c224401783f6005c10f819b002a050c09d82c5024d16f61d585e100f516ce10f87db033516be23584690dc5166617c83991061165e0c888be85570dfc15583828b03055c00345318e1214c423686e08af30e141bf838b049115d620a848c8ac707ac2acc0f30181150e1b782c908f914ee24b84e48a63150c0f385430a76164c3b685cb0d96080c29887788a9b117c38445438b96056c38884690e1107860d081e1034d0c6e252831a8a77110c298c1c10d9514b6060804f01e6053c0f34025804a174218dc025063514ae01285ae879700941e54007804a001a285c0250a150c66012831889cb009427243d7804a0f5a1eac02507a914760128598809f009402744e1804a138214cc1eb03ce03cc14c4381804a010400380290701144619287ba89df075c175844889bf0b9c42444c9804a1712143c35706b20a1c16044c7804a13841d344b9804a229221ec1b7026604841b385670ade1db428387bd0356051c10d819a88730b843dd443784221212215c32b109510361ef83e38ec20f8622f872887bf116c232872687a70094003854c873b009423d831f0a850d4e2bc84d505c20cac3dd4337854609ca166c7630d810b1627984f4856304cc09b8124849712c40bc8058806b009401a422f85820d4a116c0ff116508a61fc885083d31b9c090869683bf1abc0fa852c800b009400241b18d7e14c435d4187881e122a0b4c025000e16da0b3c187008300940204165876a137a0aec2e9025f06f40d8412d804223da073c01f025903361f485cc817b177c331402f838e00ba059c3d3108d02a617088a6800708a4001409588120e1203dc18102b9)) (q (ReplayFast.packedGroup 6 0x5241424167800e0dcc0858341067a009c3c785b7092a21041ce84168293036c17c85a081b70b1400380270012036c03c81490b9a0fc41a94149800e009c00480db00f20af41a0833d058a00142ea83250a22152c2a484190aba0d1418386070b6e1254420847707ce212206dc0db0217180c2e640db800e00a402080bb812a05a42ea4027800e009c33685b7017312842724027800e126c3c784e50b6d002e192883c800b059c2bf8027108e001c16f818d058a0d9400285cd0702166424d88310bce01e42d0839309721644099823f0aa60de409085730af61f5c283836704ae0522002c00705be0634162836502ce15fc01388470052008c00281db0b2212e405c861d05c216841cc8269045608cc2a9845b004e211c0c682df000e16dc21e800b00f102e60c6800502ce15fc0ed800705be009c42384a70fba130c22d85b7062a206a002c1670afe009c423818d05be001c0118005118202ec05c808d08b6036c2db810b094a0c5440d84c282cf009c423800705be0634162802900460ba417285a104ce1872013c18d058a0b0c2d0802702ce0b8430e8047094619c20b3c027031a0b7c22b4027804e0b0c2d082df000e008c00282c505c20ba430e857f04d6059c2db83150baa11dc270816988d2168a0b3c027031a0b0c2d08007058a0ba42bf84b90322076c2c881b3083600a40fd816900f2059c2a987890ad2116c2928587101a17320b4c591031a0b0c2d0800705be0b14174857f03f60b8430e8005004609ac20d837307a60c042ea84690b460f2c1b7823504fe199c02740278586168416282e105d218742bf818d093a17342268007004e01e4251816903b60d942c884b9026608440fd88868587106c0c682df000e00a401182c30592113414288a5093a19c2164c2c905971e3c0b442c985921f1416482df031a1f1c03c800705861e942a984b9058a187419e82e5108215fc1f381db06ca1e4c2c842c985be06343e38079059212e2161c007058616fa164c2cb06c90b0e0c685fb00f212e40de819102660b0c2bf82c905971f0c2e642c9831a011c30e82e505890b0e0c682df000e008c00280bb017203f406d810b008e173447c82110a2a14941114267873223d20c6c00709920b7c0118005058a182c175857f0baa09ac0c6826684d7022c08380b4831b0b7c264800704d6182c16282eb0afe008c01487ff000a063413287c502d20b0c1a880b48587021404685910bbe19d20c6c0070012008c002822b04660b241658553017206cc22185c30b2a168c3eb866909c20632135c26b0992001c30582df000e00a401182c30ffe0afc13242c3858615fc17582c4858708ac16f80070046001416587ff01720e540d985530972110c2ca87d706ce04840d3859084d713243ff84c905be001c014802304d60afc30541d980c2019403181d90baa1f14133c4650b99076611981d9072a0f441b841d9846607641ed836e83b30194030806304660b14004861d0052147c011806d0586136c13382df05f20bec1c584c90afe01e425c81d90baa11242cd85930f0e1f2c2e580190662090404b809b01ce1dcc45485a2861f012c0a984c6858f1e141bc412b8406165a059c3250d9902ae4718628815324143c1845b0342076c0d980a90646229c34886dd01660414172809d015502ce22d87188153153405481a103b6117c34240a985ca116c0548905071a04141a3846101661b74363849b08021fe4187848c816715742a482e5100d02a6183890501660e341eb82c708aa126c41884010b3206cc0ed82df08fe02a436786870e1604ac2a7851b10721b943fc87c1061f1e5c0b7821505420cf2095c8070646229a054c2df087e0c44187830b108a185c2e986cd0e3a195c342869d0e1200b4082809d015e13a427684e709d61f5c29e876d0a4a02a409588db91d212c223fc68f0d521cd436d87270e0a1c5c08288f3005a027446d42c7860e0f5c16388c103b611fc483868f0db61d842158716920f0c1c23f830b08b61ca223fc90507ae1e0c39a42c7858e069a055c0ab034d0f5e250847f03a20f5a482c38d11ff129c17a8452865307ac0f380f30651185630a870887ab084436640b3871a0f5405988fb83a2013a47bc46308ca1c82479c09d05ca0062429c3b710a50c6623d83cf0631238e29c87cb0a21236642c86dc8ad304841da856882030c340804791837a04cc3c888168b8f0d04394867f061620f2055c0850e5202ac46c8018835b12942e340e381c603840d643c591861ac20b5c3c502d610d23b4c2af1049168e00385a28ae310542454017802e16c225bc571102d12be1fa876882eb00fc25884b702ea027c471422d920208b20bac059095e027c0ba47ed8fda1b42476c4f70249090e12082430f0a0b5a018c1910061059e1c4816685a323ac25e423d857a08f425e82d106952396397872b0d6e213434f48e18c86231c31f42cd86ea1d2a0e5c1cb0599058e08281bf02c523362c586da84f309e413a8344918b0f2c1b548bb82661b6a239c4e108f90b4607f82d088830ebc2398440801b003412e48b588ba05a233ac1fb0ce922b605686a288ab126c22a48a788021e5a1e9c4b906ca14dc1e947f3906e0d2a2c1c23f057a160a346c8bd075517ce3f9868d0e9e17cc36b815d0d4915c62b8800e89a313443a547a5872e1e92314c2e50c51) (ReplayFast.packedGroup 6 0xf1c01b840c808f04ac35640458e6a04143474037806e0e5c3e8403787820f1c1e58339008e01e401b80b3008a028c0788061014a03dc3ed40b58f7a1b32059c3c1078e0f2c19c80d500c216b4051c1df0c1a195203cc3ad0216189c0518079021a035407680ef09260e8c0f2860c80f3189c03c80b30c4e0d6c05a83250e5a1a7c0ae8686816b1a7438f815d0d0901e60dc803706b602d4160854b0a9210642ae8079047e18343bb83570a590d6e37c86f70d061b24185800b85ca002a022c08b008902d616f82e105d21a1c04580b485831b4c33c82d70f760274341404786720f2c1e483c1093a011c18b82f50f4a077408382c0817712741a88215042602ea1abc30b057a0d4e412869c86a31274247848d082207aa1a6c2e910b10a0e14186de867307441e540658bc20192068c5330489032606480d101990b061ab835b06720b020b6c31d0a160f3c332815102da09ca180c8bd099a0e92162c133036e232a103c301040d06a60e3802f0352021a103c759040e0e741624207892a081a142c08b059d081e3ad84650e4501ee20480f500be15ac1428207042601ec19e82a50f350c0622f8722850f21ec007404381f6010a11ac103069504ae10886c481671b3c05986ca801f07cc165828b0172125400782ad069a08d42ba81eb0eee04ac0f9828b08d20b2c1438495001e0d3411a857503d60c8c05c83010e7621cc154c2f90f8d0a1e0f982cb05161254007834d046a15d40f580b9055a11a43888777091a0f9c44b86ff0d462274133423583e60b2c1458495001e0d3405c82ad0012080c10a8213091200140f582a90eee21d41a884690d7a1b5439d81b5046a225c43f86a3024211e41d68287104908d6388868b046a1dfa1a8c1f305960a2c24a800f069a084c0f5877701720ab4095c12b0e410d3624787e10ae20d1e10a800486330d2c41b880682571a7400486b506021c74426856f098a125418c868508660f9c095848c8603125418043198d3a002435a88970dee0b44180871c85a306441d782d110990a2e316828b0ea5003e00787450daa07cc00486bd059602e4156849506021cec3518311832204cc0da8310801f092c0f9800908d21ad416580b9092a1b34156871f07d21ddc34e800f0f261e9438e431182421e4c0a383e709fa12343b682030ef90c0623d850b07ba11e2165c8f705931d542348728858b02e4156400f88d20fa437b869d105a003a0a0c18502810b0e10885b2850f23ac1b140dd81ba0426076828681bb0a1c06e8108855b1c8c14cc4690e9d0a2e234872685131cac39783af0e610a1607a856b01f600a419e42838d020bbc372422f86461f340f942098de623643484207891a03ec24541f38b5e1bac236872081bb0a1c02680dd045d07c6103820903e207ca133c8150b12003a12dc0fb067901b624c806c83d70ce40f54067892a123c2468067055a0cf212bc49d08a508d640888f284530f0443c41eb867600120ecc6f306ba0e7c1b587b70ef106861cf87430b4e066c1f087b70ec1066e0ad836902da09fc2ec418d85ca171a0c3c1330db906061f98821084105b61d382a7075105a61d383ab050609ca0b3c48b091a216c07d8004829f04a4405414983d6079c0798218827f0a0419b4117842a084c0024007857a001a03dc005027e1faa032c40900f60252031c283066e045a030c06100ca018c002411787420df2085c54d0e2d036e21f81e080f701ec1d540cd85c60d1a05dc0050672061a036c47911a214aa020c5030a7a202c286825a805318e424682ad091d0026004847d0052074429540298052002423e806d0176036c06688fb0082068c1458289006a0684226826c819b010423e83ad0942125425181a3021619fc0d0844d0556033430883eb0f9e0fe42f98228821713841e6808f046d036e0c081130aae069c04784e08177010422781a080db0104004847d0942125425181e700da068203cc6890e8e1cb43f286fc80db07ac0798025089a113c19482190ba201ac2e7837f0bea16d426682ce8053002423e804b02da00a2004c2990a16053c004404188f211ec14c816d0a150026032806300c20022014c56303cd001e08282ef0699001602086030b9a001c0148005017601e2002c0070b7e002426484b903aa001403685cd0892164c3b6813311f101b600484c9000a036c223806d0b29036e25c800903aa1322036c7d9000e01b42a98009099212e400280db0b22073c22381210336166c2c985030eda0d9409985b10436051a06dc00903c101b616584b90012132400281d50892166c3c3836500da1e9c2d1863109ca211a036c00709720024264800503aa11242c987cb03b216842ea84990c3a144416240278f5a137a011c31908f1002608580230c3a0bd40038551000e16fc00380270012036c03c82c50322008c30e849d000a147c03681bd0266052404e809f014215fc2f3859102ce16c4101820d091a123c1f3832302d204b408b879082d320641bd4167858a04cc24e85170a061e1c0a381211056215437a85a08293036c03c8133037a001c0138009058a0644011861d093a00140a484d505ae0c8c0d785170a2a1064292848f0916080c1f38223084e03f44674149826606f428c81ae81b7001c011861d0052010404a85a3049622d2011c027000e00a4011834101b616840b380790722)))) (q (q (q (ReplayFast.packedGroup 6 0x664440406780f21a4402587370e0e1c6417086ab04521d6c15e8629112a019c3a6410b8e0e1aac02580790d221d0c1f1873701721d6c33f83bc80f301e405c840c80f3012c36e86ab0e6e1c1c38c82e100f21d34099867f107d01e6007875b00961b740d186c50d560bf438c87070e6e01e41ae8149052e001c394810b00c2056c194868d050a131a085c3070a16099c1f3830e80971aac08f870700961d6c482874d0216068c3ef410b823e1c1c355804b0eb624143a680b90ec21b1447f83930e86048438c823f0dba18942b987d900fd01ee085874c80f31d0c1c480788097012c3a1800f00f61032085c71905d21c6409786dc80f7128c3d3404b801e012c0d08760809701ec20d800f08de0d740b28061009a012c0ad83e50215047e08f84a30819047e08f8399001e008c0af87bf001e0506030811582b6219c0a0811482cb018443385590165057e17f8391114a003c3bc800700c204260ad810882931d6c3b086ab02ca1d0a085c3a707520a9c139410983ce0ca40a4818506fd037625487a480cf08ac03340c18d220b9410440bb8a96106441286a880d302740df88da80cf0e241b4404787720d8a020c6ad0d2601a436080410d76019c023865c80cf1ad403386c300d21b0433e86ad10de1f1435b82f1088e164c3e588f30d65019e22f86b480831ad405d80670d6a01a4360867d0d5a1acc41c86af01ba030435b849903a6104c20a81eb00810306359809d05d6006426a859d10e1019e03486c10a36167c033406983ba01a406086b281bb119436240c18d5a19f42fd86b1018200a422a86b50d6e1afc1928105057a03ba060c6c508ca1ad2034c6930d5a1aec0ee806905f2116422b83990d7e1f0c36284950d6a02ee22f86c280d31ab434986bb0cfa1ac40ae86b280cf20cc35640298052003a02fc0c103d900a602f849d05ea095c1cb87ab00ce02ec1a8803700521904034409b87ea212a02fc0dd00be0bd424e810b08021054209809b00d307ac00280690211042e02f82f5093a095c085848f0312057c202842f06b200120afc2f504ae03741cd410b85ea095c06e805f03d6101c1cd40dd8496037405d800e81bb127417a87c700be0f9c003860d0db61d2c35487990f79017e02f818d0d99017e0d6805f04961c5a02fc05f0f3a06b424e81d3000e0bd4085825702be060c48280dd0646092c382834d0d1d06b624e81d300f5060e003839b0dfa1c3c34482e9045e21620afc3730371042e02f849d05ea115c0d982570f3a074c003815f072218340c1835102161d2c35487590db608140d64183893a0bd412b8391091607ac0c18141022a01820d6c4cf0a2e1e1c318824b0ea50376248863901b9017e0d6849d05ea095c02f81d303730e6c05c860d09a106b624e87ef05ea095c1cc849d03a6001c0d682070372076430686a883b312740e980070bd20ed40c6872683a71234245821303d506e623086c280bf017c007418d801e11b405d818c835b06b41258740835b117c38e409b893a15d40f5848e80f711840034041868e123a01ac33501360b5a019c2fd0fb90096152825a800f079401281b9000e1b9403d829f05ea077401940078dda01ec01a8697004a06e41c4868103a60d040d686df0506001c020855e837301ec14f869703d21b1c0ee812b017206e4376856503be1ee40ec41df80f61a040e982f505f2077c37241b98a0e01ec340802501721bb43f386df07220be415488a5092a06e437941ad87120be4119826904da091c135407b8256009403d82a9092a06b203dc12b031a1b9436f80250d2e0bf414f86af01721bb434a86f3092a1eac37382d100f61baa14fc1a3031a1b1c0ecc6810dca074c370800b0dc5074e0c681ad0dca0c1c371830b0eea1bc20dcc6e50d021b8421586c68083074c016887d0081019e1c987a0804b076437481e500ce06340dc82f90bca08cc1cb802504da09a414f826b8b9e0f620dcc6970d8e1b7c0d1868102ba1b82033c6e90d2e079437686c70d5e019c379813587e206e2033c1350d2e1b1c35781b70dd20794376813303b21e9436f86e1047e09ac37583e9106a11ac10187c500cd09ae37681910f4a1b7c37186af0f4e1bc43c6852104060d4424686e507ce0c2c133422d906e14420efc0070dbd07660f281df0dc6076424a822c83b31ba437681d90dc60e74116c45f0de1077e0ef81e5817204aa0efc6ed0dd21bcc1f8888483b31bac1f486e7075e1a5c42b86c68373071c3c5418d825607cc0d68499031906b634a86f28343128c011418d8c1a008c378416389560e7209ac49502571bc422f86e2821b06443f88901045a016442988248217125424641078e6a0af43ac40f7903e04d2078c61908fd03be172831881d706d416140678172019a06cc45b03190196204806481ab0b940b140b785ca1142052c3150359009e20483a480270f1c38b80370eba004c34780a309de164c3e588cc802702941e380370eba009c32880a30e6a1c9c38b874b0ce617bc1e581c10892164c3b687cb01d6198c121801301160bec11982cf01b202ce2d68060814b0f1c36d4027878e00dc3ae80270795024e04583170895009e38b874b01160c5c17b82cf04661c14173823f014a024c3b88026814b022c17b8317059e08ac083826b016e00ac0d987a881471c9c39a83250e2d01e60d081d8806f) (ReplayFast.packedGroup 6 0x22ca058c01b096502be00d80390ec9016601c801b00b1026601c84d8807f00e401f4077807212d2039c039096100ce01c80e6804303cc062401f87560a940b4401d80e604aa00dc01b0c5e007c00e8609038206bc300801b0c5e146c2cf88628037006c3e58613003a008430b80db05b9006e27380330c1e184c03b8623003e007401086090132186c00d85fd0bf218140da81af0a32135415480bd0c6e0cac16e401b8036007408281bf05ca02ba019c0330c6e119430b403380660934309801d004200a430b861b01b60b8416a854b0a7a21b2019c61300ee188c00d801d004218ac482861b05c202c431b849b08aa185c01981b301b617f416a854f09ae224203bc0770c2502f624a80bd0c2d01de30b801f003a008403b862f01b6130416e40db86660c9401680290c3502f622f8632816318ac05c845b0c650266014863708b6092c3194077803e008403b83790f0e166c4464077803e0074010821d05d615b42fe4075871e100c0bf87c080e71834236872680e3117c1ba871e80b71e5435b40558e4602e43924053866e17fa028c2070e2e028c382810701760b4a005c7350e4e1b6c347800b0e2d00e601c863e807b0fa4478403b8a06026201cc0770cde0144029803b00aa00e401e805b017a01d403881d500e601dc33785030b36218a03bc0b10ce601dc33b800f00f712541ce407780a2014c01d8055007200f402d80bd016219cc05c866b07e223242c38813102e191a039c14b0266191a02dc03b00aa00f4029803900a2016c26980db0c86042c33780730ce601ec03b865e80f7073c09083b30fc6226203bc03b00aa00f4029803900a2016c269810b0cde036c32181cf00e619cc03d866b070e0db4085866f01b6190c0e780990456042c337853d00ee08cc327407780e201dc06e825e80f701d403b83b100f501ce06d8643021619bc0e7803b00aa00f4029803900a2016c269807500e201dc08480730cd6047c1c5864f0886166c20c85030a7a052c094812f04ba228411c822b06de0eb421283e7070904be085866f01b6190c0e7810900e619ac01d8055007a014c01c805100b6134c08f838b01ba193a084c1090cd601ce0e7803b00aa00f4029803900a204c430f812100e504260e7803b00aa00f4029803900a2016c2698109023f01540298051007a00e401d861f118e1f8c42640db81b619bc085c05b001d01ce0398442821301d403b84430b360dac20c886480b7016c33980b188be195a03dc07b0885016e058805b10f6197a039c7b11131016e084805b0cde042c335811f0342196c32b80090c9601d40398077025e0eb4214858f098a088c1028646825f0024325807300ee11f423c8307092a00b4193820b069222e4414411f8162042c335835d00ea01dc47085010b0e10a446483ad07ce11f41be813f0749016e085866b016201d403881d50886166c20c85031192016c0a5410b816202e4337810b092e19dc0ea807500e6110c0a6859e82170ff41e183a7086a05ac0be8192816302c4084c1bd0c8d02c601d803d00a2014c02a80390212187c03a807300ee047c337838d072219ac32780b10216052433983b5025e00a401684290b1e053626282230422191a0a4c1a1025f196c17781a30c75042e058811f0cde0e44327838d0cd600ec01e805100a6015401c81090c3e23842808587025e19cc0d0865b05c2194a058c11f0cde0e34335803b007a014402980550072042430f807500e602c447085050a0614042b085270b0e04bc0858672825f01d403b88d68163047c337838d0cd600ec01e805100a6015401c81090c3e01d40388077016204a40a585050a0614042b085270b0e04bc46b8672825f01d4039810b873a1254251822311921964241802c8163047c33783910c9e0e34335807100ee02c428285010a7e161c12e8239070a0f9c46440b1823e19bc1c8838d0cd600ec01e805100a6015401c81090c3e22640d3864f00ea01c40398077010a042c450825d06be08e41c281a307ce18ec21287b30161042e042807100e6150426b810a823f110c2cd8503021223840d3810911c204bc08f8652825f02140388073088e16743e9810b8162042a08fc2eb0217023431d4109871219bc1c5864f070e042406e866b0cde01d403880770892166c20c853d04be08ac432836e82130e2433781c30c8d037617385308087227c02140c1805a1d7a03dc7b50851011e023840c80f30914441823080cf0ad41f68440808f011c0b18754808f0e7c16540318242073c023803f099600c2025c4670dc500b6025802d00ce01e4007839701ba0f1c1ec407980ce00b41cb82331162003a033c02d00ce1b1403c82f900f602e41cc876103f61d0c3a686ab02421b7403f814d0a1e08ac2818787058a1894015823904d101ee3a180790e9a1aac03386c50eb6003c060856f0af620741d6807b000e1b7440b80d987ce05ec030407b80ce1b1435581c700f21d343a181210be2143c281807a81831aac3a180670d8a01e43a6875b038e0484283807b830e23f203cc061005a003c1c882970212001a033c1a300961a4438c86dd0e6e19fc06c80c100121d82016c02d0d8a01e434887070d56042c03d8389001e0744462402d801e1aac03c8691039a1c1c016804b0e6e1c64170810b07c21d8405c83c70eb6019c082854109ae141c26280b10fce)) (q (ReplayFast.packedGroup 6 0xed44018825052a032e00287251066070406581fb03c21ad2066c1110355032e2c9876d0b3610641da845d08b605e4022812c818700140f040bb83221a7205cc0b9040a1b3205cc0bb0b3e131405c88770d3902e639181e3017102ee002888b0e4902e637184610e4e02e438d84a5004607ca05cc6e3000a1c940f786cd040a070438480890b2a164c2cf87d90eda13143d1885d043e050c34e400980121832055c0050e4a028e0ea869c813b164c3e5859b08320a6c149886111e1023e1b9814080ff14c422285930f960b4c16c809d030901f6366807188d21b52029c0a9074d014609c820d0355013e1b9809b015e10841488070808b167c26285930eda083c0718220801311bc206862d093e0ffc004403f83fe032a00ac1c10b2a1f640ce859f098a164c3b680150376072401f808109c500a647e87d50b61006e19280cc802714ac045817480171034009801b00161f4200dc0130b32013c022874b0e821d64014801b00090116027800b002600a4181845903b60112027c0130016003c01bc40906fe0df412380a902d1002e00986a907221d2c36d813307321d641cb874100521cd400285ef037a028c38b800b00260e441cc8029072e011401b81a4808b1aa436d81bd0eb206443a581330e821cd42f786c30cc21e4447e81a907e613fc27e85030c6a1f5c3ec879f0eda149c40e807d033e0de40d787f1076e07e4113808101cd00de22680130d521b6c1cc83910e960e5c3a08759000a00a400d81db06221b0a00dc71701461aa436d81bd02661cd42f7800b8d1e011400588f301de0c3413b854b0a9e0ad4281851b010e006a009c0290e6a1c1400980a30e2e0b84354804f071a00da027c0130936114c17e871700521cd438282e101e100de3a588bb107d004e009807f0e821d6401480a31145004e00787050eb2013c3a580290e6a041c00280a30e2e2024170818d0a22040c07f85470a9615243eb853d0f0e157412c888f0456068c361803700260dba01bc74b0bde1d041668123006d013e01487350eb21c14083805105fa1aa43a081a30d861984168875308120c040478825075a009c1d3804f08120a0402983850153044c030404f859e0184045811302a2013c1c282710491023e3ac8735038e161c280854911fa04a41c2823901461c5c17082d280ff1aa4347805100521cd43828759000a1d2c055871680a31aa43828029020e0e2439a80050e2e0b841b6822b00a21a3c44a85390f9623cc36d4051871201fc155812900521cd4382871705c2001405186a90eb2041c36185ef0fea06cc36d819106d60eb425e80510176161c2c6823b003214042b0809f028e22bc447811c80ff1c14014873503461a3c17780f080eb00bc084406386ee0eec1584055847e13741bc40398a620b8c01c4043863a142c06183828073239c38d400d871e100403a816e8013074c2064005801e0024002807b0e4d0016004800f001a00a423787230e361a740c8801d00861a1400288bf0406064a002c00d0e461a74002871d076a149447786b508de007401c800e80870154292869d001a1c8c002871d076a002401480550b0e209438d819100860d0c2388135044901560068723000a1c741da869d11de0622021c00d0e46001438e83b50b5205dc0c44039834e023c0b2400d801e1a7400686b5038e001438e812101721c9c004849b07fe1f34230800710b6059c15086cd02de01fc1c685090e3e1db40bf400d80860e6437b80390e3e002424d869d0e121b340ae800d0bce1a12021c0390e3e002424d869d087e114c366800d108900e605c80a90e4d002600480390e350026016869d087e103402a80090e3e1f0c36640098d2a02e4007839d0012142c23a815301f206540b84009887e015400286cd0d3a1c742e9869500121ad41ea8121036e064407581f708fa0eb41b185670ade1f5c2d5876d098a16141978179021900de03b809a800b003c0028043005a125400e849b0e4600a438d869d00c60e241cb871f006e1bdc36680d9096d018e030819b02b600dc031817d081205a20c9c86700c1010e2408043081904d60de86cc8087010c00486948087010c38f8389050d010e35a843f00aa1a7409a86cc800b0014016804308b61c9a0c4c1a30d69010e21f8188801b1c240ae82fd0d090016007800d000a1b32006c389008615aa002c0290f4e1c9c38f800d0f9a122c2478723081e001410a800703ea14dc34e400d806e1c7c38480290e361e9c3938323004a0f9c1ff87230f4a1bdc170823f057a160c3b58191031e156c29c82b70019009624680250749010e02180f4831b1fcc21c41898e4a0e7400741878cba1a720c2c685064a1a1a0c1c22d102905fe099877d11f2080c3fb802c813302642be83be82fb102c1d5417188fa05c42854005867a00140eb848e82eb0b3c41d850a82d70e541ec4163846622a20afc82305da12fa0a6c68905d61c3a0a5c7330e2a0c94392414990d2036c1ba406980b201ca01cc24b081900c601c8030803700e400d80688137006c01c809a821b00e400d810c827f006c0f8412f8072214a08ec03900360472096c03900360fea095c039058d047e01c84f8821700e41214109803600e40ba40f7803600e414e40f38072006c11e40e7807203da008c0390036004206ec0390401036e01c812c818b00e42aa40bd8036) (ReplayFast.packedGroup 6 0x17aa039c00b0ea101ae00586d880c7002c3ab405f801612b2027c00b0e05012e00587148093002c360404580161d22021c00b0e7d00fe361830b0d6d00be294801d803a0a2a016c4af02910076030800108be007436d886700160074000845f0eba070410188330b261db40d581291001008600581e0801f00bc05e400b8016003a00fc67b11e61a6a005c001003e01ec22f800a803f0004232802c800f001c377401787de217a00ac345046a09ec03940098b6204a404a400180020182002c2790461000600080090515000600487210002118c3944001809216743e980050e4a0004298871b002a1ad436681a7010a023406a8684802b14ec02480b90dc6003423e87230b3610640048721002a0eb400b871f11121a7200bc0050e4a000438d88c30dee02b434e40158e4616543eb80090e421c74426869c801b0c7c0214009801a002438f80050e4a080c0c386cc801b002438f8001000a1c9443386e3007202ac22285930eda02d434e4009802e102400685c501ea007c0898151012a0dfc3f5804b049215e41308027085a098c00482cf08ea0a32006c0170812003410180170812000400280150ad60114025879b0b7a0dfc21684ad002e10241018015008a012c1d581570f36008401382390d9a00040028725007e05b4270821700fe03b406f404b802e1024151833702d2092413f828102260dfc0048263059d011600b86cd000a1c9404a81290d3a070c3b78448802f001439280010072005c10180050e4a000439480ab088a164c2d5876d0f961b34298867f05a6121411c85ba807f00140e08724802f1ca4433804a802b000400280390e49003600f80fb02261fac2c0400980121b8c366808500021c6c002872501721ad40468685016e14c2004c40900021c6c002872510ce1e6c0ad82030c8a007c1d387e110a210c439184ad0d3a049c270808b0d09000602f87270012017c39380c30d6a02ac00287250886165422e87210d9a00042cf84c50b261db43ec80150e5200fc384800d0e3e17140308203021e005a006c0050e4a003437b82e701861ad402f872703f602ac22186cd008a164c3b6859b0f0e106400a83410ba6013c02880f705660fcc05d842680bf01ac00ac0150d99015e0c88893024209544124015802a015c38e80010e4e2374231872108e6017c0e886b480bf00143928211002a070402b871d0886164c231872100021c9c3b688dd001a21ac2398615009a0bdc045823680af116c231872711ba22ac39040158e46002418d872680130024391400d801a1c7c00a8723007e029402f4015800a1c9436681c10886164c3b6801500ae1b8c3de869c80af0fa40478720802b001439281c1088620bc34e400d800a1c9436681c111861c741b982f3001a1c8c00a84430e4e166c2cf8419098a1a74031806a801b00fc0528057057e127c00640638322001439283150d9a070401f83d5044603f423e8355075a1da201fc03f0636017e0048726809f1f2c45b823f0ed60b6c1f9812a807f0c8c03187290d9a013c002872503821bdc38482e70892164c3e582d303d61c2401f8239047e1c7c09e8060809f001439286cd00c61ca419d81eb0e461c24027803f0646028c39380490b2611843e586e300021c742c581d30d0a0d3c030809302aa017a051c06300d71f143944063809e119c23186e303261c8202bc3df0e51013e07d804f00d60cfc02782130dc611843e28726809f03ec0f58218807f0f9c01f872903d6101c208872105161c8c002872500da1c741d785450d3900fe01f83df004623da01fc0050e4a028c243872907ce0c8c01f85930b5610dc3664049815600fe00284430e49004604f80da8003001439281c10ba60ed401f80150022110c3c084190f0e000409b85950b260d841b1886906f216943b6811b0356083c04d852f00ae012413d804f049e08c202bc1ff043601dc13a8428809f0ed401f841906a500fe00287250b3620cc3664011800a1c941da88330b2a1f5c00a859b083216942e9803f104a10a40c7801104f605dc06186b480230ed441985950fae0d8c2cd81730f0e10642d281c100ae11c4022804f002223b202bc3b5009205dc0ff811e807f001439283b5106616543eb801506c6166c20c878703020d840b985930eda16940e085d304ea00fc02481fd02ee07fc08f80770efa083c057403f876a001439288330b2a1f5c00a836104ea0d8c2cd81730b3e13143c38419038211c4022804f09ee13ec0088063083e089401f834306250046419859b08320ed43c381810b261db42ca87d70382048c33a80cf0021005600287251066166c20c85950b4a1f5c2e981c1076a00541dd842311aa062c1b0805704ea1ad40fd867502ee011406780bd0189015e20d80050e4a0ed423086e30e3e20cc2cd8419002a108c02b818b077603642c9876d0b2a1f5c0e0846f06c618b4206840901cd015e00287251066164c3b685950fae07042378111019a23e4101872908ba1c8407185c4802b00540878060802b001439288330b3610641da80cb052a10a40c785d308c20fdc39483ed0e42015c1f380d90e3e164c3b685950b4a1f5c37181c108de106c1b180e70d6a07ec33a8177019e09ec06280150682080c25680f481cf065c09284f509e604ec0d582030926038e0f380f502b207ac25640d9800a1c94419859b0832))) (q (q (ReplayFast.packedGroup 6 0x239c005846d0f961db400086e10d8e020c37483250b960064126802c801711b43764009800a0084001800d00821d8c0008039088a164c3e588e70812000429885cb0472019404a80a9006e131c2e2804d0c7209ca002c1f300070084006853b00c2000c002804300c6045400a84090016219c3cd806b0406045c1518095010a04a40908028800b0084030800300820034002824d0a6200e43b184450b2a1f5c27885930eda1f2c004811480231cc43a386d700320144008400980421d8c00083730812219c0bd879b0406045c1d6826f054616b41478385017e04a428e83250b960c14184807903561922001c0010092010401c80210ec611142c987cb0a620034000853b00c2002400c81450b9616742b0876d0b361e1c2ca87d7000a093400a8003053200c4038832508d21d14016c2410059000e0008003006311a439d40038002005401c829906e61d8c22285930f96172c00c8145064a16742b0859b0a0610642ca824d021e00cc053803f0daa027c35185cb00060c943eb801b024600ec0188227061209f2019c7cb0072000403e84690ecd002601c8763088a16543eb8058800b0184006853b004200540008041011a00f4002807b008601fc0258063011e013c01980450812011c469879a800b018401e8041011a003429d8021002a00043b185310886166c2c987870eda1f2c02f80090b9608e4023806f0886164c3e58001003205142e5832500561bf400287c902161b22004c15b00aa1024433879b0d9e080c469800880bf000439885cb047217dc023c409011500f6020808d001a14ec01080150002017c01e807b008601fc0258063011e013c0198044807b017c020800d0a76008400087630a62110c2ca859b0b261f5c3c387cb0f5e00f42e583250bee00ac023405f8082003429d8021002a019c021807f00c6017c02740678082003429d800100421d8c29880670bb61bec39580690e79019e01080410ec6003429d84430b3a15842c987cb0b2a1f5c2988373011a000415688e5064a00642e5814500561bfc01fc5c300ce00fa034c3250055017e03982d1010900f6144803c80bb11a43a2405991ca1cc2023c4690dfd001622285930f960b4c120859f098a16742b085950fae001402c80ff0fd100ce15e8511047e060c05085470aee0c243eb83f507e6048c019402d8642027c002802c8037040c186801a801b00343bd8695001b01040008061001a017c023846910861d5202bc04100be011a020c7c500820bdc010800b062a017c36282c9073e0174239822b0509010603482cb073e0104179802100160c540e285930eda017c362808100ae0b3c115805c80af02440594041862a237c02080c108c601cc036839c80830c5400082cb115607142ca859b0fae10642818021001611f41d6804108ca1d0c383875b00ae1aaa041c001064a1724376802b0dbd020634886dd0de620e438c40558df20154396406f8df61c34288873880a71bfc456874e807b014c39786f90e621cb4413824f007901b624c80698182017e232800080bb0c54060805d0e86110c2ca87d708fa0eb444986aa80bb1d5402dc0931155016607484ba80a71cbc39585c30e6101262348072807f09e403c403580e611a40004033820603fc03440258fb217c404240238152025200ac01500461ada00ac01506e601242e0800106821d8c01286b100661ae401a838f08861afc34985950b36164c2ce87d70832140c3e585610f2a1acc01c85cb047211a435e8409012a04a404388fd023200ec1288361075a014a01dc5cb007608d44128805025e0a6c068403b8b96006415a82bb048a14d405880770102020c081830d0192034a01bc0a9074e0eac1e682a504e500d60008015004a1ac401b8034806700541e28025800200d43ca8341005e009402f80490ec61afc2e086b300570bb4224859d0ac2057c18382bd046a000444785930f96166c20c85cb0a2603ca012c04905da0d043b1802f0d7e11242ce85610b261f2c2cd8419002a10242e080010ad61acc02d8025115e172c44783ad01e50056024800b0886164c3e5800100461adc35d8033007e005400080230d6e012400584430b261f2c2cd87870d7617043e483750d660c94171810b0d59005601186b70f2a000401186b7007600bc35f802b0d72012400584430b3e13142ce85610b261f2c2ca87d70d76170435982e30b96090400280e101ca1fa2002c3f507e6026c02c852f000a0d841dc841d002900fe00080490016110c2c987cb00461adc03786b28047007424c8023007700d4000402b800200ac017803588d21af2015c01d005601b435b402b800200ac35886bb00921d8c17684490b261f2c019c5110d6500ae01980490d7e1a4c01587630d76226c01d880a806700fc02486bf06821d8c16f84490b3e13142ce85610b261f2c2cd85030d761704000869303221acc02d85cb00320cc412082fb0cfa041409385dd006a203c08080970696035c09f80330616017406e403f8002012435f82330d260d04359803900b621c42cd85930b3a10643e585610b9608e413282af100a0d140d88163007d0286170818c8023028400840a381461b4a03cc22700f102962dc807a81470534022409382da0182005c00b0395023e005814a808f002c023408d801618f2045c00b0ff9021600586a680ff002c399407b8016) (ReplayFast.packedGroup 4 0x178c35184d301320fd4401400b8012000c002853b000e230c010800100821d8c01c84470b36164c3c3876d0f960184298810f064a00642e581450022002c03e80a3003e18c43b3400b84660bec00940098006001429d800711860104398872d0c421a7c48186ce800f000c02d80030a86001400380030a76008400a80410ec60eb429580c700c214c401c810f0112014c2ca859b0b261f6420c876d014a002438086990d92005c4128321001d002605280890b3a15842c987cb0eda16543ec8001064a00ac44788b70d4a1b5c1908074800f000c02d80410042000c3b18005000e14ec221859b0f0e1932003c0150a861be429d87310886167c26285930f96166c28184190bae0eb41e3852b0e5e031c00b85310072027434f882510060ae41f3800705a608e4129814f0709001e0008323066a02bc03b849303ee10ea002c00300ae0f440b58001000a00840208763000e00e422385930f96002423287070a221c62004c4650e99001e000804111cd0016001813100ad000e006853b000a018c0028021001a005400180070012148c0f7806b0bda0212004c021001a00540028003000e009402140058006001400487390fda1b4432e86a0800b000c010800900821d8c0068015000200e422280a50b2a166c2c9859d0fae1e1c2b08005005e)) (q (ReplayFast.packedGroup 2 0x12c0c183071155001e1e38006801300040028048800f10241d3802711a6008a002c003000e08cc454800b0012000c002853b000e230c010800100821d8c1ae846f08fa0c1c28581610072111c2cd878700ba003c38887130ff5003e223859d0ac2164c3e5859b08320c9400d832d06620d1414c82bb08d2) (ReplayFast.packedGroup 1 0x740018005000208cc4548034800300140208003001a213c0318009000e0114027800100fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  intro h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1506,Z2837,(R Z3945 u84 84)⟩,⟨(R u1 Z370 1),(R u70 Z1940 70),Z3211,Z4018⟩,⟨Z752,Z2268,Z3510,Z4109⟩,⟨(R u71 Z1148 71),(R Z2643 u113 113),Z3825,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u32 Z1610 32) u64 64),(R (R Z2880 u52 52) u64 64),Z3966⟩,⟨Z493,(R u71 Z1993 71),Z3301,(R Z4041 u84 84)⟩,⟨Z860,(R Z2379 u109 109),Z3614,(R Z4135 u109 109)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2729,Z3866,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u70 Z272 70),Z1760,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R Z3982 u84 84)⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z2060,Z3335,Z4060⟩,⟨(R (R Z949 u84 84) u91 91),Z2435,Z3660,Z4151⟩,⟨(R u32 Z1382 32),Z2780,Z3907,(R u32 Z1382 32)⟩⟩,⟨⟨(R u71 Z308 71),Z1828,(R u61 (R u57 Z3112 57) 61),Z4002⟩,⟨(R u7 Z691 7),Z2228,Z3412,(R Z4080 u107 107)⟩,⟨Z1057,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3762,Z4167⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),Z2803,Z3928,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u32 Z1537 32),Z2843,(R Z3949 u91 91)⟩,⟨(R Z443 u42 42),(R u70 Z1947 70),Z3257,Z4026⟩,⟨(R Z786 u96 96),Z2331,Z3563,(R (R Z4123 u107 107) u109 109)⟩,⟨(R u71 Z1156 71),Z2675,Z3829,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u1 Z1653 1),(R (R Z2885 u52 52) u64 64),Z3970⟩,⟨Z544,(R u71 Z2002 71),(R Z3314 u96 96),(R Z4046 u84 84)⟩,⟨Z898,Z2387,Z3619,(R Z4139 u109 109)⟩,⟨Z1339,(R (R Z2751 u113 113) u125 125),Z3876,Z1339⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1794 u97 97) u107 107),(R (R (R Z3077 u52 52) u59 59) u64 64),(R Z3986 u91 91)⟩,⟨(R u6 Z647 6),(R u106 (R u105 Z2148 105) 106),Z3351,(R Z4065 u91 91)⟩,⟨(R Z975 u52 52),(R Z2459 u64 64),Z3719,Z4155⟩,⟨(R u32 Z1387 32),Z2785,Z3911,(R u32 Z1387 32)⟩⟩,⟨⟨(R u71 Z312 71),Z1849,(R u61 (R u57 Z3122 57) 61),Z4006⟩,⟨(R u7 Z706 7),Z2232,Z3433,Z4084⟩,⟨(R u6 Z1077 6),(R (R Z2588 u113 113) u122 122),Z3776,(R u6 Z1077 6)⟩,⟨(R (R (R Z1477 u89 89) u94 94) u125 125),Z2807,Z3932,(R (R (R Z1477 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1541 32),Z2847,Z3956⟩,⟨(R Z468 u73 73),(R u7 Z1965 7),(R Z3261 u125 125),Z4031⟩,⟨(R u1 Z795 1),Z2345,Z3570,(R Z4127 u107 107)⟩,⟨(R u32 Z1181 32),Z2681,Z3854,(R u32 Z1181 32)⟩⟩,⟨⟨Z163,(R Z1715 u42 42),Z2896,Z3974⟩,⟨Z553,Z2016,Z3318,Z4051⟩,⟨Z905,Z2393,Z3641,Z4143⟩,⟨(R Z1347 u59 59),Z2755,Z3897,(R Z1347 u59 59)⟩⟩,⟨⟨(R u7 Z285 7),Z1803,Z3098,Z3992⟩,⟨(R u6 Z653 6),Z2188,Z3372,(R Z4070 u91 91)⟩,⟨Z1037,Z2476,Z3735,Z4159⟩,⟨Z1391,Z2790,(R Z3920 u107 107),Z1391⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1881,(R u61 Z3168 61),Z4010⟩,⟨(R u71 Z723 71),Z2242,Z3439,Z4088⟩,⟨(R (R Z1105 u82 82) u94 94),(R (R Z2593 u82 82) u122 122),Z3784,(R (R Z1105 u82 82) u94 94)⟩,⟨(R u32 Z1483 32),Z2811,Z3936,(R u32 Z1483 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1585 u91 91) u96 96),Z2857,(R Z3962 u109 109)⟩,⟨Z480,(R u7 Z1976 7),Z3293,(R Z4036 u84 84)⟩,⟨Z849,Z2369,Z3578,(R Z4131 u107 107)⟩,⟨Z1286,Z2690,Z3861,Z1286⟩⟩,⟨⟨(R u6 Z255 6),Z1746,Z2909,Z3978⟩,⟨Z577,Z2023,Z3327,Z4056⟩,⟨Z916,Z2416,Z3652,Z4147⟩,⟨Z1378,Z2766,Z3903,Z1378⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1820 u52 52),(R (R Z3102 u122 122) u123 123),(R Z3998 u109 109)⟩,⟨(R u70 Z668 70),(R (R Z2194 u41 41) u59 59),Z3378,(R Z4074 u91 91)⟩,⟨Z1045,Z2486,Z3757,Z4163⟩,⟨Z1395,Z2794,Z3924,Z1395⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u6 Z1923 6),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4014⟩,⟨(R u71 Z730 71),(R u106 Z2263 106),Z3491,Z4105⟩,⟨(R u7 Z1129 7),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3791,(R u7 Z1129 7)⟩,⟨(R u32 Z1493 32),Z2817,Z3941,(R u32 Z1493 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1534,Z2839,(R Z3946 u84 84)⟩,⟨(R u1 Z379 1),(R u70 Z1941 70),Z3231,Z4020⟩,⟨(R u32 Z755 32),Z2269,Z3512,Z4110⟩,⟨(R u71 Z1150 71),(R (R Z2644 u113 113) u123 123),Z3826,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u32 Z1612 32) u64 64),(R (R Z2881 u52 52) u64 64),Z3967⟩,⟨(R (R (R Z524 u73 73) u91 91) u107 107),(R u71 Z1997 71),Z3302,(R Z4043 u84 84)⟩,⟨Z863,Z2382,Z3615,(R Z4136 u109 109)⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2730,Z3868,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u70 Z273 70),Z1763,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3983⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z2061,Z3337,Z4061⟩,⟨Z952,Z2450,Z3672,Z4152⟩,⟨Z1384,Z2781,Z3908,Z1384⟩⟩,⟨⟨(R u71 Z309 71),Z1833,(R u61 (R u57 Z3116 57) 61),Z4003⟩,⟨(R u7 Z694 7),Z2229,Z3415,(R Z4081 u109 109)⟩,⟨(R u6 Z1069 6),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3763,(R u6 Z1069 6)⟩,⟨Z1428,Z2804,Z3929,Z1428⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1538 32),Z2844,(R Z3950 u91 91)⟩,⟨(R u106 Z460 106),(R u70 Z1950 70),(R (R Z3258 u123 123) u125 125),Z4027⟩,⟨(R Z789 u96 96),Z2332,Z3564,(R Z4124 u107 107)⟩,⟨(R u32 Z1172 32),Z2676,Z3830,(R u32 Z1172 32)⟩⟩,⟨⟨Z141,Z1693,Z2886,Z3971⟩,⟨Z550,(R u71 Z2003 71),(R Z3315 u96 96),(R Z4047 u84 84)⟩,⟨Z900,Z2388,Z3620,Z4140⟩,⟨(R (R Z1344 u25 25) u59 59),(R (R Z2752 u113 113) u125 125),Z3880,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1798 u97 97) u107 107),Z3095,Z3987⟩,⟨(R u6 Z648 6),(R u106 (R u105 Z2152 105) 106),Z3353,(R (R Z4067 u91 91) u107 107)⟩,⟨(R Z976 u52 52),(R Z2460 u64 64),Z3721,Z4156⟩,⟨(R u32 Z1388 32),Z2786,Z3912,(R u32 Z1388 32)⟩⟩,⟨⟨(R u71 Z313 71),Z1850,(R u61 (R u57 Z3123 57) 61),Z4007⟩,⟨(R u71 Z714 71),Z2233,Z3434,Z4085⟩,⟨(R u70 Z1086 70),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3778,(R u70 Z1086 70)⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),Z2808,Z3933,(R (R (R Z1479 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1575,Z2849,(R Z3959 u107 107)⟩,⟨Z474,(R u7 Z1967 7),(R (R Z3263 u123 123) u125 125),(R Z4032 u84 84)⟩,⟨(R u65 Z830 65),(R Z2351 u42 42),Z3572,(R Z4128 u107 107)⟩,⟨(R (R Z1210 u84 84) u96 96),Z2684,Z3858,(R (R Z1210 u84 84) u96 96)⟩⟩,⟨⟨Z164,(R u106 Z1733 106),Z2906,Z3975⟩,⟨Z574,Z2017,Z3319,(R Z4053 u107 107)⟩,⟨Z907,Z2394,Z3642,Z4144⟩,⟨Z1375,Z2758,Z3900,Z1375⟩⟩,⟨⟨(R u7 Z286 7),Z1806,(R (R Z3099 u122 122) u123 123),(R Z3995 u107 107)⟩,⟨Z656,(R (R Z2191 u41 41) u59 59),Z3373,(R Z4071 u91 91)⟩,⟨Z1039,Z2482,Z3743,Z4160⟩,⟨(R u32 Z1392 32),Z2791,(R Z3921 u109 109),(R u32 Z1392 32)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R Z3184 u58 58) u64 64),Z4011⟩,⟨(R u71 Z726 71),(R u106 Z2260 106),Z3452,Z4089⟩,⟨(R u7 Z1116 7),Z2594,Z3786,(R u7 Z1116 7)⟩,⟨(R u32 Z1484 32),Z2812,Z3937,(R u32 Z1484 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1589 32),Z2859,Z3963⟩,⟨Z481,(R u7 Z1977 7),Z3295,(R (R Z4038 u84 84) u107 107)⟩,⟨Z852,Z2371,Z3579,(R Z4132 u109 109)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2696 u84 84),Z3862,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u6 Z256 6),Z1748,Z2910,Z3979⟩,⟨Z578,Z2025,Z3328,Z4057⟩,⟨Z921,Z2418,Z3654,Z4148⟩,⟨Z1379,Z2768,Z3904,Z1379⟩⟩,⟨⟨(R u71 Z301 71),(R Z1823 u52 52),(R u61 (R u57 Z3106 57) 61),Z3999⟩,⟨(R u70 Z670 70),(R Z2195 u59 59),Z3382,(R Z4075 u91 91)⟩,⟨Z1048,Z2487,Z3758,Z4164⟩,⟨Z1417,Z2796,Z3925,Z1417⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u6 Z1925 6),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4015 u84 84)⟩,⟨(R u71 Z732 71),(R u106 Z2264 106),Z3498,Z4106⟩,⟨(R u7 Z1130 7),(R (R Z2619 u52 52) u59 59),Z3792,(R u7 Z1130 7)⟩,⟨(R u32 Z1494 32),Z2832,Z3942,(R u32 Z1494 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1535 32),Z2840,Z3947⟩,⟨Z421,(R u70 Z1944 70),(R (R Z3236 u59 59) u64 64),(R Z4023 u109 109)⟩,⟨(R u32 Z758 32),(R Z2298 u41 41),Z3514,Z4111⟩,⟨(R u71 Z1153 71),(R (R Z2646 u113 113) u123 123),Z3827,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u32 Z1613 32) u64 64),(R Z2882 u52 52),Z3968⟩,⟨(R (R (R Z526 u73 73) u91 91) u107 107),(R u71 Z1999 71),Z3304,(R Z4044 u84 84)⟩,⟨Z866,Z2383,Z3616,(R Z4137 u109 109)⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),(R (R Z2747 u113 113) u125 125),Z3874,(R (R (R Z1319 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z274 70),Z1769,(R (R (R Z3075 u58 58) u59 59) u64 64),Z3984⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),(R u106 (R u105 Z2144 105) 106),Z3339,Z4062⟩,⟨Z972,(R Z2456 u64 64),Z3716,Z4153⟩,⟨Z1385,Z2783,(R Z3909 u91 91),Z1385⟩⟩,⟨⟨(R u71 Z310 71),Z1847,(R u61 (R u57 Z3117 57) 61),Z4004⟩,⟨(R u7 Z703 7),Z2230,Z3417,Z4082⟩,⟨(R u6 Z1071 6),(R (R Z2564 u49 49) u52 52),Z3764,(R u6 Z1071 6)⟩,⟨(R (R Z1475 u89 89) u94 94),Z2805,Z3930,(R (R Z1475 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z1539 32),Z2845,Z3952⟩,⟨(R u106 Z463 106),(R u70 Z1951 70),(R (R Z3259 u123 123) u125 125),Z4028⟩,⟨(R Z790 u96 96),Z2333,Z3566,(R Z4125 u107 107)⟩,⟨(R u32 Z1174 32),Z2678,Z3831,(R u32 Z1174 32)⟩⟩,⟨⟨Z161,Z1696,Z2890,Z3972⟩,⟨Z551,(R u71 Z2004 71),(R Z3316 u96 96),(R Z4048 u91 91)⟩,⟨Z902,Z2389,Z3632,Z4141⟩,⟨(R (R Z1345 u25 25) u59 59),Z2753,Z3881,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z278 70),Z1799,Z3096,Z3988⟩,⟨(R u6 Z650 6),(R u106 Z2161 106),Z3355,(R (R Z4068 u91 91) u109 109)⟩,⟨(R Z977 u52 52),(R Z2461 u64 64),Z3722,Z4157⟩,⟨Z1389,Z2787,Z3916,Z1389⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1851,(R u61 (R u57 Z3124 57) 61),Z4008⟩,⟨(R u71 Z720 71),Z2240,Z3436,Z4086⟩,⟨(R u70 Z1093 70),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3780,(R u70 Z1093 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2809,Z3934,(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1576,Z2850,(R Z3960 u107 107)⟩,⟨Z477,(R u7 Z1968 7),Z3291,(R (R Z4033 u84 84) u91 91)⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),(R u106 Z2367 106),Z3575,(R Z4129 u107 107)⟩,⟨(R (R Z1214 u84 84) u96 96),Z2685,Z3859,(R (R Z1214 u84 84) u96 96)⟩⟩,⟨⟨(R Z188 u84 84),(R u106 Z1736 106),Z2907,Z3976⟩,⟨Z575,Z2019,Z3320,(R Z4054 u109 109)⟩,⟨Z911,Z2395,Z3644,Z4145⟩,⟨(R u32 Z1376 32),Z2764,Z3901,(R u32 Z1376 32)⟩⟩,⟨⟨(R u7 Z287 7),Z1812,(R (R Z3100 u122 122) u123 123),(R Z3996 u107 107)⟩,⟨(R u70 Z661 70),(R Z2192 u41 41),Z3375,(R Z4072 u91 91)⟩,⟨Z1041,Z2483,Z3746,Z4161⟩,⟨(R u32 Z1393 32),Z2792,(R Z3922 u109 109),(R u32 Z1393 32)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u6 Z1918 6),Z3198,Z4012⟩,⟨(R u71 Z727 71),(R u106 Z2261 106),Z3488,(R Z4103 u107 107)⟩,⟨(R u7 Z1118 7),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3787,(R u7 Z1118 7)⟩,⟨(R u32 Z1485 32),Z2813,Z3938,(R u32 Z1485 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1595 32),Z2862,Z3964⟩,⟨Z484,(R u7 Z1978 7),Z3296,(R (R Z4039 u84 84) u109 109)⟩,⟨Z856,(R u106 Z2372 106),Z3602,(R Z4133 u109 109)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2699 u84 84),Z3863,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u6 Z257 6),Z1751,Z2911,Z3980⟩,⟨Z579,Z2028,Z3331,Z4058⟩,⟨Z937,(R (R Z2430 u107 107) u109 109),Z3656,Z4149⟩,⟨(R u32 Z1380 32),Z2771,(R Z3905 u84 84),(R u32 Z1380 32)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1824 u52 52),(R u61 (R u57 Z3110 57) 61),Z4000⟩,⟨(R u70 Z674 70),(R (R Z2196 u41 41) u59 59),Z3384,(R Z4076 u91 91)⟩,⟨(R Z1051 u69 69),Z2541,Z3760,Z4165⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),Z2797,Z3926,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1926,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4016⟩,⟨Z739,(R u106 Z2265 106),Z3508,Z4107⟩,⟨(R u71 Z1139 71),(R (R Z2641 u113 113) u123 123),Z3816,(R u71 Z1139 71)⟩,⟨(R u32 Z1496 32),Z2833,Z3943,(R u32 Z1496 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1536 32),Z2841,Z3948⟩,⟨Z424,(R u70 Z1946 70),Z3245,Z4024⟩,⟨Z778,Z2329,Z3515,Z4112⟩,⟨(R u71 Z1155 71),Z2674,Z3828,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u1 Z1644 1),(R (R Z2884 u52 52) u64 64),Z3969⟩,⟨Z527,(R u71 Z2000 71),Z3307,(R Z4045 u84 84)⟩,⟨Z868,Z2385,Z3617,(R Z4138 u109 109)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R (R Z2748 u113 113) u125 125),Z3875,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u70 Z275 70),Z1778,(R (R (R Z3076 u52 52) u58 58) u59 59),(R Z3985 u91 91)⟩,⟨Z633,(R u106 (R u105 Z2147 105) 106),Z3341,(R Z4063 u91 91)⟩,⟨(R Z973 u52 52),(R Z2458 u64 64),Z3718,Z4154⟩,⟨(R u32 Z1386 32),Z2784,(R Z3910 u91 91),(R u32 Z1386 32)⟩⟩,⟨⟨(R u71 Z311 71),Z1848,(R u61 (R u57 Z3118 57) 61),Z4005⟩,⟨(R u7 Z704 7),Z2231,Z3432,Z4083⟩,⟨(R u6 Z1074 6),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3775,(R u6 Z1074 6)⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),Z2806,Z3931,(R (R (R Z1476 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z1540 32),Z2846,Z3955⟩,⟨(R u106 Z466 106),Z1958,(R (R Z3260 u123 123) u125 125),Z4030⟩,⟨Z792,Z2343,Z3568,(R Z4126 u107 107)⟩,⟨(R u32 Z1178 32),Z2679,Z3832,(R u32 Z1178 32)⟩⟩,⟨⟨Z162,Z1705,Z2891,Z3973⟩,⟨Z552,Z2011,Z3317,Z4049⟩,⟨Z903,Z2390,Z3633,Z4142⟩,⟨(R (R Z1346 u25 25) u59 59),Z2754,Z3896,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1800,Z3097,Z3991⟩,⟨(R u6 Z651 6),(R (R u106 Z2169 106) u122 122),Z3359,(R Z4069 u91 91)⟩,⟨Z1035,Z2467,Z3724,Z4158⟩,⟨Z1390,Z2788,(R Z3919 u107 107),Z1390⟩⟩,⟨⟨Z315,Z1852,Z3158,Z4009⟩,⟨(R u71 Z721 71),Z2241,Z3437,Z4087⟩,⟨(R u70 Z1099 70),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3783,(R u70 Z1099 70)⟩,⟨(R u32 Z1482 32),Z2810,Z3935,(R u32 Z1482 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1581 u91 91) u96 96),Z2855,(R Z3961 u109 109)⟩,⟨Z478,(R u7 Z1971 7),Z3292,(R Z4034 u84 84)⟩,⟨Z847,(R u106 Z2368 106),Z3577,(R Z4130 u107 107)⟩,⟨Z1269,Z2687,Z3860,Z1269⟩⟩,⟨⟨(R Z190 u84 84),(R Z1742 u97 97),Z2908,Z3977⟩,⟨Z576,Z2022,Z3321,Z4055⟩,⟨Z913,Z2406,Z3651,Z4146⟩,⟨Z1377,Z2765,Z3902,Z1377⟩⟩,⟨⟨(R u7 Z297 7),Z1814,(R (R Z3101 u122 122) u123 123),(R Z3997 u109 109)⟩,⟨(R u70 Z664 70),(R (R Z2193 u41 41) u59 59),Z3376,(R Z4073 u91 91)⟩,⟨Z1043,Z2484,Z3756,Z4162⟩,⟨(R u32 Z1394 32),Z2793,Z3923,(R u32 Z1394 32)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u6 Z1920 6),(R (R Z3205 u122 122) u125 125),Z4013⟩,⟨(R u71 Z729 71),(R u106 Z2262 106),Z3489,(R Z4104 u109 109)⟩,⟨(R u7 Z1127 7),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3789,(R u7 Z1127 7)⟩,⟨(R u32 Z1492 32),Z2814,Z3940,(R u32 Z1492 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u32 Z1609 32) u64 64),Z2869,Z3965⟩,⟨Z490,(R u71 Z1991 71),Z3298,(R Z4040 u84 84)⟩,⟨Z858,(R u106 Z2374 106),Z3613,(R Z4134 u109 109)⟩,⟨(R (R Z1293 u25 25) u58 58),Z2700,Z3864,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1754,Z3052,(R Z3981 u84 84)⟩,⟨Z580,Z2054,Z3333,Z4059⟩,⟨(R (R Z945 u84 84) u91 91),(R (R Z2434 u107 107) u109 109),Z3658,Z4150⟩,⟨(R u32 Z1381 32),Z2778,(R Z3906 u84 84),(R u32 Z1381 32)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1825 u52 52),(R u61 (R u57 Z3111 57) 61),Z4001⟩,⟨(R Z682 u94 94),Z2223,Z3390,Z4078⟩,⟨(R Z1053 u69 69),Z2560,Z3761,Z4166⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),Z2802,Z3927,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u70 Z1938 70),(R (R Z3210 u94 94) u122 122),(R Z4017 u91 91)⟩,⟨(R u32 Z749 32),Z2266,Z3509,Z4108⟩,⟨(R u71 Z1144 71),(R (R Z2642 u113 113) u123 123),Z3823,(R u71 Z1144 71)⟩,⟨(R u32 Z1497 32),Z2834,Z3944,(R u32 Z1497 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
