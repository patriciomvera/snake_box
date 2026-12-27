import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476681 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (lf 864788446912544912) (lf 7315529805) (lf 66528037642343)) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953443865) (lf 121510330671253) (lf 13577312604388730732592)) (node (node (lf 120409073901723) (lf 1187952) (lf 120409073901723) (lf 120409073901723)) (lf 9298023808194401697948) (lf 68725718556701) (lf 1711436586065690684)) (node (node (lf 125906229502117) (lf 14631256154) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 123710025113761) (lf 3383707))) (node (node (node (lf 11342651529) (lf 3514795) (lf 11342651529) (lf 11342651529)) (lf 103916265447603) (lf 5436465227) (lf 16712016041)) (node (node (lf 6641530511650192507012) (lf 15436128358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184565) (lf 8120885333) (lf 2023543)) (node (node (lf 14832345243) (lf 125354526933016) (lf 14832345243) (lf 14832345243)) (lf 106115691372703) (lf 139103053717709) (lf 14093884496544902529118)) (node (node (lf 1333122668064743432) (lf 138551351017536) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 117111747289283) (lf 1876069) (lf 3227925))) (node (node (node (lf 253969) (lf 3375473) (lf 253969) (lf 253969)) (lf 11437512784544570728470) (lf 14966972615) (lf 138554371768492)) (node (node (lf 819742003734659206) (lf 15033491552) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015911276699) (lf 104576584816600607743361050) (lf 16577781943)) (node (node (lf 6375858207) (lf 11275206696) (lf 6375858207) (lf 6375858207)) (lf 9371806279240076607646) (lf 52232909938767) (lf 140204310388959)) (node (node (lf 128105521160357) (lf 16643981398) (lf 128105521160357) (lf 128105521160357)) (lf 14027382981) (lf 1062977070778040484) (lf 3424565))) (node (node (node (lf 270353) (lf 3473785) (lf 270353) (lf 270353)) (lf 35737953558581) (lf 6107619411) (lf 140203773452495)) (node (node (lf 6789122479188201341064) (lf 1523857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187741) (lf 9224371956933029609626) (lf 8523849851)) (node (node (lf 53330676293661) (lf 139650057355316) (lf 53330676293661) (lf 53330676293661)) (lf 106115557171377) (lf 1008928926708908190) (lf 141304224751841)) (node (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 6107553867) (lf 131407277777063) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 14027432139) (lf 62129454227497)) (node (node (lf 46732801187861) (lf 1187973) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719541) (lf 117112082825364) (lf 203417839386706)) (node (node (lf 981886983952629915) (lf 16912621692) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 139103322218715) (lf 141304224768221)) (node (node (lf 1026919682631049348) (lf 1523824) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14161600707) (lf 141302345474209) (lf 3195149))) (node (node (node (lf 630813) (lf 3457381) (lf 630813) (lf 630813)) (lf 101716973625493) (lf 5302214727) (lf 7584194661)) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 8120885273) (lf 8121147447)) (node (node (lf 12684861589) (lf 138548666662936) (lf 12684861589) (lf 12684861589)) (lf 105015911309487) (lf 9298167940976811344028) (lf 14093884494345342271550)) (node (node (lf 101716168335525) (lf 123159530176596) (lf 101716168335525) (lf 101716168335525)) (lf 15369609413) (lf 195720049893444) (lf 3195163))) (node (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (lf 135802505339063) (lf 1712209) (lf 1135037413527748780)) (node (node (lf 1677910037) (lf 16644104312) (lf 1677910037) (lf 1677910037)) (lf 1126004373065261210) (lf 138003676373211) (lf 1693419988264484920)) (node (node (lf 14966595743) (lf 100067638165556) (lf 14966595743) (lf 14966595743)) (lf 11806208975238779568176) (lf 69825364451359) (lf 9445881521099734106334)) (node (node (lf 8560081976655523119240) (lf 125358956118106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15637995657) (lf 1892455) (lf 3408183))) (node (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (lf 35737953558569) (lf 14698569923) (lf 131407076245678)) (node (node (lf 828750302635278472) (lf 14228267092) (lf 828750302635278472) (lf 828750302635278472)) (lf 139100906021045) (lf 53332555817045) (lf 8523833435)) (node (node (lf 123705863954585) (lf 12214517814) (lf 123705863954585) (lf 123705863954585)) (lf 141300197728433) (lf 1843297) (lf 1157564759124410592)) (node (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 131407143297191) (lf 3522881)))) (node (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (lf 12550824083) (lf 14027432133) (lf 15638257893)) (node (node (lf 117108257235091) (lf 12214902838) (lf 117108257235091) (lf 117108257235091)) (lf 106115288719529) (lf 5839151175) (lf 2023603)) (node (node (lf 4093911069) (lf 98966247473176) (lf 4093911069) (lf 4093911069)) (lf 69823216672799) (lf 121510733455517) (lf 141304224522429)) (node (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (lf 8338874188302428700867) (lf 1153045214564941984) (lf 3326221))) (node (node (node (lf 1679505) (lf 3424615) (lf 1679505) (lf 1679505)) (lf 828761849185206420) (lf 7449862223) (lf 8389501005)) (node (node (lf 87421443301523) (lf 11275395112) (lf 87421443301523) (lf 87421443301523)) (lf 7084382990303170461848) (lf 8120967193) (lf 7986798679)) (node (node (lf 1302559) (lf 12483625000) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 1826911) (lf 141304358953199)) (node (node (lf 97318121824393) (lf 136353669906516) (lf 97318121824393) (lf 97318121824393)) (lf 1630279) (lf 128108474425509) (lf 3424553))) (node (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (lf 135801968320663) (lf 14027448525) (lf 7584211023)) (node (node (lf 88520954929301) (lf 10201735192) (lf 88520954929301) (lf 88520954929301)) (lf 35738221977629) (lf 138003542139083) (lf 141303956185273)) (node (node (lf 12819095703) (lf 12080300084) (lf 12819095703) (lf 12819095703)) (lf 106115691421881) (lf 123710025195727) (lf 9445881518900173848766)) (node (node (lf 11879686309) (lf 138553095848026) (lf 11879686309) (lf 11879686309)) (lf 127557309087940) (lf 1612353544764842054) (lf 3522871))) (node (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 66524279136297) (lf 51132995625029) (lf 62129856946257)) (node (node (lf 155033153011739) (lf 14630920282) (lf 155033153011739) (lf 155033153011739)) (lf 106115557138589) (lf 68725718605909) (lf 16980598971)) (node (node (lf 123708011454621) (lf 126456051843126) (lf 123708011454621) (lf 123708011454621)) (lf 141300197630113) (lf 53332689952801) (lf 1157563659344150720)) (node (node (lf 1369129474381381648) (lf 139653412798566) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 119860459299010) (lf 8781695141208057757862) (lf 3342661)))) (node (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 169328817668149) (lf 15906480325) (lf 15638257833)) (node (node (lf 99516339658901) (lf 1089622) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 5839052823) (lf 1859795)) (node (node (lf 6241624093) (lf 116558433779736) (lf 6241624093) (lf 6241624093)) (lf 106115691405487) (lf 139103322218709) (lf 1153060609606779068)) (node (node (lf 1035927981531652230) (lf 125357211287616) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 178127595208773) (lf 15504023779) (lf 3260687))) (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (lf 34638441930775) (lf 16040730831) (lf 68726792429645)) (node (node (lf 6715326495144419672198) (lf 12886007872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9150449853405299277976) (lf 51133398278219) (lf 16712130791)) (node (node (lf 4228112411) (lf 119858042454056) (lf 4228112411) (lf 4228112411)) (lf 9371810785588751548590) (lf 53332690034719) (lf 141304358887615)) (node (node (lf 101716705222821) (lf 15033172054) (lf 101716705222821) (lf 101716705222821)) (lf 15503777987) (lf 130307766132901) (lf 3211569))) (node (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (lf 9076626847213796245654) (lf 1008921229322190992) (lf 8523735143)) (node (node (lf 88520954912905) (lf 12080783412) (lf 88520954912905) (lf 88520954912905)) (lf 1423172670715232284) (lf 138003676356763) (lf 136905708339384)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 106115691389089) (lf 140202833862815) (lf 141304359002305)) (node (node (lf 15906218149) (lf 15033303136) (lf 15906218149) (lf 15906218149)) (lf 127557309087880) (lf 128108608643271) (lf 3162431))) (node (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (lf 66524816023605) (lf 5704818709) (lf 13577312605488510992432)) (node (node (lf 120407060603027) (lf 15302008932) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 68725987057749) (lf 2072701)) (node (node (lf 8265006124671624773776) (lf 139650191573046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602264933595480224) (lf 123710025212113) (lf 3449251)) (node (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (lf 6241755211) (lf 1908841) (lf 3162443))))) (node (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (lf 864788446912512144) (lf 6241755205) (lf 62129454243881)) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (lf 66524816023593) (lf 120960574963908) (lf 1007735)) (node (node (lf 120409073868947) (lf 16643981329) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808194401632412) (lf 105180088500219139439820828) (lf 1711436586065559612)) (node (node (lf 810742502202318980) (lf 15033909344) (lf 810742502202318980) (lf 810742502202318980)) (lf 14161584323) (lf 141302345490593) (lf 3178761))) (node (node (node (lf 6198790635083801870468) (lf 3375461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716973740181) (lf 5436465223) (lf 1117020816129425576)) (node (node (lf 7822122132367603810436) (lf 1089648) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973658265) (lf 5839167513) (lf 8523817079)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 140200686117047) (lf 139103053717661) (lf 14093884496544902529086)) (node (node (lf 10920940896786848227336) (lf 139650862661696) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 125907840311491) (lf 1603340847951945796) (lf 3277077))) (node (node (node (lf 647185) (lf 3408241) (lf 647185) (lf 647185)) (lf 1396180759832092694) (lf 16040714439) (lf 130307430383788)) (node (node (lf 1253401) (lf 15301927012) (lf 1253401) (lf 1253401)) (lf 855787295844221082) (lf 104576584825607806998102042) (lf 1144050661371723958)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 1581121) (lf 69825364451415) (lf 140204310388927)) (node (node (lf 128104447385737) (lf 16912449622) (lf 128104447385737) (lf 128104447385737)) (lf 15637995717) (lf 1044961022799544484) (lf 3473717))) (node (node (node (lf 401425) (lf 3506553) (lf 401425) (lf 401425)) (lf 31339772813353) (lf 14698586323) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 12885426193) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472891) (lf 9224362949183415074970) (lf 1024123)) (node (node (lf 53330676293657) (lf 12483739702) (lf 53330676293657) (lf 53330676293657)) (lf 106115557171361) (lf 1144037465621479582) (lf 141304224751809)) (node (node (lf 16040468655) (lf 15301738596) (lf 16040468655) (lf 16040468655)) (lf 1486237360290627659) (lf 131407143526567) (lf 3408193)))) (node (node (node (node (lf 106662426886276) (lf 3408215) (lf 106662426886276) (lf 106662426886276)) (lf 12148170899) (lf 13758980293) (lf 66527500738601)) (node (node (lf 1243039678521868309) (lf 10201636888) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 101717107974313) (lf 990909030104334484) (lf 2056439)) (node (node (lf 2214830107) (lf 17046683665) (lf 2214830107) (lf 2214830107)) (lf 35738356211743) (lf 123709890977949) (lf 139105067180253)) (node (node (lf 100617059377319) (lf 16644522104) (lf 100617059377319) (lf 100617059377319)) (lf 15235342531) (lf 141302345375905) (lf 3244301))) (node (node (node (lf 147339658625040) (lf 3539301) (lf 147339658625040) (lf 147339658625040)) (lf 103915996881045) (lf 6375989323) (lf 8389533805)) (node (node (lf 30238650343447) (lf 1105937) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184553) (lf 8120967253) (lf 8523800679)) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (lf 105015911309471) (lf 9298167940976811278492) (lf 115457101795695841518534718)) (node (node (lf 92919941079177) (lf 125358553464916) (lf 92919941079177) (lf 92919941079177)) (lf 15369674949) (lf 195720318328900) (lf 3277089))) (node (node (node (lf 1433745) (lf 3539313) (lf 1433745) (lf 1433745)) (lf 105015642841239) (lf 62128917192783) (lf 1957999)) (node (node (lf 2214797333) (lf 16912539772) (lf 2214797333) (lf 2214797333)) (lf 1126003273486450842) (lf 122610379350171) (lf 141303956300009)) (node (node (lf 10671579287) (lf 12483723316) (lf 10671579287) (lf 10671579287)) (lf 11806208975238779568160) (lf 69825364418639) (lf 9445881521099734106302)) (node (node (lf 8560118005452542083208) (lf 126458467762266) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15638077637) (lf 13208400242012188368966) (lf 3424567))) (node (node (node (lf 1450129) (lf 3375485) (lf 1450129) (lf 1450129)) (lf 35737953558553) (lf 14698569875) (lf 139654017433774)) (node (node (lf 828750302635262088) (lf 704529) (lf 828750302635262088) (lf 828750302635262088)) (lf 139100906021037) (lf 53332555817037) (lf 1007707)) (node (node (lf 123708011454623) (lf 119858981978166) (lf 123708011454623) (lf 123708011454623)) (lf 141300197728417) (lf 6510338141) (lf 1157564759124410560)) (node (node (lf 1071961176731410598) (lf 15435956326) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 120410416439491) (lf 135805189808295) (lf 3547567)))) (node (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (lf 837769598330101906) (lf 14832771277) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 1523845) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719513) (lf 5839151127) (lf 2056419)) (node (node (lf 6241394717) (lf 100065759117336) (lf 6241394717) (lf 6241394717)) (lf 1432179870104207390) (lf 139103053766861) (lf 139104127525053)) (node (node (lf 819750800968704134) (lf 12885606464) (lf 819750800968704134) (lf 819750800968704134)) (lf 1613893) (lf 9445746397716005126304) (lf 3162383))) (node (node (node (lf 1286277) (lf 3457383) (lf 1286277) (lf 1286277)) (lf 846776247694688404) (lf 14027448523) (lf 68727060930661)) (node (node (lf 100615582834835) (lf 12080701492) (lf 100615582834835) (lf 100615582834835)) (lf 9150449853405433594024) (lf 1794139) (lf 7986798647)) (node (node (lf 2214846491) (lf 105564391079976) (lf 2214846491) (lf 2214846491)) (lf 140200551833775) (lf 53332690034775) (lf 141304358953183)) (node (node (lf 128104984289447) (lf 138552693194836) (lf 128104984289447) (lf 128104984289447)) (lf 56630687948871) (lf 130307497681093) (lf 3457321))) (node (node (node (lf 1695879) (lf 3473779) (lf 1695879) (lf 1695879)) (lf 7010591510958326464662) (lf 123709085573325) (lf 69826572574823)) (node (node (lf 84122774184073) (lf 11274616849) (lf 84122774184073) (lf 84122774184073)) (lf 68723839311925) (lf 121510733373595) (lf 140754200477928)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (lf 106115691421873) (lf 140202833862875) (lf 9408965512754617893054)) (node (node (lf 12685025453) (lf 139652607492186) (lf 12685025453) (lf 12685025453)) (lf 114362498449544) (lf 13208400242012188368966) (lf 3178813))) (node (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (lf 66524279136281) (lf 46734814781461) (lf 62129856913457)) (node (node (lf 102815008792731) (lf 15033171985) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 51133398294557) (lf 17114816731)) (node (node (lf 123708011454617) (lf 12214730806) (lf 123708011454617) (lf 123708011454617)) (lf 7121298999747529801888) (lf 6510321745) (lf 3219847)) (node (node (lf 1369155862660448272) (lf 16643981424) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 119860593516738) (lf 9076843046387410583718) (lf 3162439)))) (node (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (lf 1387141674337476628) (lf 15906611405) (lf 16712016101)) (node (node (lf 117108525703317) (lf 14630821978) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297241) (lf 52232641470535) (lf 1859763)) (node (node (lf 10805813403) (lf 10201251864) (lf 10805813403) (lf 10805813403)) (lf 106115691405471) (lf 123709890928797) (lf 1139548160517701820)) (node (node (lf 1384489) (lf 126456722931776) (lf 1384489) (lf 1384489)) (lf 13758931139) (lf 15369789635) (lf 3293455))) (node (node (node (lf 1679517) (lf 3441003) (lf 1679517) (lf 1679517)) (lf 1396180759832100919) (lf 13893198023) (lf 139104127590605)) (node (node (lf 711652314142883974) (lf 14228185172) (lf 711652314142883974) (lf 711652314142883974)) (lf 105016045559987) (lf 52232909905995) (lf 16712130743)) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (lf 9371810785588751548574) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 97318121808009) (lf 15301640278) (lf 97318121808009) (lf 97318121808009)) (lf 15503843527) (lf 128108474179749) (lf 3309873))) (node (node (node (lf 927837191354318982) (lf 3408249) (lf 927837191354318982) (lf 927837191354318982)) (lf 9076653869361651826838) (lf 1728595) (lf 7449927759)) (node (node (lf 101715631349909) (lf 12214255633) (lf 101715631349909) (lf 101715631349909)) (lf 1423205656265465884) (lf 9224371956933029675210) (lf 1153058410315186360)) (node (node (lf 35736342749209) (lf 12080513076) (lf 35736342749209) (lf 35736342749209)) (lf 141300197744825) (lf 140202699612367) (lf 141304358969569)) (node (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 127557309071496) (lf 128108608643239) (lf 3211583))) (node (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (lf 31339638497305) (lf 12544200348022960848916) (lf 111225344864161882050265136)) (node (node (lf 120409073885339) (lf 15435874321) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 68725987057741) (lf 68727731888189)) (node (node (lf 99517413531813) (lf 12886425664) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933327044768) (lf 141302345490653) (lf 3482023)) (node (node (lf 106114751783081) (lf 139654620758136) (lf 106114751783081) (lf 106114751783081)) (lf 7315497035) (lf 62129454243941) (lf 3195211))))) (node (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (lf 864788446778294416) (lf 7315497029) (lf 66527500754985)) (node (node (lf 29139004497941) (lf 1106053) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023577) (lf 990909030104334484) (lf 974931)) (node (node (lf 837756402579759250) (lf 16644186232) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298010295745849426076) (lf 123709890978005) (lf 14020088513050138345532)) (node (node (lf 1026915284316102788) (lf 15302344804) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15235326147) (lf 141302345474257) (lf 3227913))) (node (node (node (lf 237585) (lf 3391845) (lf 237585) (lf 237585)) (lf 103916265447589) (lf 6376005711) (lf 1630370142700273738)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614280873) (lf 8120967255) (lf 8121147495)) (node (node (lf 12684894365) (lf 10201464856) (lf 12684894365) (lf 12684894365)) (lf 140200686117039) (lf 9298167940976811344076) (lf 14093884496544902398014)) (node (node (lf 10920940896786848227336) (lf 14227783764) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 125908377182403) (lf 195720318353509) (lf 3424537))) (node (node (node (lf 647199) (lf 3441009) (lf 647199) (lf 647199)) (lf 105015777091751) (lf 16040845519) (lf 138554371571884)) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (lf 1126004373065261234) (lf 122610379350227) (lf 2039929)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 35738356260913) (lf 52232909938719) (lf 140204310257855)) (node (node (lf 6789194545579406164104) (lf 17046683734) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277897) (lf 1062975421309026468) (lf 3522869))) (node (node (node (lf 663569) (lf 3539321) (lf 663569) (lf 663569)) (lf 31339772813337) (lf 14295916739) (lf 139654017630414)) (node (node (lf 828750302635278484) (lf 12886089792) (lf 828750302635278484) (lf 828750302635278484)) (lf 103916399665325) (lf 9224371956382669815962) (lf 8389615707)) (node (node (lf 87046200935750735069642768) (lf 105565330604086) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 141300197728441) (lf 1144037465621381278) (lf 141304224555201)) (node (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 127008828350631) (lf 3440961)))) (node (node (node (node (lf 1122437) (lf 3424599) (lf 1122437) (lf 1122437)) (lf 12550856883) (lf 14832738507) (lf 66528037642281)) (node (node (lf 86321931657363) (lf 11275378728) (lf 86321931657363) (lf 86321931657363)) (lf 101717107974297) (lf 120960574849172) (lf 2023651)) (node (node (lf 4093878299) (lf 17046839422) (lf 4093878299) (lf 4093878299)) (lf 69823350956087) (lf 121510733455565) (lf 141304224653533)) (node (node (lf 127005338443943) (lf 16912957564) (lf 127005338443943) (lf 127005338443943)) (lf 14161633475) (lf 1153045214564942032) (lf 3260685))) (node (node (node (lf 1286289) (lf 3359079) (lf 1286289) (lf 1286289)) (lf 846777897163571364) (lf 6375989319) (lf 8389501029)) (node (node (lf 47832447000599) (lf 1187975) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184537) (lf 6510256153) (lf 8523800663)) (node (node (lf 14832607389) (lf 98967321215016) (lf 14832607389) (lf 14832607389)) (lf 140200551866551) (lf 9298154428528259072156) (lf 141304358985967)) (node (node (lf 128104447402149) (lf 126458065109076) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 130307766132963) (lf 3375401))) (node (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (lf 105015642742935) (lf 62128917192781) (lf 7584211047)) (node (node (lf 1677893641) (lf 17046757502) (lf 1677893641) (lf 1677893641)) (lf 1126004372998078618) (lf 121510733439179) (lf 141303956299961)) (node (node (lf 12819095707) (lf 105565196386356) (lf 12819095707) (lf 12819095707)) (lf 11806208975238511067168) (lf 69825364418591) (lf 9445881521099733975230)) (node (node (lf 8560118009301034123400) (lf 14630649946) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14027366537) (lf 1612353545167503463) (lf 3473719))) (node (node (node (lf 1712273) (lf 3391869) (lf 1712273) (lf 1712273)) (lf 66524816023607) (lf 1744981) (lf 1144045712428351662)) (node (node (lf 1269787) (lf 1187926) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 68725987057755) (lf 17114833147)) (node (node (lf 106113677893785) (lf 123157516910646) (lf 106113677893785) (lf 106113677893785)) (lf 141300197695665) (lf 53332690051153) (lf 1157564759124213952)) (node (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (lf 113263389532354) (lf 9076870068535266394310) (lf 3178821)))) (node (node (node (node (lf 1122439) (lf 3440987) (lf 1122439) (lf 1122439)) (lf 1482805) (lf 15906513101) (lf 16712016103)) (node (node (lf 117108525670547) (lf 12885991488) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184567) (lf 6376054855) (lf 2056403)) (node (node (lf 4093878293) (lf 12483493912) (lf 4093878293) (lf 4093878293)) (lf 1432213955031851038) (lf 139103053766813) (lf 1153060609606910172)) (node (node (lf 1035923583082487942) (lf 119859653066816) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55531042086981) (lf 1153045214564843680) (lf 3211535))) (node (node (node (lf 1417349) (lf 3539303) (lf 1417349) (lf 1417349)) (lf 846777897163456660) (lf 14027448519) (lf 62129722662989)) (node (node (lf 100615985504407) (lf 12214919222) (lf 100615985504407) (lf 100615985504407)) (lf 9150418326558640242840) (lf 52233044189267) (lf 7986667575)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 140200551833759) (lf 53332690034767) (lf 141304358953151)) (node (node (lf 101716168335497) (lf 139652204838996) (lf 101716168335497) (lf 101716168335497)) (lf 179226167328839) (lf 125909316706469) (lf 3522857))) (node (node (node (lf 1433759) (lf 3539315) (lf 1433759) (lf 1433759)) (lf 9076653869361651925158) (lf 15101206735) (lf 62129856897103)) (node (node (lf 101715094462613) (lf 11275477032) (lf 101715094462613) (lf 101715094462613)) (lf 68723839311901) (lf 122610245066907) (lf 1153058410315186360)) (node (node (lf 14966841503) (lf 123157382692916) (lf 14966841503) (lf 14966841503)) (lf 106115691421857) (lf 123710025195679) (lf 141304359002361)) (node (node (lf 15906250925) (lf 125359358771296) (lf 15906250925) (lf 15906250925)) (lf 1044949476048404616) (lf 1612353545167495238) (lf 3277117))) (node (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (lf 35737953542185) (lf 6241820741) (lf 62129856716849)) (node (node (lf 120407194837147) (lf 15033573472) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 68725718605901) (lf 17114816699)) (node (node (lf 7084274890716363292816) (lf 136351656640566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602264933595545776) (lf 6510321697) (lf 3350935)) (node (node (lf 1369155863667154960) (lf 16912449648) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1679437) (lf 9076870068535266164902) (lf 3227975)))) (node (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (lf 169328549208084) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 117110136316053) (lf 15033475168) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703145) (lf 103367511432038389123694614) (lf 1728691)) (node (node (lf 10537361557) (lf 119856968712216) (lf 10537361557) (lf 10537361557)) (lf 140200686117051) (lf 139103322218701) (lf 1153060608667254972)) (node (node (lf 1333122668064800809) (lf 12885819456) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 14295802051) (lf 15504007363) (lf 3326223))) (node (node (node (lf 1679533) (lf 3457387) (lf 1679533) (lf 1679533)) (lf 11437512784544570728470) (lf 14966972619) (lf 139104127590573)) (node (node (lf 819738705199775878) (lf 1106006) (lf 819738705199775878) (lf 819738705199775878)) (lf 105016045559963) (lf 104576584825608357357961290) (lf 17114783975)) (node (node (lf 4228112407) (lf 125355600674856) (lf 4228112407) (lf 4228112407)) (lf 9371810785588751483038) (lf 69825498701903) (lf 140204578824415)) (node (node (lf 128104984289445) (lf 15435874390) (lf 128104984289445) (lf 128104984289445)) (lf 127007486173379) (lf 130307497435301) (lf 3375413))) (node (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (lf 9076653868811560468630) (lf 5839167571) (lf 8523735119)) (node (node (lf 101715094446217) (lf 12215001142) (lf 101715094446217) (lf 101715094446217)) (lf 106115557187765) (lf 8191345281055680184474) (lf 140754200363192)) (node (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (lf 141300197744817) (lf 140202699612319) (lf 141304358969537)) (node (node (lf 1062952877965025444) (lf 138553498501216) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1663051) (lf 135805726957799) (lf 3277119))) (node (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (lf 66524279119913) (lf 121510330785941) (lf 13577312605488510795824)) (node (node (lf 102815008776339) (lf 15436226662) (lf 102815008776339) (lf 102815008776339)) (lf 7084401006900703232156) (lf 68725987057693) (lf 68726792364093)) (node (node (lf 125905692598437) (lf 14228602964) (lf 125905692598437) (lf 125905692598437)) (lf 9445602263833815416992) (lf 123710025212065) (lf 3514795)) (node (node (lf 106114751766697) (lf 139654889193596) (lf 106114751766697) (lf 106114751766697)) (lf 5436448837) (lf 66527500755045) (lf 3342667))))) (node (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (lf 12282405043) (lf 7315628109) (lf 66528037642341)) (node (node (lf 46732801155093) (lf 1089553) (lf 46732801155093) (lf 46732801155093)) (lf 66524279021593) (lf 120960574963860) (lf 1007699)) (node (node (lf 981871590655615122) (lf 16912449553) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808193998979228) (lf 123709890977997) (lf 1711436585126035516)) (node (node (lf 1026919682362613892) (lf 15436562534) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 13624729795) (lf 123709890896033) (lf 3178765))) (node (node (node (lf 630801) (lf 3424613) (lf 630801) (lf 630801)) (lf 103916265447573) (lf 7449747535) (lf 1941613)) (node (node (lf 7822230220957885309060) (lf 16912523388) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614280857) (lf 6510272537) (lf 8121147479)) (node (node (lf 14832378013) (lf 136349643374616) (lf 14832378013) (lf 14832378013)) (lf 140200686117023) (lf 8265136760400524181660) (lf 14093884496544365527102)) (node (node (lf 97318121824421) (lf 119860995244116) (lf 97318121824421) (lf 97318121824421)) (lf 14295867589) (lf 1603340847951945796) (lf 3162395))) (node (node (node (lf 148439304486928) (lf 3457393) (lf 148439304486928) (lf 148439304486928)) (lf 105015777091735) (lf 8781650092566125297862) (lf 1135037413527748780)) (node (node (lf 13745439023113) (lf 1106032) (lf 13745439023113) (lf 13745439023113)) (lf 9224227824150620029082) (lf 122610379350219) (lf 8121032761)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 35738356228145) (lf 69825364451407) (lf 140203773386943)) (node (node (lf 8560118009301034123428) (lf 123159932829786) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15638077639) (lf 1062977070777794724) (lf 3359031))) (node (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (lf 66524279136309) (lf 14295916691) (lf 139654017630382)) (node (node (lf 828746454143238280) (lf 14227767313) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916399665309) (lf 1810525) (lf 1040507)) (node (node (lf 106113677910169) (lf 116560447045686) (lf 106113677910169) (lf 106113677910169)) (lf 106115557105825) (lf 1144036915530023070) (lf 141303956119745)) (node (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 135805726941383) (lf 3473729)))) (node (node (node (node (lf 1220741) (lf 3490135) (lf 1220741) (lf 1220741)) (lf 12282388627) (lf 15906480331) (lf 136904835916005)) (node (node (lf 99516071190675) (lf 12080685108) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297269) (lf 6376054867) (lf 2023635)) (node (node (lf 2214830101) (lf 92369177608216) (lf 2214830101) (lf 2214830101)) (lf 69823350956063) (lf 139103053766869) (lf 141304224653501)) (node (node (lf 127005875314855) (lf 17047175294) (lf 127005875314855) (lf 127005875314855)) (lf 15235375299) (lf 1013431976714698912) (lf 3293453))) (node (node (node (lf 1417361) (lf 3408231) (lf 1417361) (lf 1417361)) (lf 846777897163571348) (lf 7449731143) (lf 7315693645)) (node (node (lf 47832447049751) (lf 10201653272) (lf 47832447049751) (lf 47832447049751)) (lf 136901614182553) (lf 8120868889) (lf 8523800631)) (node (node (lf 8117414157133615939732) (lf 100066832859176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866543) (lf 9298167940976408625308) (lf 141304358985951)) (node (node (lf 101716705222823) (lf 14227996756) (lf 101716705222823) (lf 101716705222823)) (lf 8412670172895966150788) (lf 128108474425541) (lf 3408169))) (node (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (lf 135802505322647) (lf 12396644407632502292496) (lf 8523751535)) (node (node (lf 84626873552489231146975240) (lf 10200743953) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1548349) (lf 121510733439131) (lf 136905775456441)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (lf 11806208974138999439392) (lf 105784551419033653416149022) (lf 9445881521099197104318)) (node (node (lf 8560118009301034107016) (lf 136354072559706) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15637979273) (lf 1612349146718330950) (lf 3506487))) (node (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 31339772715033) (lf 5704933397) (lf 62129856946281)) (node (node (lf 50029859676187) (lf 14630469649) (lf 50029859676187) (lf 50029859676187)) (lf 106115557138605) (lf 53332555816989) (lf 16980599003)) (node (node (lf 123705863938201) (lf 125356540198966) (lf 123705863938201) (lf 123705863938201)) (lf 141300197695649) (lf 6510338129) (lf 1157564758855778496)) (node (node (lf 62126769446953) (lf 138553901154406) (lf 62126769446953) (lf 62126769446953)) (lf 119860593524939) (lf 9076870068535266394278) (lf 3227973)))) (node (node (node (node (lf 1237127) (lf 3277149) (lf 1237127) (lf 1237127)) (lf 1387141674337476628) (lf 14832738501) (lf 136904835915945)) (node (node (lf 117110136283283) (lf 14228168788) (lf 117110136283283) (lf 117110136283283)) (lf 101717107875993) (lf 6376054807) (lf 2056371)) (node (node (lf 6241361941) (lf 105563317338136) (lf 6241361941) (lf 6241361941)) (lf 106115691405495) (lf 123709890928845) (lf 1153060609606910140)) (node (node (lf 1035927981128999046) (lf 123158187999296) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 178126521466949) (lf 1153045214430625952) (lf 3244303))) (node (node (node (lf 1679493) (lf 3359083) (lf 1679493) (lf 1679493)) (lf 1499191) (lf 14966989007) (lf 68727060930637)) (node (node (lf 100615985488019) (lf 1523847) (lf 100615985488019) (lf 100615985488019)) (lf 9150449853405433495704) (lf 52233044189259) (lf 17114800375)) (node (node (lf 6375612447) (lf 11274993704) (lf 6375612447) (lf 6375612447)) (lf 7084410014100092207262) (lf 69825498701915) (lf 141304358887647)) (node (node (lf 128105521160359) (lf 14630469718) (lf 128105521160359) (lf 128105521160359)) (lf 13893165251) (lf 130307766132933) (lf 3178801))) (node (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 9076653869361651925142) (lf 15101206733) (lf 69826572574799)) (node (node (lf 88520954929289) (lf 12080021521) (lf 88520954929289) (lf 88520954929289)) (lf 68723570810909) (lf 122610245001371) (lf 140754200477880)) (node (node (lf 8191210140627843104918) (lf 125356405981236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744829) (lf 140202833862863) (lf 141304359002337)) (node (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (lf 127556637982856) (lf 131407277777123) (lf 3309885))) (node (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (lf 35737953542169) (lf 6241820693) (lf 13577312605488510992464)) (node (node (lf 102814874558611) (lf 15301640209) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472861) (lf 68725718605853) (lf 16846119099)) (node (node (lf 8264866511433774596240) (lf 138550679928886) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602264933595545760) (lf 12986944728738600452128) (lf 3416479)) (node (node (lf 97318524526761) (lf 17046683760) (lf 97318524526761) (lf 97318524526761)) (lf 5167996997) (lf 9076870067985174806694) (lf 3342663)))) (node (node (node (node (lf 145137145610249) (lf 3490145) (lf 145137145610249) (lf 145137145610249)) (lf 1387141674337476628) (lf 1695823) (lf 15638241449)) (node (node (lf 117110136348821) (lf 15301910628) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703129) (lf 6510272597) (lf 1126035161941164210)) (node (node (lf 12684861595) (lf 123155503644696) (lf 12684861595) (lf 12684861595)) (lf 106115691372719) (lf 139103322218653) (lf 2089087)) (node (node (lf 1333122667527872520) (lf 136352327729216) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 15369543875) (lf 126459139875010) (lf 3178773))) (node (node (node (lf 918828892453732484) (lf 3285391) (lf 918828892453732484) (lf 918828892453732484)) (lf 1396180759429439510) (lf 16040714443) (lf 138554371768524)) (node (node (lf 819742003801809030) (lf 14630838362) (lf 819742003801809030) (lf 819742003801809030)) (lf 103916399648923) (lf 104576584825608357357961242) (lf 17114783927)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 9371810785588483047582) (lf 69825498701855) (lf 140204578824383)) (node (node (lf 101716168319113) (lf 917590) (lf 101716168319113) (lf 101716168319113)) (lf 1035941177349128326) (lf 1062977070778040516) (lf 3391797))) (node (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (lf 1515577) (lf 6107603027) (lf 69826438291535)) (node (node (lf 101715631349897) (lf 1523729) (lf 101715631349897) (lf 101715631349897)) (lf 106115557187757) (lf 9224371956933029675162) (lf 2056315)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744801) (lf 1144037465621479630) (lf 141304358772929)) (node (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 6107537483) (lf 131407277777095) (lf 3350935))) (node (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 117112149942421) (lf 13577312605488242360368)) (node (node (lf 120407194820755) (lf 917521) (lf 120407194820755) (lf 120407194820755)) (lf 9298023808194401697964) (lf 68725718556749) (lf 1711436586065690716)) (node (node (lf 125906229469349) (lf 1523798) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 141302345490641) (lf 3547567)) (node (lf 797232803100295312) (lf 6241787981) (lf 57731273498665) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2476681 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9e3ac8714954b0eac1ed4aa38c1e1b4a550c85f10fd1fd642b87f494fb29f43df4a9f840e1aec1478258953b1bb43ac8a9b85e61c5a54cc87b10592a5e20b803e952b1adc3ad86d69523025c2434a8d85de00fa545c6eb08be1a22542c40d1519031643c887f0f021de43de87e10f96086c1a580c5047929d63fc88670fd928962218a2494cb198c221805a94b31ae434f4a458d461c8a51bc62d0c4928b6435883790f620da512c1e900b5287e36f86eb0dc6271c4ee8a1f144a291436f8a25145a0b2a512ca25146e287c37389df0dc6277437589c70dbe23d4460889d05da0bac01f8a5909be138434783e714ea1d4a52cc6e313ba0bb447a889d05d600fc5128a37143e1b9c4ef86eb138e1b7c46082bd02061d4c34784db07d2002a516ca25143e1bac4e386df151628b2512c6eb138e2a1407d86e713be230447a8a65065e28dc50f86e313ba1b7c44e8a9105d600fc512874b0e2a1adc31d8a5913b5289637189dd15220ba44aa82cf0dce277c4dc87590eaa265c4ed89d9144a216c3bb87bf04f20862549c59b00152a4637589c7150a287c37189dd0dbe2916522871a950b230437589c7113a298c37189dd0dce277c44e88f50dbe1bac4e38a1f146e2304532832f150a138c548871b05da0bac01f83e914be0b32548c6e313ba1b9c4ef86df0dd6271c46088f514ca0cbc38782c8951319344eb4a8594ce1d2c38a82ed05d61a3c01f840f09c528de50f86e713be1b8c4ee86eb138e1b7c47a889d146e1cdc38c82ed05d600fc38a840f150a1a7415f84e2950b1b9c4ef88c111ea1bac4e38a3714ca198c4eb89d90dc6277436f8a1f0e6e1d1c38c82ed113a0bac01f87150c762754174895505c6265c0f3855d0e82192c1668103150a276c544896d151e2a0449d4a8f84c217ec34181ef0b9a1eb60ce882d10f61eb2544c25d04aa0a6c05d4a858dce277c51b86df11ea1b8c4ee8a1f0e6e1c64176889d05d600fc38a863b14b3275452c89d8946f287c37389df0dc6277437589c70dbe23d44608a370e7229d421f84e1057a1c6251bca1f0dd6271c36f88c1113a28dc21f8a6309b528de50f86e713be1b8c4ee86eb138e1b7c47a889d150a28dc176803f15162a24347873109b62a36207871495171a7415f84de95131b9c4ef86e313ba1b7c3a68759132e1d544ed8a3713b20b3437189dd05d2255413c82cf0dce277c37589c711ea2304080805b0cc6275c543ca55145528de36f8a36950b1b8c4ee86df05d628de1628a2d943e1b8c4ee86eb138e1b7c34e871b148a137a50fc6e713be1b8c4ee86eb138e1b7c47a88c1113a144c28a803f05d6287c3488a3714ea2a143a68a2d0ea52a1626582c894eb0cc4197805a945b1bac4e386e313ba1b9c4ef889d0a2623d428a803f05d61b7c39c82c90c961bac4e386e313ba1b9c4ef875513b628b442c8781105a276451b88c111ea1a0c080805b0cc6275c525c6010b9928de50f821111822274005869d0d221bac4e386e313ba143c37389df0dbe156c1f584e50582292c3a64a1f8dc6277437589c70a2623d444e8515007e0bac36f82c514ea1b8c4ee86eb138e144c47a889d0a2a00fc175850f0dce277c36f88c1063a0cc4196832f132e016c4b68a650596133c0818a1f0d6e27fa50fc8c1113a002c18486e313ba1bac4e3851311ea227428a803f0dce277c36f8683143e1d24325866113ae28dc4ec4a83904a29f6437885a946f1b7c38b863d03b227542fd8a7d04be098451b4a818c421b4a53fc91f010e255253ec68314f708ec2e68a798f9a29de4248832943f1ce43aa89db13b21a7c50f826d0716166c2ce86c9088e27544eb885d089218a43268779108a19da53ac6e313ba1bac4e3851311ea227428a803f05d61b7c26982ca94e7020c10e4a71825a0b1a537c10309bd29b618d82c694d721842d188298ef620a2534c0ad0479299e16386910e9529962ae855b00b5298e235846900152986289803e94bf08440054a5d8d6e1d543a64a5b8f2a1dce01587730f11296616786830dc6277417182e9132e255413c8a55144d295e32685cc94ab216c529c7770f7e0862528c23b10b2293e43d87c6949b21643c0882d0b99291637389df148a1c64525c75513fd29263aa874a948b1b9c4ef80fb0206118c38c87590eaa265c4ec89db1372289442d8777104a23d4460889d0016291401f8a478742120a522c6270c7a2754521c6070b49290634d8691145128fe3198a3d85a61c0251dc3b714730fac1c84a37845a255251ac795008d28ce37f8a318ef221c2517c29701d128b63ab89d90eaa1d644cb8a25137128ae30086a50d9128a60c785f2944f181c3644a259182227451289ff08ca119c0054a25944a097c136828504f225b448f8955040e27fc04e84870e2208ba512ca230bf2181c50f89d513fe28441d5870d0b7d288e35386c8944302742444a1f8c02181c4eb859913a928760bf85c294372564300895a941b28345054a1384f22592506ca0d142605fc50cc965142f0a0c4974a15935a18044d74a13941a09c4136817f126528464ff8a0f8756120a506c25f045a282e504896504f22522504c26704da2532503ca0513ca27b42fd89f2940b28144f0860113c528162fe860713d5280e4dd84a513a927fe4ff8a019402269425289a8940312ac25089b893ff26c44e0849f13b5) (ReplayFast.packedGroup 6 0x1f2c11f4c6f8e0631b643b8acb043131ae43c8c6990f62102616c6ff185a21aa633c209058d319604e80ea98c72d4c3814c6196a61c8262fc5f907b5317661786c898b721e43c0886b18b318ac37f4c578db20a543b64c558c9a172a629c3090475314610682c4989f190c38b4c39810630e2626c6290d01312e326867e98930c24325874a988f025c1194c4584120b12621ca4d0d9131065d586c8987f0acc04e82b6987b058c4684c3b820e0b3261cc393091130de41185a4986b305434f477b90661dec3e6823a986701ac0348bbf0e5130c647088dd041a0b1a617c859185b1e0443c8bf78dce2fda615c6270b4530a62fc85cc95a71a242e68ad3109d309e1868b4b184b08ec611c87f1843217c3e54c1f8e4e30762e68c1b90fe306642f883088f3087423c85a8982f08344704c158012167a609c5f90ba1304645688890b3a002a602c06900ce097c14280e911a1300660489048efb23a44768c0111da23a4033877d00d230140748c02981f0b3c3814c058efa23b4474806d00d2019c02688ad005a2224602857b181e128c46880e3014a002460886d30d720efc1ec4c1180da019c02688ad0062222430d83af0c2a0efc1e94c0f854e300a606c39318170ec41e94c0591d2203e3e788ec8efb23b4474877d0f9f127c47a477d91d223b460088e90a6215ec60288ed180601a4033802d11121df4059829b014a03aa3bec0a911d223b422e806d00d2019c02488ad0062222446e80c10d6a002403780eb04be08fc3e7877d101e12741d883d90c360ebc1e94c0580d2019c02488ad180a30244828b17017e0a9c0754c09894223b2603c06900ce012445680bb01820a340754c0591da0124456806f0182300458bc6bb162d300e25188d0980312844824bff979e1a7a5fec1ef0cf12fee167821897f301ac033829917192fde327872097eb11ac0824b3d8c52193c59e85a497e72c9c2d24bf18b4a2fbe426882297db0a9436a4beb8dde2fa6284871897cf0fb42724be58de223825f1c6ed0e292f862cf869e8fd30d2c3bfc77f0fd12f7e32c85ca97bb14ec3904bdb8dea1d2a5ecc0ad11a128c6518882697af0a3c103822c977f0c245df837897ab01a40338049115a027411880e10416081c0604bd38dc618b43804bd185d223825e7c20911c12f3637882c4979718a430385a282c3058452dca5b008d2f26056823e978f1b9c32c830d14892f160ae830b06992e96035806904f2099c5d288e4978719642e64bc18a7623b25dfc2e311c12ef63c3802a9777021c10e4bb98c9e24025dbc871176b1de43e0821a976718ac519ca3310b92ec618e8378975f0b4c10d4bad86120b125d5c85b104b1ddc41285a4975318b42d24ba790b221363c0884d0d112e965d088dc97471a9c4764ba186460dea5cfc31d11c12e7616987029737021c10d4b998b4628cc4134b95972a2e5e55e85a4972b021c13d821c8ff3219c3fc43018702102c1d742ff860200e417f4b9388c6137a5c8c07901712e3e1488b8d831e0732564c2f715912e2e20a84110b7d2e26148825497072e0c5c3c51d0c761c525c1caeb17052e160b8851f0b212e0e38a87170a3e2b225c0c7490e9a0c9c5124647883600fc28f864696ff105c1d74b7d937617ec4de4b7796e618ec31e8b7696f7228444f8b798b32170a5bbca61007e2dd617b871896e71c5438b82f514c314545304b7186461bb43a64b6f85522db60b980e896d70bcc1174b69877617b25b3c69909112d961cf85c296c7161c2464b6189020f6a5afc6e916952d760eb803e96b70c343914b59854e1b5a5abc8230ca61e0443c872a96ab1bfc5a9cab710d52d4643787ae969f14ec5a54b4d957a085a5a5c6af061a1c925a4c85f10192d1e43d8808968b075c1184b4383de06925a0ca9910452cfe02383130fbb1e6441f87dc962b109458a481b84120b74116479d90361dd602387750f392cf659387209677118429984be96731aac32f8720966f0a3c36c4b3582060b32599c2f30e311ed63bf87b49663217c3d84b27956e208a10fc21f164e1c0a597c53d0e512cb61d585be96571a2c1634b298d7e0c8c5684b2794621f02592c6530b952be618b8af89647063c2f74b01841a0cb45804b218a761ab43924b1f96221eba58ec6610e912c6e0f2805a96330ec42e54b17851e1b5a58ac4270e411f4e3e982da96270a8436b47bf90de1efa588c86f10492c3e32987228bab19642ea4b0d8a2e2c2e1d3848296131f1c43d87e0960f1de442e47a790ce1e9a582c621157d2c0e39284310e452c0637a82c68f5321a43d44aff841a0b8c1634afd8cae1c8257dc2e9058d2be6106825695ef29dc2e84af594ee1732579c4830d2a1c52578c3ad007d2bbe35d8207051e095a3d9c77b0f652bb634487bd10f62132575c63d007d2ba630b8ae785561b52572c70315c7216c570c86f10d92b7e3bb886d0e052b763b386d295b70a8436a4ad9949e1ef256bc6ef09bd2b5641285cd15a71ddc4174ad1840e0a2412b4aaf955e1eca567c17f04592b36231850509bd2b2e3bf87c495930bd401f4ac790b62b1643787bf04392b0e103828b04b12b063b186d6900b21bc4024abf854a1b6255ec8290f852aee3918ab990b22ade43d8878956b0e7c0054ab390ba217c4224ab189da1c0a557c84910c12ab63b18aab852a1b52554c28904b1)) (q (ReplayFast.packedGroup 6 0x18b437f4cad95c61b22652c07705852dc63be806d00d200b40188b710a5616544768ca519571a9c35689050eb62432652c77d00da01a4016803116e214ac2ca8ca5121a1de63bc88e0995331644844ca596e200c4016852d11e22424372877d00da01a4295859511da150c38f8aa5194a17e430d861f0e42241446a876b10fe217c42e86c918fe09f446c4ca78c362a92652caa50c2231d647e8653120130c62d8869e98130c241868c3096e324045b8890518ea14646044c7598ea24345b8890511e200b401888f50a4e2a942fc8611194a23f263acb7118ea2412652c6530d4a01b403386e90a6e1c8443f885f10620eac58ccb1907a52dc630d8b7099471bb43a44ca1910219fc64fc849108d32763b0859496e32dc401680310da61d84552852696e32404478877d00da01a4033802d00621a8435b86b9121a23f4476864f0a862dc42ca852717ee21fc42f8831075630a41ed4b718d1a00b4018870d0d961d845b885be98f7012c02685990cd131d6034806d0efa31d4404c80911e9301660288d898eb1d5c2ca4c0784161a7a5b8c3ab0a4d2a2e2cc817f0c26170a427c2cf0e2d1e5e3cb80468ea321bc4278a8a8e9f1d3c3458750950f308c11e48218eb22dc240fc821103d1de6543832d11ba0c7447284e7006200b448487790a5614b43ad8905120209b43c08c068eef1ddc4368bb2980f301c47647798ef21d6c2828905181330244744c5989ce2ece3718c588f031b8c5d9477992122a1c19688dd063a239439a86f50efa139c4568031005a222429784630f021a7c52f82090582236427282d304c20e04371870310e21de43e08c0d8436020c2444781950e0cb446e86f5005a00c429789091202118c3be84e7009a00c43c08a938012040c5f34781915a222460888fd0d661e0454988f88f03193431586e300da019c2fd86ff10d621c43c08779105a209c60685ca950f1bd43be8031005a2a1c63a87550d6e1d743ad890912021d4c472852b0a5e327434d8c7b058d3276315846309ce1a7c106820911ba236413082d318da1c1a63aca870dea31d464dc6910589326631485a498eb2a1c37a8c75058931ee267810318f61a7a63ac6f50efa1d4c4808905150e139c026804b115a00c401788890d361a741068a5f0412084446e88d90d52099c63a87571212326433486450dc60b2451984d311f20e7c56f4c998dea01240168c9a98eb241410886f50efa1d4c5438049005a23d463a8c991937041c1644c998a1e12ac4744c758dea00c4016852f0a56242410488d9041a237413386a9115a222452f869d0d362404273804d009600c401786690c8a1b8c1648a3309a623e41d28adf8b7e177c1c84a878dea1df4273804d009622b4018802f005a22243888909150e1a4434d869d041a297c10482bf0ea6237446c83070eba1d7c48089050a561aa413384e5070219a432286e3146623e42e285bf0c26060a543c7110dea1df4018802f005a2b7c46c83070eba1d7c48089050a5e14ac2318c9b059e1afc35e88dd11fa099c5434adf8e22242416784e705ba239463a875b120a240464c86bf0d7a237447e826d15be28aa64cc6f50efa00c40168753193a14b464c8031005a14b4456888914c5327648489051202139c28288f10dca1c0c436877710b623b46028c0698eb1c4437a877d006200b4297852b08c631d435b8c9b8ea6326634f8b3518f701340258c110cd131d647a8ba5901224125cfc0ad11d9202625288ec8efb1df44768ba5120a2e7c64888d1101215ec25388f49013202446e8b9f174a2c5c4824b9f901223745cf8c7518f600bc016830711c2325e106832d192b1bd41624809973e23943be8ba5120a31ec48488ed09ce20242bd88f5094e234464888d905a60984649cc6d190532460348067054e31925a8c62b0cf120262738c7b12122e944828c750d6e2e7c47289010da61b5c12f880911a22d6415788d911aa0b4c0f78b50991b1de43e0821896a317e430d88f90c661c1c0ce8b5110d920262fc88ed0d6a2e94482890118f624243be853109ce01b403380ad094e23d430d850511f223c431984610dca1bfc43588710f021de44048827093a303660685a2973f31d45cf8c8c97b31ad412f82ad17b208f2646c8ed18ea2e944828c8111ba1ad43ae806b00d20dec1bc825f055a23440568c8d191f21ac3e3c7810f8e08fa646c2cf18f624242738c8299031d74035806906460a541bd4ba58efa23b464088e5174a31fe03480670952234404e829f01d52e9647688d918fe32044728c7509ce31ec4848ba510b61ddc43688e1063a1df403580690a0a15ec47883790dca303a5d2c8ed120231d43be8c0704be2e942bd8c7e980f1a9c6034c8191da1a9c480877d191a21b43bb885b1902236413c8c07944e301a640c8ed18ea3204646886d0eee216c63d890911da1a9c480877d09ce23c43728c051466301e36488f90bf22a92602c26d050a301446e88d1016602746034c8d98f6242448084e718b231ec645c6e3121132263718b9c954b01b40338aa4990f216c3bb886d190b1b8c37f4c838dc61c0a640c55318ff129447a4adf90b61b8c56f4c7d841a0b3263dc77d009a012428785190ac131e64178c778eee213c3444c758efa013402485650a0a159a519ca270c6628ca2e9c6530e42306c2e94c73953221aa638c87f0ef2) (ReplayFast.packedGroup 6 0x26bc43f86530bf6349a6a3c4a713521d9c6a2c6210db5350e37a875d1a7d06ce148820d04aa062c57c88bb11d2225c36289a513fe12a448c80b3004234140b9800b01d6016c1db845507b206cc1b98d4185ba0b840524d3f8e961d34222815300b534f623089a69a770a4405980211a0a002c02d83b71a730e7c1eb4acf8522083416e8ace9a6f03dc1634d358cf234ce3808d3195c2210a697c3a90b7d190612f8267129e0b741b9463f8c7e00f43204c3580fe30d2696c6e30e011fce43387f299c71aac6714d2b98e61732590c6bb0ec61d9c3ae89af136626a44da86e117ba2c843298309135a34a60c782549a4f217c41885cc9a4b2fcc5fb4d238c122ff2690cd210d5e1ad44e24d2192d21ab44bc4d1f92c61ad44bf4d1d8d4e1aa44b44d1b93e21ab44de4d19807600e43214d1788c6143c38c8b931a2b136c0ed811f150a00fa19dc59906730eec2f9425b8676015419c425384b61a441294b238d822c8a689c3111a2315343924d0f86562892686c5230a4200fa685c51d0a3e00fa0dfc1c1037e0f6a684c03b007a0bf257bc6a50bfa2bdc3644d07846208b409480a29a0b0c8405a82569a071bcc37b898e9a03274c37a898099ff1acc3444cfd8026170a58dc019163533ee0078013091133e619a874c99ef33cc2d24cf59192016a1c6c4df09c20e341f648c5918a22840054cf3957a0862678c38107d92d062e58b410b4533be0078013091533b63a98749063a1dc2675c779174b241447680cd174a23d42828ce9894223a25d2c7791749339e2848ce58a1e27fa57bcaf710c1338e32985cc8f27219c3c9804699c30cb412e4caf81d203ac03780c08f9f1d5435b8ca28ef303343bc850f11d223b428487ce8ef31de44804ca98dc632ba5eec6e117b922b637086fe8ef31de447e864d115930a60f78680915b23b43bc88fd121222b467186b1194e2d8447c8633195233841c985a3104621ec4168c2899531de447e88ed115a338c35885cb105e21bc4368ca899c717e45b04ce180da019c6054cdf8bf6168a66ec2290b8533663bb882e998b1ac462a48ad92121df40368069005a00c4297859511da1de447e86b100da019c456804d09ce1d6c48689010dc2336447c86330bf6331437f83b110e20f4c66dc85f0726209c2d14cd98c360f6c1ec839f077d32ae03680690b29201e42f88068ef3185435c87790da5298e25388d090f31bdc106869e8ef3335c47680cd09ce21e447485050ef223d448489010c561b8c48686ad0a7630b243cc6b919ae2424480862b00621b8c47680cd005a222445684e708da14bc37f875b0ece32ac439886b121a2394424887b0c9e211c43c8723061a23744708bf90dee083446a81ef0cf2182447c859914c5335e47680cd0a12143c47a849f11d1335642f882694c7298c34f4cd3870e0fb23d2c85f0f491f463e887eb1106313a668c75d0dad333e1868cc8999b1c8c665c77710f933265ce82611981331e2ff85a8998b1b843198b2518e61bfa661c20d062e0b12660c871197f308411e4cbb812e08ba659c7eb0fa132763038c98989f193c61ec6e70e4530ce17182c4981301f40824be5911222b40054bd98b322f56103869e9723304459288fc817302e45c88bbf80ee0b1a5b8c00900ee2f9a066c77d00da01a40168031019a23a4293852d193a30025b0c06d00ce22b402683d907b60e741df4aa195721c82406c2130d3d174e32c8720819b03344828cb30a322022066ccb30efa174c066890d0096013435b8ca30da6185433442178d6630a2066ccb317ca32cc28c88f50ba62dc448088f10a6e1ba406688e5042e1b5c14a88dd0d5e1ec4392887f10be1f2c5ec88ec8f6301ac0348bbe842f1ba435086b911da23f423086530d1230cc5508850819b23c429b86e9101a0b3c06688dd0d5e0c345a5887f10f2217c43d88310fc2085c36b86dd0d7223f43298c28842f097c1a5834902c607bc46882af11a9033635d8b170dae1b4c46c825f05360a642fc88d111aa058c0f7834f0fca217c3d887c1034a033410b480d805e00c4627470991aa18841ec45d391da174c659851911ea23c43aa890d0a6e1ba43b188e512021c24388806d00d2019c27384610d5a2f5443f887d10f2217c437887b101a204c3f084bf01da302461e83b1093a02a425388d101d2038c3688b60987b01b4034806707a60f64240862111aa07bc1a686d101d630f25eac6ad11e214dc5fb45d39966146447a88f10eaa243429b86e90ec623944808b710ba6097c036806900ce0f4c1ec84810c4203ac46a828111a1174e47686ad11f20ec45ea88fd0bf6174a5eac25f005e222435c86d90c2e23541408275030a23445ea88d899672dc4478877d00da01a4016803109ce14ac2ca8cb319762412659c8ed16e223e401680310a561df403680690b2a32cc480890909ce23c437286330dfe21c442f880d04be019c2308cab0952234407480eb0152120404e83d311b20ec413c849d11ca150c3af890c980b09e46024cb38efa01b4034802d006214ac2ca8b7111f223c42738cb31976241465ec607120132ee65d88ec99671df40368069005a00c4295859511e224243728b7111f2139c4768cab197632cc4824cbb9956242437288f90eb6240448686330a8630b265cc6ff196f21c465ac85f104e1692659c6c91963216c437886d195f))) (q (q (ReplayFast.packedGroup 6 0x17ec4d889ab0ec61d9c6ad89b3135226944a786e117ba21fc43e888110be21bc424885110da20e4423862b19fe2ecc6e8867d0c4a118427d8787089634de3fc83e294bf16fc1cf8a5f1a6e002a6bac25f04ce36ea6b5c1b312ce35d44d88d6b1bd60b74171836b129e19046fa47c190be1f026fac9b513661b8416789af0c5635b26f5cd75136237ac6f8c2a91a9d2ad601f864501ee2ad42df4deb9bd635d44d887c7135e181c4d585991ad617e445d88e906e637c434586f10bde17b43b4818d077637ce0b5805a9be31f1c6f58897117617e46f7c795058937b62a189a69bd735d44d88a150f8d37a608d82c89bcf21bc41c4d6b9ad635d64d782ab0f8e17e46ae89ab0bf635fc4d64d5d8eba26d44d78763136606cc4b386af0ece26a46da86e11ade26945ee887f10fa217c43787c110da35741678dc09abb0aac0d988bb1aea35dc3488d5c9bc7046c1bb4ae98d722ba26b7c7c71ade192c4d78de3136228546d58de58d7a2f6a6f1c64b0556369c4da8653135a351635c8d449b4f1adc5ed4d799b4e0dd23cac69b0d2235e2318c6e11baa1974023879510d21e243188dd09adf35bc4d74de1855212c448c4dc587760ee46e24d6f9ade36aa6efc3a90b8d35ee6bd885a9bbb0aac6bf4ddb8f8e17e445d88e9112e1bd43ae89b1142a181c35e89ab0ea616642f785ed031a0eec1dc805b14be37660a782c69baf11844d24a5594aa1b22318c6310055375627e8dd385ae1c0a6e8c7010dfe0b5c27d802a9b9f0c4429f8724810b021416b821a9b9b045c10d4dc580b6297c6e24dcb9062338a6e2cdc5058d1e3e01588190f1d372658386c89b8f1a741634dc581fa002a6e1c6e31b8318ac3804dbf89da269a6dec2ab0db936ee6ad894e9b7307c433c481d908e212440e4db794be002c163807f0d3d34ce69986769b6b1bdc4d38db38a6e13b46d8cccb17ed36be437886d167a1c026d6ccb5108936ae32789b49b53193c4d747c78f8e369e1558da58552353c4d84d91835e36426d1c6e10e01368634582c49b3f2184419c8491066359a3f7c8570fdd36466c885f29b2b020c10d4d419a161c623e3c9a51a8224646ca87c71b2d35063e38d971b3d2b3e0108d41159d367e010889713fe35046a94d9d8c4e18cc4d98d9b85c61c5a6ccc17313fd365e31086dc9b2b12a44d84d4182e603ac6a083769a7f1bd469f4d8f8c421b626b8c62113fd357e038811d01492cae1b482c48f8f1f1c5954b3d859e0b123e3cb3d0d161a443e381b312ce269435a86b90d6e1d8c3b389ad136a26bc4d989a90ca62f7443f885f0f8235c44d58d5b129e35741b88d8b1b1e24626aecd5b129e06cc4b3876711d2357448c8d5f04ca2fea6aecd5b1176225c01080e71b16048c1b580a5001235726b8cd71135d364e5e489189b231a6c1624d8f84ca02b435a865318e22f726aeca5f1aba002a6c6cc6b0cf1362e01080e89b131b946c3c4ed0dfd36163e4823e9b0708646c0cad9047d2cf659e87c71aee354a3c5c78b005535de30f86d89ae702b448c4d6d98da1c0259ec7c7167a354a652c53b17ed2cf60d98967134a1ad43ae87630ece26d44d789b313521b8429d8b3d13552cae6a987c7836622ec59587c70d221a2c6b98369194a35b26b9c68b0d1a06cc4b38d5b129e187c45d88e9112e35dc4d98d75059e0b8416f803f07522e2c2df86270dc61c04438885f0f82086413289191a9700841ed47c78366259c5958d5b129e187c05487c713492cae0d988bb1ae60da465280c10296352c3488b2a9a9735cc1b488bb134a06cc65280c1029636044a789ab1a9602a44b387c78d6a1b643e34d8184120b0a6bcca5f077217b2652c211194935ce4d58d4b1ade26d46b989ad1af235fe35c86d89af326c445d81b3134a35dc44b87691af235326bec2cf1af721bc43687009af300840b980eb06e635060378d409aef1bc41718d7586e62efc0a280c09ae726bc4d581b312ce26946b889b113fe1d944d986331a9a06cc4b389a50d6a05cc5d58641144d35c632986b50ec61d9c4d989a90c662fcc5ee4d6f8eba35aa6a5c1b312ce269435a86190c4226b44d78d4b1ad626d26b6c0c102960b1a6b5c75f13fd35a62c183729acf1acc2e64d658c5626ca3eec4570b1d0c5632a80470fba0c526b1c6330b4935861678d2c9abf0b1c5b683729abb01c416347c79362099c36487c710b1356e0bf881a9ab30b3c1ba40b9828a0dac05c4bbf84222efa6abcd4719c535561718bcc9a930ec46a44b6d8286046c0bb4acf80422db20d9c1b3159e1aec6a9c9b1134a27fc25489191aa300845b74acf83661aec4d886c1142a06cc35d89b1159e353e4d28d4d89522462567cacf052206cc35d8897016600844ff817306ee35040754acf935e35344d58acf0366094435d89b1134a1a2c148820d112e27fc25489190c3e02cc0b98021039a03ac1b480a5023a0b1a6a6c1b30d7e26d436089ad0d761a846a5c653136226944ff84a90eca24644d980210dc218cc6a38b2507621254390882790fe220442f8849104e211c2d186770726352622483d29a8f20944174d438dee0b32590c61d0da906ce106829115f206cc4d888e9117609540c58d43164226d269dc6331a6931a633b882d98d220b2590c29104aa063c4d6818b052226946a389190d6222ec47488970c4234ec36d89ab1642) (ReplayFast.packedGroup 6 0x20e643f8bf6906311441e947cb85c62fa20dcc1b913521f1e3b387898556365a0dcc9af0f1202e418b8967063a26d4357830903721ae44d68653134a14ec394887f10be20c415581b313561e5630e86dc8f1302e418b8967063a26d4357830903721ae44d68653134a14ec394887f10be20c43e582ab11760c6c1af81b31356356c4a7823b04ca1b6e48c8021195d06e64d780b9062e259c18e89b50d5e0c240dc825f0552246432787c710be21fc3c446418c9e1e2219dc1730b2d06e632089b1135e06e405c831712ce0c744da86af11d20c2444b833b1366193c36d894f04ce30943c4c30918791b6e17186f11ab61c5c38c881b1a32106c0bd803e867726c405c831712ce0c744da830906861e2419d89ab1aea1e52320c6410372185c36d47eb98d61c8a3e3c7cb047a02b44d24641935a26bc3e389b1142a02e418e89b50ca606e418b89670d5e0c243f589b30de219044d58d9d196a0d82320c0b9063a26d418b8967061219023f5c0b9063a26d4329831712ce0c243708a4510fe217c418885d145606cc6ba89aa8f8f06e43e2c2ab0dad1e1e3788d9a837302e40dc89b1063a26d418b8967061226bc3c38d750c9e1e56357823b184630f23c3c9af017206e44d8831d136a0c241a189ab0f0e26a43b289b3067718cc37086070336239c3278a4510fa2204437884910da211c37f833b07fe19da3c3c1b90f0d1e2605c831d1b551e1e2b489fe837302e41ad81b90e63185c36c433b8c661bfc380811900561e2443487b91b7106e605c831712ce0c744da8309037226c419d89ab0c8335d44d686af135e285432985e78d920db61b6885c867726b405c831d136a26bc32981b913620c5c4b386af06120cec1b6c85f06c321fc61e433b8bfa372a0dcc9ad01720d6c18b8967063a26d435783090ec626bc4d986530dc21c8c43f885f106206cc6bb89aa836717ec67141b18bf21b6205cc36d0f8e17e447488970f0e06e417082df007e06cc4d780b90d72179c4d8860713fe26ac22b83a907aa06ec5bc40b9837206cc1b081fb05be23a444b82e1007e02e43c3836d0f8e17e439889ab16420cec0d884430cd506c61d485990be606c40d386408e6306cc4d781b906c202e43e385f90c0e1b6c4d8472d909220f20d9c0b90f0e2ba46d281b28c83171c20a83d4836702e43c38ae906f627fc0d9889701721cc219dc0b90f0e0db445d88e90cc61af469f8d52837302e43c3836d0f8e17e445d88e9112e1e544d8872d0c8207ec0fe81af037226bc30389ab0f8a1fac19d868b1a8220e23f5c89711d222ec3e385f906da1e1c05c872d0c821f143ca89b1135e181c4d58599037206bc0fe81fb06761a443458a5f10720b1c31d871916ee0484293433b867619aa3e2c1fb0dea1af46e28d908c8323a445d836d0f0e02e41bc86410f8e17e43ca81b31aba1cb2320c6630c811cb63e385f90f0e02e43ca81b3112e0ddc3968731959e05ac398472d8f0e02e43e385f90f2a27fa320c6f50cc21af402d81490e9902e639689ff01720b84474889705be00fc6b782cf06d20b8c4d9872d0366259c4d8836b0c820b744a7875f08ae26d45df87eb0f8a2fea5dfc6e10d5221dc44187030e42139c55ac5310b1d1cb605c83650f0e1f1c2fc8d7e817333fc4d8878706da1f1c2fc81b3117623a444b89af0c0e26ac2cc80b90d2e1a2c39686f10ed235745df81fb03fa19ac22a83bb067606c416183d507522ad26aec2a91aba19ac02b87309abb0aa402a8730977f33fc05c86f106da1cb43b481b306e605ac0b987319176357205cc78719fe26c43e389af0c0e26ac2fc88bb11d2225c3988765177e02e40fd81fd193636d25dfc1b311760aa46a98bbf0179357605f8d52817333fc0d988bb06e605cc05c8d528e6333fc4d887c7135e181c4d587870b320db42fc88bb11d2225c6b68d5d03f61cc43b48a5f0e1a35e43478a109af316646bc8b79073e36da398c89711d222ec3e385f906da1e1c67f89b1135e181c4d58d6d1aba07f40fd87590e6236d66bc88398b32297c41c8b789af316640d38dc50be535b64d48cff1bc226c26aec59906e635743b48a5f0c7618f46f4803e9abb1984331805b02860b2267fc7c70bf237743c34b2b804203aa3c3c7870f8e2cac50a89b094bf16fc2e08a5f075205f401f4b2b935a0db43e3875d135e17ec4d58d5d03f6199a3cac2ab16550db61b68d6f0f8e17e40d989670f2a1b7c37b86f5134e26d43578d6b136233fc16e894f04ce26942a1872110fe217c3e5823f0152354a67fc7950de226cc3e385f906da35ac4d881b312ce1bd44da86af0d161a4c45d88e919fe07ec4d78a151b6a17bc2f689a9035e0eec6f983769ad71a2c5734cff86da35e2595c6b90db51e563ca82e313660b744a781b312ce0b7c474889705c200fc167836d0f8e17e44d78b2b1bca26d43708ae91362181c13389ab0b320ea42df86271ad92cae1b687868f2b0db43e385f91176225c6f787878f8e17e450a8dbd13610db61b68d6b135e07f43e385f90f0e26c430389ab0b321e5434586f10bde069c5bc85c110730ea432247959ad61f1c1b68897117617e43ca8b2a8f0f225c45d87c70bf20db43ca81b312ce35ac1b489af1bb626d435787630ece26cc4d48db505890db60d989671ad60da44d78ddb136a1abc1b681ed1ade1f1c47389ad142a)) (q (ReplayFast.packedGroup 6 0x22a73dca310e0139e632c89ec9c470a547114e778756171a73ac3a5090539ce6ca84869ce331e40d94e4b8dde143c38a871908c6392c68a4e6f8d7217da736c95b0ca62562735c6ef0e321c5c31e8a609cd316642e04e138d76384a733c64f13b1399622e89c49cc720a42d24e6180be018c0d24b738dde2dca72fc6531335397632789e29cb7193c4ce4e598c361b4a72bc6ef0a2a2dd272ac45d0f35394e044821a9ca305241bc4e4f800e001400c4e4b85ee2b24542841909c6392c2454d158dde1c6438a8d1509bd393621e88489a2f1bbc28787190e2a076c2318cef1a2e3924094803f150a138c725c0711b9d3926231850f090d391e0eb818288e711cc2d44e45876222ba721cabd043939063078b789c7f23ec52d4e3d96221efc2d48c3904392a8655086c89c77170c2df81d9030538e60f78348917707bc45d4e3788ba384271ac12d0a4d38ce3bf88829c630ab436e4aab8d762aaa717c6591c5b31dc715c87d0e4138a62cc860f0d7217b2713c465074a0e42712c5990b7d388e35d86d69c3f1ae470f4e218bf216923d0c6bb05361b5a3c5c7a10f15387e30a86d29c3b2b2438b4e1b93aa26ec29989c891e323c4003800510313866659823a9c2f0ab436b4e15936a1ab44d24e1385361b52708cc7710f9383e54283910832105c38a4e0d92a614cc4a84e0b9c160a0c13c892c9c1724cc13e894c9c133824138827d129138264968267125d381e37489809c07380c70289c70a8626e2702c5370a7626da701c9df138a14cc4e94e01886e11041ec4dff926618244ce4dfd927637ee2528936889b11342258a5a9bf3027c178822e9bef37dc4978287122537de1398271121d37d60a781069be727a430589469be305240bb4def888210f41c84deb82a602fa6f4c441077d2f0e3558bc29bc3372c6eec62d13d1376e4fb89f11ba319343124dcf829e04126e5c5a313d1371631685a29b7b25ec5a589629b77168c4294db98c5618b44f14cfd802233f26dbc9f112f21acc2e845638022003c118455f8ac6015c2af4db580a6013c2b24dab8dc2263a6d2c153017536761d383d29b2f0e741e94b259a822c926c8c153018135e62ce85ec9aeb182430689e49adf35bc497826b121d35be1408269122535b648e80ad12d535066a089b90952247a6afcd5d0a56120a6aec4890256120a6adc20b08ce1a7a6a9c6e51301350625284b1123534fe04e80e499ef21a425288aa970720642768868918f082c4634b2593b62704253892695ff25544a884a512b92bee01d81049527006c00c85f69447183451148cd92220a6c4a448cb8bf624fa464c96f05362482463c097118708c411788c183ae061245fc6150db122f630d86d89177058c140834e91732c241a448b7930613b44c0481d8aee207434048b58bfe33da459c765170522c637b8a92915f17ec59245d58d561752005c8a3001522ae44c88b0914f225c457489b912a22aa43dc89110f521be453886e90d322744344867914a219a42fc8a910bd215e447885690ab222c42a4853913e214a428c88d10a120fe449883e9033226c40c48898de22bea442c31715fd016e444805a8fbf221c3ef4015801a0052011c00d0045007e02f801e80b7221402d4007800e016a002c00500b5002e463800a916322f400548af9176002a455c8b9001521ee45a800a90df232c00548699182002a433c8c90015217e466800a90af22cc0054855915e002a429c8c300152146458800a907f22dc0054819917e002a3efc8ab00150146028800a809f013c005401b8036002a00cc0190015005600a800a80a7014c0054017802e002a015c7df0055011e40c80468f2320fc3c8478d907e1e323d0c8570f411e1642b87848ff721a43fd47d990ce1f623cdc85f0f35204e4378812902321ec408468990aa1a223cdc8510d111e664298688808f1e6c02347918f32011a015c79100551e363c6802a9a53106c01f4d138d6608ea062c26501890c563298314984f1abc6134adf8b3a2b7a61ac07d18692dc62358b70952711ac5494b8180362e02508c6c51421343e3578dce9a0b1abc6894bdd8d5a2f72592c6ab1649340635186c894cf1bd45334cff855e365a678c01b1a1d2b9e30e8ae699c70abc6c5483d8d8220f2657c6c11a512fee1498d0495f7082457d4bd98d822f625fcc5ff0b492e163b28b8495ff1bc457f4a65803629920fac06303e907ce03181f282cb01840b241f180c607c2227c065089d2fa63708a3c977f1b845224a378dc628da3c3c7630f0d2dfe150881a96db0a746ad48218d7e2082567c61717f1297e0098b7e877f006c1df445980da1162050c00f0141028e00780a2814b003c05241ff80d607fa101c06b04050816035820482eb01a40ba4023802a008a0bbc06902ed289600d8a248177005c05d40bf802e02fa05ec0170179064e00c81928183005c06040a7801e029a100c06b040105e60348178832f00640cb4199803206620cac01903290ebe00983ae831300440c44185802206120c3c011030d060e008818290db01a45b6485d801e357a424c40b19e1211e6818d008603004c180483d841a34a236dc12d0a5e06e601e8306817306e44d88df101710d8642e885f0c9e0d8205cc1b9136202e418b831b134a20f44d489a509521b6c0b98918907b06e425289b08db7269445d84a90db5) (q (ReplayFast.packedGroup 6 0x222c14d82ad054e224444a82131eca22a47bcc6e9184d3dde009800d000615e47bacde907a53dce35a8a689ec71a6c00980111ec53da67b687611ed13d9e2a18f6711513dc607580e7028a05e27b7c003000217e4307889f1e2a002a747c3d71d1e0f6a7b6c899113a3d247b5c69d19f53da634886d69ecf224c7b2c6970d221d543a6869b006a004c01b801105761c5c3218f638c36170a7b0c0570cd13d7e18e88929ebb1d7444d4f5b863a1d743a64f599e9a21ea7abc63300153d5624f88989ea73d3c4474f51909a21aa7a7c20911253d3610688929e9710f42714f49893e225a7a3c14d066d3d16104883e9e87051c3a64f3d829205e2798c2f90e321c7434b81d9045934a6348868b045e08b438b8719013207646944eeb854e372e04e822e9b6f0e2421a83be9b070be417d803e952f1c5c38a82f905f62a5a6c0c6b913e21aec4e286cf0d9a1a84345868d04be24344548d810726360c6e5892b055e251c79889b508ba36dc4f483a916ba2bac4fb86031dd620bc63b86eb13a639ac176898e96bb1c5c38a85c1025a2d72798c3931b6e0eac4f44dcb9b06360435c89f1138a1b34350868b1e7a3cc44f48393121a22a479d89d308c2263c79f87170c4e27dc2fd8dcb0dd62fba79fc2eb05da3cfa7a0ccb30d113cfe686803f08321c5279dcd170a1e1c6438a82eb05da106401f4d838d7227c435089f71b0620bc79d82af128e180c7754f3b9b061f2435d8979138a1a8412f8bc91255360e6c189e91b02271479d892b1e7b0eac7984f3b8f7e27f412f82ad13463ce616982189e6f128c4954f359bd20f626c1cd8107261aec4bc86b9138a1a8412f8db705560abc6c1892a9e670dfc1df4f2588c21e6a6c1c9c5015a27f44d182d30d42097c6c14db793e225e448589470bfe331c411882b1532293c3da8db7047e06841d980af015a1e0a6c0c2150d7227c4367868d04be3c944fe8d81055e0ab44a389a305a638ec4f488b50c6627da792cf25131d3cb641785cc9e4b2714366868b121a22a479287170e2a0bac6858d0d1e57277c794c49f13693c9679289470d7227c412f890d1152189c79482cf05da22d457589e89e533c9436786b90d9a1aec345869104be3ca438c4f258d7625e44e286a10d161a44347825f055e3c92794c62713e2243445489471e5227a42ff8bf9104620ac54c87b51b6e06841d88f2a9e532bac09082ca9e4b085449580ad131e3c943e4823d06123ca47984f2592563c9410a87bf04360b3c7968f31894626d2796c4891d120b2a6c0c68f12563c944e286bb12f202b4350825f1b023cb2797c68b0d220b32796c25f04393cae00e83d69e531224793ce8905993c960418087091226d2791c5fb17f222d441182d31532293c2e6823f047604f418a4f218cee2acc3644f1f82fe170278ec1ef0c1a19fa78dc6991db73b6c2d14cc1861a33045f444c38c1218cc0f7887d11022b8464f84c30d013c66304864f0b463c5e6918b1110853c565f78c9882bf0b540af834e8f4f08f41858792898718cc38082d50dfe3c4c1ff80450842109c2128503177a348c23087a71086204c07884c29e271c0437f82d507fe200a75ec5190e2a1c640ed8ebd007e10542c6859706c63c460a481749d7b04940948ebc9e1f0a3c35d8a9f04aa01bc19580ba9e1b0a3c1468b249e170fdc1cb4f0997de168a783ca1f13053c1647a800510d13c0e19a80ba9dfb18cc2fd86ab0ca63bf46a385ca9dfb17ec3198dad1df93bfe14782549dfb1b8432986ab1dfa1c842168723028217ec3198cab0cee1e4c3ba87ff0fee3bfc2d1882910e61bfc780c3ff0ada113a77fc42d07fa0ed429d844e9dfb17ec3198bf29df717ec3198dac9deb1dcc77a4ef9905a19e277bc29f10353bd62168ef3828228d2778c2d304ee3232578c487091204b45784a8d9bf22a32777c61f1ddb00841eb4eeb94ae27c2774c5b90b761072773c60b0d913b96298858c9dc7001c00b4ee182e603aa76fc54716713b76007801309193b6e1c98482957b087455e8cc69db3151c3904ed78a8626ea76ac84d0f7a0872769c45f097d3b460b983769d9f146428289d094fb29f410d4ecd8c0e24f2765c7670b193b263b38e169d8f1d9c7114ec583a607fa761c6330ced3b0655781a29d7f05cc2c84b9b84ee2e6a75ec7610a32123424385970d1e0f2c3694ebb88c61414243479d8c1232622a7c79d0a9d2a8e35c8aa29d73147c38c4b758ece1df430d86d30d1a1a2c67e88b30a3e2dd275bc7ff089d3ad65e58eb3964e2fda655c06500c619fa575c63b15d51df63be8caa9d63003c00988970a3212323bec06900da1df42cb47838f261e0c00f4803889e00ac4014eaf90fa2fda756c6290b453aae13e8275133d3aa62828ea788c6283a752c60d0d913a8e65087229d430a040b1834c9d0318447404b678c360eac5b385c28f23118c2878a0e82cb1e440b24e9f95c21f2274ec61b0b813a6e2318e029d330eac2444e978bf2180c74a86d8889b01942264e958d721aec4b84e9388c231da748c6b9117d3a3e21a84588f571eac26d4e8d88d6083c34f4e8b829e02023d5c14f09c51e463c887aa9d13047403880a09d0f101c3b94e8591b2001400388569d0712944e24dbf89f236fa740c599165939fe09380ea9cfb2d4c3924817935a194c4d745038a061e3440b478b8f16) (ReplayFast.packedGroup 6 0x22aa7e2c46309153f0e29b86e90e4a12fc18480ed058d3eee3df8bba8fab0b6c3c687d496f72244133805b1152000c000800b1f762dec6804fbb9122099c42c8a4f11260b8c378889100b622a43578221175a08ea7dcc00f001a000415680eb01ce059c0604fa198ee1f2411d4f5f855a366a770c4ff0dfd2b6656c821a9b37003c0068ee099df003c006825f04ca3b844454c538006000427c8cef08c6229a02dcf5f00b51cbe118868786a208ca02dc0010006016c4378c530d0e224411080331f86219c3548fbb1f721d7c397800b16f61b2442d8ae1107e366c40c8df517061b9460782c69b37314c000800300b621bc44886871f86219c3548fbb1f721cbc3af889d001620fc6cd8221001e003426a88991b220b1c254836b06ca3e826cdcb7b0d92216c5708d9a9f73000400186871f86219c7dc874b1f171a3c7c54fc38eba369c4494fc18d6e1d2a02dc68718a600043ac86ed00063f044338f8b0d1e1d2c192832700b6155c67b4fc191321d6437686b70e960c94193805b0aae22742538e1711153e2e7c5889898a71a1c62988909f7f0d642c84fbd855a2a52629cc531ebe1d3a7c9c68f0d2a1d22629c00100061d7c3ac875d113a21bc433800b0d523eec5bd86c910b621645708a4f18a620fc37a87530d1e366e6778bb298a7000c000875d10ce1aa462942d98f1a1f5416c46878006000445586871f723e4c6cd4b7b8bf2004c00886070c022dea7d9cb7911413ebe27c8bb29b37366c00180011f3f33dc4334f938d0e3ee400180011b36219c193875f0ab21d343478f8b8026003c001800109423e4a6cdc3270006000435b875d0e9a15640a98149113a22646cd8f87894e21527b0c6091e29366e007800d055a0382619c0551ec11a1e4488d9b0cc6078c0f38fb90d0e3e1c6194f8994ee21845154f8788b6000c0008f9f1f1130ce619800300022314359800b001a00447c58f870b5a072442886031f513e1e619800300022314359800b002600447c385c69f5b2e9c3644f8b800600044628c3300161acc00980110b863e1e2fc8fa88d0f22446cd83250cc6000c01b805907da3ee42cf86871f0e30ce110800300021b8c4378c33107d3e1e44880030002002c44f8fad11891a1e44f800300022314359800b0442116c343869e949b1acc1388a4d1d491a1e00180010d6e1d0434388669b37192c44880350026000c01b80010022016c222843f0cc223146cd8f8b1f0e1a4c3768fb69f0f000c000800b118a088401a80371f5e3e1c3228c33112529ee3598fb314f530ce18e8c329f77088412f82671f613ece110825f04c63ec62b1888e9f0f004c00180010022171c7d8886f1f0e1c5a7d8c5f90d661b8c7d44faf8d66000c000800b0eb21d7443788670dc618047d44f8b91221acc00180010016116c7c58fb310ce18047d7875f0eb221bc7d88d2b17653ebe7c58221006a00cc0098037000200447d78105063a1d34162868d05c63ede32285c49f5f3e2c7d74fb39f1600cc00086b70eba3eda6cdc05b088a366c7d988a49f6f1d347d7831d02093ece3ae86b71f723d7c3a64d9b80b6000c000800b113e19844628037006a190c44886b3087e11147af8fb31f6e366c7dcc6f51125366e448800300023eb4371886f1b3620fa7dbc00300021d6443786e31f593ed616e82c49f673e2c3434fb18006000427384db17053e2e00180010de63e2a343c45b0d0e08840198013001e000c000889908ba118445388190916143c27284e710de041451982c504ce0b744474faf88b6000c00084e51f173e2c40c4fad8bf63eae3598fa98c9a2b4a7d3c1e303fd2cbe32b8b2e9f4b195c2a5872882230d3408883489f471d5c6514fa181c2222a7cfc45d11313e7634b8691063a1d7c7cdc5530e993e663b287189f2f062c18f82529f2b21ec106883e9f2712244534cef8006000427384f919de229a7c8c6a711553e3e186823a988717f46214f8d8dd63a4a7c5c4611155088600180010d3a08847c4ccfb114d3e1e17188929f0b1b845ce4f8390c229dc5e14f8182e60dea7bfc23b11213df63058c409ef705540a782c89e873cf47a181788443000c00082211edb219c7b5c4a111553d963b38b129ec700d400680110396073c0ef82009eb307bc3598ef90b993d4e15786d69e9f17e400180010ece1d6c44a88a900161b843198f4d996e28f2721ce430b4d33f67b1800a8443000c00088991ed6225c11084a310a908860008003044221bc34b8691001e00347a6829b19fa1b4c0058f4f02b2038c6c880c102a21d3472c86151eca22a27a7cf4d0002000c7a78857044221bc156889505a60abc4288f5303de0d3c64687e499fb00040018f4f10ae08844378f4d055a225416982af10a20a6c4488f6d1ea61a6c3ad86d11152002c67e830d113e18cc7b44f4d9eda0004007800d01d6039c0b48f4d01813d4e7a9825f0002000c110886f1eda1a44007800d1eb2222c54a80eb11521b640b98895001609d4446861d0c2e3d9644f8f639dfa23127acc001000609947ac42219eda1a443b086d70d2e3db43b08f650e320b3c38a86270d3a33bc44b88990006000412f822110ae3d8c44f84a311160abc42888b51eef387c4504f698c1207bc65a87e506913d9e2a18b5e9ecb3db43b088990006000428c8509112e20647b48e1f1eee097c0008f670946))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0c52488a899f70004001805b0d76088412a829b10aa1b4c67d8761112e12b444e4fb79142186c4524893806a016c45088a5006f1aec14a8ac0806b000400188a1114a3fdc42b805b044200d40098037002221bc44988a90dce002c7e7862b0bf218743078851118a1aac3298ff9107e226c18b8fb716431a4c2e682c51afa20ba449c8a31126000c00088a1114a3f3c30788c50bf22c84428886f0c563fdc42b805b0d76088400980111faa1714349864d0dc63fe444d82950eba09543a58ffb83ce06527fcc1ef05a634d27fbc05b0442003c008828f04613f5601a80370c893f3e01a8013006e00447e74b2180b61aec14c8b210c3a1d747b14fb18e0232c657087e2914332c4450801100263f5265fc29302e60dca658c003000232fc4288fb119621a940058ff38d923e2e7c588609fe3065412e489380b60cb44494f4990c229dc7a44fb18442097c13e8fb0997f000c0008cbf18a6226a7bfc86114ee3dfa7c5ca7714ad3dfe3268f498d4a17326fac64d0cf1314e0018001113233dc2548c53111532fe000800300b632fc14b8fc6997f0d0c30f8f629707181c6b148918d6a32fa02dc05b1122000400186b5115529ee174823280b729ec4478221001e000c0008011107e016c11982cf05d221bc5c18c8300b629ec4478001000620fc110800f002208cc1748fdf112e22741188ff110e22c1c7a488a5054e12b442a4d61859e2f4a02dc05b112a22447bf830d115200040018df50eae21bc005862b000600047f988671fe23d2442d8ae114f6223c110800f002235841194df5800600047bf8ff310ce224402d8895107e0c3445486f51f1637d27fac6e318ed3fce00080031122016c44a883f061a22a437a86b70eb637d27bfcf7f1fe329ec447822104be158a7bfca7b111e016c44a8221001e000c00080111efe308465987e510ca3d24452823104660a941678851069207bc4514f498442003c0088a7b111e08c400180010d923d2444682a31f8f3f1c42a4f498c1632c444f4cc989e21b943814a7b913229ec44e8cc91152016c44a8891061a1ad4130823b184221fc3738b4e9993226453d889d1e9233240008003113229ec44e84a510cd3fae19782c49e8704041664cc994f63324445805b0066003c00680010d6e33ec7ef86950eaa3d0c07180c11b2205443a64fe38dd214dc7f0ce1116953f763728b9c9eef10b42e54f7584c231b27b7c7e315c22e72677c1e9067d29ee0008003115633244458891000600047f58fdd055e214467788a90d6e1d6c7f086ed1bea29ec4488cc911163fac00180011fba0abc4288cef11523f847bb875b1fc6225c22e86b50026003c0068d9101c63dbc2c08f749beb0884019800300020c243a6883f0aa637d27bbc6ed0eb61adc7bb874d061229ea7bbc0030002154c375881894f71d6c35b86d30bf2328c3258a7b1eed3f86001800110de1b8c02d889505a63f8c44b845d1fc133be00180011fc6225c22e88910d6a016c44a8261061a33bc437823b0dc23d027f7c2d304c2323443f4fa18dc213c42a18e7d1f0933be02d889511220c3400180011fc6225c22e86b504c233bc40c86e91f413dbe35c8f6f0da533be7f5805b112a224418686b504c208ec2848cef14a61f227f6c2d306913fae7f188970006000425088669fd31ad4130830b1fcf02bc11e4e5385a2394a7f2c6f10e353f8e001800108da3ac44378edd0a0a2064372846100b622541698fe191221ad4576c26115da08627eec00f001a000407380eb1f9305140604cc9800600046648fc910cd3ee63928b030a9d3d7e1308f389993000400188ab1992129c44e4df59bea0b32664c8991992128c7584cc980b62254000800310de00d40198215060e224444c80ad0d6a0884009800f1ebe139c25188a709123aec347869510321b946648309061a20fc45482c70eb637d43a64f5f9132004c007848d0946225a677c00300020b3c169886f107e1d845b3c6f10e310b6e38b86f1107d016e44880030002004402d88a90d5e224c16d88a516fe215c5b3886f05c61d8c7dc8cef1d622fac7af881910aa1ba422f80871da93ee6000800305b6229444e8fb910aa129c44c4b678002000c16d88a500b622a437c8fdd114e2d9c7efc0330026003c01b84891dba118c2954b678026003c3b384890d1e1b4c007801116ce3f7c44f4fdd85b6229444c849f09463f727efc003000233f630a8cfc9fbb22747af888a9fb71a343694fd1976e1c0216dc8930442003c00882db111e0b741194b7b832617da16dc89100b622a4001800116f6214416d8fd1113d3f6632e87929faf2c542274fd1802600447e888a11fab18445bc4fd184ce32c47d9cf831a0132c600980110bf218147d94887975a30f23ebcba71d490b6e658860b04ce1abc364885b16221efc10e82191efa04541a1888705b61f5c3c78405880a16a209fc6af062208f409f87249f9718e42d384030dfd32c63058fcb0dc2099c6584fcb84ce182c680885b0f7e086435786fd1ef92dee7e88fcb16f53f4e22e8c769f97000c0008b831f96314e1548d9a9707000c000889d18a62e0a7e8cb7b00b622a444886e104ce1abc0018001001628cc44f86f9006a004c01b80110c3e3f3e32285c69f9b31cc5e14cb199623402239c47318ed2dee001800116f621ba7e5c8551f9300040018fc78952) (ReplayFast.packedGroup 6 0x35ae0008f3a9a53000479f4a8d80022a3268ac0011b0534360008ee295d700045754b5d80022d72578c00115e1342e0008ebc9a0f000468a4c53800239aa5b9c00116e52f360008e4e96ef0004725405180020142027c001009d005e000801680a7000402940198002006200dc00100352a4e0008a92959300046864ac58002342a530c0011a0d191e0008646916700045bb48a9800222ca452c001159122660008a60807f000401f4827825a0484164457d84c63c8a2b1c001158a214c2be85630d2e1a7400d8015090e120c20c8899114a1c6445483d9179a209c4334bcd8002013c00b80150ec61d84368817901d23d1405048998002158c34e857d0906106456283931156121c42986270d2e006c00a809b0252215438c88a907b2002c5e6882b0efe12a443387630eaa1d84310889b10be21a442881ef11323a825e6c5f90b4522a60008ac510a6014c22c87611152219a562c57d0d3a283a554c6e90a861c82454c5631152209e413885f0eae33da52ac3930b4522a62d0857d0ac61a5c38c88a583b61a7458586428afb14647cf80010ac61c345f2800b0a1e1a4440c88ab08c21bac686863d10a61b4c70f8621118a21443588f608ac7158c433857d0a3233da2b1c8ab000215f4291804f0a322f9429088a502f221a402984590a1e005c00d80150ac6038c7c348a580021a5c3b18e1c8afb1a5c38d80010d3a2f94243848302520e9c2be803e914700046da489d823e041244cc30d1f2915f6175883e85b70b6c41f45638256149c24083d285b700042b182db0eb2217c3b188670eca21a41798be504121bc411788990e360b2c08e8aeb0af9226600086f10412013c0958899020e0b2a44cc50f0956229a2b1c2db05e60d6c41f820917990b6e00082f300a2158c44c829d03fe075416d48998002158c179805117ca226444e86970e2e075420d81ff007e190c095817f04692276000801b00a200545f2822d045e074409581ff1a1a00fc0de817f14be104c1ea48998002158c17980510e3a1c6479886970dda07fc116885f037a35ac0bf88670afb209c429456380020bcc0278019002e01442be85630e321a5c3458aa91129158e000889905e6013c00c801717ca158c1be88a3040e09641178d291139228e00082f30ac60df45f288990afa013c02888950e2e2bac20d864303b208b411a8691113a05cc04e8b1313fd22760bb85190145158e00082f30afa013c02882a10512219c44a8562913300042be82f3009e014444b837d05420a2443388951666158e38b856310be0c7441f48958dda225244bc2f306b2049c09187190d2e08ba2bec2f306ea0de4150829f10ce15f408d8889107d15f6000885505e6013c028805317ca05dc44b8aeb10a6209c42f86ed166615f43a7874d0d7a19a244bc71d0a3212bc45348958de20d02447c12702ed223609081068d53099c3548a549117109477948278016193c31385a10c0e18fc413888b00021b9c3278a4506121a8c00c801704be094c43d830d04ce20fc44d885704120b8c3788886904f0004303801b002a209a2b1cf4500021c4c20d862717ca158c575803f10a6002c0ec8607045a097c445cbab1a01158e385871302420b2c41f4221845e08cc152818480b71534187872880231d5c5f1400d85a61c1a001c291062e20f2000c05b00060004006888f00220a3c1468fc710cd00460068221111d0036006825f0022229444c888b0ac6225c7aa889d1b36225413a888d0c423d8a44cc8990022229402d8003000209dc253889b1d8e2272008c003000222a2006c003000200347b6800d1eaa004444e489f893e22aa008c8a300b61aec008889f0006000436c86d70ec23d3c43748a3801a016c00180010536215425188aa801b004444f805b000600044538edd09ce00344378c530a0a20643728ac50dfe21c47c888a51d620a644288cb50c12228a758c05b0d763ac436b4f918002000c453800d10de3b74629850510321b942738011113e002c7c88a3298a73f7c006cedd0006000428c8cf71132314c00688a498a7000c0008cf718a62292006c05b113a129c445829b00192b16008889f0c52228a239c4731589403e0a580baa01b150c5fb500b8c1232d2804c7610da5401e3ab874c9de33bc4438500588be31da801c54b1671400677e800a9fff0c5c6aa4ffd962216a2019cffb04a9003e1d88af6801b00cc007800d1ee13ac602d86bb0002000c110885708da004444f8eb110de3d3c36c4ff7865a2f6a7eac30f14b53f3e37485430e493ede1698bd298a7016c71187631fbd158e02d8033001e00343d080eb01ce3b740a285891fbe1d8c0bc42218442158a524c323195d22a613c827d1136314c4464137826a04dc39248a1887e0fb2449c1e1040100d63718a3c80270a4c05d40119146000c00088a1114a2924462803500b61aec00980110c9a3edc2e3862711521b543b188951ec6224c42848a98022004c7db85c70c4e000c00088a1114a2924462864d00b60a6414a8851112a224e30181ef0cf2000400188a1114a29244498309118a193402d8841156e20fc19688a91c831b9c355872299f707940ca4a498026004472048939126225401a88a1114a016c00980111f6e171c2e186270d261a6467d8a4905323d8a524c00300022314326805b0d7621440ca81ef0c06079c33c88451832)) (q (ReplayFast.packedGroup 6 0x2e8c03383d320d30e4c1d58ebd11f1419e089834aa0cb020c10d809d11b140d63be8901159e0a6447e8d772069418e25b8624980b2e3c60288e8a06b40d447c5061810602745d78e8498031a8c61740cd971e23a428280cc971f2e3c4728c01121a1df43b38aa4a0b30b54601c5010e052e3e600890d171e2a965528904971f30044868c0320822424236806d00d21de42c7853120c20a9c82c86bb171d41660348c03208224242368c01121a1de4036858f0a624184153877d1202416447e9035117a23e2830c6e1009601240268e8520be0a6c46e8fef1695417e0348067005a417607580e900de029282dc29b0db1416615388be98031df43ad8c00a0af216c82ac62d1049414e35f83230e99414628084ff14b5300e60188ec988b1bdc622504f84d6021c1698ad914d141363158ff8a0970a44657504988d6040c37b84dea08f0b4c53e4be580fa2f92822c0a30465410e21284310ced41063be8761120a1d5c6084a69861a29a2514c613145140fe10c8e84a07b07bc1a7503b8062168432150398c1a2ff264ecbf710fe335464e4a61846201bc530502f87160efa814c7570e3106de12e81b704ad3ff6326862916812e965888bca8bb31b9c39041c98bb207245d24fb782060b2a2ecc1c9120a01b403485d90b1e202279ac6050b993ad6319890098f71a6c346829104ad30464868aa5954a23b2384c6a31d691766384806d00ce0f6c1e9838b0bb237a25ccc4f117652d363198b988e1300c43848b4d206d2e467fe885a969b072448288ed070a1a642549029090d1c261c2806d00ce16642d78f348b9f1c841a8c87f18322f0a0e4c7790d321a34036806b00ce012c024802f009a173c47484870106240463d88f906a2304430a88bf012e0f6412f8e850312179481781c911aa18245a68c9886a331ec47c890111fa17ec34c87790b9e23a4241839306a21a3460a86290c9a1c24486875d0eaa239448486e31b8a20a45888873108628fc69188d9160a2352384c9010c9a31ec47c86290bf61de41a8806d00ce3edc77e86ab17ee242443f88810ec6306464f88e51722348c1d887088b9f173c48050358ec21d6c4848efd1219173e81a803108da31ec81b88f900da019c1ed83d30bf218842ec83b111aa23f4412882f0c9a173a81bc385075d3ede7db88eca06b31ec31488f8a067040c27145cf8c06173a63dc61b0b32166c0368067009a0efc1ec43518d1a1b4c30d83508eef1ddc42143518ef21a4c017803106a240cc484435186a2243448088f91dfa387c47e435192021a34369861b206a242434686d70da623e4319835111b2185447e864d206d0d4647c8351206a242434686d704be1b4c2fc863311c216945d8c82b1596175c79c88e48baf01ac0348bb086a340d4484868d0dae1b4c349805d00960124017802d009a0d443a5864b0bae31ec47e88f90c6640dc742830719020aac46e88d50afb1acc2be503791f223f415082a5051e239446a88dd1a4620b410b435192121df447a868d0dae1de434c802f005a0c241a888e5060e0a94153822711aa234424381ef11d23a8427c87770fc540d634686d30ef21a4c01780310e2a16b432150338c861c52818c37b063a0c12817c02f0b3233ac6088693059e00c481789090c861c6a817c69b0d260b3c0258049009a1b8c16988e511c20b14165810306120c7418b88f1121a237435788ed19d311847088fce997b038c243807b01812e3e03480670092409a552cce911fa128425288e911ea1df455288f919d632f45c7502d85a63f42552c611154940ae42d86e718ed40a6468809117c9409e07580e900de03022fac68d0be9408e360869e9f6f01b403485310a76163c47a4ce98e3e01b40348049009a128425288e911ea33a447c8ea90ace03342c74c7f88ce11945f24b8f8e3e0134024806900da163c2b384b30d462e3c42d8ae11622128425488e911a2118c63f8fb711b2408604e84869f6f1c7c026804900d201b42c7856708c63edc4848e49090602441ce8be498ff1284474856900ba012c024804d18fe1d94742890912021b843198701115a0b5c7e58502971f01ac03480670096012402686c904be128425488e911a203ac074809d01223a14060827904fa239446a8619171d33a6811902119d140961ec8f3307b5408e4308a77036624027dbc85b15c23edc47250218bfa1a8c03480670096012402686c904be129447a877d12023bf4254890911a21d9407588e5013a09e4742501f862e407408e82c2a03b0a24117501b85321b5280cc2e91889405e3148624a02b2f0c4c7501384b233ec12b50118012028a7cac231045a04a47ca4fdf841208b47e3c2e505ce00fa7cac1db007d3e46108887a9f0f185c55f4ab3854a0a9c0114a2383de288c55986789edb11ac234887a9ec7106c096803e9eab08246e54f4f89b6137437b8143023604127a5c2eb0e2d3d1624585bd04651f6618987d917793cfe193874c9e771d643768663064a1d2a798c75d15d13c8e46e8005000e21ea779c59b10f52c0e581813714693b8e36085ed1dbb0ee400d4ebd944e2a0c5e54eb1812e027c0834e6b88c63d2c5c94e4f80f6369242ac8d1000e001442a4e4b84c208ea70ec69d0d1e095412c8151017536de1ed8db707ad36d609480a09b371d346d2825c9b07187454bc02f0062190a000c001152d) (ReplayFast.packedGroup 6 0x3364388c8480d70c340628b4a80d30274033c2a3046101361698c6c80971af437a869e80930c3472540318c1e35fa017c6b70eba385a016c067120200b44388069005a21c466a8bc1019a243403386b7006223441578e210db100b6026804b009200c44688bc100d6324474280cd121a00bc3ae88e50eaa2424033802d0d6e072451e800d0dbe2e7c34f406b97820334486802f0eaa242402e88f511d213e40358779905221cc654406b978201ac066890d0d6e00c446882a70db217e403385a480d703344868bc1005e1d54484805d11ea23a427c89010eba2394033803111a2012c024804d1d0a417c00682af10e201a680588d4805f0134025804900d63a14017890900ce03344868bc10d6e1de401888d10f861e8470b86d30dae01a447285f904be0b4c5cb90648f8700bc484890117820134025804900d63a14033803111a2017447a88e920be13e415682af11ca2354006877d8c1232da035c0cd121a2f0435b803116b22342017c02f019a24343768bc10ef240ec38a406797821de4066890d0c4e019c31688ec80cf2f04066890d0eaa3ad4484402d979e1a5c0168bc10ef2033448687550e2a168454b402d978203344868909005a1d7448088e50c66019a016c909178200c446880cd121a18b403388e5055a00b2033c04d009601247428c1711ba1684017826105a6062403388d504321f0c41489010c121692033cbc100622344035806700960abc3be81ce94c70ba438d406980d2019c0248cbc91fb064c2f748e1996a21c42d28a3d10521a0c43086c8805b01ac034802f005a40c41be45d7854602745954031977223f4484862d00ba23d401888290962241443980cd121a012c024804d11c20b3c53186ff09da2e7c4788aa51d0a0b4c2eb88e4954b1bcc35b81c917fd298e47e8c8a91c323f4484862d019a243402e88f5006220a425889050d6e21cc0e4804b009201343838701173e1b7c470869f0412083474288dd04ca013402580491d0a298c066890d006223f44848bb91761298e018882911fa24244398d6091fb017447a8a63019a24343768cd7177200c44158acb0096012402687150e320b3c47e903f019a24345dc86ed19ae2a925dcc0cd121a017447a8bb90eaa298a5dcc031105221cc4158acb019a243402e88f5009601240268909096224143ae88e517723a1413b8f389773238437a89010d6e07245e7869f17662e7e02e88f50096012402684f909da41044744031806224020f9c1f3069d2d8618e874a959f17ec6b145d78bae2382552cbd10e3123f63aa86b704be1b5447e88e50502360c46a48fd809601240268c8105e623741328e848f631bb43ac8b32806300c447e85fb193101b6103828f118500c63d8805d11ea298c2d0806d00ce00c430a8bb907b51ec602e88f50f62298e25889048f63033448686bd0c2a1b4c3aa890900da019c1ed839d07262404675805d11ea07240258049009a212437187b111aa18245a684ed11e21bcc23184e317ca1a7a3d8c0cd121a1af430a86d30eba23943aa89091d22097c480804b0092013456782a511ba3a143d88b9f191e28fa476cbe31211203e1918b888f631ad447640cd819a2a9210bc0090141033640788e9019a239453188fd12023bf432989090ec61ec471188dd11fa1aac02e88f511da2d8429d821718361ca2531c0cd11ca017447a8e9111da0ab45314c7598c61c8a5dcc3d906fe0eba066c0cd17722f0435d805d11ea23b425388d1053622fc63a4c7f8d762cda5dccbb90d5a23b25dccbc100ba23d44708bb911b323644744bb9819a083435d906100ba23d40e488ed0a761c8443e8ae118fe1a7c3788bb8a0c307240258049009a1b7c374869f2083118c4784f8f983a1ca25dccbb912112f0640489049773017447a804b0092013437b88f109da32a23f5c2831dcd1f8613486af0bfe173441a8cb31f1d033606688d50fc2182448047e19772033446a88dd0d5e0c3448087e10dbe18a43f547e197722374357830d00ba23d482087e1156e2f043945041819a23540f78bb92082335c46e8269061a0d24167871b0c4e36b433c5041921218b448486e1019a235446e86af061a240481ac64f0fd71fac69140cd819a2402608c189039d2d7e29b8b5e901301744044b8f9842392a066c8dd0d5e0c3402e88f5019a1a2c3278b8f120a1ae447688fd0a761ca4602c87f174730640d94b8f8d5e0c3402e88f506861c7c362826d144e181c3b7885910ca2adc3bf8bbf0e52242466b87150e32189c1678f210ae20d2a066c8dd019a1abc482826d144e2164527826d168f1abc7c7480f80ba203a46cc49f11d91df630b81990389033602e88f50c421b6415788d1094e23b202ec06d00d201742b4904112122e3c47480cd0efa163c2988b47120a1d6c3b38ca7121a239448088f90dc23bf447e86b911da2e8c46e8b4b10fa130c57088d5147e2c1446c4ba3971e23a4036877d168e24143ad90411212329c47c890d12023bf447e80670c2a0f6c1c986b90c661d9c47290351e3223525a3cc11174641044848069019a01b45c788e90b1e14c43be806700960124026875f11da154c47288f1180a118483583b120d20f6c2fc86c910b621643df8b47093a12a405488d120c2038a834c77d0ebe23946028901171e23a45d19068a0d71df43af88e5180a24040368b8f11d2))) (q (q (ReplayFast.packedGroup 6 0x1bb4814515f8c42457614c86d8a2b70a2c1038f94a2b3456448b826d12254566142827312c93c462cb8f110b19455e37589809c3b006470e51558e2e1c542908d14a2a71bc434f51518d2e09528a7c169066a02d40ab514d8c1a3c828a5c2f30d221a2c11687171666076420d8642a29319642e74ea183de3a828a3c02307a5451628c8010974f1a945d351438cc61d2a8a0c46708ca22aa89fc2cb029a041a89ec2c505960cc4083513b85c20b7c01f51398c222da289bc71b226b0bb4899c2eb007d44c638c871505da2baa897c3df14b544b618b8254a25724dc14189929aa709a45a34ab18966354c55851298122121a893d127127a18144f051278bfa182c49f4f6393ce182c4a2402d805a3d8a559c02d15653e560168f949fbf00b47ef4001805a00026b5c02d1ad534a60168d289a2b00b468a4aeb805a2baa5aec02d16b92bc60168af09a1700b46854d07805a341a629c02d18a5345e0168d1696e700b45b94b77805a2dda002c02d0009001e0168006959300b45644cf1805a33c2562c02d1589191e0168646916700b445948a9805a22a25c0c02d1701229601688a4913300b444c4a65805a2992011c02d004528960168a24807f00b401f488d85960b140a6888ca24b1a943028a510d91448e1dd85f0a243274460b89fca23f00b45e68005000e006c2f8511d8bfa168a88dc02d0a22143401f511988ca119c00b511784f228aa5d3cba714552a3604e8a8ca22b1bb437789d2a227075c0c451118b36219a887c02d1a2a1c5c886c1d90465442e016800710cd33d6016855b0aba33d2884c74b1dbe0972883c02d15921912882c02d02fe3c7c2e184191f29440e25089c4a20327dc186899ca1ff1a3434790e09f8f00b47e34a8d805a372c1188a8d21fb075c0968302a1f7076c0ec8234a1f313e465450f78c2a0f4287ac02d000e21427d2c02d0d8209642f98fa50bdd43ce69886769bb3048483947d382aa37621a2c2630d6617fc2d4882310562a6452787b5159617342e8823b047e067410c821d085e04f41a281150f261f4a878c6910d3617cc6bc90ef83ce064a876c02d0a2e146c01f4f8f8d563e3a875c30d0e5143a687389fd0dca274a873c6e10dd22742872c9f50dc227da620c6071881438e0168005000e20fa870c02d0756283c2df85c31aba106c0ec803e8e631ae43984cd18d6e3342745c69b0d32054c74550df8d72185c2f750dd8422215a86dc009017543663318752a0e7052c83950d7824605d2669c4df081a334a865c15521954356315895aa1a713c445650d18c2217ba867c4a1129d43363738724a197053456b50c981f60b2a863c2731291431637090c39c223202860c85b217f1bac63b50bd8c5217f41368bab145542ee2558954a17321943bf885b15c20b5483387069fcf3f9c52d50b782e6165285ad0b1129d4016353895082771b8c80240f1898212f409d80f0a16700841e950b189422542857c0b1009d42b607f804ea157327c33c50a98dc222b43578c60a14f1b844568b531695429677e895a9713062c5c450a39dfa2562850c87119aa16aa84fc4410ac942760c885eea13731dc43e872aa1331b8c6308ca8a12f13e4654909590e233545d4509389f24202848c95b0c9e2582847c6590fc142367088bf6a117128c488508986fe297a843c31d1295421627c845d21071b8c840cf510dfd41fe4c489851262261c46f857d12c541f61308275125d41ee27284db0242041283cc0390a5d41de02a8668a0eb26243198984a0e701dc0824d0d805a00146864d83935a360c4eb507192b619344ac506f8b9617fc2fd8940a0db36fc4d484f1138d41ae21d8387077d41a620683eca0cb418427284db0242104c29750618866102422c505f8602139426d8121082e14ba820c6eb18f2315281fc18b04a93ea62fd8fa8a07711743448cb31a2540c60a98edea03307a4334500f8c420f4256ccad91ee5402e0168007000a21ba7e7c3d707b210441d74fab9eea2e727d2c15114493e86196897e9f2f00840e74f7d801a3da64388f1999aa2b3a787c02103993b7e0f38bcc9d6b12b448d4bcd805a2f32720cdbf0dfd38be07682cc9c4f05844b84d83895a248a3ecc2d30fb115f6319857c9b03180c7d54cd78c523c6265ec6ab19ad29a61358a6897bf1abc65e466784ca3dca332c6ab17bd17d6016811d007d17c62fa85f08a53199402c86668a4b149401d85289ac3019440147d985ae1f62675c2751ed129363028a4c99af1b9c7174a698d5a29a2660c6ad1f4132f61308cc0994f08347874ca584fa3df2648c6ad1949323e351872099171ab47d24c818cb2390260bc6ad1f9d222e032888a97ff1ba476f4be58de240625f1c2911f2d2f4635b8d80979f166c7134bc1893e275a5dcc3d7086a0f6a5d8c02d000a001c4624b9f805a0014003889a96d32da45534b97805a198453289090be52d9e03b900e96370cb44c54aa7805a00140038a92954b26cc54bc4a3125124364a1818f13d924260168b1a920b127c4e148f9841a1afc34f48f58d760a6c45e48d985c62d9a404c199039901763028bc2805b00b447c805d11ea20244828ca711b10586130821882bb05740b049018d6e1b4a476c75d0d6e2c4a474c84909b523963aa86d291bb1afc106832d04a923561f7839091a3060c2e247c38c9a19da0e4c6ed154d) (ReplayFast.packedGroup 6 0x26e475a89a4a427484c35a86b31379484e4b486b112e1484637b84e1057a1c6a907c6e3241b28f437f899109f2265a905c0cb12ea1ad44e05207a40e257258ec6bd1639482606589f51342279c13c8ebca40f032c4a4895b12ae282475e5205819630f2901c25f04ce09647915201915a19dc8ffc3ff0a0540068008852a3fb3f1c86451fb83ca0cfa8fcc14b00ee03028fbc9ef09e2272a621c0cb188547d637891f384220b32537c46b14dd3ae60bf829d046922a63b28eb9115147c620884170b2d47be0fd831f06f547b644c82f50a2a1424442831702020dd41bc829302ed29ee1048a7aa3d7118c73591e99092138a8cfc50f08c6314c38a8aeb023e04a4735919f09c5476e1cd83d508120e428e0c03f22ce45ba656c279195a28fa8dec69f0416006a8d7c4f11971468e34d8230a33716642fb85ed0c26064a8c8c17b046946063a787530dda1dc289cc633196e362271cc5990c2617ba68ec2831c71032e0658d1c8d4f07940c946a386020f52065c6a10d4e1a8c8de80cb232112162cc913881971a9c4df848501961f4e31489ba8d4b18ac4e140cb8196476a242c5310d4e1a9424289c28d4b46bc43886a7019626e435191a323361f4a242c6a7090a254435289372302032c36289ff2282479c4dd827d137e18342d2882b15960864167821d010646bc40a86a30d0a1a0c7248487136e139c25f80ed238146be06586a70d4a24dc4df860d23021b1466a89ff2282479c2d289ba8fa71a0c3808d8912fe0b3c4db820d0fa6156c8d4519b8df2032c8de86a10d4646048d186c506661d2c3b881911a820a4c8c6869b041e466c54940cba37a1a9c3528937137e183435086a3234612144a8827d11d61a0c2b491e1235e155c8d483330e961d5c3af89c313260b4c0f7862b147a3fe47e8887310ee327c3bf8c2906920d3c213810f019604d40b251e1866a15643a951bd8d4e1a9449b89bf0c1a468c242895123021a8c35086830c96198433191a9066a47843a691bd0eae1d7c4e191e5a09a264a8dec6a70d464604331866123521a848f28d41237a2fea8f3c5990c2243828f2c6a7137e192c35289371326478c8ed89baa3c71e743148f16a3b746042cc91daa3c31a8c35391810cc619848d483352346477c4bf51db8c22476a8efc14f18f94776442897ea3b71a9424286c51c760eac4ff51a38d4e468c35151d9927618344ec51d7803209728eac74d23a70cb419991d1866a438a8e7c6f5059947361698c6d1739472e0e48fa18e320bdc57546a58d4a1a9c7d089bc83e71eec0f951c986660cd400351c78912357405051c38316094a7d0c6a7237a3e82520c619077229028cdc663077217da802c57b09053e8e2ab8fa29f43401435086a30d4e063c4078993238e1a4c2ce88ab0b3226ec7d086a10d46470c35386c504ba02cc8c5874b2392466c4e151c984f20b4c6368bd2a38f1a84351818f0c3217cc5918a6523860ee402751c58dda1a7a802c485200940b6341862b2059470e19a80b704b9448e3309122a3832c044bf51bf88821d4a8dec20d12fd46ee05a82528d471a8c35389c4a3730b4c1a551b7977626d2514c599145146d6148916ca3670c5c16351b19f4a412a5cac6291729121635186a7090a271261dc005000e217a568c3211212081c144831f1a1a0962242c485066a30ec35386a115a2270c8d9814f236146ce37686c523361d328d8c88912fd2b4624283350d4e1a944de91ad1876081c35091b113262b44144814504aa46cc17786c522f60dec3af8b24a3670dcc8bd81d1045946c63538485066a1a944de91ad126e30ec10386c5236646c42ac8b24a3671a9c341864b137e183431581ef1a6a0b3c64a897ea3631a9c8d7c6a1232146b6103828b195d12163538fa1090946ae0928174a353001c00288aaa34f081c145916c890b081c350848504ba1a9c8d3918103222f343308557232142ae430862b2155469e61d8d40a34b183449f4d319a6219e2100c1cd03960744100503f840e0a2c81f51a1807e0eb4241519d8b3a005a8c9cae11b11121635286a70d4226f48c584850bf2464c4dd8599233317bc0c88b68a327181c4df4485a32630ec353891b090a0ccc8cc448598761a9c48d9193017601ec03786a5137a462c3508683233a270c25889b9234246943a58bd90af626ec4df8b4d072612148ca51a58d4e468e37a897ea343154c4db84e709e2121c4d2519f9092122a8cec6c50dda1d2c8cdc757164946666868557096226e28cbc1d103fd465625789a4a3271a8435386a5137a462c8c8d17f12fd463e8768486a31b06441998254a31719843318d0ca31308c411788c31dd2459a8c3c7710e9146160c08f950b89460e89c8455088e0c041e951818d4a1a9c4de4c3b98761a9c4bf4c3b8d4a1a8c35386a1138a0a34103832d0dea237412b80b5016626f40c88bcd0cc245fc2ad8c9705ce30ea8bfc32d0dea1d4a8bec20b10bd45ee0ef81fea2f31c2c3b1917906f20dd409382ad05920b14436814304221424083517988361c2c0ea9177904e00fa8bac2ab06ea0ddc0fe8127007d45ce1498af8a2e30c9c3a5516f813208ba8b6c18f0d8209628b5c4a1137545a631f81dca2cf0bc4177803ea2cb106401f4b0385a61b843f2887110fe0d2c5f48b9d1606044c743516388d211ac462516185360a6401150298a32)) (q (ReplayFast.packedGroup 6 0x4bf6234846b00a54bee92984dd2527001c00285531157229c455849f1e09495634383cb07860c043799255029a13641e78afb088e4a4c30a8528a5271a5426c868b0de6053419e83410d2e14a42f092fb04b201dc7a79292a5f746244ff52f992fa12ac4c14afb800e001457d83aea4ab1bcc34586970d0e0c0418483930bf213740aa8341067a4be414a86150c42404c92a8d0ca5f31bcc0aa853125de0c241c985f91d96001c00288a710ce032c7564ecb8aa227fa343c3cb0602016402a8ecb24da136c34392e525f215943b2871d06aa165a97ccecb060249b427184db0d0e4b9402a825b25f2185435d8c35113a1c6a97ccecb060249b434384db25ca0e4c9444eada5ee1c9443f8cd5243212844f28ead13e54bde4e284a113f54bce373898e979727a44fb8bcb13f54bc606592f113f54a2618485f9131e26144c586e725114bae06589ed0d5627ea972c73b0e291a1e1808ecb24da138c26d853106120e4c2fc92eb25e60c7c34392b78c2a4a0e96392b68d0f0c7c97780550a6201641e58309072617e4690856523124a0c02a8619072648846dc831f25de32940f281e907860c242fc86870bee1a44461927924e31c9443f8cd524e149e64fd92bb12c146261ad92e4994b01c493c4687863e0f2c1808309072617e434d859d206e014401e8071030a32943439188994b3294392887f19aa2c1c2d1929713c94bce180926d09b64bac02a805925e64bd630a927fa4fe2632979c25b25de0c0427183cf09b614c41e58309072617e43b592210aca165c08d8175020a41cc03880e7051a4b2496680cb25e31ab44e052eba5de0c242fc83330e76154c3a289ff0c2a4baa977c6e313194bae975898ca5db11746c052eb872636e490986d704be4bac4b789e1137640ec4d552eba4b23c22949c077017649e4075526d88d211ac0284ecb83ca07a41e183090d261a2c37986ef0bee49b4949831f1d954b961ac85969d974b1c1c985f91d9614c495b4ecba58e0f2c1c985f9256e4ab49588ecb246a48ec77e923ea5271bcc12d8693078607940f4868b0bee1bbc34b869507960c041c985f91a064b942988d1b25254ba64f38ead13e94b9e6dc8700a5cb17e426e92e30b1a163c3688f4f00ee0962971d27f24694b8602a92df80b2159296ec97d13064b662568914a4db1bbc34983c303ca07a434585f70de61b7c1e583930bf249b496c52db9dfa27ca936c309250649b296cc69303ca07a434585f70dde1bcc36f83090bf24a0c95352d7936612ac4ee52d5936612844e14de19bc227f2969cf4f0b1d4b468b589aaa59f00ec01e8302a59b36e4964872510fe21f466a8ae10b461c04965c99905a6255a964c9e912c227dc4d18de1146228fa45ac2d311694b1e94689790d6627c2962c87f160e4a5a593cb2717514b0e3158d34a5431c9455c92a0a58305540a692bf9092137295ec1ef13314aee06589e913ee25e41338ebca56b36e495a89e6a573032c3578974a48714c495b8685a51e14c43429242a56f4a3c95692b10e4a21fc66a85a31b724ad631489f4a567456436452a393f6032c4f489a313ee25e41368ebc9507032c4fe89e915064a8a958c9e106a23202957c9eb19ae266a956c9fd13e227dc6f088231532295a955c967132226ac4d789ad126a4aa632787e0a54f27fc952c76b0b194a3e371928e8fd724dc3f58992a547251c3f589a2a5434a5c4c5529f8e4a1c8c91d8653247d4a76487912512254a6e4c5929992fa12bc48a52979c121b2294ac94713f6258413e894713e227ec8928978a5274a44184898f0e4a49ce43f8cd524e54a466d5928f8dce27f2342c685251b1aac35789708d0b1a144a389f1251736044bc5283a49a4a0c944c0cb0a6216a44118ab70e4a4a1e88189b4a49b49344fd52858dbe208c55b87251a054a0e4d589bb13d21284926528182aa053426ec4dd0d2a138293fc98f130a261c93ecefd131149ee4bf84a5130549e608e8104a4ef27f48a489eea4eb279c5e589f4a4e716a44c252719b7249be2d38984a4db27fc935c58d06be163a934c4a112fd499e07380e90246029292bc0cb24ae2702932c9af08ba26fa931c9f913ea25144bb89ef24c3193452651878d7e0c8c8c3525fa29226b292ed16724b70a24116525992fe11744be525781961ac44f65255a4a61b7c34a86ef1c4613743b38531246a48bc6dc8f2b0e4a21fc43e8cd515c2168c37f9223a44626aa929c6f30ab61382917d22f1a362712928c29f1b9532964fd894713fa27a44b0862d1949493e64089eea49b27944f689f919022c9c6e24a8395063782925c65913c149260658ca4a48f0a94116524593ce241c4f7894512ee0d144af524393ee27ac32c8f8ea48327f44e1853b13b9489691289baa47f275c29d89bca47b242c4a389e913e225842be8978a47727dc4df853b13b148e64f8899b13ae26f449f8923192238cc750523793ee45244f54d1b8d56346a91ac9f513fa270c4f389dd0c52168c919cb27192148c677e89569e573cac4e2522f8d62346a916c9c10a76276a915ca0313c93a0e4ef8e8313f548a63928b270b45489e38d871505c61dba912c53b13a9488e27c89d4a44327d44fe89f90e12279a90fc9ab136a26bc38489b0a43b1e7449a5219938226ec5e589bea42b485490c921b9232129c4d45219893e485e251891ea42b) (q (ReplayFast.packedGroup 6 0x27ea98dc6870c36024c18f92c1265e4c6a99bc9ff0aa24cd60038005266746a4998c4a1114d4cbe4ff855121c52a9e3358aa6a65b3b2c003531b812649ae4ff83cb24d53efe1ad8fbea527261c32989889dd7216455b8723131d096e04992c10d0e1bcc12d84632635096e19286f30b5e136412d86b70e8a1cd426d8849086616344ff4a9193b222ae52b89d689b311a4235883e84b71bcc9608a910ab64a4a07cc007000a22aa049d2c10d0e16ec2d783090bf23bac979825b067a0164936884901f214c404986ef0e2a1c6c271811f194a0414107869f24aa4bc412484d885ff382c3644093a5823bac19e926d03c21a1c2dd8093074a0eb40288487012e025417f932b83ba00fa049c0f90a624b04775833d00b22124936825b25e61a1c2dd83090bf2024c34586a10d7609242718ca509b34ca426c40938d0e186c07c85311dd64bcc34383090bf2024c97884d9931e262c392887f160e1b2430f8e0a81273bac07c92c1067a096c34385bb01260a34994808f2615024e2d792c1067a079402c856524da096c5ea84d9040e16ec995824707960e7c3b580511e22024c040532b840e298412c40f9a5823bac19e8059109249b426d84dd0dde329424380f8a49b18ac4fb4eeb8d0e16bc3798eeb074a118c8f5924d0e8a1a7c03e883ea49b1bcc92686bf15213bae343861b1dd54c66235889f914e227c4344eeb9dd64c562a989fe81f31a2c34b8eeb04b61a1c2d78309067a01640f481e51092137498a807701f209641e185f70c36097c2fc9319051a05d41e593278b1e27fa98cd22f25de263c4c586c910b22c1c55b872324e239b446f8b0313194c5619e930b873e0142942c9fd0d5627ba938cc8113353bae3798eeb249a11a4235926d009e0cda926c4df09b60534424922980b20cda775c6f30d0e16ec2d783350d7e2a4434e846908d6006400a80172422096426e8ca5020a047c08d8e9d0466187c07182b895231a7c26f84db00fa4842343c3090bf21a1c23192c115221bdc8f58103057a1c6c90884db1dd60c6418b831d1a424a3c2988393249a154461d80072632402a775c68708c62a4437b91eb0206484426d82bd0e360b0496083930bf248a47759317067d3bae23186f709b60c242fc832f25fe154c3a2800720162e7c43488530dc618b42d1882b10521dfc4398a3d1d0a1a7c2cf8cf719ea3bac30b885500163a8487a52298a620c241c98329065a4a3c92685511876001c80591a910a61ab4914524d873a228a908c8490702014a548c68725822a4437791eb194a3922548c6872582118c1849211250a49341a0931526162a443b38487194a47ac34586d707964622548cd210a620e4c2fc839d00a22a4493c92ef24e24882985d2c1249a4b7c1a0526f90fe3354937524da5820e4c18f924d0a624c9c763855126154ca61038230a64f4934960846307264c8c35d8295090e32948f586970c2a0e7431093291145493692692c126262124219926aa49b4bbc9608309072617e4993924d052a1aec2319313090e21241c080530c42083c994c06f20254936917924d1d064a7c43f8cd525d236e42d18a02a64f1854992c39326473a0c990c98512fe262c4c189890a761c22989c46326254c7e4bb895f138627bc49486590cce308c395531d92f2099c4b0531ba60a47aa98cc853245318b491452cd8512230a942d21125de1a1c960846306120e4c2fc833d04b607a40f293150a620f0c98c86bb090e32948f586930bee48bc98d92cd250a4ba298dc487153e408404b80baa6334bbc23183930bf24bc491092cd073a121c04b8050a62f0e7402852c180ae4b0298ac68708c6016402a884926274c1426e52fb84be4bea986c07701754c2632c89eea60b32942434ceb85a633aa97dc98513163af44c452b7854608ba908c6870de647ac0a68ca51d5b118c243468786021a1c37b92b724224bec39d8ead0ec21c6c15e930508d2138a756c68706024adc90892fb0e7614c47568393243e4c243b289fea613484497d873b0a624a043b7855126124bda982c301260a11ac45153058dee138c08188a2a5f71bdc38a52b79d5a1a1c18492fb260a4c3498992b696f7185c35c8b7aa56f14c41c985f9256d4c4e97d93050dee083435d931308d20e1434f53138c2a167c43c931188d6458c437900110bd21e635d8878a61f005c809530d8dee0c0453784db08d233f6437885f19fa214a982d2fb06024a041c9930d0dee4c12986c5311d964c2e61d9309800e001488588530e12002a983c28321e94c1653784db08d24bf4981c8a710ce4c0625091a8a5f71bdc1809281072617e419692ff1e46001c002900b114e214c31691a91b761ad44118a990942442c30a800b14ae2ec2756c6870dee0c04184832f065249b427184db057a1c6c75652e58dce4522509ca1312ea09844cf4a139412284a756c3930bf23ab430a862124853ab62988d21251e3ab490f52558d961a7a343c30125020e4c343925525f64b941a0833d26022bec97e84db0a624c0c3b18714a60717e4981921e96d7081c5b5530386124bc49798eaca5cb0c0494092ff15f64b9426e52fb86024a041c985f925f60d0419e930115f64bf426d85511d964b8e30a92e2a6030f2c18084e309ba1a3c34e846908d6005c45180192312096292ac6ef24a94bee18092ff15f64bea97fc55b09b6) (ReplayFast.packedGroup 6 0xcc40bc832d2236143c24086f7082e139c1c985f9079e4ccc94e81d7041205ec11782cb056e47e40715333900e0c7419685f9253b481c9aa905d0dc627e282ec6e32411201e10493488e6b024c34286f7082e139c18483930bf2297c2d785bb079e0f2c308861f0e6a27fc28488070d3a11ac267938927164cb2403c5090a164bac2738309251e201c9c5932b24c6382494b933310b621645708ab70dfe4de492687250a620d6494e817320b94a76257929d12454e2e9758309062e4e2c9ccd39313f14e2e70586c910b621645708ab726f212844e2899312a23e144e148078a124a3c37b82091f8e3f7c403869f04660d64124876b27160ada9cbc6c30d3d4cae97589fb13da4cac4f9538d8c5625ca999d2eb27264a5c42d885915c22adc9be86ff173a49c492647358126297c30f861107960f0c1e785bb0b5e1a142fc832d065e0c7410183310dee105c27389ff0aa6142c284803f05761cd423584cd01824e34159926702ea165439c9263088e4ccc9c9538d9f8e077239ac32d24260c74184938d0d3e1cd42ca815924c64e4c704929710b62194570877f26fa46e49cacbb313394e4e4a189ed13e6267c4ae93918dc618ac9c7c64d1ff10aee15d81dca71b0c7419682091f8e3f7c34f8233056e1cd49c5c0db0b294e267e382caa70f2f744bf5385845a08d410580a2a70709c489248b38ec622ca9bfc50b007d4ca61539214900f1324262853109ce0c24403820704164cb2403c3090d3e1b0c124925d045a4ca41678083100e4dfc9c0c9b308ba270a9bfd2eb181e21ac55b872525ee4de29a0c05126814de69bc89b4a6fb2ecc4ad537b846608b414680a28e5f1cbc8b380a3053e08b29bccc8113594dde095812d04654d7602b935ca6db0a2c9944685a6da0eac342537592fe02b448a536d8d0a16ec2d7936c86b30d641ad8594a4bb081c92e5373895e128448d53718a1227fa9b7c6f30eb222ca9b6ce9d26d542de3af90b6900f4d44381887110ee201c3bf847b135e26c449a8d1d13214dae4c5936992fe4d9e250897ca6cb11ac7b55363928627cc4ae904d133d4d861469328a59b081c966535f82a205340279357841e020291ad167045d1a1691a80930d0a143c2738309072617e49ab8615245e4bbc4c2898d0c5a492a9abc0930d0a143c977850509ce0e4c9ab535d80b20d0291ac0930d0a143c97784810a22141423184e7072617e4379923502aa1cec3a2855b26aa4d7400380052016214c5a6800aa6bb1b5c199832502f20e741e786210c2a167c34f80511ab601e407182b0a6b333d49a7c007255f001467b52358de61a142318093246a00241c092aea46b1a1423186f32512024c28785110a0a0e4c91a934f26b21adc30a935d0eba1d2421f84e5186a04129aec33717c24d6e1078052a6b34bbc27393578bf24d5695a8b571406168c41488730dfe4d4e4ee84a513854d3695a934ca69f4a244248005255f4d2c272528980ae053442484e4a46b024c34283cf0de6143c24085110a0a118c02c805503d20c94424817909ca041403b80e3246a1d2461a86150ee148d635b8b2496af27944fc8b4d13e51a16049841707260c0452f9037001211a49a586850dde1424272815516ae48d42b28059067a00dc1a05235a5122d5e377846900121cec3a2855b23921c5c406cd1510191a160498417079e297c18084e706120e4c2fc92ef269e4d540aa8685000e3b2c2a88615245e48d495a924a8d0b14c497784e7061217e473e86210c2a263c34292af13ea4ba45ab89eea55f4ad497793528d0b0c2434286ab063e488649f92af13c139f629892210a62139c18492f1256a487c37f8e7d25ed4d561c98093082e0c041e183cb14be40dc1e7934f25de139c2fc935726b2188430a922f0a524d5422389e713fa48d44fa8945000e335c0a389a10ece16529acc46900124d2c272934f09ce4d44978868b25de0c242fc92b50dfe492c438886b0c32335455b8de10e46192c22385f7000e064c0a383210ed616544ff53578126297c234841707860c04004934b09ca1a2c1c99037079e4d3c97784e70bf207a40f285f7245e4d544fe92e910462a649505355a56a4d4e184924b8dfe21c44358cd5156e37842d1924b0e454d464d989c3094227e29a7c009269611a437984e502aa156c2a991c90a5e0304095812701c648529a6cb1115c21bfc974534b8242053408253499f8e08ca9a3c973133a3fbc4ad5345a47a27da9a1c26d0d914d06002933722154c16231930509bd4b6e4f289fb13f24b6c4f6533b8e360bac1768687875200fa049c68707561a1c30d8092a65b4b1c42f800b118a4cae52b92c198363202049c6870b76024c99592c126764cf49968f6aa67f1bdc537921109b54cae37b805903c249b4424903309c6014415e80fb07464caa99ec005087a40ce37b846b20654cee37b8a6f2422136c2348f6b90ce096e7b588a68127024c12d86ef0e2a0d5c38d425b8d0e0eac12d531ba65e27ec98e86c8988f082c623425b8d0e4c6c12d860f0c3a49aa950cbc313dd49ae9779189a4b2258c4c389311b02262212dc25b26364bbc0498687061217e493585312312187c99792a1131d4626343809304b64c6c93592c106820164424926d0b760f2c1d491670aca462411682350d2e32942715339a52e218453b9015a02a261a997c0cb2572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26729f7c207051608b2009c69d0d1e4f2c00993e4a7db0a0c49853eb9dbe094a9f4c6f309be138c2ad8848a7cf360448753e58d3a1a3c8eb53e39a9e27044d893e18946249a6a7d3731a9d40f64cd903d127d4f7e169897a9bc7047c6f153558796163a9a0c0ad123d4c964dc84f913494c862ad9340a62713e44be45a986ea0de4154886c82d716a4235804f02d54af695e893c82d705ac37785a908c60c049ce846b075e00ec08284e10a620e4c9898553249d4c4e2d4846313fd16a60b5939d0dde16a402b88490f5529f653e86c88b5305ac9ce8393277214c42d485532792493e90f92f71316261438489888bb70adc46145a982d64e749dc85310dde0e4c2ed93c9075e0c0401d84e30b52041437787150e6630d22edc16b273a1bbc94185da95f725bc4ba870912e5176e2ed816b273a4ee4298924e8bb705ac9ce93b90dde024c2ad884909c64f3c72486bd075e2bec01d803d0c323cec3318c09040a07ac2ed869ea61b13e44eb52d384ce09fc4895001800a402c5d89001187549e64b684a512d149be07180e7055205e20b5c3930bf24bbc95a816b0d2a118c2358a5f075e0f2c180803b24de186492b89ff24f214c42a992d2a4f313842c78143020949be23584630d2a1a3c34c862324de27fc2a985550aa249b4553526fa79a1382927c3930b513f260c5825504ba0a5c9864a9380ee005a2d4d21f26424bda1b5c75327b2136a0b5d2ef01260e4c2fc8a9326aa05ac941816b249e4ad497783930bf21a5c9928619090e4bac7e4836b0a62263c342926f0e410dae30c92eb074e0f2c95a92ef072617e498993c10b1e0f743b5817106de0dac01f93dd24f21a144c585a9107618929eec17b04593f267e493db80de005a992d24f26494f164b78efd12e54e8677e899ca647284c903416ba49e0ebc1e58301007618640b584db09c61eac6e79073186a27fc2a8939b0d862f8c0c5876b1e220a5c129416ba49e186497583af00764ad497783930bf24c8c0b5853125a7487c97b86850e4221fc66a92190b464e820b5c6970c324bac29483c306020f2c95a92ef072617e49e0858f088e1374969876b02d60dbc1b5939b20e601c40b98be3045e262c9e289e7138626cc22e8f08a78b49e49b989ab135e3bf44d653bb8b46488a549d2ef01260e4c2fc924f26d62a4c94184e7131a26145a68988a5074a0c8f593c7090d2a4e9b583cb0786188c1c985f90d261a5c3458a93264a4c5475d93bb0bee4f6498992f1278a097412a806f01aa36929ddc623072617e49dd85550aa22a9c978819127894eee1e593132782163c424876b02e20dbc02c8173014201bc12b819295274dac1e5862327764c5475d809715264f64989855100a219aa9ecc43f10914eee9b583930bf24ebc27392ef16ae4bc47cf93bb118d4f5e94389faa7ab032c5504a938d261a2c54953bb84be4eea927d2ef072617e492793d526ab139c98a9354a7ab1bcc94191eb090e1574652524f8de6493a9e9c97b061a258a9e8c7e11e454f3e26d93c709c54f360278104a797005c12b53c98dde47ac72493c7829e32929dcc6ef27714f164c593bb1bee408470453bba7761b229e1c9db124e12b44d84a099412284c4a44fc98d161a5c0db4de181d6231c7e480e68ef327a44fe87791bc14f061e5858ca77f4ebc57f53bd975226129ddc85b162226146e2898ca773136c9418300a76f065c0f5531389ba163c0a19312a76b218453b8bc3130d4ece15d88712763306480a53afa0422c929d6c65918854e762878a5ea6b3156c2ae9358a737001408253158a0a297a941c4db260a015c424524f94be0c0498a84da857732a44c2409385760e7c04946858c9e19644f545dd854208ba049c6850dee0aec2349289070a0e042ee8093082e0e4c31086150bf211a49cd92830dee139c18493a9273a493a9d5c551088d493e96392ad251e4ad4927539da7521e1c175833f0e2e39f439a9254a5071bdc1848899007e03ec09684e50e8614c4941539b88d21bdc9ce86b727350aee2ee82bb0b5e16ec74e53a9841a4e9635d869e8577024c20b85dd0d0a139c1c985f9075e118c282850f2236188430a82bb251e4ad4184934d10fa48bc94f924b13f90aee37b832f063a1adc10182bb17c21cd6104818685771bdc15d8be08bbb1cd41cf85dca30715440034e7d83c20772587c62b13391d0e10682ca8bbb1cd41ce809326e21a1437b873508d24a2404983cf07960e141bf838109ce0c241c985f9256a39f482f8743251e2d5c2ee80cb24964d344f789f513fa21f458745dd8bf21d0c23486f709ca0b0430c9183274a0c6400384470bba1a7a9d2d32f251e2d5c18492a3256a4e9472e85a71052218443987eb115a4e9e25089b2a3074a3c95a830906520c5c360800725e2460c32593a513ca27ec4a189f3206a267a9d2d28f15061c8c43f8cd50b4e4b423a1c4690dee1394160832f000e111c3a1869ea73f4ad49cf93a3935626ec9d0c4a113c94e7e2d18829162221cc4218679195227d273ece7d273b0cbc2ad8006a7371394160869e8b53335458385a90d924e2e4b7826712ad408e1069022a53b12ac4da4e7da51e39f2927d34d249621f492747358e6a0eac0498735253a139c282850f26654d26028833ea6670e4c2fc928f26a94a260aa9288a53b1cd41d580930e6a1414342831d0a22) (ReplayFast.packedGroup 6 0xe6c2fc839328ea1bdc1c28093007e186454190731ad10706a3080fb28ea0e747658007012607041cd803e83831bdc0e093f30e6a0b126b4c6f708d2061c81191828b533acc2d141c183fa16a42a8800727e607046b483748b531da42d454758dee0e1423480930bf216ec1d286130746408c01f907327ae460e997853128ea25744fc89b112ea27cc3158bf70c9e3fbc854899f09f20b7c9f9918313b551d6997929710b22adca3a547985be4fcaa3bc72517ee5162a3ac53117ee51ce4d79471894226fa97bc0a10a620e4c2fc9471073a487c96d92b525d64a3ca39887f20ba4bdaa39ccd50b4645aaa38c39f014151be4ba830d133d51b64cc8b4b12dd51861cd913aa8bf517c0ee4a1994324c461368271126521e635b874c86d727644df849f135d0286988816b267e0dac0b586f71c9a40cc05087150eaa1d8445140a182d6028498882cf06d6227c0498878a4ef16bc34f4dc5a51e518434292770e424a143558dc513c149de43f887d19aa2b8497392e89ebb4a3c93b4dbb92c245244ac48799c9a40cc1c985f910ae014c43786e310f2002c67e92e70c5628c46dd40a186d64c440b586f7113e024c38d933f0dee0e4c726903309c603ec43c8f9b0ab617e442b886f10d21b8c005862b19fa214c6dd8b4d105213e443988a7147a226c01780a1090d33f6005862b0dc601442fc860f0c3a231433488510c9a369c7fc8f5c90f34a3c72690330a6233f4819885f0bf216bc3078879118a4b1c8a4546b8d564522a0cc57d10a14d96975886710ae2314005885f10de4d943299418a8c327a46e289fca413117465e505d8d0a1c826bdd2b524121b2482e8d7a86d70dac988816b113e024c2fc933f0a623934819886710ae23149b280cb28c2217c32c94698dce2a829b2c0170032097c133825310f50dae308931102d61bdc049936523d6040c1b592829b1b2fdc3278d8ca8cf110422285f6a5070e4c99f853125050dae35e836b28c3154c0289358a6cb1844988816b0dee0e4c18090330f56136c298932125054c66348945ca623518444f93650c4218540b586f701260e4c98886f90e2a1b4498c54658f3a24ba1a2c90b13d2251c4b0834512f148e691c89f0a63311ac34e868f10ae006402888530fbe014c027916310a209541a28f22a6234d9430a931928c24c42a31c68518c14c669b280931f36118c98c54618c364d9291cc9eb28ae48e2945c9f72516251aa2fc1ad03d551760288053009e2a9aa2dc9f50c9e27f2a2cd10112e5515e4cd830d12e15076a0e89aea8ab1b8c4cd89eb28a70b4c6e0536588c64d92958c96f13320c34958525f84120b749285073841241ca44fc89f02d6024c92f528390ce214c005870910bd497e10486f7074e41ca44fc16b04121bdc049889f082e41ca44fc16b0126497c819928328a61854a2a889ea8534ad4a0f85a310522c44439884317a625144f789f528522682a0fd2b513c2279c4f1893d1332488c371864d03de4d34a0f5455a0661bdc5318f9b287d37166e28a3117a5514e0b5809324be40cc7b5508f937a24dc4c9908f12d12a0e54189faa8a304042aa84dca89f26b4a26c4a11379512e4388c1914ad510e94789fd13e227dc4a389a3249a1934a1ac1ef1a6950663708aa0a08b082416e8ef720894a0e0b5809304121bdc1d49072a4bf082437b840b20e73f1c162416b82d65094a1a86ef273a1c5438d876320e6342494183aea0e750d43779425273a1c6c68a840b20e6118c9e78e48a0e750d43779425273a05ac38d82fb1a2a102ca0c87150ec61d843688e9d01260e4c2fc86210c2a41cc92f93cf1185497e30a8621131e4b1c22d92f324be38449fb525fa886260a839caef20e61374298922f25e648dc795868524be2fdc43f8c190b9a22ac24f89bca8932624a23c985126225eca22c64f23c5510e91d853b137624dc66b8992a8831a5ca0c543f80a2014c0279000a87b27bc4f389f5128a26849548976a8773bf44c252739d8e34844c7927327ed50e60c88254a86f4f6c8095435a84a3a7497a816a9847308c72554338b9a26f2a15c463279e47ac424805719493a760b58e9d0c2a50aa74ec6f302d61d5468b87150e2e297c44c81d70b5e3a72a15c09302d63e6ca1286212856334401782a1052a41fca18c9dd285f270ca16c4a7125141fe83f894aa85705aca12942a9efb252c7be897aa857263431083930bf226144988987131241d44bd85a31622210ca14c64d1a45509e10181dca84b186c0b55423930650864be849f12fd507e4218678a61b4c344d65325a64a270aa0ec9f509f22762986d30d13dd506e119822d054e028aa0cc69d09c61eac6044f9b8d6e1bcc3ad8f9aa82f263c4a58f8512f5505636482832815504e25089929be30a4c6f89052a8234f7c4a5540f816a34326e4c8711c163722a06c931130e26245268962a81724dca04c4a112694a0e2319282a80f218453b89870bf22f0a06ac25501aa0972a02c113069d500e5e68d0d04a549864fb89fb13e2251c9308978a7634ec443f5401932612844c853e588d64f929ffc62b1b822ecc3278677023247fa9fec62b131905ae0b583ab26d54c4e4c6931313054fee91689fa9ccb39944da53f58aaa4fd426e53f9a5261c829fbcbf713114e1e4c6938713054fd60a18592a7e707e40ee53f192c209e44d14e5f9cbe)) (q (ReplayFast.packedGroup 6 0x1a147969220868f0afc1a386f726d50d1e15f936b0126028420b82bf099a0ebc23481c120be0d1c1e5903709ce0e4c2fc88f91af742dc9f148f9a4ae41cc47c93512496481c9918d7aa4971b8c5ab4d7ba8020b4c6bd4347857e4dac97580a1082e0afc26683af08d2070482f850b007e0c0427283cb0786139c04983930bf2040494792db0c464ad4294934d25aa1de4456924b088e216c3428871000e1b249cf8cd503ee517c1a385a32276266291cc99f05a62572266c4cd073e509290fc97d230725fc2518914a2ef263c4c3897b178e258a266c61b0999133e37b869d099e0b32266c4cd0142142415f89fea1bb211444fcc191acd133626682bf0142105c04985f9073e187c44f84e721ba27fc89d86f71f3a0b1286ed25726a24e4ca0082ff10b62b84644937c899b186c2664f9f935224ec976896c9d3b39949454dc99f8e0824a0d44cd8dee16ec15f81c10142105c0498dc91132145428482eb18a61dbc76583c3079614a4266839f11623a726e4c6f70142105c04991770dee0704050809307860f2c2948dc9099b111c26684d3104d3726050839f251e227c30f8039057e16ec0e0841709ce17e445893511b923b2c74ec04f2605372697593931b92373e38186ff26fa0b4c587438183d6001a15ac37906ea05cc15a42bf8382028404984630a223e7c6e786f30d6e1d4c15f8e9d00120e042728c3302090afe7cf81c10142105c8c18dcf0de6024c43c875d0a1e446c231839320e60e7431090dd02060afc2cf9254857f1cd415f8051284d437616690dd041a08447c8924510a6002c46287df2831460e30d8f9f8142141423181c10126373c379839d02d6209c0818f9ea11f4d3c8854dcf8142143c23181c101260eac1ce816b0dee209c081943e950744ec162482789ca0b341089210901b209c29744c5a58e48da1a2d13b059107060e080a10992131420b8093068a1adc7cd8a831132143c3aa871705d63a740048385101a1e8490a4cfd926a26ac8f1899095070d1404981c11f36028426584c9082e139c1c985f9150614bc01c8127025a460c31086151b9e508ca0f92b50b4620a443982c70412083465492449507070430a8345150602840e080930996132467e839d1d3933f61668209041a08441ce862121ba21ec3ef8851001621bc429857d11892a0e050855b0126070435b84c9098a49dc1d2816b113e084486e8cfd10dd0d160e080a1099613240498393243e226428a85090a1e2a0c0049183079e188430a834516e63646a24898e96e71d8c5b943458df214c42fc82eb059a222410687870e2e02946c886d101ce48e41a292b125564824847524386f21b441b94a838142132c26480931505487e8c181c1014214c427383930bf218543bc928f22864d3443e51838c360702541c16b059a084445141c1814207042848a8313fd3dae17582c89ab3081c9bd41c1950627fc54185310142139c1c985f90aa64a3c0e0921f16ae1de425089bf0e1226ea0e0c39f03812a0e1ce81c18142132c26484c5012605ac44f8f2f03824e74287927704223daa0e0c41709963cbc26484c50a6217e40e083af24ee18441089365009e4c820e0c4cb09921414166821100a24d6445140a1814200242348381070a07046ac8a8309b64cfc379839f25e93566377871b0e2a138c3d59255057e2272541c0a10382024c5418d591f360e74a114dcf8d6e1d741bc8dc59f4e1d2a6acca83014207048c1805900aa15941c0846900120e4c1cf83cb0c42185491792ef0a6217e46ac92731a0648843428c1d2285356691792ef0a6217e427193cf1b9e35644c7914300da37126e7c7671b9e046c2cb51839b0617e41c9839f25c53cf6222866a9b0715442aa800695072a0c050838108d21bdc27180fb0382024c8c18f3d24860e743108d82a49f082434f4d83873e4ad400483930bf20f3c1cd8615007e507ca1485a3059e0b145888c9704121cd442191f9014a07740718d8303da37d41b55243950602841c084690dee1eac0e092df08d214c437b83810f56001c222839d070a4ea4921518381420e0423486f709c603ec3d581c10126460c2ad80071f6a18847a7cf4f030e0e6c7655183950602841c084690dee1eac0e0809323064b7c92752a192da13e44b3524f8a62001c22286212486083435d829504aa18540ca5243870a0dfc1c985f916f63484921861b2559490e94783930bf2450c43f887d19aa306457092a10c364ad49dd88aca3070e740505133935e26fc25189249507028423483810dee1eac2a88007012607047cd84e301f62a0c31084691f360e141c985f9073e44ca8a1d22f20b944ce94786f70a624ea46908d590d721a7c1048dc528ee4b244fe4dc5a56a21fc43e8cd515c2168c4f389e312ae514c4cc4d59a55a488492192b1287a3bf4a2c4a838a620e4c2fc87671e9e2a0c30b82ab03f635646e24a8395063ed61048fb495073d3c29881870c2a3d3c1c985f91b8a0e6c1678a829e9f16ec1d18ecba2762a0e9f9803e838302840e08a8300120e042348f4f26a92e2634586971711364e35e91429ad3364c4b341c18382154c54180a0838302840e08d690a620e4c1ce924e9ad30e949b541c181420e6c05086f7070211a427180fb038244cc38d41c1814207042a98a83873a27fa0e0c0a107021bdc23484e301f61eac97b839d0382) (ReplayFast.packedGroup 6 0x4a8d9c2df058936be294928f0c4e4bac93092c50d0a46cc322840f083636bc26d8531098a417443f8c19160e4a5c906ca5713d936be931845b0d3a36bc4f689f3128636044ba4dafa52e36bc42d51b3807a0b7c0ea8c0f058a0d1434e81011476065c97b81eb2215373e23184828f1f379c31244cd84b616dc2d6861f09991b0e4fe86c312c11336947862725d617e43c78685099a191420d841526424e647058aa10a624a949478e0b0d922a8442d8ae1247649047908dcf241a15b44aa44cd8f1e4b140ea81db058a0834266478fa5d627ec9f8878f0d911336294928f25d6498426692c50d0a2974164810125ed423e10482ca9f6f08348d94f4f95c228f252ed46f13f523e688d8b92899b4a3c975929511f229742664a6fa4424bfa42fc4cb0599215e16083eb09c90e06175889884b7187c42b83810b36217c081869b04b63edc9138a6f0aa215549308f4f05993ede44c850905d6314c3b7888524c1215e30f838113f6096c04985c516ae25844f889f725d617e44a3827d1fe50e062fc83810d36215c888810325da0b3242bc61f070216c42cd869b04b64bac04985f910ae489c44c82eb18a61dbc7db82db1036040c1ad82cc9f6f1a147db8309062e0db494b4fb78d36423c98148578d361a1497585090e2a298c38d876505da0bac17f803f10b2115c55b841d10ae14c426b8fb70e51215e34c8a6f15ae0af498143818c3e215c12d80930b8a2d5c29492d7244e22640eb8c53181e1dbc1c08866a5af2d5c284871b05d6060a42bc61f04b6024c2fc85c516ae1a1429492eb0306075c38d8c53181e14243b7838100a6013c028885110d2215c373827d154214ec8d443818306075c607846914760e0418d8319000d4b2629891489f6f0c241664f4f865230ea666cbc314f22d1a607c2111f6d2d5e531818111310e060c181d703a20b141a3820d02020e0212dc25b13f64a1c7548e828f1f27c47c589f68d8727c44fb864d249a242c2fc86c315c2379c5d98dc128a6376c08c83f90f1e1eec52b8a771832218442286c90cf209f40f846c38bf2216c364827d0c3e251a12dd28f25d617e497a825b0d8614c4964928f0a62417443f8b070b62082434285f91542097c40d82310c3e166c9ed825f0d1a404c98892b3011e3bca361c2090d0a1b0c6664b5596aa1c8a361c5b10b361a6410486c304be206c9398053009e014444d861f260d1b0e34285f90c3e1b2442c8ab70e460c24991425ba5ea1a1494792eb0bf2096c298905d10fe21f460c8ae10d8617344f646c38d8611a4231846b24da013c99b46c3812617140c082090d3e4a3c0498b570906303c08182cb0456020436180b327c5303e1048093181e0b2c27193711f8d303e04980fb09ae00fc20e83c708ae0e4445384ab10d12d5e10484e70996446c96f82cb181e4b5a12dd2f5012617140c08209251e17e412d89f313f218ac7a7868f08d62d5a7a7c9f924e6219c9aa927310ce08242738f4f09a61bfc1c88871076230640b5425b83024b8c234846308d6096a971d27325c54dfe88d848aa4e7082493952e3a5c6137c26d80fb007e4dc61f48409003600541e952e3a2364b8a97ac61f25e933364f989f922222cd4537830909ce33329b2d3330c494d66234935589be136c07d83e9007d4d3662a89f4a667139c1ee84daa5eb1a142fc92c525ea1a6c991cb35260744442cd869b0d1a070400588c50032214412e8a4d1de54bd62fc92c501264bd408083470b894b16342928f25d64b1497652f5a5ea17e4049930303054c862319315a236120a981c685251e14a4975803d03a2075c97b89f927264bb41a282c502061a74106886714760e060cb8380a5ef4b14162869d042208340cb929703d6218453b8a3b17862ec251dca3b00a54bd604985c4a5db0c2499552e3a5be27fa962c30914ba1c8c18b92c4868f0d1c0c151c1853e4702885c00522153e461068f90a5bf141c9bf52c9a29227b2956c20908c649ce0818f4f14dd49c61088b3483eb1e4c3db81f4a4ab118c049924b8a0a120a910c3eb00a5481e1f58006a24b0b3c661508f82060b1a83cc03d20f1297670582ff10b22c1c55b8a5c9e9f1394206938899cf391c1624b57a2221a7c234886694bb49c43918e6d190223ec58189ee91f327bc4a289f9134225dc1419124899b27b44cf895d12ea3fbc64043c383ae0c1a1a3c1d7059107062cd801682d719944f64093857e185404940a1a44a27a2049c0a119ce024c15f81c107861bcc35e875327b2198486c80a109ce0d1c47c816b073a17e41c992ef099923e620b88b10ef2297c98a846309ca0404847477988d2001c08084e48787028467383c2899b4da45ab43c3878602841a3850509ce4cca1e1c3470142139c1c985f926a2492c3bc92b5115a21c466a92190b460ebe25089aa868f184415fc1c101260d1c37783c314ba0d1c1e18b73099a18846c881c1057e028420b84cd075e11a41e183470a122dcc18086ef09ca145444c83cf206e0bac08093a90e2e05e48fc86d101d248521e1c2bf01424dc41a3c0a1082e0afc26683af08d20704049834707861bcc7cd905e87870f0c05084cd09ce17e49d9898c87870afc0508417099a0d1c31083af08d20f2c18083c30382139c04983930bf21bdc82f84e50a1604049178529088e001c47c8fb51e9d23e69478779269a))) (q (q (ReplayFast.packedGroup 6 0xebe42d886115c2327c1d7846d27fd23ee2e7801325b626ec47d84a9124123ee6d783ae8b9f15a40f9801325b617e425985cf11f627ac4f786330dc250644de84a10d0a323c43e888115c2327c37f8da302324802a0cc531137a513c254850528fa248a2e7c01325b6173c4fa865328323014a3ac6e7191d50662e789f503e6004c96d92eb0bf214c4a0c8505223a1b24a3a895f04fe24a4a3ec17328f7163c1e5924aa8eb36bc49484a9280d3876234846b1c39173e97585f90dc251d434285cea8eb1b842fc8685280e12542478c790b9507ce00992db03e648aca30d46128d3275c25289bca8c351a4a3089dca8d33bf44ec9461894a501aa13c9d5095626aa88ec86114ee06ca656c4ab13b107ce3b5801325b6188c97585f9284e5184298946f195a17e40f989e313ce26644ab86530dc209e455041f388da15a40cd85f9096607cc4fa89a112be194c13c946883e73bf437088ff133a256c13c86c91542216c4328b070cbe2b8488e877f03e62c0aa37c50508c636bc75d8483013e0f2c78854618a0a4f04925545f84f2310a656c9eb13c227bc4ac899b0dc232b2a24c2791221509e00992db284e513aa1bc123024a08baa13c01325b64b44a0cc01325b65064a0f54258a0e115c2c6541f935e3bf44d954198942501e4df8efd13854fce231850f09054ef6258892aa77712a449553b589ce32a29d9d0fb057d39460aa8e50a7131b9c1319388a73f0e4c7844bf589b62fd4270539982e6451a9cbc45d12cd3c160038f04a72744ec18c8378a713371c239cb1108e54dfe14e817b03894dee60a82110d3d4dc60498482a6ab09e49d645d38dce174a0f9c6e105a62e741878503008e044c0f9533989f618e4456533785ca05ec104822ca6570aa40b9837ca3fb08248fe803ea647345438c416b876205aa988c1370aed4c1e37088711faa2c0a981c65f0766172a97fc32b0652442a87ac00521e94bde21185caa5eb345438d52ed8a0e1632971c4070b454b5e283841ca0cf21943bf885b15c20b548338702a23b2b845888639223a100c4564c0385ae300a925c463249530ae2fc839318560afa7ead0591fa94b3e1ca86390b45498621583e2a30b10b424d83b4a2b7106415f50e58286046c0ba4dc7905e2f0a681cb11277922165d489e08e5f379c5708ca9266628da009c0131a06004c37b898b0c3e283400986ef0dee1cbc4428ea924c5221600986f726d116e601e9184899b456c96793ee84b70a0c142890e802713344c784cd002616e412d8aeb01f6221430f92609587025c7e245b9899a2b0c4c784cd13f6004c506825b15d618ec2dc863d208a201c4da8099095e24aa561c4cd134627dc4fd89f125d617e44b087439f16445a266c4cd13161d0c2668013141a439410392d71b8e0a2c0bf823127de0bec68a8aeb0a26171434686990b364f3c9ed83e7036e2b0c8658908a5af081c14482f3045a16e40c088990e354b262fc92c89b8f1d0c8728207002628346e38aeb0c7616e431e90451f2a3e0e14693e29b8f133497590e50026371c68a85130e2a1dbc75489870bf23e0c964d41528014b163c7885aa1cb187c26685f921c94a9e33c893103de25ea872d2eb1312252c498827d276a3a923a1c4cd0e86262a6e3c71b18a614243b74743899a187c87244cd8026096c57580fb05da423c26645e780ae15541c644cd8c3e004c12d8aeb05da145407d863b0bf213343a185e69b831cb444045e7a6560c241a28a5c899b1a1497584cd041a22141638e0b0612179a266ce09252e216455b86e70d0a2a8426685310612371c56b40138026263c6e0801313154a960598016a52b12844d7526393fe28845925221840e1714118868d0b3650da6e0c61f0026370450692eb0bf224c4a0386c9050e24544bf8a2126cd458e04c8234a1cb1a14a064a2188c62882775d043085a211460c86649b83004c30f872e8fb3253c13389668e5f4a4497585f9131a1cbc11b89890c561a1446f89871262252c13e8a2b1e422a8442d8eeb15c205046e08bb307fe1f62603d163180e2312822c463013e4dfa6ddc27d050e24426d7c4630a0a40826bec93104e2258a506c5b7057d1cbe97593388d8744ec7db42498492439437089ef12ee268432990ea84931c9439094590ca6515a009c25b0b7216dc2d6862725d617e400986c30c3e092401d840f083610543978943141a0a2440d4a0d93f627cc4cf81ef1b1a14c4952922c8e5f40cc1048a0d208a1cba506c4631d52122c04e8b248e5f4a3c975937b059e510c4ff92a50a62417443f887d160e2b84a0a87011341092610486451f8e201c7ef8039051a303c16280a30492118c5ea46c38026096c2dc85b70b5a17e430f86c3141a297499546c384121cbc322803b081e106c81986c320891cbe16e8209007a00e48d98c0f06121cbc18d831908c64cb451d8006941b0824947862725d636bc322841b082a1b0c93192610d0a4a9c2989477154221f46be8a0c9b5f082494792eb007a4614172825f058a0c2493086c915721332361c463272d13363428a4480274a3c12d85b70b5a4bac2fc84cd0c3e36bc106831723661914207841b0d8627b44fd92c900251b0e12d85b7099a17e42d6861f1b5e083418b91b30c8a106c2079321251e4bac00985310d861a14550940b04fa36ea009d033062e137426d810108d2) (ReplayFast.packedGroup 6 0x7cc50189e113c617e42e789210e86255c13f8ff28e871d0c179915a8e8726641428ff28b9f17e458c89990b9e1d0c4ab45cf9b5e4b42033c0670bf227cc3148d5713d9019e550806725d617e4259911d0c4e173c4f58959124609fc364885b10b22c446f38ab70d0a168c79086e7202e2fdc61e83fd162a0f8c3fd888a8b9f004c31181f300ce2a842e786ef217612c4231848722ee373a916ce89090d42ee2fc92eb002607cc0338aa10c4644742e790bb0c4e1bbc9418bab0d92445c13f89170eca48b49f152838dde52049418765245b3aec92588d9285542ee377935521763aec92591779d1247aa88ecaa100ce07cc97585f9012645dc88e89eb12b2248c13f9484a23b4bac88e8d40896312c49728918a23b1a14925935525064dfc9168457083a0f7488e82e325e6405c6f38dc6a23b4a0c9c2911d250548b689a922d12294e16364911704fe245a941d283135d4d564a784af122145de0098aa100ce07cc31185cf8a1e14242e7917726aa25f28bbd0bb22ee02e49aac4af25cb12ac48f5283895e24928bbd177245b09fc9d644b1896212bc4d45177a6aa245a85dc95509622442656c94b04fe2452550c1f30026188c97585f915422c6465689ed27f64b92672c8990e1a07f41ba4cad8026188c0f98aa1163251a4009862303e62a846568b1919ca27fc6e78c2b10462a640d94ce58026188c0f98aa1163233926a4c0b912f932b6009862303e62a8458c86ef195a26bc231850f2252121c941848296330aa401085090eca05cc5b785910aa2155481391ef1a192a866a48aa113e618a44f686850026188c01092eb16324fec2e94d49954227cc31489ed0d0a004c311802103e61bbc97585091632174c640898b0a620c2452e820d058a44d422b94250e1e024c20e946107a52c662fc8b1895431a1403392eb0bf2352455093850bf24bac009862300ce45dc01090bb0c4e076c68c803f0832070a85dcd490ede019c34281f30dde42ec38a4d498bf24bac03391770d0a12cc2b48d491336256413c86e70c5251026a4c06722ee3524049924b24594e16342806725d617e49c294871543266c4ac82790dce48fc550548780ce07cc9c2876f0d0a1bbc38c90bb8a1e42eca2f946ea90b18a462050bba176253aa37c9910956265a9c2c5f925d6019c8bb8685096615a49c286271a92266c4ac82790dce510675e86c91e422a8442d83fd084a379c22786251a6e1ffa6a4c627002607cc284806722ee1bbc6a484631d7644a49259283873a4a0ca15538583e614249bfc6ef0e3548b63148d48a2ef27ac4ce935512b52c6643f888119aa306464f8b18a187075c0e981c49a93004c311802100ce4bac6a48ef7a16a445ca004d498ca617e442d88611622327c53b8b198cee11242fc865318562c620e1c6530b4a208c5888a991086172c6a4867682d7266c13c895880cf07cc37780130c4617e40338ef702d60bcc8bb938482d7019c4f981f30dde004c31185f926fe05ac3b790c30e2905ae00986230bf2019c4f981c303e64dfc91680130c4605ac9f741c38c5227b452e8bf3190105ae00981f30dde1c6c68c89f30c52188c2fc81c302d54dfe4f686530a26226468a817b27de25d452e8c81113e21fa77bc06703e61bbc00986230bf2008477b82f326fe4e168ad871b21871b9c31392eb0b4a208c55b93fb20b93bde009862300ce07cc2fc8ef7218648b6174898aa18727cc31486e7004227b437792eb0e321c6c3b78d191b5e26c44e0845d02d64fbc52e90c282d705ec2d2803f1046115c20c8a9902d60f4a77bc1f313da143c28489b1245a48244e0406783e6004c311806705e6456c6a082bf85e6456c14e86ef00424dfc38d8d19057e3bdc11682350416510404e82db20c20c041c383d2857f05ec15f803ea6ff0a741798513113205ec0fe937f24ba06640f283750e1a07728bbc29d05e6143c44c851502f64e128adc76517d5019e0f980670ede1bbc67287150e32345415fc41924c5019e0f980130c464bac2fc80671b5e51bc92582bf074e1c3c321817b18564fbc41488612565019e0f980130c464f8c2fc82a3004252148bb8d1522b6345422b82e9290a008428486ef07a6518420e86270e1e521ca128de908d251049e78066a8c30f9c1f483bea2ef1424377871b0c4e45dc0bd9165290d45de34293ef045a5184104944122ee0f7443e8de725e6405aa43c17b0b4a00fc411845715320f4ca398e45289d5216151809902de2caaa41c45907a552064f5899d124a0a149d6547d86122f92a30c9eb133a25cc13693aca6374fc462041f383e64c6c7415419a1f6446a98dc1f313fa27dc00989e913e24b6c97585f909665064a30947d26364a3c3198f690e02211c892898ea8fb004c96d81f328fa51fe49584a9138951f600992db03e651ee6d79286a8c317e4364876b27e251bc943541983e627dc00989e913fa27c49ffc85b16222b3a0f9c01325b607cc50181f30026518496d53b388c6408404e8a212766446a900c9d9094a26fa47dd3372235173e4eb84b112450ebe77e89d883e7004c96d85f9096615a42e788f713c627844f386530dc226ec0f993ff191d07ce2e7801325d64b6c0f989bb13ce1b844f188f70ad217e425988fb12ae4804490827f075e1b229ffc87d11022b8464f84a127fd48060b98531137612844d5850528f5)) (q (ReplayFast.packedGroup 6 0x30cc80c8a250872451ca1dc2a50dad451e5ac9146a1e743cc37f53b9a772263aa0ed41d1319241648289dca83b17e44be8985212e260aa06c49f13b14a76002929ca7af1d7482953b9a8762622665c9e313aa488c4dd8ccb1921378604e82a71bc14e1e4c782bb10d62adc32c9386a6df21c46d1535b9cda2582982c4630a1e341a97cc63b0a261c5215fcc33057d4b96131895c9bb3136c6ec84e4a59302b4137823e81a7034c4c552a7864a0c9c8854c99a4ae136672a89c081a713640694be7930e26243268105a54e2622069c0130de6034c8c38105141a2f9c61992e513fd2f9e0698be70026461c5088104986305fc9b64be78026034c8c381050c3e45a444c863d0a2a144c9b786f30d7e4b2464c8ca317ce080c388923503ba4d6c61852e58a1e4b928c3c6f30eae14247c98c33230e1a3c2358beb0e9a227497c9018a30f14243ab8d06820b461c08252f9887e13728c3c46325f104160828c3300261bcc8c3930513fd4eb608d8178820b034c08291872772498a9b2c9bd0c9a26fa504c64d1acd041606980130de617e48c38d0715ae1d6450486bf259230d444e81051a321c6a914c0572451326635f83332301282650480cb0d92216c5888c98a5c70ecc62a4c99930a32644c452c98d7e0cd48c0523580ae00241f5810509c9461e069850f25f13e4e28487571f26341a83bc40325c5034e069898c98570a3405d40d39856034c91a8ea90026032c37985f922d2261c4c489311d5a19344bd92c903de42aa79fc443087e0e440294ead8ebe414a6a0c75f1e7d034e06989fe96e301dc5b884e5081a137a069d187275a19a40f38055203248d46158a0d00261bcc2fc92e50a1a11649b283ed070e263423180cb20ee21c45838ead0d92350412f848907a6034c12953ada30e30ac00986f300ae10fc4ff9365941a118c2728ca509114aee8618372a46b187c615518780261bcc6ab8c2b0c3e45a6a0693d7130d41de2738d7a9d5b032c93192969af72ecc4c44d578d7e461c3a94c2b931a004c3798ead1856355c31185f91af648d4a44944f27c6509401092bb20ee032c364825f28e63b7c813817302de3bdca43803f03c6430c0bd9168a5d74d9437f52bb8d7e1d340f491d0a46b1bcc6ab8439088618fc04990b29af7004c3798ead1856355c31180cb0bf21d3c3a486911af6261ca0e86c928e64f8c12f942500425214a40816f02e6242401f8ef702f6430c1164d7b80261bcc75687490d7e1d3c6158d5700ae016422a8d7b066d355e2828acd278216440a18d56985730ac4c6511d8d7e1d340f4911c9857004c37985f9275a1a3c615905f246930ae00993ad0d7e1bcca468c2b0cd2510402a84e7260930ae00993ad0d7e523475686f30e9e4aec4c2948f10b62c44a208c2b09ce4baaa47c0cb0bf21b24959825f2766282295dc325257552363798057260a139ca20c5f925de18fc95a86ff012621c45839440a75b004c75686f30e9a1d2431190190872110c31f809327593ab67569368a9172b3c4c25489a83a261aa43c0cb1e464d0c5cf5403a80602d410381b6a83b2614a0e885aa90b5204074902706663432a40c14702a203a2a0ecb11159e26229cdd0750dfd48d695a92ef0de61a3c35f944110b62b844c386ff283a488c326872e9eaf00147ab8852a1770a7491a4ead8c7e024c925898d0c7e024c231939b0c46004c37990bb0c9619a402a8ead0c7e024c95a92ef019617e4273850d0dfe11644388c1928d2350460585caa1771dc431f8093256a4bbc23180130de617e4a4083270ea61afca20885b15c242ec37f54418196510436454818ee218fc04992b52736004c37985f9260a4bbc23180cb0de6139c288850d0dfe2f9c4388325160e1d4c36486bf2883498c57f93cf84ce49e29dec1fd06e54e6e00993bd08aa4e6c31f80930c4617e496a93cf2882115402b86f324a62fd408d858ea88310ec859d0b327c54f5e3268988a79f032c27382bb10e23064a39944f27c63154605c02118154ef64ff939b8c7e024c00985f927354eb61e980211a814e6e37980571aae4b9495a92ef09ce4e6c43886ff13194e6e66a85a51405355e23185051aae2b329c2c03b08362fd29bfc21d12954d561f3803ea637103427252eb97263f140a68ca4a5cb2e4c6528fc4a127117484952bb864e438a87cc9a5137243e44e1529d800e214a8bfc6bf22fd2f9e9cd800717cd4a0e90383eca36f0ccc3a5511d866a402a85dc4e709054116681885a9fe70aa41bd4ead89be355e652848a96ef00e48224b198d2208ba15fc3270aba1d3a0f9c33100cf001c00288a68027019c00989fb03e61bbc58c89df16ee355c4da850f057e25847f984631d5a120c1c9841928564aec321820d062e46ca7f9c06703e62c644ef8d57136a143c3779227131d0afe0f980670026188c58c89df16ee27ec15f93bc9aaf12ac4fd4b7780ce2c644ef801313d227dc4fd81f325d61dbc314931b13f61d0c94e4b198026019c4f489fb03e61bbc31192eb0bf214245bb8b190eca2ccc495896104fe1b2442d8b110f7e30ac92591b696ef004c03389e913ee27ec0f992eb0c524c6c4d1850913ee27a44fd92eb27ae118c9259021072624ac1428ebc954323645bb47438a1e118c37787190e2a0ba468a8419081e4f3c7e245cf90fe30845344067a5d6004c03389e50c46) (q (ReplayFast.packedGroup 6 0x4362773c207203d225e0658ee686bf0d7c44b4d298de234a2364c0cb0d91289e0658a26a5f30d0ca534f938aa63e4a930c6ef25f12e2618f8b8887ef0fdc9304c0f8dee303a459c6ef1165284e10a8a1296d70a245b54a298d8228a28cfc6ef233d457e35d915e94c71bc4531538587ee0f8a79dc6bd1e75346e38f8d1a805b076c016535d85523e5a8c4c06100c60d3a8a4c53b0ba541ae34e846b08d240b600c801704b13f6e36c868f09b641848354ddf8e1e377c68a4bf5881e190a436c86d17ea1d84a5594b29b2310ec1ec4bf5a9564bcc43680d309c2364435d86d5053248bc4c78989130e260c4bf89310a76180c8a444e18dde14249c28beb0e2a076c5fa8d0909c20bf26c8cd9110da034c683868f0da5364643686ef01a6144c28a8d9115d63f6c5ae4d9190da52ac069921f25e6364481691889b2333fc6c852aba55626d2816c89916e607540ec8513114a0aac672935d038d134696384d113ad35ce6b989a49efb021c8164dab82fe073c0e581fb033121b6069886d1efa0a846d594c18ece1b72a5ec40f0b7d36ae6d58905920a26ca6d5c97f01a621b47be94bd054225f4a5b922f0d0a36ac4c154bf8c0624ea6d5c45d1b5638445ee54bd81a621b47be82a1296e263aa5dc17f27dd45f60bf91050b860e7c8be54b9882e16faa5bc6b70eba1b527bec86d01a63df4a5ac6bb052a1b627bec86d1efa26344bf80d3242638c492c894b12c624547fa8265015a361256cc08704ca2b627becf7d296752cc4c3526b93be49348494f7d90da3df435b875d15ce49aaa59c98312fe49644c794ad8a7632f2436c98d01a652b463f9423295a21b49178dab130e49644c7896312f60c344c486530e4652c67fa887ca70f0a9c36e486d81a61d6c9c3886ca95b034ca5694af243d2ed60438bb4a95f1aec82d54ada95648bc6d588df24b225ec4c7894b12c6525e1868261292d52aea11875b1203034c480486d8eb61bcc43654a9855e1b72a53d32904d62442a52cf511739528e15388bca94348a43a9549f855e22f2a4ec46b08d2013a7becf7d1319526e35d86d89c631d9c7184f7d9efa034c4c393b929331d6c48053878d760a3c36a506b860241ac1e8532984c2099448b4f7d931a4e1c3798f7d27ae526415082ab20fd3df64c68f7d265252669c386b701a61b627bec9871312261483a93131ef90ebe4ee89d513ae0ebc4ef541fa83e26aaa4bc79b160552565da8b02a70f261c4c69313270d028e038811d0145524e15786d889a327544d489df12aa24ec4b685ff2711034e26886ef01a6118c2879235890e50ac24140d381a6186c91a54918e2a1c64684931583b6190a91ac0d30c424c5426880d30f9e48d43258989291f261449891e312f552364dd899323c624daa45c62912ad522661a88a0a697255c4968d23129948d698a84d10dde034c3aa88790f9e1adc5c08e57203210fc21c934b0dae0ab401183d314be11a491a48a1801211ac45084e4a6971bbc3aa88790e2a34649a554878dde144c44c8d1503b21c5a270c11f024a0e3427084330b254c56069861b26294fd63778c5325f23452987c469261d4c5606984d10dde4c54a4387610a122fac38a81db17ea34243214bf597d614243778e57114a2a1420a93f517e94d761be935d028e2422a43c0d30c4226244c2898f12fe24c44c192330f394c560698621262a261a9c2c6ef0ec214245f587151a2a103c20a93f527094d2e9408bf4a62b034c268934b13124c54599c6ef16e61d8c1508e5705e62ccc8a5889916b2490e0ec90fb248608b29a5c0d309a252149a58988a90b1d8458b534ba45e4d2c2fc897f131e2614498898312f614ec0f786291b19520e3148dad1a454d2e103828f0dde2dcc3b18b3308363e540ec8898a62b263c4c2893112c64aa44bd527d93aa277c49d896d2552265a268c4d1130d490e03980a2917322e472552219a1a001493344d181a6186c4c6898509a2034c310907f01a61344310927f131218cc37993d71262252c4bd82751169472631f8092a28f07940cc4eff93ea194c4fe4ef993c6194c4f44c09883619225f3c9b5118f3cdc4e241c393ce070c4fe44d1a90a034c31084d090db1adc46344d1a28e118c06984d10d6e18fc0498b772496288424184890046143404b886d0b71231e43c874924524062436c6f3246a11641e9902f070e1a7c272934b181230cc3a946cb90e6327c5f345b98036014ca4144d1a28e034c2dc84630bf218fc0498b772496288424184890a1a446c04b8ef90542459c268886d0d221b2c11681d106ea0df40a3817689a3263497792c708c61a4c268943f07220ec4463864d0b9620bc588948a9df3263c4c2927d287921b68a380d308c618fc0498489012e120c2868a210046492c5bb92b525de16e496385f90dae1db48b3943f246a11641e983b1070e1394436934b248607b4463864d1df2172a463d23b098916e68a3846301a60a3c10388c7141a187477f85b926293bfe2d885ad2441231e10380d30d76451c23188c70de61a7c31f809316ee167c6ecc2070d761bcc34f9235071e47246ec8aee918f081c14786bb0c7e024c925915f14422c5c463876d202602ec10386bb00aa0c840ca8efea90b186c0695441840e404a8a3c0d30c36451aa0ed3db1185451e4c6941d0c7e024c9dc80d30d6e1bcc7cd875b0e92) (ReplayFast.packedGroup 6 0xcb45779261166a0702930c56f24c2508a939c2090dee49cc0818deb211e089c040530f8146423a930c6bb051e082437b8e1d27523a349874fd7a84615bc5ab8fd6a3eb07bc6c65089934627f44fb8979128e4934835c64d1eb3180c7ac4fd7a42a1db415394e69d6b0a9c6934e1d8c3a0a948824d2784123f1c7ef822f0302026401f4b5784121bdc9fa82e919021c3428a8b571907303ca0d4c8194c618ec31e91fc8adf508c2b78d27134a26e44c9895119021adc930932513860b4c70e8969095a246c6418871183226f44df8a09293e24da70ec9b911ea3ad2640cd27138a48bc4a88993137a38741868c2319013876693856f211225a2693ce1d1782349a7c8c8f51245387670e950715122762670cbcd000e34347918f9119c13a1e326868513ed3876693856f28465404438887f1c3a265c74389a109f24e52743c99724c2267464889a29c3b540443f8871108a349c2b7950712aa508c50f8e1d13be49844ee8a3d0c56276270ec8f32846287c02d9003146a38744ee8f8517d241647434e1d80b6508c50f900311e61ac439187930ffe0c344b6830913b2387449d860317fa07bc33f84011fad387610686bb0dee0a6412b8e1d016641ac0e093a89c3b0a6410686bb04ae38745b391f5038154361678c9691770b4c45d550b91ea25daa84c4a3122d540669395012a0f127c693550591ea25e2a81cc21168d5406a1186b1143e3952a7fc6bb053235daa7ec2d3173553ee2ae83310e995036371879a9a4f15bca118d2710e221fc4c889af1352253c64889b524c24acc4d94d27935a26bc3268d269c3b1bdc70e4d27984215bc4d6894f1322349c4da921511ea259c907c261168d349e69389ae8adb0b4c1a787e30fce2b8464f800d0ada19f2693c6b71a4e180c90789349c3b4ea414c8e1ca4c31d54629cc532447498489a520fa93e4852844c8f524293c6629d946a8adf53ec911920f1e32503443f8845137e26f44e286530bf626e4a7e856f0c5219da7edc62128461bdc01082af21123f6aa7ec9bd0ba62712a06c9bd138a2e8c4df520fa9f62f04a068f19245e17ec3268629241d5036a0694fb9e3226944d689a929f326aca7c89b49e2f3c5c5fc54f9935e14ec2fd946a9e333c644d59223a9da26ea693c6b11a4d3c6678c9223284553de56a879ca9e730547465223a4461d54a7989d71372287c4ec86b108ba425c7b0893aa9e71d54a7989bf26ca425ca4654f3893e488aa78c64d23c5488e3aa89ad135e193467e909799fe48521c0c6f70e2a0e0438b4f199e32253c4aa895712be25644ad85fb212d3c6678c89c313de279c4fa86b10bf64ad4326920f9a8e173278cd4f11e3226ec4cc922308ba36e400688710dc62784358879a9e3353c478c8bc113793c66a7986331e3221c490754f5865e0cc45cf54938c42524aa79d40d137d07ce19781f2a9e326b44d589af0dc62644a77cf69147d53b624f89d4a92f1b84a4b54eb938a127c4ef54ad88ba52b281dc261207553a637b810109be1b6c16554e78c361b72a72d4071375538e9e28976a9c3507c4da54dfa7422662a6ec17f29b1536e8308d90a9b3073c0e581df0331535e0c091c09f3f3e7c4ec4b3391662ccaa6ac93314122592a69c20f017543762fd90dd1a45470e14b91c2a9a3186ca6554b3930e52cca118553245e14c492c898f1312194c9798e2ca997532c36954cf8da61b7435d82b0a99b008c81254cb97a21b7280dc6bb203553265fc8940a98f00843108e010aca054c0a48ce2a037188480d54c58012084aa61c41508b152ce436898aa9571bbc454547783fa05f49ae443182d21642212c431084a19f2844c3d921120f6a98fc6e7263d48d62319234a4df0084937529f8e3e4a7a470c27511c140d63149034a80740fca0152039a1a480a511c283144533a63748ce89a171d84685531984224c626f8c50f1be1477e0aa91dea8d71b9ca3547138e261e1a9acc6f726b13b9e37b92709413180c5044b8785ce3b9a454c76511522e1c452545384ca2eea81dc6b520752c8634d8b209fab1b847ea531fa4264c7a789c0651e254e263599388a8671c7ca3b529fa45e4a7a470c60b11c1366e35f8d9aa06b1b9c81a50c58d56431245cc261117116e600a85b8a8070a8ca0151438e3e450a413c6f7104d50569099432a793032ca0a5203979a480a913c6f1244d442635f910899db1bd46764a238c12288a674c6ad19d13eb60658fac9e43032c79053998b024e62672c02d19c907d603181f4999b09d466642ff81960bfa98cc69b26314ace3719452a52f0c64162517981964aca8a6c0cb252d1fae06587ea9f9301547e44df1a7924fca53ec0cb14f90dbe1b78df0a003001c800514981964532620c0cb188144f637a913c972b18245ca47138e2645e2887c03d221d413e35a904e9eaf1ab48a4485f800e3d5a264c4c910bd4c0e3569302a94f0c647da4a3ba5fa28ea3bcc6f70ef150e601e9072a8571204a15534381964d0a9f2c46927c92e5e35e8b96a1d71abc8754ebd81963af202dc6ad00b535ae3778d6a9d4b032c7524a33819628ca2e9c6ab0ba535062ac8d40a67b1b04a1c51fd8dee47f2537c6f314dd3dae3788f6aa3df4cf482451e18d7e47828a7c559229d44a62339128a31b1afc8c650d18b324342883c29123dd203e35f880ea1b3106c883501f8d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x5396a7289bcaa5f248c4928efd124137260c08dc8aa5b515ca2c830d2a59537ea6f899aaa5b3bf44cc51d78d0a1c8a0e0c20d2752166c0e091d6aa5704dc1a555298b8607642df4b5b8d0a2d6a204c1010dee1024a28552792f2538c4b8552584c2087a204c58f0812179aa91c1010dee54861958c7c87031d842848beb070244d420a858ca1e74ad487989e2aa3f0c743a650a592b225844af90a512ad518ea3188acaa3b23dc52d551b88361912a8cd35d22260b12a8bcacf13d13d769428f5c8e271d8c389551583160732a89c95f134201244bb50a1a14232a2a88c5d328ae1c92a80c3d907ae104422c54f992f624c44c287e112c553c694993d30e51531e30e82a529b952b654f890915dd520e5e68200a64b0c3429f506989ca41a426f530d934227d48f18944a58314c4a354cfd99fa26ba828c9f1134641444f452ab8bf6520a935c3d7070a3f3a8fad1e3127d47b69608664a30b27ac49f86291a4543e61308269125941464fb94f1128d3f6e4b2897323c624ba7cfc71b083a44d278cd48b12b5395e130823c99cb0cfc1624cb3a26a303a053c129014d320e7ed85d328ad316e3018ccc984b20b45044b73a8d6266a5abc96512e647d44974b338a2a2264575817d0b812b9e194832b2001135696386f90dc2318c12444d183b60c1a15fd4230dee135415f89bd09a21adc3ae831d0e9a287ca7d8bdb137e156c99289c31dbe19a45ab81e3176625a44388c19141224dc1558cff06f60dd4092817690d3246ca29896889a30afc26889bb138a26f44d284d5284626fca038b7d0ec62dcc59982e311b22544289889903aa47b44b49389126e0aac8ba8cff06fa0c6c44744d1857e1354459932509a114fe612872289a326e44e288b313861b8491789bd11d626fc5d9887110d6306455b8bf70a7e14f43cb87f5109a46142ea42bf89aa508c37b82bf16fe0b7415084d10eba0c74a5b94a706ea06f48cb44d190d2135415f8b3325550afe43484d528461bdc26886b70eba0c743a682bf17b6156c76f8b57143e2b9c24f89d712aa23cc4ea89d913ba25b42be909712752b9e4d688e70172253c4d589af136624d42be8966943f0c743ae87138e262362268ca1f10d21354a11876316e60b8c46c8e57113207548f68ae709a20aac672837d063633fc0bb4ae790d2127ca7c89ac943f4aac434c4d5143e23b44344a1f89aa508c37b88690d6e1d7418e82bf15ce1d345ed855b1dbe2d5c9098a1f12ce26b44a789af126a098c504856f106a32cc6b44a1fa8461354434875d057e1adc18e8bdb0dee1d342ad8edf16ae484c4598a1f13ae27ac62d89ee943f508c26a88690eba0afc35b831d17b61bdc3a6855b1dbe2d5c573849f143e3e7a62dc6e30c56424a5abc29511b921a626a88b328462d5c43480b9135226bc49a89b50c063c625abd28f13ae27ac4f889ef261a316c648486989aa22cc947922f16ae23cc4ec89df13ba320c434896c990718ac22e90c5197a4204188854b20a121a626a94230dee1aec18b829515f249c40e093a908d221a25abd28f295a49ac4fe456f855a22f226ad4230ade13544de8b57137e531c4dd8c8313863da487c54c796ae1adc2b78fd7a94648525abc4d5137a27145ab8fd729c92d5e26a89c5245e508c2b78b57137e26ec5be86290b4a208ca3e94c6a9f71bdca7d4d6590fa174a5e0cf0b0b5513566b294230ade135464192b52a022f044d68991135626bc4d989350bf653b632690859a4637be82a884297833594a11856f09aa320c6f7921317824ad484289d8a85326844bb94e1128943ce4f08999127a279c30181ef0dc634d63268d34978337bca808d65284615bc26a8c83256a53b45e0849f132e2a244b690dd127537be2b7942309aa0cb4577828f11ba54046b28c830c7e4ad435b82090dee50746f78195071e0e140f3917f192e0b3426582cf1f8e1b6420e85f9089250a41b5849f08ea287c54490f313b9543e4178a56aa0f2d9c16655018ade540426a5085a10a27d2a80c6b71609521e7a887009907082437b82e90eaa1c5c38c8d19290e320aa70c64d21b913566b284d52555422684489f0a557498424f83ae89ab48bc6b294230ade13545f28309255626444d589af136a40d449a54c7956e50d63428c3ca557127c795899724fb27544ec9035127513566b284d50b3e508c2b782e904121bdc1529247045e05ec44c908f26b2531c05144d5a84615bc1748c0f284615bc6b284d51bde4aac24f89d724fa2762a0dc9e113c627a449e860325613f6e34287289bdf082437b828f0d764ea4809846928391356a1182e904121bdc1529247045e05ec44c91fd211e298c20c840f0202028c20a84d509b637bc45144d589aa3f6a9cac2a50c420802930d4e113593d66a1e89fc9bdf37bc2b24d659fae49849ca8d650c36506a6b2d261284615bc5ab817f1eb226b44c889af12ce35948358934a8371a64a11856f16ae1adca0d86d9054e49caa0dc59b002a006477982a503953d669ca9261284615bc5ab86f702fe3bcc081849f211e275c50f899713b22a244ee893b059e18ac30194349de7166c779800b10de214444d8f5911894e5693094230ade3f5c5ab86b704121bdc70e8c07980e1a7a7b6c03b00721912603c46b08d2002c7b6886f10a2301c44d8f598c9a18ac7ac5261a84615bc7eb82090dee) (ReplayFast.packedGroup 6 0x3bcc6034201a51e27bc4fe89f5134225144bb8b5b183628220abc0bb014e0afc91794850d760a3ca9188bd0db217e4100830906522b9c2a884550a524ad494781570b1629844f889f7134627a4a76894694c30a3c10491d710fa2b8497388ad059e139c11791ef0b1e006465380d1153d162e4fe89e713ea268481a894484031aec15f828f117a52141048257188a3f1c1728457030a298405993cb07360fa431f92d68177029c10482bf245e1884582915f054a1a3436e8e1d0ec2549c93080bb0612162c9478201152e27c44e289f7134627a449585fb04d641543e48f72952f4f94a724201952e270a05dc0a704120afc582868d1c3a188415286dd0ec249848af922f0ad202ec95a928f040227c44e289f7134627a42fd864d20aa20bc4218cc50cee0ec41d984491e260f4466d88708403188415286dd0ec24a3c1048b050d1a387431f92b52a4e1bdca9691d710fa2b8497388ad059e139c9238c6702f6040ca1f91fd0736115c1f4841c81770824582868d1c3a188415286dd0ec2549c91789c313fa268422e830d251e3fc2053d22f057e02ec1849051014e08042c58ad90f9a48c49a24ad98dee1d8428487190e2a2c8489a82bd081e49b42714201814e414405d8309057e51445528ad904024b2c0e082d32146256a053d05101760c2415f922f0c3641f405387cd15ea1b8458791d709ce21f49a3930b15c20cfc3158701059e303c9114af593ee268c4bc8961128e22e616981ef11711f364f789fd13ea544c4a28eff0f9a180c57a40a7857e41f430d905101760c24917858b154a4a3c56c8b0f09ce4c2c19f80bf24da4c7c1088103181e029c040530b8aaa051c2044ad9936a27144d1897912c224ac1698ad8961f475c43e8ae1115a4df45ce8b0e954b2a944e1458b80420abca40833f00b2162a828c0bb06120afc917915f261651449d0923120a14e8615f930b28a2457c01180bb06520cac184922f0c364a3c9d593a113e227dc4d18961128e49343269388a743008c8eb887d15c254d445684e723de4e842a8845507b2163c21d90e509b94e8600393a0a75727bc4fe89f52016251422a860307b20ec48f653a18dc23a145d88b9f21ea002c32793898c063fe2985c2bf22be02ec184922f11ea1e84a5787610bf24ad4947923113e227dc4d189fd12c24e3c4a35231a56a1a1405e86e10e4621f44408ae1193e368c96581c105a64d2c4ad41c1a742266a05ec9ef13ce27d44d08f17128902ee05d81c1057e02f4a28952724c248bc46394e508ba1b9c918952d1fe148c637389a11c222d6a100d4e52a4e4984985952f2a5a2b644ad923112b102f605e805500b202ec0e0922f057e080493095272886162e310802129520abc812858b204d080605e80bb0dee0afc3b085090e3233fc1758529040a4eda05ec0bb038248bc15f820128a24984a9380bd0bf218847ac93452a5e54b437094e523ae4ad4a0d868511024d1c9c48c9f209e4d2a05ec2bf0402514405d81c10a5202f48008ee702ae50fa985c9a1061a54fa0abc455076e481c9d540bd8dee015c2aa81011dce02f40ab8f2f0da616242c584dd0bce212498542018176070491782bf16424984a93820128873d649a2952d29ca1b849f2c45d1fe338448eb42018c420084157820096431d841c08cff0aa21554aa340bb83821bdc15f922f0d76457c7f880552886008ca28928f20a21a1459094f301752c8695a805922be083437b93e5275240bc162926b059e17e459090f2a8a31bdc3b085090e320bb489a84571e21510e10686f70f4252bc3b085f924da0b149d482cf256a43cc94794430d0a2c869868b21133627ac4ac8ff9127d3fc68af820d0d765144a918ff0aa77167c9d45451a2be083435d829b104f065412a41c1857e186c83e88272a9e008ca6781c100b2015481285850afe4124a9d92228383553c41382bf20fa186c0e094512aae54f20e0c6f724e2548c35d86f70381553e41382bf20fa186c37b915f2a9e015405f931f08d608440818081014e0b2a98fd31f2ab7166c028531f80a215a4259839f0b7e54a431392df26b2191429883f517ce4a3c9178249263e21f45708da30dfe0464aad88e70a05556eaac8be92117422c4a85559aa12264aa2ad45512b1553e15f915f104e41f4a28953d1dce553caaac59b00a5553eaaa8a3aa8a3186c37b855502023b9c05e81571e5e1b4c2c4858b0bce51441d4930ba8c20f42413c2bf20fa186c37b922f11ea553c413927124473bcc9858e3a904f186c47a882720fb14249114827904e41f4aabcee71de638ecaaac39f00a541f60038e8518762ec480580051e462e7c83e86e10016554e18695518ca614fa413c555020205a477384091de64b7c26788272a51553e47a861b00420abc10080551dce0304933420183320802aa6c0a30595552e42a84a323515526370872516a6368a9c4c99b126625349c489649fe33b9c05d8ff098eb1b8463a5547a1ea2e7c94e8bb118763c8c74285ff199955160289543a5be4d62aa0c0ad122d2f465e88960aa7f270c4d9895f15b224a298fc9a112ee0c3498f553d973e402c8d4806718763c8c42a904f1d0954ee35d86f71dce07060e080bb27c936363158d8caa7307e49c95537894654baa9ac62b2265488e37b876124461c62a99d5290b7e103c01f5397a72e25a2a98c6e116a9)) (q (ReplayFast.packedGroup 6 0xe340dcc03b03712c3e7f78722857f1bdc0538b0f057e1a642ce805302064124272840d19663c3e297812d181d32ce58786f7057e1a64053859d00a6040c2729049081a32ca737c6b90be2091436c4b7b8f3a24da42bc2ad1d210afe5878059057e029c35c8e6f062e215c21f8b3308762dea42bc2bf161e4bf405386b910ae1bdc26d84e520f203ec081803f00a643941d183bd072139be15f8b0f0dee4bf402c805727520cfa42bd2fd0dee41f48a9885700a52c3e37b8b0f1cde1a647b58f0f020622c698d88b09cdf0afc05386b91cde0c6c18c8aa69cdf029c30a8b0f057e029c35c8cdb20e639bc8c2c46908d62032737c1010dee029c52c94e909ca0e1c98c4cdb90da242451285ee961f029c30a80a7161e16642ce8f0f0a26297c66d4b0f857e2c3c0534dc983d219aa64dc6e71935370632786e70c52326e3128dc118792c3e35c907d19361ae483e8b0f0dee454c9d482c109ca51741c38dc903d20794737507d88d608448a94b0f8dee1ae4406846922a60b04272838720e5203600c801b0be50afe37b80a7057e1c4c7738f6b161e41f440690e4a1e30eec87b50e59ed6029c35c92fd28ba417c51cc3bd1471203683c860f2a3616fc20b880c9ed7029c34c859d0b323daa52cc20914b143263b18ae8961f1bdc05386b920923c3c58790c928b941464f389f51ec22512587d049014e1ae464d8b0e96432d4c6e14b0f857e412437b80a70d72136c26f8101154e517428a86f70d724d641c382df20e64144162860f0e6a18fca3c45158ec6236215fc6f7014e2c3c15f859d24e2014a15fcb0f057e1bdc28a8ee725fa417c51d4515a1ca029c58786b900b2015c30a833916661bdc28a8b2102f2133c60384e523f2338c90a50e5961e1bdc864904900a5432602c805708d2481c26d50a3a3c627a2587c2bf0dee029c5878ee720fa1a642ce8f6ba0be41947b5507d9dce029c35c861520e60ee4a2e50738be617b40f3866aa0a31ae430b818d0be52c3e15f80a7161e16747878513273a11644588f6b803643da787c0a70b3a1a6437b904909b64cfc00d8b5ba0c243da587cb5b0dee029c35c8b0f099e408c34f93190c2a399e1dc90f09b9319ac5bd4b0f814e1ae48248615161d360e73389de96b70afc053861716b61a642ce8ca70a264e7466dc4591162006c00a83d4994f1bdc82484db267e006c00a906107a92d6e05386170dee1ae465384cf0d3e4c641dc8b5b0be606343bc4ca7814e185c35c9049161f2c3c64dc46928b9319eaac8990961f1bdc34f84db15ae2c3c98c4c07853220f25adc89909a63daa5abc6e71c6d2c3e1c3810110db17cc76f85ec857f0afc3b68aa3014d0afe053860f0b321ae415f8339166601642cc886d16422c3a599c43f087617b2590c6f7099e408c0c94b0f8dee412426d8469003121b62cc86f716664bf48248ad709b603ec9089532857f029c30785990d720afc44c9529099e0e7c98c9152857f1bdc15f80fb15d64cec2df42bf89ba0e3420594bc814f029c15f855310da3e6c19886f30d6e1d6c3a48a250c963d6c1c086d30dae186c3108af508aa16342ca863f0a16024c0ba80df07a52bd6198832f29ea3384003929d000a2ec480590f5001618cc86e4a61854e2a5245cc4e502060b04aaa869e916710fc27281032aaa3cfa3e5c331065e0c2474294f519c2001c002900b21ea22e400543598c420abc78741eba1ca16420e1c1c12595055e21d83d0817700841579266814f1b14a5982bf014e1d9c3c486f7017608245bf82dd0542529c8cb837d045e05ccaa640bb857e029c3b381eb1d8e1e2491780bb06360c640e190010aa211542ca835902e61b742fc92b502ad07ae37b87ca83870c6418d83090ece1e2445994e704be070c2a88d83187600145d8900b1e46002c370955083870c6418d830906b21154003800521ea2ec40058603265902ee15f80a70ece1e2437b8713017618fc0f585510aaa40040e1869114c22bd404992972276141c20e859728c24e6257ac7670f1238c4a664a618dee115c2c0913b2a72432401f41eb814e0afc3b386f7284a44ec64d81c3814e0afc3b387890e2602ec95a8ec70da61b5c2fc82ad02ad065ea97892882af4984011922f02ae4d14a9b94e482af27bc4fa92450726070a05dc2bf014e1d9c3c486f70c3638c436980230d2202ec2a8902508ae2a0a05dc7670c361b4c34886f7284a2a0a053d22f057e029c05d8157032e0c240f58a61251e0804844952728361a148eb81c11102327c8c28a979dfa1f844a04a618dee1d8428482e90e3107ae053815701760afc83e81eb1eda29847e38645181e3722530c2bf014e02ec0ab819703d6189c83e9089245e4a3c30d83090dee141c22b83a9081e0f4481983b114c21a3c26d8531152d07ae83e861b03d61a3434c8ef3294649cc45e4ad985ca0b2a54bd1d710fe308460c8a970baa2bd254bcad912e5065e0ab80bb014e48bc0cb8c45059e0ba4a938f5928364a3c973886b156e4224102cb5b0381065e0ab80bb014e1bdc15f861b0a5241cc22b83a907b6065c01141eb8b8216fc0c083a923f9065e54b868f0d1a186c37b82bf1d6a00ec01e850708ae0ea4102953307a2065c26d8de903d6360a57ac99b1aa624fa573c60317f92b664b8892f0c062d5a54bd4a3117a2984235927294c30afc83e82090dee) (q (ReplayFast.packedGroup 6 0x22843a942278f96034c35b86d904be1bcc1608b05044e0c243a98901007a118c619948920f64f648e34227a426089a480c46311f2446c91642c184061d5441a82c0844f25fc4b18915129602b40b182268f97080c3aa875b0d6e156c3e5898d1172524c83f861b11d122e62319021013a0a9ca0c82a71442024c36c47cb8ab6080c3ad87cb11721874474c463141e0eac870850d205e11641e847cb8d6e20d4101875b0eaa156c3e5897b131a26244c389631296261432692b30bf6227e44f88708f971f2c58288b98046118c30d8a0f204a143422c47cb960a0b0695a82c112f508f695a823d13dd0b064c48987130a19344b190dd126108a643887c11e72252a109c97b042621c43e08baf1295084e006894a840720d435b84630de6084c02b80590ab621e43a48a25087210fc26d84e5223608a445c82c1057a1a7c10187431ea63a245064743854a4cda101d3050c7e080c0ee81870b3e2d640118d96847b27d4a1489e68453084c2ad8900842720d435b86f3042619a43a4874b0aba2ec48d486b121c608a47a98b5904361f2a114c6b71762001c002800b0c9a20d437987431cb21b4c3108af4844f08f458491b88427084c23186f30a0a492c2a988e8842720d435b84630de6084c3a5832f1a2e4bbc11386d716b2283412f894b010650ac4c6848309ce4f7c10f4227866620d435b84630de6089c34f86d30dae283431082230561089e19783331ab6345c41a86b70de6556c31f86d30dae283431092350562089c1148e7d2235356e35b84630de64c347ad4213906a1adc379864b03d21d346ad8213043735ac9f94213941a024436b80dd0106097c3d0921316b21b4c7a984631b361a7c72c92b50c7e02f4049848309ce1434265845907a60ec410982c9059e43cc38388710f82306410d906f12b1366e817955b0c7e024c99083d3007a1162506c6d308c639242448a0d2391356e35b84630de6356c3a18d9b0d3e396436986d70c7e024c8e382230911366e379805503d23b7c6ad87430d6e20d434d8d9b150240bc23180231de618fca80809307a62cd4241474388c6143c3a187191ad636d42454d5b8d6e1bcc41a931b1ab63a3454082b10dad283623186d3141a122241ac75d106a3efc996c6f30ab62c727dfc6f30eba20d49858fbf242200bc42a931f9e0a129c8d4530b864a364a41ac83526161d7498dc6b7261b396460a4fbf8a0a154c7cd8fbf15294c2e23186b70eba20d43798f5b8d3e084468b80730da6118c2448a0d239120d690886b708c61bcc41a855b00a60fac7ad907a906b00bc41a92110eba1adc37993d706460a543a58da527d520d641a8e198556334241ac6f30d6e118c908802f0eba20d470c8050a5af359c4178b1117f13866017839d11da471a41ad0f5000e21545d886691e46002c504874b0d6609bc41a83091c3148463ae86f30aba0c9c43c515d9dba2ccc272504f929625f44bd8963209e2452270c76109c141364bd898912622634826894a94b31ae430b915c8db7006c00c80510cd617c215fc0a70d721bdc0dc82bf0aba0cc4a7d8f5b1f361d5408083310aba015c37b82cd04121b6c16442bf814e18540dc82bf0ab62964002832f1dcd3c3e1538e9094b306e415f855b0dee029c35c8f0f0b3220348c2886d14b2001c532837f0bde063471d509f865e364a787c1b9057e156c05386b90702001c406801b002a49aa1c0c66300a20ee46bc42bf857e3c3c1c08615014d3c3e05386f703723cf4235810320920014272866107ce1f3c7874f3d865e407a1c0c2bf03721bdc05386b907021a642ce8599003600540298ca714be0f5459ac41308b10e06406835719b6407c00343578cc20ef42f642bf814e18540dc80a70eb63daa0dcc6f7014e0afc1c0859d037204040aa91f28373029c1c0859d0d361bdc35c81b906ae0c5c14a8b3520590d5e05386151e7a06e405383810b3a1a6c15f86f70aca4b844518441088a040c2f882cd03262ba41ab8c0e9e7b029c30a81b90ece3dac05341b9814e18540dc4e6f9842395a0dcc2bf0372427c05383810b3a1a6c15f86f71e7a0164222805302060b34737833e9e7b3cf44848dc90be13cf679e8301223d3cf679e83019dce01420dcc0a70d720afc1c092111cba15442cc859d0d361bdc36986d90ec20c0400d810320660b2c72683ed07b62acc0dc430187b20f4400a8301206547ce8f9804e98c71b84631872089af0e4426b929787d20d12939c9a1061a25da76ec441088a17b21c0c0a70c2a0e02553c7030c664b2a1c0cedd07020afc05386b920e64b8405386f707020afc35c8aa7020205541dc93190599499ea4f8aa49dbb029c35c8381057e155466d886d1dce3b72908c57f0da539762bd86d287030afc37b80a70d720164a338441088a17b430b92fd24210afe15f80a7070216642ce86991cba22c4028804f0cd6185488f4e5d814e014c8248a5f1cb9491e4ab89bb12de199c4905231a61a279a911d48d137d439606f80229cbb11548784381814e1bdc72e92fd057e0e0435c90e50c1e18fc0498a3926321a7a872c0a70dee397497e80590d720ce459984e50206014c1de85ed08724394908d3a90325439635c83d9036a1b6283ec9f7128e348c4f44f6b8d721b4a72ec0a70c2a029c35c918520e622c476e4cb39cba27a2458c6f7020622c482446db8db6) (ReplayFast.packedGroup 6 0xe4c12f829f054649d442d86c92456476425287eaa4eb4ad493a52bb8d7e0ccc81f874b259a1dc291ad317246949d65888ae10dfe49d291ac0bf2387006493140bf8602143c95a863f0ab6143422c84cb2236139c2ae801908c61bcc05f8009000a2b549779305072650ac04991c307264bbc592922b25f64aec91a52fb819607dc0c6802125f60732982cb2501224abc95dc0b326ad02fe05f838b19ed02fe180850f0ab6143422c911b0032118c3798d6b262e02fa8e1ca07204a07e6592922b0042084c5a68f02817f139c59292b509124abc35f83330e961dc49158aff249202fc0fc82930042470c0c580d125754abe97792b5019648ac57f923500420f4c1ed83b10bf21864a3492af279e1b22957c85b10c22b8453b86ff269948d695a8e09042628cc7814d6b89960064379832f1ad63cbc3a543018aba156c180907f21c537ee97a8d15221902fe6fd80bea3a30ee41c8462387a20f4c0108622a0ff00648e8912916493cce4ad860712ad0c062ae855b0602299e1c592ae86030c0400c8463275d1cce2ce805086030cbc79983010e6641fc89d91d10206299a180c30108c61bcc9bd91d180a20e746e751c992b6370c4af507f807a41fa799c0190602281c79992b5065e1bcc3b8874b0d7e282c364885b1622281c6e783930b4648aa180cf33065e00643798de50ee20c0426bc463073a0ee42ce84d69e673ccc379871b226a0bac83fc3a726413cce31f855b20fe43cc1f68f32a1e70e9c9f9507f873a4fca11ec6bf0479338667086bf1e4541be14682569ff7445c7edcae325653efe231933e9eb72bac01f871b03ae1702799d03300a13c6e15191049a5334a438c4f0393ce257c92489449df703fc8344ef38b322ccc42485bf1eda54ca6ecc9f50c0e279a6dac59d009d36964fa894517fa26822dbc5b70125366e3ab93049b0b1e744a24a398b3a28e40034ad5865e2b540284d5ba9f60cc40808d5a9af34cfc2414d6b8a1a143c2658d5b868a1dc260ac599074a305434f4d17a09229ba1abc6bd0b3a0d5a67dc4630b3216fca94869f21b24d6460ac21110192ede4f2862d13f120d61698a7c8e77063471c421393e6278c4ad9249128102fe4ed8955249224ea00cc0bf00323a4430a88350d6e1bcc39d82130cc223a489182450ea5084e00c846323ce1adc30a86d30eaa4ad405f875b1d22097c41a86f304260e4ca15848709ce26245db8b0525de26344c288a112612ede4c68d7b045225ea39dc0190d6e18543698755017e1d6c41a86f30ab6118c30a8e9123ce4ad4109942b090e139c1c991e7256a26346bd887119aa16ac4c2421384be118c241848909ce1434041845907b62acc109898c817f1adc00c86150da61d6c74884630de61cec79e8ad900ae19841dd912316d245fc6bc81930d36329c0299493036a040c05f83d70902020256cc46311622b641ce80150036540256cc463090614342dc845907720f4239dc6f308c6006435b86150da6156c2ae873b0e6e447c1c08211020613248f5848295ab084426448fb84122b62474c6612941080e506902682af0ccc6c940bda3a21d3200cc15704061d6c35b80bd00311b2e7999500817b22f430d83ab22c22ee4474401982ae457c1018755106a118c37980bd05360a3c00c8393073a54eca15848709ce26244c692ef194a2d342fd8986817b080c3aa863f256a055c8af88350d6e118c36c8093090623ec39d89010d9627bc4fa864d0179006637986b702ae53cc2318019238d1b2e95a86d90bf2457c231863f0126120c27386cb0575240610684c891f7034c8bf8ffb11b908f61998752844f09d4487401982ae1adc23186f3040e0a3c34f8c15044e00641c7823d03160e145bb838b1bb223ec26d438b8ab61574003423d832a079c67d90131b4a1d4a113c28f040e1adc54f8f0304a9055e1018755044e0e2c3ad88350d6e118c379815713ea27bc32689770d664dec4f3823d0bf62c14a4991c707262b5497448b585a65492006c2d3001a09845db438b844e080c3ad84630de60e2c0abc61b07564384474855b2aaa040c272906102ad226e13082d318da4aca3bec6e3271d0e2e11388350d6e118c379838b133a26644cd896511c64dec3be894d0afa24cca4991c7073a226a3bec6330bf60824582869f29aa30e4417438b844e080c3aa875b106a1adc3798463256a0e2c45c9493194a22d44f594550efa24fa45ad2131a2e240445a4ca5a59643ca480d0f90dc6193486e892d194a0b4c48048b5a1f2278c4ad88b51281345e4b9896f0c9a3f6a1c5c46326f60e2c8e3839d118a4ad48e383930016484c4298ca599be208c54c85fb14ad0e2e95a846304122c1434f8d6f194a0e2c49189d712e2278449f81ef0c1230e43f18843178a057c22686808717345c1c5906b12791f0e4168ae68717008c2fd859f0716365c2248efb0f85345e4b7892f0bf6193461c884315cd32966b792b5242627ac4928973137e278c4a080ad0bfe361461ccb1115c24ed478d4b09800a001c00a4a0d82f2048c0938486920330e47e847cb800a001c00542c18dc619346994227844e1f2c06986b70db20abc101875511722634160907e914318245a6422784061d544c6883512f60b04101875b044e260a160c7cb01a6080c3ad88350d6e118c3798a0f075623a4870850d0912015c9149555194a)))) (q (q (ReplayFast.packedGroup 6 0x46f256ac01913fd2b364c48607130929d613a81ef10561ed40ce4a57927a4af40ce4a5593aa1e7449d4a3b86f2036c1ba4a2da24e1b22480c18f22450f261e484e4918b04041988f2f0ea522ce73088d29163182c4a04781805a44323bcc6f30d7e3a323a0c9c31252257c4bb827f1791134e5098a0b12b9036696990c71221006623186f3003214142a98acd1d52366c26d863f09a62124049805708aa10ec2c6858f07b21d7c08d817501b23aea269d24b003102fe4fa8dd113dd006600c80bf131602fc93d44cb8c221664a9443c98876334a1c5cc33029a1d4a0eec1ed03b9084e1548d8a819b00ec1f493cc817f02fc00c84630de603341c583ab255a084c5bb874109a6132c26d877907ba27cc88889ed13f225d431595330dc60f22265c3ab04121bcc88d850d05ca03547f584cb000e16e23bcc0bf071603341d58b770e82134c10986f3255a082423184db09be3f140808779007a0b947f584cb25051de608085f507ce4d6443d8051118a002c653864d0c3e293487a47418a1e2bac531438b817e00643a089f313ca1e041c9877913f23efc1c586e309ce281c5a6478180321d044f289f30de6118c06680bf0f0227e41c58a0713da1934397882f24ae295a3c0c0190412118c379850f15ae0ba426d8ac3098e040490388668e831bcc06680bf0e820e747df911b11f6040c67b477988c6143c99f47418032498c06644c78de63faa066c0bf0032118c37980cd0756373c273911b0a1e084c26984c713e627e44f689750dc618ac5d9864d10e221cc60c872d141218944a183dd0c3e1394a9481032221134e10983ab0032118c37986bf1aae0834196869f116619a4938955a898f02fc06686f30756118c24484c70996040c04884e520c210ec1e883d30c3e008a263c0cd0756118c2448083017e373c263850d223622c4269938d21aa099c3a0859b0b711d06a9485f90c472b1c36444d388c602fc45880cd0756373c263850d2236139c2dc859b2a5217e430f8c872299132e1d595551475131e109850f22360eac23186f313ea27bc32684c7128a29344bb86bf041a0cb434f92710b3621ba263c17d0c3e54a42e3859b005a303c437421387561bcc35e861119f5033605f801908c611b437984b3019a27cc4ed89e50c52084c4fc838b140e27b4326872f108619dc22584c709ce136c1ee8a371076335452a8dce898f1b8c5d98b4d10e61cb40fc8a36871700644fc89f308c61bcc35e8f3d19da192c330910b0202137c27284e707ba2ecc5168a368427118c287933f27e5035637983311e8503361c5850f0c7e02fc00c84630de603341ce8093098e084c06a8b2484271afc1068be081ab006405f838b0a1e033431f8093098e281c240839d07264ad428884e708c61bcc26584d301aa015c109802124de47e4a6d84e48427084c3c0914c81ab02fc23188b101a9134e02c88b100a1132e4fa89e712be25dc1338ebc898f006435e8ced0cc22b62066c0cd00322c92066c38b017e118c2448091098e033400c80bf0716143c06a84cb19da1a3451d44cb888610e431140d580320e2c28780bf08c61bcc3348ced01aa139479790690662481a06ac4d30ef233da066c0bf0716131c28780190de60cbc06686bf1aae08340f380d4819b0e2c273850d0a1e0064503805908b24ad426580cd19aa2c1c36485a52715132e4fa895f12ee27bc26582671f11132e95a80cb1e0627bc605934c898f143c28680190de61af4676866108b2356c26344c98dc6189451692e6898f3cf45328b0907a50e2e2318d79017f00641c580bf13150f2630f8dd1128620ec60c8a08817f006405f83ab24c600641c58cf5065e02fc1d584630de61d0428684cb098e132410883450792471a1c5c0bf075600649318019164a240400c8a750a1e143427380bf0756118c24480910716556c87085f90c3e2b543648aff04fa37f21c5c38b0b712b5642d8ae11af62632480ca75099614343798901063a0d12480c019164a29d426380bf0aba156c1e4934e898f0cb448043c98756118c2448091098e157400c955b15aa43845e7861f079230fc1014a75817e28462318a1094cf166402547419d4e02fa26bc6bd0c223bca05fc019017e27944f9862909ae0e4c3a084e70a1e42844fc474189ae39341ce8019017e262c819886689af006405f898b003202fc4f28cf527e627e426b864b0cc6495c503870713d9135e00c89f319ea0cbc4fc8ee709ae281c00c89e513da193492b8707a0aa3cb226bc01919ea0cbc3798de510ce135c3b840bf8aba156c05f8a668603112c0fccf0b14ea4e1205fc0190de602fc39b83010e8e1d042318663140e07e46f58393073a0e9c7268c3509c6139c38392ef24ea216c364825f164a2a341058cf6986b30d40284deba38607e2383c209099107e600c80bf0cc6281c0f186f30e6e0c0495a863f0aba156c76f87470c9641fc273850d08b21c1c1c9839d01261b2c56a92ef03f11c1e2738a0706024ad42318707164a48ac57f92af17561b2412f827904a61224068837b12f51c1e26384cb0a1a139c06584631dce1324480834505921a6c5058051059e1b241c8885b10c20ec45708a770e0e35ae2e589ee8603143c38a871921e64c5205fc55d0ab6299c05f80190602143c265850d09ce118c3798d6b25de48d4105809701024aec6f58a21151a) (ReplayFast.packedGroup 6 0x12144dd8ebd08ea28ca26bc6e30cc21bcc03c85530d7a1d4c18480570ebe00642b484b30942239c4d7899112ce18ac13684851356289c75e8a332172100c28144cf9e2630a2204c85b15c22ecc27391ef14dd035603c801903ca154c37980d50cd2231499a43818c023dfa06ac0790ebe006415e81e50aa61bcc1c083310202353c8a781690812139c26780d509ca082450586e30df215744df8a3309ae26ea2aec6f9094226bc51984d713550e3608080790aa61bcc6e18bb3059e139c67d869d09bd0e0600c933485830c747ce874d071a1d3a15ec2c1057a0e02263d2df09b633d426f443f8662040479794fa871b1a3c21f84db0a0e2a0a15ec0790aa60e348c3855d03ca131c980823d80f2154c379823d0e9a14247c9843f24a60af45f544c780f2154c2ae85091f26006403384390b190e362ae80790a1207942a986f3265a131c0028beb113a1374542838c8abb01e42a986f3047a1d34284814d25022a142f344c780f2154c11e85091f260794a7d889918a647bc56b42c1803201e43ab92d483cb1bcc03c855303ca156c16084c71315156e35f83330e99131e160898903ca01e42a985690de61a8c26386f900320b042ad83250e9e192c3a6868f0dc6261c3008ad90aba20bc25094148abb18ac03c85530de62b846f38bb326663742160c019098e1bcc03c855303ca0cbc3a686910d420b1416782c1136227044f986e308ba3d446e142c183ca01e42a9832f0de61d3434882c524e20b0416f954485830794263801928e601e42a9832f0de61d3434882c50d46157430082cf00f2154c00c862b1b860b044388449160e3bdc9768fc68abb0064a2744c7898e15744c646a38d7a198c3a4455d80f2154c7c98663230d131e0f280790aa61bcc197874d047a27e41c0c9c300324e9a11ec68f00f2154c2848d0683cb006403c87570ebe07941c084c7047a52cc00c898d1312261c77b885b15c250446e1423d8de601e42a9823d03ce0ccc35f805500b221b2263c6f300f2154c1c0823d03ce192c19986bf03ca1d5c3af8055041a49c416686a31f92131c4f689f913e6267c4ae89430dc618ac9c444c780324b5426389bf137a254449b86010dc64792263c019094226b44c88a15135e253c9c88934870315744c581e50aba01e44f9875713f21b8c3af899f003226c43bc8381098d1de637182091932257443892b28abb079400c80790eae1d7c2b4855d0ab7156c4bf455d83ca01e43ab875f0aba26fc4c989c312d226f4300934310b62b8426392b3041225422efc6e325cd15760f2807900321d5c3af85690ab712841d944c79b860b3c26343b39366259c4d68991142a26bc371862b04da1b24326885b10c23c845708a771e260ecc66241e5803201e42a986f31e7a4daa07cc1671fe503d635f86f30aba33e203ec07d137d01e600c8ad5014e1adc2ad860f0b32079403c87791dc6198407a407980322b54053855b0b32183c03c86b703ca23a407ac0f9230a03d207cc5990c1e1adc5b48a6501f103d600c8ad5014e1adc2ef855b0c1e3bcc2cc80790de6136c27290792a3603d4a5c803e91d31adc00c82bf014e1bcc996875d11d12c266cd89848ab72b5400c86b7014e185461f85df15aa156c00c80a700f21bcc82f906500ae2c241dc90f6961342b4834455b9612156c56a86b700320afc05381e500f21bcc58e8007019a1a6430a8cda9613156c2ef8ad50d6e006405381e500f21bcc39c861516d2447c34c905f20ca43c2066c00520d241ec00280cd07d9156e56a86b700320afc05381e500f21bcc3a9866114ca00140038b090c2a20342ad8dce8bbf37aca4e80790de62b543aa88791bd605342ef8019014e4a245ad84e49bd7177c00c8ad5014e01e43798755163a1adc15f81e5000a2f3458480f90c2a156c2f98dcf8d3241ea2efc01915aa029c03c87cf0eaa1adc2ef86d29b37348c4984d8b810e087a6bcc10120d135d60658a4b13e9356e4b4826712a1347e4b9826712b533ee379810106620b1a67ac0fb26a922663ac86f3063a1d3434891b311322362669c20719a533b60c78e3899a702d48374ca784da258a61fc699230930d65278e4a916330ac4f988b113c530ae6ba8ecd12852b5e330864b22162e7c53291a9000e338494e8b0904da002c3148ebd1446181c790839321ea112456b41e580322b54053866300f21bcc80f81e50d6e0afc86887cf256a0ccc9779259131a4c4c68f9080981726b44c88967135617f49a14b7784da26625b8c9d70c022762354c2d30d51285e1368a1690db081c351825d08d62dc2351c20704aa30ac12e455ba0c21a8a07cc60f0b3221b203cc0790032156c2ae80f895af18641ea407980321bcc03c8ad5014e1d74985452f8d7e46da1c0cc9910e101e600c8ad5057e262456a801900f20e0415f852f12f929d66ff89988a5f2614605860912610e0656a807900320afc53a898880fb1ad44b940798032029c33186b70aba156c379860f0b3238a456b8cdb0bde364c0c8818d0eaa38ec93683c50d3e0e041d4803100f201f403982b127d2038c093852e94eb2b5400c80a7057e2ddc53a8f0f243d303e3ce899894eb25ec4a589850c52302c4988a750b49302e4bf86b70946524c48a4b7780322b5415f897c95af006405386b70aba156c3798ad695b300644be4ad78b321844436926d0772)) (q (ReplayFast.packedGroup 6 0x4cbc03c89fb13f227cc3738bf710fe0af41d9838c857b00644fd89f30dce4cbc2988bf710fe0af41c6c4d913610af64f2801913f627cc997853117ee21f443f8cd508c600644fd86e713e6193c6f3901707ba1bbc28787ab08da18a42598565083e07e42d540798a620064997807913fa27d44f38dd9057901e603c8067076651cc03383b30a620064997838d193a4b421d9c7650a122a8203cc079076627641e4c4ab135d0ece2988019265e0ecc30389e917ee21fc4d589e90dce39544dd43b38792509a15ecbf70c522fca03cd20100f2181c50140798a6201e493c850f08c60af413393be857b00649978c5c81ab18a4620407980323a0a033c53100324cbc033801300f203544fd897513f227cc4f68c8310fe30645048943057a154475489c11362128c4938021204a15fc62994b2857b00643b78c531315035603c80d513ea1e44a3940d580f20064033853101aa27f49478977134227bc342826d01eb18049ea40d581aa180407a8ea9289d03d600c876f16e2467c25589ac81ab006499780d50aaa14c407a8c8310fe2c1c8bc86c9141636bc9fa8583099103d600c89f112f2268c3268f49268503562988019265e1dbc62993f5057901e603385310032281c03c89fb13e629744f6864d1f1d01e60338a070a62006406a8079076503564fb899d12e61a1406a40798a6200649978079274603d4641887f160e302c51384a1280209b44b440f5803227c44bc90bd134501e600c8a070a624fcc1c980f480cf01e42cc806713e627d4204947280cf0064997806713f225dc4d0826d003227f4186864f251e14fa033c07900ce262c2cc840926d11326364917904be409ca00802127910af650582bd0d91019e03c859908121bbc2988019265e314c3b785830afe15ec2a885551902138426485f90a6218341c68839071a019c2a9c89912cd019e6a78c2100ce12844c991a9126e154c4a840679322019c4a789350aa70c3493680211cae0f6c0548e4d01c6217427144e18a62006499784c900324cbc50586c910b22adc298801917ee4a1a204c6ef0032118c8cf850f0ede40146f883ad23d616dc07d8f5a80f301e4204947313e5102603c853100324e8c204932f0c0e1322204c531003210244f289e91966266406a896e881301e42988019265e1024264c9b113f6131e4e0843f96ae2fda204c0790793006499785310c5234941c6c019250d0af642c8ab727ee263a135c6e727a901e6298801900f24bcc6f889f513fa0e344fc407988c6006437b80790a0a155415e89f313ea26fc2548483124a44a413542bd80f214c400c82bd076727f44fc928f071b25dc4d08dd904da193c9ea42bd8a0a1bdc15e8d2927e50af62aa85050dee118c00c90051c9a40cc135c39d074e4c6489a9349058903d69518afb265e2fdc066887f13ca2664583934281ab4d0c55c90ea819b18a42d440798dee118c00c876f00f227d42878d29090501e62988019265e01e44fe89f912ee26845fb8dd915724d0a03cc0190ede1bdc231850f1a521c6489a8a850f5640cc9708a391145006606686f301aa01e42a9875b0032029c99686a3057e03d413540cd8de6035435b80790aa61d6c3a48019014e4cb435182bf24222e040668edf0d3218542f9426b80f203547cd8019057e1bcc2a9875b014e1a8c19b8f4704d6035403c875b0032029c551949d0032035415f86f30d6e01e42a9875b0e922614053864b131218ac30a897b0e5e139442183dd161213245f682d3129509ae03c80d50aa6006415f84e1131908f6135892683cb07540ed837882cb06042e041338c263c7a06ac0d513e6035400c89b1071a04cc0f289f9265a495c4e0816513d9079699680790aa608f48c3413381aa00644d8838d00f227cc3ab89f9138204cc4f6925702cb193422e86e30c561e6c41d887125fa0eca099c0d500f20e342a986f30d7a19843a98b1b03c9042e099810b02c90796204838d06ae01e43af86bd0de6154c33087532452035400c81e525fa219c15e8d17020600f42c283c922ba466c81b83d08813482c06a89c10c32035403c875f133e25d44a186bd0de6154c1c686610ea60c243ab89f90dc627cc3158019083e26c4481826908ba31dc84087c90a0213fc7f3438d81aa0794885838d087e262a1c6c0d51316006406a89b1138211740f2910b0de60404198838d18fa482a1c6c0d500f21d5c4fc81e5221627cc1c6940d10e1033603c85530de6001c06642c19a82438a06ac0d5058103d607a90e2858315744bf42bd80f2154c37984c681ab079415e801901aa0b04a3943b38dc601e42a986f325d50b062f386f300f2154c462843f0ad2006499a840905821be4a0983b28813006403c85690aa610fc2f393350de62314204889c918b1afc196874c913b0d0c37c83b310da09b444cc4a112d121b62508a2b1379102621f840887670ecc4d245e7887e0064996933481ab03542f3897e8ef324cc14389168bcf03542aec01926cd135e31b8ee081ab135c06a841f00f21d7c15e80cb0ad21b8c3bc89bd26ca264c4df86010c56179c136855d12d11de603c875f0df2032c2b48019094226b44d78a1507661576196944b0ab9179e7908a2b15c63c4a2aec6f324e22ecc2738a6e89af035415e81e500f2154c330917f0cc21af402b80790ebe006437184d7134a25a44c989bf04da) (q (ReplayFast.packedGroup 6 0x244c7cdc4a712d13e4e01c852a9f1f245c7c4c4a713253dfe25389209edf21ac55b8dbc9e9327f429b89d09e8f263415f89d09e8726e44e184ed136d10f621e85609e5f4a844bb4ef7925212b44d94e659cca006469e4ef39e823b32773c4f1130133be16582c5029a33ba771c309058a3b8269ecd3d04a22692770d3d3131d3b369ba82409bbb37744fe4ea7939218b44e84e8d9ada26da73dc96b061a265269ec2511a7939be4d084f11321395e0c983389be308dc0c94de1857e260a1e7d49329460274153848d0db20f3c6f04deba1d227f477f8720901f062c4074dcfa7be3f426d5c55108aa16326cdc6f10a3234a26ccc1251ae3050c0bc4d5996960c34737887e9a9f1bdc5c94d25a7a61c8a68bd459133a256c72b89729a0f4f7401f4cf999aa33e44a34cfb93a643a47924cf98f3a27da67ac6351779331641c89d2993b060401f4c81875636542464c7d8c1218cc65a4b578c2a186c5ab4b9b8f822e6c4da4c3f88262fb634c8a0e818f208c4158a4f0f6a2b2c11f81a1018e08725c0d14109052c6e83689d113ba13a44d94ad18de22b4257dc6f10ec22b4638b871505d62b1251dc2d329292426a2c8ce890130e9c24646878d7620245ac829b16221b642fc8ba913ea1d544fb86ad0d0e1692404c80913ee24243aa87a0921324243588f0f13d524264fa84ed0b424ad4375883188c24202404c87d0dd614cc3568f0f20b91a1e2d092b50d762d643aa86eb1e1e14cc91b456182a60b6a228d4770d0d06260e681cb03fa06221c8c599164628a41908a2486e30ee41cf83d486b300fc5758d2e849f17f44c340d1855200844044017802e0aa401080e716de0274068824f1ae25402127c01700420aa4073809d16de35c400b821300420aa4073808f16de027412780d102ce006c1dc800717c636ac57d40d186b20344010861907760f64228803f02f607f49ae435980b2005c10982a900420d64310915f19fe0dc44044359802e008415480e7013a2dbc4ff42db8ac200642b2424f849e005c01082a901ce023c04e82db0426059c1db800703f62dbc1c8890906b227fa1c8c0170426008415480e7011e027416d8167076e001c0fd82f316de28ec3b189fe849f0084154801701ce023c04e80d105b60bcc5b7824f007e05ec0fe8d7126b9093e1cd83d308a24184a618413072106f620d852681a30aa404c80c182da2caa058d20d13e5005e15480c1016a2fb404c80d118fa005c22a84571a1a0c7c5c0401780420aa400b80c10166081c58d8bed013203440de8c7d0c42187c0588c3f216e1afc1918557280506f61798d5927b605ec0de803f06e60e6c1278ad1076e20c263ec0c1040e2c6c6b8801698a70edc1e94bed8182081c58d80170c420aa46cc8b2a9637027488c84892176105c81040c19636175c04e911902ce122481080c1082e082c85d4b1b802e188415480211636366481340138032004a58dc0170c42187c05882a9004205440b38153165602645c0803d16360f1c5f689ff158a42dc61fd26125b6302e2508ad897db054c9934b1b82a22e0431093db07360f4c22b89fe87231c6c34986950721094622f845d136d005e154801702ce2cac04c85d7016202d40108dab00ae4094a6c817b045600fc22b8413082a0944345871b15f727fca5b8ad7a4c20ebc24f8ad884a3005c154816716560084058809900ae409405a94d902f600fc22b85d7160a27fa00bc0b10552008458d8b2b04a22bec0b9816d160a2b5c68683b7086a005c1ed80b329b205ec01f83a713fd2b5e57d80b1055200840fd81cd03162b5a58dc0b105520084047809901a24f6c58d83d7076e34340608beb83f6545258dd3db0736459c01f81fd163502c615480210c322dc40588d0d07762bec1ec83d7013a023c9ed8439073e49ac59180c0816318641548021016205440b3804f16560ee404c83d907ae10445c0d167277a00fa5b8c18d03f607325adc3bb08a20f525abd51713e12c6e58481cd06e609340cc4b0980b201540fd81cd12120dca57dc2a900422cac1ec83d702da10448b39191007d2b5e0cc805900aa2b5a56cd4e5138909461548021163209440e68367165509461548b2b05521a4485d802102e6059c12880e68bd700642b0874e84a30084128818d0bd62f3422883d884a309440cc80592a022b5e1df8ad580120302558c6331cf62b3a550c6970d2632bc0c78fa4950b166430885be94df1c5420a8596947310e422285949423186c87f47ad84d21eb46b34a0b8c9a27c2474c45f13a5228e3b087170e2a227628e8d14907306e44c746f38c420a948be45e7841208bc7ef809f03b200fa2d4cdbd16a6505a2aec2d303de3dbc1a444e185a60c346468b0289b30b4c1a182151562505c00c898089931ab413b830d14d2131e6108b02871b40a4008812915d50db6377942a817f07e405f4079861a0db49a1406780ce01e41c684c913620064997801913f627cc29884c6899327e4a55850f0dde00649f98e491be247ac913811d15d50e3603c8067071a27d4a5589d907920e3403c879113e90e3603c8067071a3aa4a5592d4871b0e344ff441f92da10262558966876736a4135438d80f214c400c838d251e25dc23183b30c02479c4f743b3803227f432793d504ce09cc1d5895f144224a21c6c0790a1e284215ec135047501e603385310032) (ReplayFast.packedGroup 6 0x1c5a41ac62913551f7e3058ba88fab135c3b947cb843a086408a87d48cbf2ce432f8f768db71934573457d8eae004444e87168ac7032c85f4479807a060a0e2c0cb10c229dc79a416f8dce343a091c601178502ee588879c80370c8c129401598f2359a002c0050f95002e18682611475001e2309040800b002c0e28007000a006c00a812308f202ec36883d72a0240241d5875b0db6400205dc12308f2071400380051cb22a0470f885321ea2ec405d900b287e158c0e28007000a1f7c476829502dd158e2b180bb2016048c23c81c51cb2001c0028e1f287e214c42f8d0d17622a0487a8b9f0afa52b4a708f228afb001c00282b1107e08dc6704563824611e40e28e590176402c70f8bb1150243d4003800510a61f7c3d082a702df3c8c2be8e848177048c0e2800b000e001400d80151a1a158c37680bb071a40a440c8d0b226a3454452816f05f902ee2b181c51c3e2ec40918479150243d48d480bb1e0a0b6c25387cf10aa192c70b87a1173e3c8c367c1ef0f59158e00581c50436387c5d8812308f22a0487a8007000a396442986d3235230ec2b386530ac63c1425388551c2e1e849e88b9e8ac714642c893c10906123434a80db1a1511e600581c5000e001400d80150d1e1a2c50886b90d9e1adc36695012002086c28c886f1a16159c06d8590824707140058007000a3a445d8847f10a621440918621173e43d46688c3b20021aac3b1821b11e246a437484611ec1048e0038005038a002c23f88531d222ec46868bcd068611e487a8835024621ec54f902d04a63a142b1830919d6402a41ac6bb0d6e20d47914851838a002c23f8e91000e001400d80150db21b74a8086b70ec2400223cc007000a005431094828247001c00281c5001611fc4298e9117621b6431090f504d207bc091885508f220d69548c3a88ff284445e4479838a2a5498f4123868607140038005002a343407480e702b2048c0bc8a9518762d1c1868c210fca0d32005c1c5000e001400a8d0d179a229c8d4849f09463c1442a800b08f203a4910815902e652b49ca8f0f173e3c8c0538a6121ea07bc4788c3b04d2150c374830d169638cc1a64479800a001c0e288a72352002c25188550176097c15682a7055e2e7c74290f503de11fc30d8853033a1ebc58887bf08f111fe0e28007000a229c8d484a310aa0a6c79182a71d0a0abc1568b9f04be005400d849f1e0a3f3c83c80a711e211fc61d875b29a111fe2a18f78838b071434e868f000a001c005910b019602ec00a8d0d235233dc25084a9114e215423188f102de11fc61d85430c9e1ba4390887f160e340412f920301ce0274742416f813605bc071447fa216001400381c50d2a33dc8d484a1114e12a442a801500360e34231869d0d1e02ec6868107007e11fc1e98819201620d45b180e2906b020c04e8e85240629f441a82cf21c62e7c18e82c6903340a428c81db002111fe0028007001600546868393075611fc42980e704be3af21c6c4571b3907168858867000a001c00580bb002a34348d48cf7094212a44538855071a3a140e286c902e6216c07187bf14e50e360038005204236bc04e84e70a3223c4244900b0dca0eac5198852838b07147918b9f221646a42548855000e001425088a719ee219c00580bb002a3434364885b10ca2b843bf838d10a62144071815910de402c8dc8a3f061a1b9461d8019103121be28c848690a3020c53e8835059e21bc41f856320521bc467241c5973e442c8d484a910aa001c00284a1114e33dc433800b0176071414b828d21ea3a14364885b16222b841c6879d10a50e360038005071a283c754900b09ce3f7447841c5a21646a42548855000e001425088a719ee219c00580bb002a34345e680e901ce094c0ac809d06123a1436488650efe0d2c8dc834d059e21bc0f681ef107e0e3428c86f110a2120c38d81c5074e07643214867800e001400a8d0d04be219c5cf8279050a3a1442a80e7235202749984867800e00144338851000e001400a8d0d235233dc2548b6f10a9219e12f8007000a0054686828710aa03a40b98cf68177219c5d880bb221618043e540bb90ce2ec42fc8007000a006c00a8d0d001617ec301929d10a20f5c8af83ab298e229c05d954a90cf001c0028bed10ce1ae42fc8007000a006c36980150db61d6ca804bed800a001c00d85f92352005425083d70016229c30383ab253916e671887671d120a8436e438d8756006c027805300a200542dc8ea90a32428447883d707a612348d486950bf2184430f861b08920e344548bb1001643d48858c3b173e07bc37485430ca6328464745b9875642b45f683ab217216e401d803d0c760d642e2861f0306298c41f45b9875616e285cc3ab215b14842dc50a18a32283a77bc76d0dad104677b89dc8593104420b859285870b2434b82c28fbb145c3ee507f840e441283dcd19037941e635c85991c5241be87785f2a0d3008c1ed4f458d221a3c04f8f44a0cb105c11993770902149a830c97f094e245282fd02500ae38040bac58d0b2a049c0ba465b87c2196c3124ae595ca1b2281bc465074a122c01685c4a03f0a7499b4ff391de00644854fdf8dca3f7a7f3c53b0a663f7e4bc801912d53f2637a951e9f8b25c44bc92c70ca614dc37487209f7f106445245b78b6e492a65accb526dd33ae3198cea9f3b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a8b7c2a722dd49be1bb837d03c207fa936c559000949ae108804ea4c74afc24152598882054c00240b7816e013a8ddc297237516d62da848a982b305471d52538ec21e8291ac763093e277c54f898e828b051c0a2825ca44f17ec32a92f70ced1f5643890590fa9488625189bea42f254c4a68961129225444a792118a8613c48534d6d9ada26545ef896aa41b21c4903cb070d91480e23089c2a40305540024b1f963e471a6b0c62b03de348c3048ca90ca21a0427a8d60a3f70a4457c51c783de18240ce488d855a2b0219ec05700b20cf2365d1bd12c1080e31091bd12c2470c8e389b522be532c3b191fb1d221b64347888d0042080c02b8b350d96120a446c621237a25844e291c3111947ee8de89610c42470c15791e5925647944ef51ef9256479625389c4a38f11b431091bd12c23cac8e1c761299546f6029898ea36f0c2460351758d5e3f8284bd215055e1cc48db82bf0a4a425c388875522ea1bc4a4986912379053616582c5029a0cfa8dec2af0c42008459a805700b20cfc81393ad058d2cd659a9024a36f1aeca4951b3855e1cc2529c6531551213e4128627109e294a8d4cd190e2d468690b89b8a33f0cc41978004a30f111461982daa2eb0afc05c9175138e127c4db5175857e149405c876315d21e1c20d82e322ea0c2418e8317258e461c22f919f13be276478386531c06426a8cfc0b9095a02e422f82bf0a4a1d8c574878708360b8c8ba831d230e467c49585371979467e15f85250ec633fa8c3c9d7095a33fc49151858a6e42a28bec2c72366048401f515da216121c73a8095812a013a8a9c483090e0e9c744913b058d453e2828d4e83870b4c0e1513fa51e41726f5cdeb13dd44a62cc8b790b8210647ca48ab8d6622aa88fd43702ed444619383250009443e1dc839d07a1443649284a9137d442e87691a0812f025c0275105828a163a87bd3e321eb119c8f350f3813e146c243446788ce119402750f18c66434a877cac50b1a1c5420a8642896312c49e150eb94be15e41e950c7a56a3102599c61316653f3e7e789c8a17b1bfc4fe50bb8a6e26a285cc9e913aa14dc4e450ad82a6409a83cc31b058906b62f681ad0bed410618d8004a06705448134eb982563ae468c502d807e149c0fe932a838f005c0e3500b8bde0ce4335446988d611a402750019c0e1c827e7c60713992cce2cc9104838f071c9f186b90c2e2b6a0e3c1c7101a106420d8fcf1666013a56dc76315b53f7632789f29f9f025c233848a96671194241480d853a37e48b38d06838f1864348820b0d36203434e829d073a2a2c7e7864303b2190c0fe81c7031a0ee48e885ed166619ac00c83ee9f9f106c7c4c69d09053de620c848a9eef26d427889d29e6b26c427889ce9e47150c4e848b7916e35ea782c765114a0dda750c3ff18513a1600c89b69c6727e463189fa9a1f1d745554cb1938626dc7a1891b12a224dc3728b9d196222ea67bc9c90c1224e2677c9e70c122512675c9bf124a129c4ec4ce58ebe4c2a670c9ab0c0e26ba66ec6950906121c1d3809f007d328685f887c94d729ac3644c798012471a623c09d10dd30ee22f908097db446c810478b843a086408a878a979b268c00c899492030ccc19a890100092ec6408886a973f0a8c010861f02fe3c6ca6e8b790d22082c1cf880c96c7146438c4b398c3a52da561c61f16592af628c886f0906020c1c98abc953f1bc45688aeb0a3e0bb438c48f192f225a46908aa8914f0a84a60489d8c3611fc1d58a111cb22acc1ed8585141e123434c8cdc911325cc4b785fb12e1217e4928cff12811d0e46788d319fe240a366d2290e9611143a6468385422b022f3c6ab0d061d0c39242218de20b2a029c5e700a61d543b1876100a20824174885f137e264c4e286cd044226ec1849215012e08bc152828f126e348481a4867851e08ba42fc85f0d9b1b342f382e908ce025c62381811592121a366c0510d99217e02987610eaa22242f3805105d21bc443382210612217c446c9df094e24aa444c5e700a61d540dc887b209240cc7268ac28443179c10482e90de2222403894390441217e70192150d5a08242338097045e088415288fb090e03b4273927d10be129c492485f8dce1ab4648887d1106204c3bf885f1272118425f485fa06a3a8449047438dd2194c4e6473383b206122f3c0510bce1b3602987612429179e029873310be298c3aa87630ec2082417486f117ca0b2c0a686cd045e179c758841927e51b3610482cb029a0a3c55986d10d9a33bc19f91fb00b2530c3a186990bde40923a1c483090e10642fa473390be298c02987550ec61d84028820905d21bc401e80390e86179c5f282cb0e4e008c14786d10d9a040423193f3067e454c02c87330d95217e029875504120ba4378887b1119014e17486f10e32217c029801910f7143c0dc485f85d21bc438b87190836214c1048729007e423c038910e8e5300e4095822080a70ba4378871904122232028c20905d20a9c7aa822f057e02640478726809f014c028804f00091c9e10482e90de2217a341c7290d061c9a433c7550ec61d8417489971346219c1538f55057e26444ca853708be1ba4787899b1cbe1aac71648678ec6245c3b187611f12265a42fd13f17c92156700950090a70ba437887170e322bac090908e90a318cc6c4483f85f2) (ReplayFast.packedGroup 6 0x18fc92580931d7614142b2801901fe4ad416780831fce1a2c8f585b902523a241e18307055e074c7cb4fe7957e1b64852825f1fa1376e167801901fe084495a883908da12cc2b283af1fce1c044358ab7226d0c0638088730e5a21c466a8019096627dc4f88ddb13d219342fd8cdf060234ca89bd2b5245e2b6489b904f13d144de380887110e621ac66a8c19193e1cb455b904f13ee27c486fcddb19be489c0fc504f8a7644fa7f3c21101fe006441c8efb88da12cc2b280bf93ea279c4f785fb13fa0ebc95a8ad9192221fc43e8cd51832379c2d39303017d32ee34d8cbb10f5377696c8913129209dc4b24dbd929a0c344b04d7992da3f9c4b44ae99d76492c282917681ff185c35c86d30e620aac108801901fe1db22d4c9a312c2377451e446b8dee35e207fc0ff10721cc414c82ab04be3e1c8d984630032159475d924b0a0a020c74493d909c6137437b8531131e36f443f87c126fd03fe41c87310556084430b86b90da6118c00c8ae90b52001423585ed0772013c07f8efb0a0a15549314efb80321b4c108876c9b6b41844c145a9877617c40da83d908aa1db2235c6931f0e46cc00285a908d52ba641c86170d721b4c39882ab1f0e46cc108801900b2063486f86930eda16a62318ebb2496141474491e888d721ec34d86930422006439882ab053246cca188f8708c6159407f846b0a6205546da82cd2856120c27385a9131d20e641c82af0e62029a41cd137014e00640dc821115d2296441c904f13192ba6574876724292ba657480a688d711ac00480571df5413e827897ea26f3e1c053488f86fa0dd40a3888e842344dc10880a7003206e42b288571d220a6c7708d2112fa25fc4c789891c6e313a9c2d035126d3e1e35c8f86a26f084400c81b9243d432e25689829ab33d844a3487b8b3a013a1b6c03b1a324bd2108c21127e50bf609481d704560bf2108c21106da3922108d3f326fa1d8443d850f0dde0842547c6af1ab121ee1ce804e8acb2a3c00c928f25e621ec28a904900a61b7c15f8463090639241c991eb010603ec86585650dce080a2b2c5650dce251c4fb89e904ea18a4721c6091c85432e1d68aeb226d412637389a28acb1b9c4b0421188c600640818211209239ac2b290cb05994df610d82be951f4dec84b933b151d4d2643c8b1d0d460cc4002533b8eaa387a84bc6e326752a3e8ab80530dd6254c36f937b0d6e1d5403b896b143e26549a489cb0c9a425c5478938a12f1d5435b8a809e9744c4564863d1e950bb654f9097226101de106832d118a1d2c2228c332212325c16682ed00ee041a547ca8f1cb227229bdc6e70dd6274a624c6b3133a256c4e6894121f242fc66687c9105e27dc11d85cd0dda1d5462453778ec22a7a9b7cd8112594dae4178d66a6cb27649298972a6bb360449953258d66554a736c6b30b9225344b08e6d26494d5e13a86af09c14d5651f8c7d10e12ec65d884bea69f537c4d04197832e24aa113d34d122e089c488534da69a09ec13b8932a69b2534140892ca6931bac4e6533b8dd6274283dc96d127636044ec4e35a92241ec71a5335a7ce248a998c9af126a26b46c08966a653384439152f9993e1e6296cd2f926522532898c6f1226144be96c897c87c30f84897532f93461ab44c94d0b9a161b5a996c9e10d6226ea990c9590d62254298fc46d2429371e63b8dc6a63714744524e358e2e342471a53198a8625fa85dd0bb134d4c5e4e5845f13594c364e4845f13554c1649c845f12694c064b4846112d53a2e4e2846113a50206040804e9b6b3a2c6da52fd8e96055465148e991d226d297dc2a5045d4bde69e879a9daf26f42a189ca96c33b5c4e44a7b8dea1adc3ae8b608e4f082417486f114f60b2c038811d0e4d4bb61c98cd6a5c307545624dfd8dca2b844098703097e0b3c07682c296432c846fe517d883600b48be52c38eb21afc376882117f6454693a874a964324b413f890f1c16382412f80cb02e645443b2875f128a25049708947126224dc6d082cf05c20b7c590868f0d8224fc3298efd127a4b0c49c854318c613c48858934a587251c4a0893f1dfa24f4754940a9643032c4968e0b04be382413f91510eca25144a0875f128e24c4970890f041a24dc0b98da1059e2c8416f82e117f645cc05982cd020e370c4358ab717ee14c4aa1804e96431bdc49c8b212019368610683731b4200e416182c50d161bdc5fd91730166041a6d0c20d22f6368412a5151921e05cc970837b06ee07b497081d303fe3e9c8bd92c3128e1afc8a8874aa5870b3c970894112620834171933d128a24fc37086010ca64b0a975c4a1126d4b8618b8930a57f1afc8298d41257d4b7e35f83230dda20846a0874b0aae078c002506fa0de17b2968c2f323531d9438e48038842200a0dec719037a1c5a17dc2fb23514afe2ab80049c1b2544706853b0032258295dca9f12954abe35b87551cb14ab655b8c4e9cff026473f51638b3205fc0998aeb0e1e458a954c76111464a7417d8aea9c6b1c5471a87168417082c02752a3a5520be417d8aeb25454aa6376875725394a8604c92a0a5472b1400852a1851a08ba832d0650e354a7638b87190c7a2b120b2c63d02c94a0ea81887ea4db155c9365281854e00c293ec6ed115149ee376875524f321e48c3874aa4eb111416d52718d1a1a4470e45cf8b9e)) (q (ReplayFast.packedGroup 6 0x4fc3c140b380a20ab41a18f09006227ac06180b312e60f3c66889f70dd207d442f94e704c6278c4df846118ee06720fac051055a1d9c0fa89e308fe0daa0fac0510ec627d41e782ad018600c44f580b312e633444fb86e906863c2447f84c71282098c2ff819d16222b843df84731f961e2a0cec5ff0f5e1f24417887d033a04fc32f81f4898f00c44f585a100a21d8c4fa876713b213b415683cf19a227dc37482151e121884a4986910d1626fc2308ce918ee1e6c184887d102a4ee4a8c83691f85068613185ff034110be16e881b294e465c1be43cf80a20ab41e7861b08fe38c41b543cf80a20ab466889f7137e150c01889eb12b6005c4a086e91e12278c2ff92368167014401788f513c600c44f5915f128217fc02882ad0d762b044fa86e51e1227dc4df8543246d0146059805122be25ca0aec6e508be3d44664405180a2273411b80b3292626fc35b890913ed01460598cff00a21be44ce8f09006223fc00c80a713ee1db46d78ebb12b6020c00540b380a2267478480b312e6131c00c86b7139a1b940ae84e709e226bc1e7895b137e0b4c2308aec82bb2504028899d016625cc0ae8309098e00644e686e513121bd435b8f09085e256c1048687135e117c7a88b3d199110be13491cc82bb01440598973133a3c240ae895b05a630d20aec051098e00644e686e50d6e02cc4b9898912822674784803113d623fc153820914c21b644ec85f909da05747e3822f22de10ba0aec209003200ec1fa815d059e08bc217c08f22790576134870310e221dc60c877f1ace17441a5842f02b91a1e15382092946179e04e88c2898f250401880b312e62674134898900a23c2447f89f728b2179c30d84c712b60a9ca518eb508fe1a341d489bf135e029c2df89cd0c4e4842263c4c71c95179e05989f7128200c44f58973133a278c34287e0816726244a0805111ea02cc4ad85e705361a1c609c6f511ba0cb43ad88791b4e15642ab8ede8d0f278c4ce82d3006227ac2ff913713ed179e059895b00a21be414d86bb128226744ec85e7139a006477b45e784ea0b4c372849989da31ba059c8f513c60a6c35d8031166e26fc05989cd09321a1c4ec44998062014437c89bf05361aec59b80b3139a25044f588f513c617fc7848a6113ee150c593913e81674ecc0534051937e27d4028899d1e1200c44f580b3135e4994053849f139a27649b28761217e098478487c9105e2d1c11f94cb0932304a059c03101661aec14d87a124a61b643aa85f924763c242b29236816702cc4f18215133a00c44f580c312e6179c67f885f043617fc4e684611892333435b89f690f71ba47f045e78eaa27dca2c90de81672674784803113d6284430d88f50f224abc804897328b227dc91d8c230bcd00c64df80b310ae00c44fa876113b2127c4d78e9122ee0a6c4b9910113c606e674083ab0e1a2bac04d848c806300c44fb86e110f6215c4df9177042a06e461086151f2e52bca2c93471a2e462e24b8724a2ef3c3c4ad487b816600c437c88570eda26744fb89bf0c2a3c3ca57895b1312516443d41b9935e2674438803112b60b4c66481b890f74d1c43d8c171399440601889af22ee27d44fb89bf2202437e10890de986b058461a87bca2ef2674059803113ee08544c489bf0df21b84169876d10f627342a1917712e64d1c5a551778b4252bc2fc91379b7232d243dc03113ee3e5c47f84631d761bdc0418091001621ec9d4897281671e840188fe70166097c15388ff1f2e27dc4b99101133a256c64689f5137e26249be90df99d22732827c26119193f9e35c8e1680a3256c0288988806300c470f4d0d863a0dda059c6150db900c600c89cd137e1ae43ae87550eb626744fa89d90dca13b44c48d0d053602cc01885f913c61a1c4ad8b9d1b7232da686c973139a27d44ec84ed0dca0dac68688710f823c3c7af895a9a1b2e74381895b059e0a9c7aa40b38dea2374106832d0322095c05980b5231634348ce91bf0bd9323658182d319192d7e9418b5e99b7055466d4f099e123e5e77d89f69e133c244f586b1137d3c2606589f30c2a01f435094990db20a6c6754efb8d5a26fa0dcc9cd037226226edc4a7137d3646231911b0906121c8f583a70be92d0604e8f70907341549b543c393ae19644ef43018c42084441c92b501fe00642b283c304be0abc15282ab0532429496383011d76492c28280831d120e4c56c91eb16821bdc6e74301842203fc00c83c30532549c15290a5055e065c1558839256a11b42b283af0eda50c456c80ad06024d3ca6543c38db220e407f83c30422376c00c8ad9245e0ebc95a846d096615943458d9109ce1bfc438887310d6335460c8c9f0e5a2adc82789f713e2437c4f44ddb8032084477d4d9188c6338e241848723d616e61ce807180e2013a2c1c4a7032d0c061698bdf06010f0e1e188391d76492c28286dd0db21a4434586bb285647ac038858327ba16e48fe45839072492c28291eb23f23aec2318e890866136c2c18ce2838754b40e195488867212421980211b212d0695a8b408787006410880ff1072376c9258ad9245e0e4c95a856507862d064fe89e713ea4c244f785fb019a2d0424d8f088787084431f88391bb6492c0498ebb0106141416792b501fe00642b28fe70d1650ac8f5807107863f1c2dcc3a1009d0f0e41c8ddb0422) (ReplayFast.packedGroup 6 0x2a5643c8981130e2a544c6876119fd2a564bd82af11be2a544c793b929fe527c4b1927112fe252c23084d490f3261c43c80a68f2b26343b68795277121e600c82af0422263423f93b88faf1aec10887d713061d8472c47d79302261c4c489310c0607bc32986a31102327c33f84490c3623d41d590688d47381c29b86ab27f1156e4c389890bf616844c692ef20ea32dc51f42c182e60a4c1bd40bd8dda02f4454898505823cec4c3897f0d6200644c08461131217ec314915717e10b0605e926d0582156c4c5897f0952245422a90b68ab71bb43ab8fbd0d6e460a19bcd6f12f90b063768757058249b488886690e9d0b0693686bd163a0b0205ec7570dda455c4bd8879131625fc4c4855b24da0cdc224845508ae438c05e92a30d46261c35e86110b321d345ae81470c7a2b142c840bda4da262c4c487570dda261430386290fae1af405e8ca312c6192c1368f208faf438c4c589870cd239748f08ca6866f156c936887912fe26244c5897b0eae1bb48ab8337130a18a43eb89870c9a1a8c72e8a2304be09b44988963040e1634877851d107e05ec7ca47d7930a2624314898b12f61d5c37680bd243d0cde936897b0eae1bb48ab92a30d46261c35e8611017a16643a68337028e164c28f851d0e8b2bac5ae46a3929609e400c898108c22e9a2adc879131625ec4bf89890032260423087570dda455c3a2855b0d46258c4c3826d174d1d1643c898b12f625fc4c487570dda1f5c4988745130a18a48538333243f258c908c26d1881429e4c58d93130e3974136827912c6252c35f903e9cbb26244c2898b0196429c5134745926200644c084610eae1bb48ab92a3129609e43a28d931cb91d163a387450e7639765d389868faf21e44c5897b12fe262400c898108c2032c8ab82830fad02f635e815724da2c7405e48798eae1c7c43c8985254653444a5487993121adc00c89810eae455c43c8fc10f9e49b4199897f12c611849088e5d1c3e18844c38d811261484637686b70eae1684a488a612307342c90f48798b421d5c37692111a3221e4a4887191a2a298420a8f1090f3146435b87570dda460c43c8962a30714644be8757230548463ab86ed0e2a14644be921112c6460e3d09182a4231bb43ab87150a321adc11b88798d9a387c00c898112fa117c4c486b722ae261c80c8d8110f224c43108e5ca3fb063c36080f704b947ce10582329ed33da442851e986460a441ba4c4788ce311a8dfc65d0e4134461878d10a33b09e48c2ca2715c628fa1c8c6130722412a8abd15700324bca05dc0bb10b545de936874ca2df25bc3038972a2bb16749ed515583020ea48e051479c223f8289fc487041e024236fc98b13e61bdc4e786f513f627047f092f110fe118436f879aa27b374425b86fe9f831d543768fc0a26f119c34f44e184c6138226ac6b3292d08a66ee8228840b1b84102426f8e3e135203bc01900ed031e13780c6a09b4bbc82651018e3e44fa32fc6ab0cbd002e357800a8e83032c3a04079819601e2641d28d190543ee9469510994b1be4652453f8d5e14fa86fd28d29e1429e2fd8f8a9a2f3e5c68b455d84ea15721c5c14f07151df6301877ca01b082ca0e4a538d56294a28dc4670a353f86356900c9f97387c4ff40fd81fa47ca73ac469267d068623181a097db081c9504aa988c62fb2520c6ad1551083e2328e7481ef2904052404f81ee013a07ec0fd009d0236046804e81230244027408f811e013a081c103009d01ce039804e80ff01fc027407580ea013a052c20f009d01ee03d804e8013002405241078012041a7e1c919123a33244944f3f92723c262788934921324246bd4ee789e225f275ace6f13293a7e51586c90c0a2502711c467141d28be0108a2e99d700c46754deba50a3d246f54dbd806224926d3d551139535be251897e99a349cc4fe4ccd9b7a2522624c9bd0c0624da61ac75d1c45146e28d915c984735bc48b893304de2592576c54312d20c344c94241a58e43a48998aed13fa25e44da89a313a624ac4e280ad1ade13c41208e9f0dfd2bb657686530e4621f44408ae1193e2d543018ae71b4a2654869899096ab251449a90d312712bb64f78971133626b48fb8ed7214d205687482a1051e3b844c792c7131a2054484cee712f9217e8fb89ac902b4a4c5aa43cf86fa0f3c1bb47e18c0624e2164c0191316077e70f88570ed9069e0b9858e80df1f848b382ef0d7e0954594836703be45ec93692bf235a069c3a782c90d261a546198edf1e7e01bc11847e18d7e09541ba81df045a069c8cb478b807222a4575817d0c3e1a4c2e0478388360ddc1ba812703aa00fa0c4c5690a66062491d468785e6071c38b44c78dda1ec420d8716879f07848cb436b8dda02743d8829f22aa43ec56441a181361444243419d94e612220c4c019139902ce04e936080a313b48c2403180623c2402882ad0166273400c8565031225cc35d8ec70db217e491d92368313014405989cd0062029c156847f13c606844ad89eb08c608dc0ce81f512821884a4986910d1600840c494d9228e26240d3951883eb098c2ff8e3c833b014405989cd0062029c0d0895b0aca06720d0c463055a2fb445c809d05de2c620cec051055a00c405989cd014e11fc4f1801913ee3c244f580c311fe06741808940833b21f441787c90f5e098c2ff81a10cbe))) (q (q (ReplayFast.packedGroup 6 0x31c08282298b32183c23390e0820b11644bd83fd122a04144a580c711be1a8c30b8c8b131a08a4a4c8a59131e258c264897e845311640828c8b131a1a8c4a583fd12f612644c184d922be08a2645c0c70d46185c1fe89150d7225fc80484a713051a8e49889850d4620ac3ce89888d4704144a583fd122a11644bd827715961a8c4c6941104311a8e1fe80c70d7218548048db488b3031c64580c70d721a8c22c8c27855635da22cc0c70d721a8c3078add07fa0414011860f07560f5c1ed83bb08b11a8e4c480c7165e26144988609131a18cc977849919710ff606383fd09d70a6c74843fd818e46cc4988105129612644b1826310ae13ac063885712f6387c3b0875513060ff44c741b98372387a275c98d25de1a8a1fec963018e46cc49881051296098c10889811c0e14dc6134105818e3c3c08280c71b6a262482682a112f60a9449890690ec2263c5519445130904166da904d05420a9412f84eb131a2274498897b131207bc8ab891512c6126446f898520ea18249cd887310ee327c3bf81051852057c213815b14b612641fe88a082b70c2c0ad834ca09b3a4406344eb89d6031a80ac46709113b3610386b90d3e35be2ce80969607119c2414499818e2c0c24c84eb8c2a31fa24cc0c71606296449884991d9a25fa24cc94b1ade031c24c897d09d62c0c52c8ec7131241a43b0898f1546511a766c49912fa13ac5818ec7131a5044063894b12f626248ab88df26aa26143079499131e1ab47668d11202a3aa44c0501589ee13d4520865714b53b3624c897d09d62c0c763897b1ade245413b84e710fe390e3e08c809adf13ac5818ec712f6031c4c49157236652bc92989310c1e26349aa8984960713ac24c897d11be258c3ca87610eb61d9c4c6898f1dc225ec581894b0016020c75d898112fe31a67f78c169607031c24c897d09d63e1c49889630f2a1d6c4c786af0ece25ec7708989113a40d44c247959c3e031a275c4eb131113be1c985aa89d7260c634898f09de1e5427d84eb160513be27e84ef160531a6063898300322604276933b13191e56063879512f631a44c68c8b8ec6387a634cc690f2a25ec4c1849912fa13b44c08463126212644be84e7018e3a4450784870906097c150898520ea020c1c98e43129531a63ca897b018e2cbe1558e908f2b260c83080c7093225f4748825f06861c7c8d9829b1262258c77081ef0d5e1e54634844b0cae2cbc4408c9f0cfe19f430486271d022612634c8df14b51e565e295030fc9126623684990ad213a43ca93128933031c35c898322ae12644c486151e1e402463f94991f0e229c4c6896318463b844c786af12fe4dd4634887f18423b32634c9630d5e25ec46f8d11191628d444887d496071e544c64499818e18544c180c7093225ec57ec7671c3d126606386b92012263427889810032263c4bf86ad09fe252c8ab88df093252bc48a82771312173c438887f16063f5454ac54b15f9173e4a587c129f9126627889810032263c1a1894b11be258c77086af209d031e54a80c70c3612647188d6f130512662e7898309325082351d41118dd173e06388f512c625ec4c486a3126209a44c3861b22ae52642e74a95922a126419b45cfa64a263a24cc0c70932173c14a847e8faf186c59645cf930e031c54a89890fae1d6c4c786530ec2173c4988603113a41323ebc9870b9e24c424c8a951312180c3d08b170fae263c834864d20991f5e0638499162e261c2e789311312180c4bd86530fae413254ac4990b9e031c47a83ab0c36008c63f847987b60f5c21a84598756530c22c84790b8d12660638499152a11fc1d5861b156630fe1ed83d7086a530c22c8c3f16592a5624c889d018d12664c385cf126226243018963018e252c24c898f0ca6316c4bd8a95004638641d5861b0ec60f6c80a898d089218ac6344a95952a031a24cc5cf1262258c4a582630032260485387550eba1d6c4c692ef1306504424c50a7818e38665088e588b9f25fc70c90a7055e2454155897b130e258c35980c70c3a2624253898322ae52644c78ee10ca6173a853c47f018d3866a7f80c6957b41fc618855b8b36025a063ce1912f6031c55e86b7130a429c3aa855b160a252a853cabd0d6e2a040634e19818e386455e50698eb61adc3768d0a818f26240639069130d031e4c38985126217fc55e86b70eba00bc48a89891626252c61a879d12c61acc0635001851e3bda71ac2991ded2af64c393b9131a1e544c393b9131a263c4c48653130a17ec35584b3157a260c29b93b120012af671a85190ec22af4347868b10de120c38c87150252076c8b24abd930e38d455e87610da626244c3862120d12af63b08985214e252c7df8ec91582342c12f82ab0d2a2af44984fbf8ec21464347868b09061c647df8714a14f1d847b28f958542452a72ecc0514a538d64c3897d014e3974053898112fa38d44c684f125de261c4c2898920ea4e6c2fd8cb69c6b1adc05389870eaa1bb44c480bd1f2a41a4a1d8e34a0d31934a474f9593061adc446912e9cbb260422f898f1c0e263c35589851ce226226b7d421152b0ab423f479584222602351c2af0f2a1a8c35b87550dad1e563ca898f10f31adca494795952a0abc4c3871f0f291a8e54a8983055e1a8c23f94208d47261c4c7887913022a544c186a310fe30644c481b31309) (ReplayFast.packedGroup 6 0x120c2448d5d010602440388ddd2032373c30d85c69b9f1a6c3498627005a2bac4d082cb1b9d40663468af1133e166c34c8489012201c42418d5d0d361a4c2d886d9056205f456483070596031a578c3ab0b361a642448091122e12a44c94235846a06045788489045e0e9410542358462406411a4bcd8a6614ec5e644798756186c23c509f8dee0afc35c84630d3d422637486570a8e4f52510c019134628844b28c7f0c3608449a74a21846e422443f8a211325422600c89a32112014c86f50898032268c4d08cc78dc243ea510c0a7198e492c4cb8a2120d3129c48b4cc799aa08dc4cd80191346029c1c9906909ce1204282850f132e268429d86e107560e744cc820b21f621f45708703059e4bec6638932a0d3029c231839d20cb025c2435037a4d6299a433c20710cd406634d903704153d1656482f90a462b2457581811e8a08cc34d820b1f7b0e942e24f45959206042918aeb09023d122dac6f11e9608242da8ac90a1e1c340c0906504663d162ad85c48b6b08243788f4b08ce298c575863b0ede027c7a288070b6a4712468c03d0c76234278ac6e914c129e653c8d1294c31c7c5304ecb809e0b2a736c4ad1b7937f677e9355127d33664fe89a313d227dc9aa8946905b4b1c84486850eee3cfc75a885f03de2d444168bc28eef33644b2892f12e24e343bb86da99b337f4a2b830d19b253526fec6850c5654c266bc30d189d047608e814a982743a4547458b93fa25dc66886af0b1529864a68959129243e47364a25a58e31c4124477d9bce12e46e8436386c6186ca4c475ba6ee031a39ec62b0ef91b36732879a8797041c9354363818e1d6c35b86d706c64a0c366926d0cc61cf43a385570ab200641e58a2514c22acc10482c5059a3f1c17391ab020e115c2cb83bf21d5289638f83cb1cca4a0c366926d0cc6304c5128dfd0aca25245f0c95926de256a1e5ca2506c64a0c366873d0e8e427c83483cb12b6335c4af43cb8eb652645308209058a0b9417390ed07963c42512c75b0d6e1b5c12f94990bf24a0c366926d0cc6192c84f801917c2116c69e8e3d105e031c6098a2528292f860638be1042a1d6c35b86d71bfa0d8c94186cd24da198c2b2909f1826484c1588f6100612f8684f94990bf237f494186cd24da198c2b28019127e24dc49c89410d62118478a4b4d95a2031a3c4c96b09e2259a39ac2cf058a031a1b1c3630e0b287c0634363a5061b349368663186a484c3ad86b70dae52642fc8fbd0f123d942b281e30e7a1d1c2ac864b00321c7c95a863f018e008c5a6869d24d61cd41b1803b02e24e4a1b1c107042e3b2c161845707360b3c1b1859707a6122427383b11cca1e644268a7710d61c146b54b4d858a0b34170810715eb01fc5f04a25a60211846b389ca8d9b1d6c35b9237018e489c94181e915ea1b34a4c85f91bfa1d6c70f86b70dae427c38f832d06622bec83485652032484c1588a250c4e399422a8a3901be4e7c1e94af5a93217e46fe875b1c3e1adc36b92272506192c84f80c7065a2bd4198856508aa28e4221858d02ea037c2738b5900620f4c1c98b4d2489489e3ad86b7244d0f2e2bc83cb16054a0e35b875b018e49ce37a8bdb0e920cbc93652638dda3e8c97e852f000948de7e480c6a13f427c0638c138eb61bd41968c13118a0a6c2ac8557214d41a628c86ed0eb62d8c83486b70dae366c06dd135091a036c537509fa46e278c4b78565018e427c4f08d811bfa24f291bc019139211844dd52278e9a328e37a80c68d9b014c3ad86b71eca2c5c37686cd24da328c3ca8668a43f18ac36d50a78dea0834a839108a13f1d6c37a9349213e49b26fec6212931335e4a885a10df2335c852895926420064a4c89530c4241c4230892d1296006437189530bf61d6c35b863311ae429c4a6831d1f921734298882f1bfa2b8427a84f705b21c02853c5fb0c6643740f789492a1a34ea66bc6152932335c925895308c2258435686e12122429a66bc9610d72185456e894d0b420e4c66b892d22be0c046668ce912a547ae15f894f21a6254a8f0cbfd18d731ac520518389da20c2466c0c3054e3d3446651658dee47aa5a0c2a3168144be95280e6a2230c3ca9550ef851a372a871c09101cd374e27b8dd2a19743b475f50a798ee21f452047e985aa032c5df8c751106044c3f45061865603f2826c2bf018d18b6316951c86430e9c244431f863e0c840024ff5a4da1d3a0a5ca930296041a7d5c6b9014e34f43508ff49c0f259c869896a9b6b1ae405386b71d2a27c44f7885f0d0a3b5c8544d8b8d1e120a5d0c75f1741322e233848698af186400946a38c26004a2e7c267027d132613382d71b9a2b9224cce9312fd0cde2a4830f0e49041682b86c8818f041462b898d09324bbc35190750dfe21c4063833712c613ac48a861512fa132470f876718fe173c4bd4c57818e13243cac7611c3d1a8e19b8963020a25f447a89150d461e543b090ca8d470cdc4b188f5122a04144be86a32195237e30a86b918ae387a351d2ef131a0cdc4b188f5122a031c30a810512fa126435c88bd18fe3b1c12f894b2822362a22cc29529810cde19b8615018d0cde22c8915020a0cda22cc0c70d7211644a584d9854e1b6222cc0c70d7211644c6900909930414a114459818e215c37c92ef042a12644bd94111f550ff626590ec820b)) (q (ReplayFast.packedGroup 6 0x64c0ad8d8321f2265a0c9c62b2451056e7669153245213642f8811b02b607cc325819309d648520c9c6f91d2243d414a88df133200643ce8193105221cc6c441f3a45217c408d86f909b21ae48a98ecd0c9607cc00c89a3209a3a4487a9245054218fc659898f19f20d6c4388c5883e717c408d91530c9615940c9929312f243e44b2419393a643e44ca415b8aca251c499862b0032343c49c9293125d046e2f884d92452454c2b2811b128e24ec00c8939254224bc27584a7121d046e2f8922909b21ae43258565048a2ab40ad8f0f023625549aa89d5018e43447138192823717c4914862b048a2ab400c815b10aa136478785f124520d0c766864b0aca224418581f30b3238a471d91f910ba0f14071811b1ae107ce2f88565155a006426c864b061638a41dd83b9093e25f40f986f524d60b32448c56526aa18247488f0f119a4a4c4a948558be248a437c84d90aca43d478792b506164d544a984ed0c1232e2185c9c9252625ba0adc245155a00641a185f12452454c611802302b62154328830a82b717c40118343048a308c5568019245207bc2b288f312da271c48f86510d6a118442a84f509ee1e6c3f2815b14b50c2e0f784ed09fa13ec7f9896b1d1a2ef43c9830b178a22443f24855a45217c426c86b91d9a159406386f510aa3dcc828c4a712253dce00c8f6b8d6a129c48e862b2305215600c864b12da271c48f8bb30d6a1184056887118422d247b983090ea614c442a8f3d87621272713c6f500b2015416d8f3c955b17c41a186f909b21f3e3b68e1e848b17c41a186f909b23b34122876d1ed5091626c8ecd0f9e0ccc19a80052246091474847cf994613643258ecd09d6008c35c87530f9e1a6c5568b671c4d2ab634d86b904ba179442a47cf8d72192c84e8b6923be031a2f8c4d922a63b343258d590f9e17c45564f2981fa031a2f8c5f113ba13aca164b1f920246b2556d1531ab21f3c6c189fd1e52454c76684d90d722ab44d18203128e13ac49582812452008c748828f08f232cc58f879c9ab3006410889fc8f9f136435c91531d9a1f3c745846111ca27423e7cecd09b21ae482888e50f9e48a48a985651a42080c6ac8cb28f9f136435c91531d9a192c2cc8e2907760ee43e782030d9608544c78e3b0de249ac1d4869f25b301fc89a82ca8f9f1ae43e78cdb1f81414626c905121ea2412828c9770d6a277426c86b90aca129c828949312514afe35a8f5125654a8631592938d6a460a36ad42d13b917c635c87cf1f821d5419981550daa001412284410be1361e3158d86a48b0ab436c5227938a25e469092c89c4f0b3406344d9a2a648a450584d921be1adc76688e489b348a48a98a0b0c96389c87c84d89c4f193491444d9a452454c5058363151213644918675894e26f226cd22922a6282c35b84d9292619d226cd22922a6282c35b8ecd09b241c233ac93f24524a4c8a98a0b06c6006433a856505a62e749aa8871244e1f0447a8e26889b057c2264675951213b432689ca8aef09dc32582d302c646e41a783090cea1d4c2988576a453454c91489f6827704ec4d7522986c633aa910d17b056138be71784bea2a71c7c34286b91d9a193c11189f52012360c875cddb1b79396e9108dbc981b00c489942238c9e36f44df8223094636a2111c71f0c9e36f434286b91d9a088c72d8add1bb6360a111c64f137e193c38f8343181a42447668c7f28b225cc34286b90db2097c7cb8dbd015a088c8618a87950e305a111c71f0df20d0c34286b91d9a1b4c3b686d9181a424475d8223018e35bc84f4c0d8c9e0d0c38f8f9711fe1a1435c8ecd0db2303414c897328b2413a606c3430c9e3b3434286b90db21c7c37c86d30eda0b4c10a8031056243d4606435b9c3e3a441ad86b908c61bdc0c38d9128f2064c2f7869b22a5366e18b87129a17031c06dc7610dae14643788d9b16c6036c68550c38c9e2732766cecd0c2a1a12766d0eb0422192c76683630dda1d5435b87cf1f824bf418490c30c2a0b6c90992a113d6272c4de897108c24afc914805320e24b643e48667124649144f585651e963d4c9138f61127d4b6630a90c3254243ac4de821113961184909856518ed4afe87587051d994a8676683630c9a33aa949c99d0c9a266a941c46117e1223e564802d03aa223a861c64b1d9a43ac8618fc0a48b0d8c544864d137a127c4d6522793c219344f1517b80a6031a89cc21111d227dc3148565227145de74591399a422fc20c4c189137d43ee37a924e8b5f16bc24450f994f6031a875d0eb0c2a1a144fb836313b2437c00c89cd09da186c4f192b50bf2159465c48278d6e0d8c14a83230eba1d2c3a78697104e095c02c8560a1d7186c30a90df0d0a17e432689f113c200641b189cb22722a2286fc9ef0c9a27d2861c32d018d33162788cc49d9b27dc326861513e128c651888ac80db3b34036501982060b3277fceff13dd38963078e249fb31b9c3279016971b0c7c00293bd0316430a297c6191719074e19186bf052605cc160837703a645ec0ff8fa704aa1a5c2974ed985e60f3c1164d3f853e34fa6e7c6bd0ebe4c2c8bb4d5d866e1e4c7ec8ed8981b357460689f49abb1aec01887611a161bc40634c0d93c615946de8ec7133a09dc1b18db917a621c466a87c10b560e4c6068f9708b61e6a578c94d15e2267c2b2859b0d32) (q (ReplayFast.packedGroup 6 0x142100c16108be08042b4853709d2077c1fe8cbd13dd0ff601888f50aca4a343159462840311b422f8161006223d42b2820107fa18ac2788bb310d62adc7f085f1251a21322f8c16102be12cc47a86b910ae524c90b88f10bdf24dc475935713250ff6100816102be23d430d85652a1627744af8e3113423344130853e8403058401888f50c36528c78782a70d4249c4a7383fd13ba38c410043fd8d4211b431584f1176636d43bb88710ece30644b68a0912750b2636280a7057e0b22101c21102c2057c2b282030ec60ff44ca88f504ea25ac73d853e87fb23d4101876307fa11660b0853708be057c2b28d211c590ff60b0815f0aca265c47a827512da0d6e186853e8407066c10885650406271c22f88f51c3e41ec4eb42038c3605840cd82110aca384c101896b29ce387c3578263055a091673d8da68407384c0b0815f0aca14dc551928d0e4221fc60c8e3703e73124a0a416193ee07cc4388cd5048a25840b08203128e1e744f4861b23860d6a0b0c5ef048a25840f9887119aa27dc0b087c70ece251ca68845882c305844e2824512c227f40f988710aca268c1698b9b12560ff466c95050d6a1b321fec1611cca07cc438856522be17c20b0c5ef048a25844fe89f703e621c43e08cd50aca1b2c4d182d302c227f44fb86cb13460b4c4a38cd90e7a09d41d58c8107fa27c2365c76716ae532a0b0d15f02c225e22f8cd210f3517be0f9886b0aca17bc4a38f2b22be0c2c69083011d1621322f7c9fd13ee18ac0f9887119aa15940cd879d13d20c2c2f786bb1d3a36d22f7c30b0bde1db472c45ef8ade2f9a185ca111c3215dc2b7876c848b07cc4388cd513ee17bc4a3824513d218248bd8ba913f9091618594a30be211b444e82450aed17c64da830b2946231a2f7c30b16090d6ea758244861707cc4388c1919aa27dc34686b90d7627c44bc8a09128e080c379951713f907ce4fb815f06b627a42f789fd03e61ae435d89f112f217ec41c41f383e60c2c7b28b050bde27f44d189f706b627a4314815f128e41f43048dee83e70d6c2f7863f13fa27a44fb862903e626d4185856512c24acc4d18ec70ece532c2fc925522ed17be1ad81f3136a0c2c8de8d0b0b6f14643b0868b1f7e362c69494908b5314643b0868b1b162d8c45184191a290d6e185835b03e626d418589f70aca27f42d489612566268c763876729962a8c2db861d13e23a2c94545a983e626d444e830a87c70a946bb430b83e626d4122830b07c615de70c847f0eda0a8415584d9804611e21f1c9f703e609144fe862b13be26d4485815f13d2214465489d309ce13f427d84630602251c30484830726168c4118b11106e210c51b86770056112c3fe83e288b31e744f4430b83e609144da830b1c32186c50892450ed90c2e18581f3136a27dc12289fd13be15944f4863f10a232a44e984e708c6408424185a90126215c15686d90d764d12185c1f3048a27f44ef89b513ee0abc23f89e9060221444e94245861647941228203128d09164f882111d16066c0af824513ee180c4d181ef255627a43d69504848b00dc122430b936a1854185435f8ec60a84179837506fa051c1af81768617057c18589df08b246cc8f7445993ee251c23389a323ce428a185c6b90ec61b4a0f9c1f329d509162b2928a83e711b40f98d5913fa23a4185824506b74ddc4c7424593d227dc12291bd12c218a44d185650c2a18844f8894725162fe413a9253105624ac5658bba8617470c365424593ee0c2c4e29235048a27a2185c46d0bf20c2c4f48ec722710c2e91a89c4848b38c449587c7128e229c5ca896083e727dc315846d0aca331437f415f8aca454c914811b06c6056c37c862b02be26d40f98cc5217907ce08d836322a6159491484d902b607cc12289a3061625841ad8f87128d0d6e08d836322a6057c4da85651d9a48a426c815b03e609144d1830b12c2271413480c7057e274c278835b13d24a0479b435b83de21cc64f8871166218ac30488a10d022d0c1c98449003a0f6a0afd15302360d8c2b28ecd245213640ad81f3048a268c18589610d721b64153892b157e251c0f7825f046e15a41ad87e5108a21c40af84591ac222744f44459818e08241b189d3078b492c75d909f070a025a1adc3630d721b64153892b157e251c610922686170d8c4e286b50c561be495982d304c221c47e880830d9a3aec67d42458236136435c8ecd15b907ce08d836322a63b344bc845902360d8c8a9897902b613649148ecd0aca07cc63f896083e70d8c4d189790df24acc169887114b23364a8290f5173624aa0add15302360d8c76684d90d7240244fe411b89b21ae48a98ecd023627140ad88e51385056e08d9153138a00644dc84d924523b3432586f921f2264c0ad896909d6064c63f8cb082b7046c8a989c509b21ae4766864b02b6031c37a8e271be217bc891859d000a0cc407e415b8236454c91484d90d72524c4c989c50d72246c58289b9003226dc27686b912a24acc43a8877103e1dfc6518576823713642f886f902b61f3c26c8b2f0235056e0ad811b09b23b340c981f3055e41442f8811b03e60abc914815b003215947b541f39d2213620adc11b0be213649148ecd1b06056c0c9c901053203dc657415b8d720064798899712da056c582895482b7271c2308565257d046e2f8864b0236) (ReplayFast.packedGroup 6 0x58405389cd13ea13c48a989f502c23e5c84c89e291471b2c0b080a71146278c4e689eb0a86501a31cc63914624b3a451c6cb02c2029c448cad916c23b5c2a1835f9dfa27420bac35f0ece3d943458175018d21d677e863323ee22b21afc6cb10ea1854053835f112121561d790b910aa14dc7a48efd13950d7e15082f30ec6452c446835f11461a5c17d81bc91470bcc76c822d223e01548cb48a1a1d20afc94848758d9621d4448c1610d96217c42b921490bf1594053885e90eb0a8456d87632295217e7018d1b256a2b6458d946313ce27d44e88e5d13dd1b2e82686ca905b26bc70a8db08d97037c02886cb02b22bf490a46cb81be014455280df02b21b2c3b38b1b105a058242ac9cd0a6e276241cce6d13b120b62b28e03228621f45708bb318191b2e06f805102b2186c5558c0d0d96259c48987fd894625a2365cd3d0aca4cc499a84a3126e36044de4203928a27d46c0897682b3080c0ac822701be05842b29153018e0afc3fe8aa50d96256c4a7895112a6435440acfe10fc32d4c86946cb902a1f844d789cd0d9626723f0c7e12a1226423f0c2d3105a269c31587e11fc120b616992b310e221ac55b8bb51482247240ac9a5132626dc48d82d319922ed443847fd844e1ab477d932f1c2a270c4a88f7d12351f8643f887d15c21c047e18bb51365056682680df04062a94101861b18fe44cc6908161242a15a48a9856502b211643d6872310fa22045708c9f173224e44db854b0c5626540f78f130cf91eb65768e7a82b3058406f82030c3631fc2b28d21286621f45708c670f5a3cfc27388830efe220464f8023242a454c61181ef0c56370c5738e070cfa0b3c4848db510be0c342248599069a0f640ac83bb0b1e159c66d814f05851eb65d991328eef115c1d483da88b337b44d2420380a2037e06f921501be1ddc8bd904d0aca23d470181611a4250cc43f8c21006211643d6893b0406255222cc8f51a42413406f8e030eee45ec0b08565286621fc61087ad093e11644db47ad9322259c024894e8eef031c06f87630f0e0b8c28a863d15d6049c93782ad2429037e30d876116ea037a3add04d1c051cce1038e6704151ca604e8dcb09120e9c7e345ef854e029c554809d168a372a11ac09d046917761d28096885f0244243417596261a4415094a705ba10bc2ee908f20f205cc0518eb1000a14146d540df82ea2d3436986bb1c3e0d8c06f80a71c32492c75d9527073a020c0b0934f287a1b8404b94cf14c200c46fe88f70015037e1b1816106c61b4c35d86a10dba097c06f8dbd28b225cc4e689bf015a2a1a06fd15306c643a436986bb0d42387c06f84490bde265449c89cb1cf607bc3018ea28bdf387c06f84490bde26844a289ef138607bc30182408bdf0d8c87486d30d76387c0ba80df08ae1b7412f85ef14c20a9c3948733189220b2399c363054e1a2c348868d018e3f1c39985c10b7e06041cf8ecb007d1ccea9784a324c11ca61b1889d15b2549ca978543015a28922f7c3630da61aec34586911c3e1b7412f85ef1c322b64a93934f1fde29022f7c5ef0a86290443f8c210e523ad44b2899b04de344c1678ee28e5321f457082d319923fbc4b345ef8bde25a2365c2d30be313c42cac54318c50ff64e88995127218cc7fc424198d619fa0bac1750dba0a6c9c380df08ae0d8c70f86d317a209042ca868b0d220d8c963821b018e44d42b285b71a7a3b8c7f8421b8436029a120c3630eb601420bac62701be115c36e836302ea387c36994cf0d221a2c35d93230c7e38640538645102a09040ed8bac85930b141958329000905d6016802301be115470f86d3299e1a34348868b02ea0f5c1df82c92a524a74a8d42c9805a1ca439982332022146431f41758d2205d4016839f073a1ca43999011046505d63458e1f02ea16a49548a5e82eb115c31f8e19014e3db429640df81be008c1fe817500ae0b2206fc5f106c6037c2cac0510c7d037e36e80df0b1a165c87283fc81bf0d8c36e90090d161a4414d85f1005a1424063814d00b20154164856701be16522f8c6dd06c617c43bb858d0b2a139c87283db07b20dfc70f86d30d1a1a2c82f938700621b2c28c8b5d14bd1b2e35d86a10d961f323bbc6dd07fa008c55980df0b2e458470f8b4d06c61ddc01846cba58e1b2a3bbd2c70f9a139c36e86d30d971ddc5e845f18dba0d8c2f883db00462acc8b080df0062165c273851d1c3e4b1c3e6877717a2396491e45f180761b7420b91f10b1a3c4406f83fd9c020b2670f90248403016402a856680a3014423682011e8e0144236820102c223d41fe82c9209a25aa1fec46d0c36215c71880a720da271c70283fc85930584018805108da08040af88f5059217c4787904d0c56265436692168be3029c41687e113950b26a4f86b924e2029c4a986cd132901460b088f50c3601441648e310be2542c4d986af113a11fc15790f50f9917c630d8051059238c40b086cb0be11bce3578b0e8d9711fc1578ea9113a00c430d8e3102be23d4365896b12ca2524959886b156e23c2365c3ab113a05840af861b0d961b345788e3a8d9b1abc18692b316a630f2365c89d02c2159487a8a608be300c40af88f50aca259c4c886af0c560c3461e80c710fa2b8451e91eb1f56528a164c30b135101460b0803102be23d42b4830b0592259c4d989a70c56))))) (q (q (q (ReplayFast.packedGroup 6 0x1945158861193e312a5a6c61f02fe08b434d8b65041503e601082a902e63544813815302a2432c0fe80f8968b0b8c345869111b245f438b4b1790b61b22589d13520512c263ab8ad0957b0aa47684abb8d161a443b282e315a245f438c4ab382e60a4430f8d5100422caca3b80b50eee00fc094812b1612001422a8e01034d2abe0658653157628aa45fc28b0c3e2af2034c46700d1067e0cf88be91671d7c191880f1fe90e4607b8390903b187c83f4069813a01a40bd918e833f017c469819f11c60a141368279119e236c46b820711d6128458988e700d205ec559419f91d6097c02f88d30952128446788e7002e00840b98d5111ae03ac13388db016a067c9ed8b45103a43b45c6845518a5207602f88d3004235440b980eb0906067e1ce93da819f02941ce8f8880bf017c48180cf033e09f41388283050e235c46d88e3119e23ac25084a51626239c4798b5d21dd1e46106912c8cf7081c179925a819f01040218025004e033c71f805f120618145574241842223ba02fc15f00be241c120890b0eaa01040218025004e033c71f88ff0c06066c6558845166230646b388db0f42233c58b8c35269a22ca120c24111e601040218025004e033c71f805f120e23fc301819b0e3e1aac3298cab10822adc33d88f70d961e4447785650a6e417233dc0410086009401380cf1c7e23fc329860319562e8c422424191d60d8c485805f120e1d84067821b11de01040218025004e38fc47f86530c06018c032824080bf01040218025004e033c71f819b0df223fc301805f11ae23ac33d8363121603bc77e889d11ed19ee47f86f90082010c01280271c7e23cc33d88ef1fe600640538efd061623da33dc06300c2019427685330c5620720c3c6530481017e47f818711ee186c0208043004a009c0678e3f0c06018c032805f166221140af867e80bf017c73088db04be526a0c3c0410086009401380cf1c7e180c03180650c66061c567405f80c6017c13181a2819f033c33d8902819f033c5a648bf96ae23ca3d2c39d0905033e067819f0f4a240a0cfc27d04e2235c10388da830f2c444218680819f22fc067819b030e067c48388bf0cf6240c013804100860094a8e860b155e09c414188db11c62e4c5b5419f804e01040218025117e547433d89030c16018c02f819f175119ee01380410086009445f951d16ea19ec30488fe972b238c16988d68cf7018c0328e611662211447f815f0c5219ea5bac043004e009402088bf2a3a018c0328b750bf223fc0af86291b5a19ea5bac25f1afd2d561b1862d11d522fe0cd88eb21ea239c45f84a1120522fe47388eb0d960d8c316c49f11e508c624f88e6819f033c46b823112062d5447f42318462241c47f821111de1ae45cc88451082335455b879d11ee183c4758fe111ca242a118c0cf0c2a159446b82310c5a238c45f88f311d61ae492284a7119d22fe11885650c5a238c35c806300ca23fc0af867d108a33543ce88f70c1e2b72425c8e70fcf128c47547a584be3a42316c2d304ea3ec48c442318086010401380250c4e18b42cc860f0b81033e5ba8903019e08c4119825f05420b3c47191890fce327c5cc88fe819f2dd448186b901062e5446780cf054222fa067c8ff1732212c3bf88450f4a017c03088e30502033c8c482cf17ae236c05688ea9733057c03180650cfa32ac31386290bf239a447b4b9596ea3c3c4814b7596ea097c5c9823096eb2dd45c9cb1311d52d365a688fe96eb2dd430688fe96eb2dd44838233059e0bcc4719189240e1f925bac6c910b62b8411982cf1b8623fa5aed1670a2e20225abc4a511d52abe55786c896ab018c02f827d0c1a3b047524b539bc6052a5a6c60d1d4a2abe5578e60833f20ac3da819e968b119447584a111cd2d0e1ce8488962712a425088e7013a233a587c54b0a8e26da586c2072039206e14e881a95db07f401f4adb8d1e2c3256bc03f21da2c2a28dc5bf0b820eb40be851b007d2ace233918e955b273466489ae95571af43af8dcf150e19849534aa9825a10e42c94aa3935613c44e44a878e961d24192926c94db3b7466d45af8d3216ba2f5c37903fe3e9c02c80550bd5298636c848704be3652518c4f715c90fee01e80390a5903c63b983fb01e1289690686fe93bf0e7410b8488923f28a40c78cf104aa0974166829716cd242693582ca91e349c41f148e988d21bdc73a8e4d09c5237e37b810114d92336103925a918f1eac16d84da914f166c04748a388ce3d1404e848a885b0ed4214842d0979217e360933d281e095a401c6f70a0a04042aa8b92900302442444411814a4e92077c0ef0d9605842088c7f0c2a217a208c0ef0d962b5c690904d01de380c58d86cb02c23c3c20887ada2a6426466544f39ede4e6a077c0ef1e1e44cc0b0915301de1b2c78781750c2a31fc690856911420584552904d0c6a319c27988e7126a269426189aa8c6b1c843d6872289e721f44408ae1193e108c3198d2316a9108e49084a3137503be2b4817511421b2c0b080a7269e498445188a70c9e231c390887f10fa220460c8ae11026327c4018907128a279c4e88cef1ad607bc5fe867f0c6a108c22787ff10021e4c3b984f301de3b4a401d05909ae21d447b89c913c224f495e930d09e2180c33f88030979231e3559285127e27840f786090c6634c443a48a7a4c2) (ReplayFast.packedGroup 6 0x29c4b58d3d0dc225a470885430ba5201622285668fcf14140534731804a254449b899313864d5c4b444e1804a255c4b78999127a13844f345d7a1da3372204cc4f13110fee80893da87eb18144f5423184160fd20d1c2f31db249bc1be8697107d00a600b829f005200640d1823105e610243768759037a1c5c0b6837c8463175c01481a30d8a08c44ff43f5811e08ba1b4c2dd04120c7464a42318032068c00b829f02e61d7c1b488d307ea216c1678ae104610fd600c926f079e0df41bb83fb1cfa49b42c8436985ba34320d1c09d0fde068c8b341ff8d8a225c9154029805207fc17787ef140107fe0148a01013a1d0c8e081a3874e4052014c5d7002e05cc0d1840906d200f41fa84570e62069c298820103fe00a43a1884a805343a414f82150686032c469885926d22adc16e87e706e600a418487251eed1f9e4698859156e27444e189fd1fc227d2014c8d310b6204c014473188120da41fa81a30bae005c10a83430d8a139c28b88d310b6204c9a88029805204342508804821b24dc30689be805343a494380251a7a2b940148459134e0b6408684be8053009457284a1136e0b6408680291da510263b2873086d3459c3f781a30812175c00b829f11a6216c57093691a4e1f9c1b489a5136e26fc4e190f113751f9e87489d313fa26d44fb89e909e228ca1b4c8d310b243a469e8368834736bc9b4817303461f9c00b85d71b5e235c8b3915b11b6001422a858f11a6216c570829f1a4e4a3c96a84e711bf36e437f48dba2ce4da410488de8fcf068c0b988d71b5e459c3f3936883471b14033829f0aa215540028173204e00742988daf0bae005c065947b0dc2234c42c8ab70e4a068c16e93f683470c2446988610f661f9c1b98931131207b430681a291a7234c49b8ea5137d234e25086c9100b24d430689ae8fcf0c646224409900a25dc43c87e70bae102457282cf0fde1b2442d80cb272e31da3f7c74324a110262048173100a25dc14f84e70fde25ac2788967013a1d0c4258c65091a0f340d347ef881236bc2a94409900a25dc4b6840909ce13b4797902108c625aa204c80512ee21e42eb87e715ca0b3c3f7840890f31b847ef47e7802e234c497473185e6005c14f81730e621a5c3f3480585e61fbc928896709561cc44b647ef8412258a204c40912d9175e2eb827110f225b43f78805081349442044805802e2012469c60d12e521e63f7817310f2234c92887dd22cd235e22b85070b1d234e2eb82710aa521e62eb82710fde21e2467c4f10dc218cc61648798aa6212e0b9809d24a234fc177815315aa01ec8c7480585ba35f23f7c017041235f23f3c71706fb0df40ea926e8f5305542b3474384161a7404e8b428baf005c2eb940a8e6305cc00b829f0eca3b62316cb8b07a1175e00b925f1261171e174902888f71d7c0e9400182fe00042e343999cee05f4564421b8ec2086a08ac09d0bae01a401082a302d2082c1038ad501cd03c62cd8800805300942a385490d92216c57090d3199213c422f88050dca1e5c51a87ef01e200a408a847b19520e62078c0250f52117c40980f086d31ad44264241840e063c8d6828b234e3e948ae822e846325f44c68cc91301067e7068954830f17e42df8a06829b015402b82c9029901960b390af0425018e79189c280c30da488981ce80bf2a9c45640438c6a0afc6924041960a4292013ca5b004b009401380410086067c48180611c7e0194483805f11de3fcc05380631d521cc2031c063109623aa02fc06311d6212c0cf890306c6242c03289070082010c012802700c238fc02f84e709e2239c47f8efd1c4623da02fc23111ce23fc0cf890306c6242c03289070dca23ac0208043004a009c0308e3f00be234c52981870e8621f415288e315c22e7446b42318fce018e03289070082010c012802700c238fc47586b1033e240c02f88d3119e0abc12088e7014e23bc278862d1216150c11888f311fe3bf4329806311ee318c2fc8d7724e238c45ca423191d6233c12082308c5b233c12088e7033e2d544814241833e240c02f88d3048221e4485418780ca241c0208043004a009c0308e3f033e061c4814241833e240c02f88d3055e019448380410086009401380611c7e23fc0c3cefd08fe23da032c19f12060904475819f12060194467818712160d8c425418780ca233c316819f120623fc47580410086009401380611c7e017c46986e90a86018c2fc85fb22be23dc46d90ff184e0f8c05688e3151e235a032c62d033e240c47f80410086009401380611c7e017c46982af00ca242c03185f90bf61b6450888f680cb067c481805f11a61adc3aa8f5280c723ac0208043004a009c0308e3f00c601940c3484b894e23ca3a1c19f1206017c3e388d28c5b239c475884b0c5a067c481805f0ec21d0a398d51d1dfa23fa030c19f1206018402f873111a501865ab805f11a6067c481806300c2097c15282ab0532235c47188db061a1abc5ba834c96af242c0cf890306c623cc02f88d32366233c25388ea833f009c0208043004a2d5ca8e819f0c0e23fa0cfc8ff033e009c0208043004a2d5ca8e86c910c2327c031806518992d5e47f8041008600940138b6516ae38fa5c6c6010c9a3c825bacb8f0fc92dae7a2848b075a0e9468a91f296cb23ac25090f511cd2d7630386291e412d5e300819f00c6)) (q (ReplayFast.packedGroup 6 0x1aea009c4630026122437b84632511004e08081551a9e1bdc47c846309021aec30880128d77015ca94859b08d51ae64ed89c127f614cc00c89ce8d6f38244a192e512e916a63ac831d168905d646b8486817f129c4ea4049817e01240ba85a91e86270c35b80c30d762b845d98dbc8d6f16a448d80490d6e05d44dc86b9095a26945088ad88d771adc0b080bf0b5205d435c89bd1c0635922d4c17500921aec4ee86b7017e43a435c86a11bd616a443f46bb8dba1aea3e3ccbd02c11aee0ba86b913ae129c35b816102ea1ae44eb86bb09da1f1c05f804921d2380c350892314222784018863328c51f1e0ba80490d6e02fc8748e0302c21ae435086dd135a38dc88046dd8d6e058405f81750d7611847018cbc8d771adc05f81751c06058435c89cb0d7634f465e46bb809202fc4e886b702c21ae44e58a1113923bf44e6425186161b2a024c565009107e60b08e03151a5442024d17b0d761a840fc86b7017e05d470181610d72544443f883f0f36544443f8c2115760944230804913290946024899283f31adc05f81751c0620fc0b086bb0d721a843b18a8f10ea34f43e38aa702be1cac43f887d19aa308460c8de719d607e44de8b7d1acd07e6675815f04a21b7423089cb0bf618a42d19017260607e255dc95108c2254a553c7630f8e3e5236ec9e1248e0ab450486dd0c4224f243aca8f02ea046c43a4a8f8ec60c245a280c690eb1adc05f81751c060584350909a8f8f092434586898a422b24452863d0e2d09263458fa10e2905d605f883f0d6e058435d86b90d42092469e88750aca057c3e381750f324cc43448a771b7a4cd471885f9151e426c6b38ed6951f2a3c43a83091576031a344c68917c22b2ca29437d8ece0ab40b9932b06f92a3e56a883f154e1adc05f90e9049234f454780c31b0236f2547ca8f154e066c12486b70d721b2c56c84a3032d2a3e5538ad5151e1adc05f90e910ea1d9c1248d3d107e058435d86a1134a253c1318b3f1e8235a259fc2ad29ce507a553c87504922cfc5538934967f21d43b382490d6e058435c87c7126e2514251890f055a539c51a8c0c95ab1adc05f887504921ae435089cb02c226b44de84a3124638c44f78ed70c36303446789e0951f21d412486b7151d2a9e05c80c6951f1f1c0774875817e092469e883f0d6e0584348868d10ea2a9c4c88a8f136613544a780ef1c3a507a547c6b702c2092405f8aa7134e1ba441f899108b221d43b0917b135e253c62d8a8f126a33fc6b94aa790ea092405f883f0d6e058435d86a1154e26544db8ad50ec227343298b3f12a6316c49c8cff123a29a4610887f0aca010a59fd17b15ab1adc0b080bf132a21d41248d3d107e1a4434689d109aa254c4e680ef1dfa38744e44aa790ea092405f883f0d6e058435c86e9154e0c344c98ad50946245c028934e95ab0c3469e8761133a4d7467f8c66954f396c35b816110ea02fc12486a10ca61ba43918a8da5ee21fa43ac2490d6e058435d86b9135a266ca2b8a8d124600c443a876119fe056449f944513c121d635b81610d7226f405f89cb135a2a344918031182e21f457086910d1a27bc43a8cc113c2256470e86ca951b1ae425189bc94b73c544a9488593c2266449e8c5b12ad16de4e1800b12a116a679289d0849302fc41f86b702c21aec35c86a10d1e221450885a915b222449a78249061a21f45708a8d214a296c13084e7090e020c47b85b6951b221435b85a90d72058435d86a1017e2844448824910fe308441f934f15b21a3c5469021154d2a3644286b70b521ae40b086bb0d4202fc5088891049221fc610934f15b220fc5468aa794d2065a546c5170d221a3c15387291519296e18690a51f0a16de67489d08b5328442d485b69477515c4cd8c6913952216508888505563efc35b81610d7228ec49f893d12823bf44a24a3b910a3efc15086b70d724294350825f107e2b641568197015a02fc8748a3b13d627bc4f089cb0c6618249414a3b907e02fc35b81610d421a3c11f87c9184207d443f89c914a6278a442c6b90d6e058405f8fbf142222440af87670dba17e4874883f0d42417443f8cd518323d746b38884946b24fc77e893c91232b642a188911399009601291fe944300947dc4a01804a35721f0c02507c124460128b3e921700948274907804a3232481c02526ad23fe0128cf48fab00943ea400b804a002a47bc02514751f2e01287ca8217009408544d5804a1352479c025260d153e012854e91df00947ea42d9804a0b623d3c0250f4d23ae0128ef4898700942614503804a140a3f3c02514691e5e01287968f2700943c94775804a1dd2023c025008d1e36012878c805700940154773804a1dca318c02517790c5601283148b73009431840bf8d7202fc3f385b891cf070c51048e3894e244246dc68f0a1a2c2a2f7c93f127a3bf44a045b98d72029c345868f19c5070e4cb8bcd132502fe10885650d72029c508846d09661adc05f86b702c21ae410880a714220ebc56c853b256a046c3458d91007a20fc35d86a10d221a3c2f790a524fe070c854913b09ce120c24385b9059517be35b86b90422029c5088ad90d2217bc2c148d789060e7404b483f8d7620fc4bb89691d2a1adc0b0821112d64c04425c543197920fe41f86bb0d6e058474a86f91422538a41fce950d761a8435b81610d72) (q (ReplayFast.packedGroup 6 0x271c1b1876106be05823c2c7850f2d22ee2d480ab8186058c4e489c706c6058445d87610ece27344e890e9132a18cc77e89cb1f0e29644a9896b1cf60b4c6b686af17be03140558a20917701245404705936e129c48e85eb855e10460248d8e82c701240b18995184e1c140b1899503721d7436541b98e0a058c4ca87670ec61d741854163809206e40b0836302c6254c30d94a30822008c2f583ab187d1bcea9485bf07b62e2c32245eb837205841b189c70092058c4a994a3120e2472208c04902c62c144a941638aca058a122cb1b18dd058e0dc81610e0a1d544e8816312d60b4c4e68f752565058e4db8245134e058c1d285eb037205842cc8467155610420b1c705037205844e68363138e1d544e885eb0c1e3894a578627123a28f413b816310ee1dfc45d91b9018e46dc49c45eb848a269c26cc0490c3622f48b08434848b06e42f5816083732734024815f0372097c45e42298d5e242a0dcc34303721c7c11490e909b223d412244d9845206e44e8871f21d20d0c3079281295e254c4b58e7b0de508a626c83430e3e008c1148bb582b22e8e30d8434848b272c355824512d508a638f822909b21b2a483c4ad134d13660dc89d106860124a49891d11e2254c13b94ff12d639ec3578906837345ec4db80490372527c3828761138e129c48e41b989b2272c38f87050ec20d0c0ac84790372008a26cc71f0e0a1d844a989cd06862e8c49c8c5b12d6056447a84d897471c143b089b7138e0124253949f12392c3e587879295571c7c42347058092396220dc6c5083517ae1b1849f138d16a625389b68883012470b441b8e0a273a1e5c9cf139a014c50f895302c21c4c184831712d61abc627887f1842273c024888d123a199c4db436f80b2015416d41778dda1d6438b871902ee3cec55589c107960dbc575863d0a46049c4d8841b08821d1c3c185eb05524f82220c6bd22e20b6c220919a88370c8c3c182910bd50dbe376875902ee0f2c55586bd0e321c5c20d864303aa394493a836f0e950f2e35e8b1d254e1d320bbc7590dda1c6438b817706df0c744c54177883605dc28f8345017905de4ed87590f0600644e786eb08361bb44f9817713ca2bac31e8523024e26c41bc845f06de1afc1488dc486df27b44ba8d81174505de4f989ed0c9a189c2d085fb1a32190c0ea81e506de25d41e5817705524b5c4a143cb986639443a743458dda00642d48345058a0e2c1e54ba3895a250c154892697370eb44684b99914a46a259cc2ab16712e5614c861715411fb63c987ec8feb1fd43cb443587560f5c1ed8435205e36dc8704b9392b241c46128b50971f012493c4b7d854e08d253cca7914112dd634c8b2c96cb458423c43998c3e148c575839896af10645814b558ca64782419c64d10652d3e01e8f92968b081c8774b438546464259fc6a323c12b56103828b27b908d6233823480db119c0364abb8ec60ac2553c9bb270a264a547c0591cad2a361798f989423238c4a848f9813a0a8c01090212232039a47bc59d23a11f463e88a68919723dc30488ca91ef25042ff89ea91d324dc30489be8ff71fec3f348d79bb6249243ac4a7124506fe1d5841b082606fc73b483f8d4614fa401c59921b22cb23ffcc9d24b91fce0bf861f1ced1f2e3c98eb68f57119c85042fd85fa17120e4c1c90e2e1484452412f813604ba2b9c4190b7a4972227c95317ca26021a8c60106a210a637386530d563bac390887f10fa30646f385cb085237421a8c6e70c02194c35587ab089e2fdc1a8872d1bce21cc42186ff1e0219da1a8c60106a205043f386e71ba23f346d186ff02320fe43b9444f8c0221f44408ae11bce327c37f8dd10cee0fe42b9844e8f5718043ff87ab28d50d4630086e70ca61aac1a887228f571fcc3c981410a9a0ed48f646bb820623a2351c15f1fb916de3608cec89cb248c25489bc88d724841c7c4a91375019e08c850280271bdc080801304120b340aa88fb11f1004e08086f700261be428782111a9e477c03340138d4611ac00988030202118c37b80190d760e3c29891df09ca21f457085b711d2120a2dbd28f09ce237c1ce87aa89cb00646908161251e50ca1c7c6f702021aec00c86a31006004c235805708c6353c27284e710920e3c9d487ab00324a3c46f886b156e36e4690816108c6122404187cb1af2070c2db8b4f001a25523e5c019286605823d5cd2102c249044af8cd1134225dc866826110fe12243e08a728dbb49047ae46bb82021bdca9080191006004c35184d325e211ac080805708c61bdc35d8531248235e40e184e510923a0c57f8489061a020c47b46bb8d764d4c94786dd1d064a3c97894328dbb21f457088df09ce1e9235dd2f113f61ae44fc8bb714ba48e4aa446a3863611ac08084630dee1a8c94b87aa8d471bdc18d81010a1a0d12317c62f0f950ace8938a24836b039407181b5056511ae935810100ae118c23581551a850d1e4fc8bd313c9004e37b86bb002603f41d2859b0d76004c08086f7059a08241a386dd11f10d1e37b95290d460d1a36ec4630dee446c3d5848b1ef60fa489a812922760c1a35dc10108c61bdc35d911b11f21eac0aa9165091603f41f4803f02523dea35dc10108c61bdc35d83a524d64a2416646bb8dee040435d82cd0d360824a94861d068f0d1c2e281db05851aee23181550c36) (ReplayFast.packedGroup 6 0x4c63d5800f8d8a27fc00784a507da2754068819b23b204c457f827d07564054041862287db003c25289d901a2066c09885a10d8a2bfc13e8a5513b220a44308ea4870f1a6407840e79ea228f2068c6c513fe003c252893b01a22c940738387074e00fc04d8c8a87971a6424343878d8a27fc00784a51276034458140c185520302190c297254a0962073c6c513fe003c252893b01a22c940738695090e07fe0ff848281cf003c252893b01ce4d4c783803d0d8a27fc0688e2313aa2c9401080cb0642271c2308db9070e27647478607273d0e1e49d80cb0bf218644ec89d715121c1a190c03d01a21b1459289ff18ae118c19088c707da21241c38eec864300845dc8e010866136a073c6c513fe2c9407393f31c9207fe1ce809081cf1b1400784a501ce265c4ff80d11c462754362813115fe09e400784a5138e3c1c230832081cf003c25289c71e0e118436280d10072032c17a89d901ce1d648a38e8281cf003c25286c513fe1c6438e86950dda2bac2418e831c0627541c9870881a3003c25286c513fe2c9406882a9052e25b407381ff0a1e271c78384610732275412f83218196213442c83ca83ff003c252899709ce1b140988aff01964d4c5a78f0700322e74741886b061a333c55b918a81cf1b140988aff001e129459280d10552265c12f84e713fe2b249a98f072399034627386c5164a008400784a513fe032c0ff80d122362b2401f89c726a60e9c20984611e0e0f6c30f89d513b218cc84040d186421b144ff8b2502622bfc00784a503fa276407389d701a2187c62b89d5138e2d3c2308f0708360ff44b6441b85ea003c25289c713b207f4362841b1cba3a0a20dc75923d10ff60658267109a216451340d180422cd402c81d101a1039e4ec81fd007a0084065861921ea14bc74789d512da0e4c240826701ce02a411f8ba50f910c863628b25004227fc0ff8f7109020c8401e813115fe003c252899704f2032c74785f918ae1b244e3885b08c23c1c63b43cb944e2762190c6c502622bfc00784a5132e09e427389ff159200fc9a984131e0e0b4c62f8ae483ff026c0938b2a8263003c25286c5164a27fc098893b034300841518017079623e2098c6c513fe2c940cd81a10d8a2c944ff809d202a003c25286c5164a00a40cd8a1913fe0e4c1d589d50c160c82007c6c5164a27fc8a0800f02622bfc8108029013a12241c983ab07fa07fc49b43fd80420a8c1e5ce7f168107fe4dd8969132609b43058b9103fd067658887de826304c40ce43b5938626ec4df8ad910a23a12190cb910d9104c61c9896904ce04c44dd8ebd137d06764b48267026226ec8a0848901060ed41908eed033a17f44de83b910010ed649b860b0c450c862fc91410912020c4b4819d84ce188a098d1410756122404180f121c2187c49b8131137d02ee82b8896801f26fc00789370176264c14186c513fe2c948a081a115fe3a9442d87bf033a26fc00789370176264c14186c513fe3a9442d8b1107260eac90c41a19e1a08d43a185e681771b144ff9141164a02ec57f87ef013a0c848b340bb834226ec4df800f126e09f405d889683431b145928293137e003c49b89ff22820eac11a848915fe020c13e8131958e3a92007c6c5164a27fc14b8021001e186430f89bf137a26ec0d08131016a03a40738167013a264c57f827918862bdc32a87f5076906861fe86c513fe450424483fd001e187c4dd89b9137e18644de83cb034226dc36289ff22822c9404e8aff083610847b489c28843200408391dc8837020c4df899304f22b1c88b43fd8d8a2c9401089ff073a024414b912e801f0f2c36289ff22822c9400781e087971b145928021052e27fc04d83cb01ce049c246839d25490786010829703a200140c581cb007e0e9c1ed84130905003e3628b2500420a5c4ff9481016a47f407480e7137a10d40b3809d137602444c98aff073a09e400783d683431b145928021052e27fc0d08c5703c207441fe800503ef02d451741d180420a5c5dc839d254a438a0e5c1cb03a207320f0c18b039a07dc0f0803f2236236c067825487fb1b1462b89ff164a0684010829707fa00145f5817887fb1b144ff801312fd0526700856105b6052407443cb852e2caa1afc7271301058e1e589cd02c627241af893907fa26540ad91e287fb07541e5841b13a106f638b8d1903790f2e4e68163139218cc1e5835f1272057c1fe908513290ff60ea83fd11da254a1fec15f0aca27340b189c90c6607541b186f90796271c38f835f1272012410a879d07fa20a43ae8873116e370c72088df108e0c7416787351c2e139c161869d24590f2e0b1835f19ee27320eac1d5018d0df6024829515f20c5c5a98fb683ab0f2c4e3804906fa254c0ea8f65132907560b189c903aa3a9c4e8835f127227340af8cf721090df64e68163139207544e8816106be24e467b864f0f3a208c4148b11106e21cc4218fd91766370c76183f905ae108469b863083ab0f2c4e3835f1272058c4e48049139a1d8402980db15a2254c4d3879d10562b2c3cb89950a2a0b8c3898ac5062e07544b5837d28a624721e5c9cd02c2058c4e483cb13a20d7c67b89b724662ea245dc6570fcd0f2e45d83cb018d22ee4ca879786be24e40b189c90e0b057c8f143cb8d8a0f2a1afc1631392012445d891d1ea646cc4e589cd0e0a)))) (q (q (ReplayFast.packedGroup 6 0x1e5410d83630aca0124804861b0c421d8436b825f258e1a0c210842d14f225ba216c79504360d8c2b280492012186c31087610dae097c96386830842057c2fc81d502c218a43ce8823156e2a6441b88110e56172c7ec865b0a8615243ba84bb096e1fdc216442193c224fc4f589590f3a3d84415845b262e2b2c539886e80c71d8402486d720121884910403380c641344e18421006607544fe815b148110864e1803313fa21fc3568063270222843cd41f5866e1f9a031c4c10a662bf42108533138613040fa892900c600cc02486171f0e296456e895f12ee33443338c2110fe0c048904533938607d436a44c193ea018c4f3803313fa27bc26081d51cba270a260c4c10066018c4f389f513de17ec36e44c18066018c77f80492496130431f809315ba48c2260c063060107d62f581f50843018c26041f583ea012482d861503ea3b1c024905b0bf200cc36e41f5928a018c4f3803313fa01244bb842113de14cc76489dd13ea06cc4178a77110237ac23188b903ea257a299c42100c600cc7ac44218c2a012492280630066162a1f0c3a50d7503c607890e080c700cc031804924ce1b2a031d0f50066080c0318033009222f414c8251a2c22ed2031c03313fa270c356804900c6524ca51856f0f99018e01980630407186c1018049184e0942101c04915b9018e4bb89c3125202b401989fd134250c4552889d1d52257c0318c12806701241b189dd0842270c019949f285900ce1b183e1084200cca18820301bb012445e836300320eac21a8e2301ba2d3c24490d916e9080e00c81631366117c29983e113de1594101453386c6277421088f5285d10862b289e707c227bc019801902c6012436c89f502be108414c89772406005635985fb0029108602480330da61d7426043e18a660124a4984210a663c3c70f875d06c60f84260453386c650c2019c5f90c364ad430a89ef13ce18844a289f5006625dc6a38a08806718543108533104e0c8c3ae836300661a5c5c74533934218544f7861b13ce27d431089450bf24ad46d686da8983057c918444d9d8a0dda210c36312090f860248e81075622f423c84cb00460374a8d848c86df0ef435e919a83132864469410f86de1d4c3a780490ee1042e37a83310599034e069875b010a0124298818881a7043c042853107c2380c0b08e9b02160a8402486d90092183c06986f716fe16c492743e1821e23b4042410f810a0124298810f1c0606263ae9236821f021408782ab009222f4180410f8032058423180c70dee043c08580490b32183c60a410f8c16067c00c80c7031235e4131808508c61bdc08781610aca0124298923f0cb214fc18483e1244a108489b926b074a11341568c78889b00640b0853108c6182c06386f7010a043c91f865907c2489402488bc88431bdc34d870887c31cbc2ff8f2c83131bdc0428531062e083416682c502060b7c88d93588217042c912410f809248bc6908295062e408c57c820d0b3a4a94a83410b821e3bf491f86330e3e380c29880ff0c16031c37b82bf08c61e744118829106e21cc7ec9333115902162108163010a1be47a185410a8a13dc3ef4085810a21c45d9810e810b108408780850c16058c37281c302be18ac0858e1b1a46210c5708de720c61bfa087c18913b1042e21087c1010a182c0b181c30216139c83684b7021e067c16982751901043e37c80850c162df4011810f0bf2180c31183ab0b321bca087c0850c16070c21081630c56057c3728bfd0f1e210a085c62b0386021430581ef0842057c0b18049176621cc43b8c9f0efe19f4085853b0a7215c4087819f2946246c140844c821f07bc13a856c8217021430581c30c562ecc4398c9f0db6188c0f7842510ee1dfc43588110842058c3728049137211842a2853301863c3c27588bd033e35e412f82d3116a0d3c087810b07c21302299c0850c16070c3158bb310e6327c36d86230b32186c37c8023242a0eac37940858842058c37287350c46021429984610d6227643cd85358c561b9441d887122790f7e08f814a810b10840b189b90a6a14e44df87350e92386c31186e5038601243158d8910e221cc3e0872d1ba20f7ca49891b010a23c40cf408584ee021401347498e6a188c21081630dca070c3a48ceb29de067a3a4c7350c4610840b186e51c061d246bc811d0f2e14cc55889d8823b0b3c43380c7065a2c0408e8aee8e931cd4311842102c61b940e186b30e9214cc23085450a8227643198acf0f8620a416a88730dfe1f7e3c984f50c611f0e31994868f2f26e47b489be8e9310840b189b9137e1cd47b486228e6b3e1c52c8d79038633ac44d819e8843108437c80190ed91c262cd90188e0f1bd4462462393ae14ec4de460b927614ec49b442188420124369453b8a7614cc0b0801902c510863058421018e380c15f818902c214ec111862306025232311c6f90615108630581c3018e00640b18533009214c421086f5137a1d24462864b12d20624315861b0c4226ec86e89368c17070c06386f90c2a182c70183af06160afa305c9b913b218544eb86b10bf2012429886f50e92192c31586210a2b275c4ec893b0f862a42210c6f5269100ce0248295203600ca20dc99d04da25ca060c09b018102869fd923b0c0e0282209c29101ee063c8d843fd8a3204a40ed8b57007d0fb62358ebd2219) (ReplayFast.packedGroup 6 0x3148eb426f888209bc711836302c2088c35580c707c206e416984e718c6150c4df873d126d09be137823708820d8c0b086e113d624fc0f784eb09ce3e1411188730c56327c7fc867d0bf23a5c22483ab22c20f6a275c441127e09d44f582d32566390c438426f88820d8c0b080c707c209bc4b88a3b13790f8628283e1249509be1b1816108820b4c10a86f9037213ac273826f0a861cc2275c16109d625cc39e892e89d7002c26a808308b6121a220c0ef014e26b427584408a7f08a44b344eb81de264427580ef132226bc077873d126913ae077836302c213aca7f896689d734f426a444186c603bc37c926088471aac19b8bff0f25086e31589ae84070c344b341938b3a023c46141698fc2305a087c169016a03a2077c46d04360124087836302c21be423688a103261b2c101915f01de524c84584231236245c489830d1981108e2788087084622d43fe44238946264a0c9c0c7021e0d8c23686f9057e03bc0c98767088213ac763842289d70d8c70f90a48847043c1b18d2102c613c42368161181a13ac43888ad0c66108a275c7c10846233c2a188688883043c0c981d58ece11020c9c6f908da043c1b180ef057e058c27888a102c2064c72d805f10d62adc0ea8891076b48bc27941d582c22964690815f0085064e087836302c21be423680ef057e058c27888a10ad20ed4852934f032600c40ea43b5821e0d8c37c846d01de0afc0b184f1076a13ac0eac95b03aa2672275c10f06c6058423682bf02c613c437c88a109c2150c35684f289c313044a843b5821e0d8c0b086f908da03bc15f8163006213ac1da44c1937624dc9aa8992876b1be43988d2109c2150c46740ef80922c1407741d5821e0d8c0b08f8510e21f04a7e8dbd121e31f449041939f0a21ac55b8873193e28d40f78dfd0aba278477c830f0c062b9c5ff87930cfe18dc75b411d82be34ac46f410f83aa11b40248fd702be047408784c10032058c372819309f2012446f8871183239b498f9493093e07ca0eac10f023a130400c81630dca117c0c986f903aa127c9098f510769075629f8951023a043c98f9213098200640b186e508be064c27c81d5294a264a29fc49f032514e67bf89ba821f4c7c26085390092524c08745398eba3f9a087c1930062057c08785990a71043e2a084c10c2a047429f80490df2043c3308663000a41bc1dc8f28821f043c47e45419946130229fc11d0982064c0248e1f0eba1ce4018949302be1a9c8688539893e523208ec11d036313ac98f411d8326047429c81b1095a14ec3588f908363064c27c84c10032058c08e8cc91cda21c466a85390dca012499686330a7e4c840d88c6e8a7f064c260801902c604746648e6d0a724cb4319887119aa01247108b368363169412f81b0823b130461a80d30032058c372819309f20b3c29f811d28224b2c58080ed1da62044675886b10a1047600c811c8a7f064c256849f0a7723d448d4539898200640ae81628a6726744cc8f69133513060c984c110fa2b847d78e6c8983034c260846d02c21be445091428983185437c804909821db436944c1a96a1302279c15f18c2237a260c4c102c2034c690853889831304299846d0d9614cc0c981610df211b445084f901a6348427980ef057e138467581631a7a3d444284539832613e423687ac8a670124a49931e89831be41014421969a2a2c1d491668327064c024846d08421b2ca4f91a0884310844aa81931e0e11b4024801920da130459c949f132e29fc45a915f12d9130629984c112d914ce0c9861b08da52bc90a44c1832624ec00c846d20da10844aa8f0704c646840ea91cd132d10b64b689d70d66276449d860302be18ac28a442183260124a5191a0832711b40c98615014e058c4ea842113ad064e4ea846d0326029c4eb816308da1086836845f13b218cc78389b90d6242020c9c42102c627644ea86331372064c40a8160832727544ec8f07009210b459b819312aa24ec9aa8d0f132d10b64ea846d084241b40b1845f13b218cc4b689b90d6a3c1c840442188da37821beca7b0eba012414a87070f222be4222903084530c34114421ba09a058a0eac0490add018e378937d05c60df201bc36302c200cc3b080490f2a402436b861b0c4200dc0618b59055a494c0188063110a2322031c36302c2018c9638049201217e40ea8e5f29ee266a0eac363258e1d8402486d704be086c2b280c715f6057c21086271e2d018e1b192c7043615940b08049126624bc49f830d0ca61c8ca7c887f01b64c143cd40378066012480486210c360d8c3ca821b0aca058401b8941127a24fc35580c701b64c1473840378066031c01b879513d60d8c7cb80492012186c4f1821b0aca075457d80db0c4e26bc5fc845f17dd00de031836302c2193c01b80492012186c3ca842d1336478c4f0442d86c605843278049006e402430d85f90d5653dc4cc80c706c6058402490090c361e5432785f90436159457d80db0c4e4c3497c8bfc80c7018c21683090e26031a216c79504360d8c2b280492012186c31087610dae097c96380630d0610842fc8161085a25cc3bd8bc2885b1e5410d83630aca0124804861b0c421d8436b825f258e018c341842102be17e40b0842d183e0124804861b0c4224f4314879504360d8c2b292c70bf207540b08c37106e213425d8fd8885b)) (q (ReplayFast.packedGroup 6 0x25ac10690a7101e074a0d4c01902c6273c315860104ce12845128ba7134e139c22d8a0e828f27c400c89ca80eb272400c89e880e718442cc86bd00e61cfc5cb83270662051c50e817f1e3e0ea41cf820b0d3e01d41198d1503b63db418141478e3e43d42cc861100e62e5c7328331064e0c240a381a906c6482c6ee896322ae3bca0d4c0c721ea12c20a3c6110b3201cc5cb814702a21cfc39c86bd14da006487a949f004227fc87a86110b3210c43bb80e302561d1429640738b32184435e90f51c7217b439d8485077205440a3832700e61a7403a81a9055a527c0da41a98b3206a2039c6bd0c2216642f683b900e6082c0d4cb9f1c3a43da039c6bd0e761214193814702a218442cc85ed077238e487a8a6d00320ab4a4f807303520ea41e081b5011a14b499341a98d7a38e4308873b090a05440a390f5055a00845bc81a901d101ce35e949f07721664376869f00e606d2156c33125ba0d8c94d424d849a3e92153c153220902562338483090e0e9c04a803e814f119c8324051a4d60b12017cd9324d9007600e897906c60ab200ec0a7005e25cc01b896d0e3e0a9c4b58fc510fe335400e896f00a25192153c2a7005f007405393c512e1007600e8051014e00bc23cc0231745029e1568afd014d0ab600e85711225089e7488abb1c3d029e01b80ef12ce0d8c4bc88790ad225944b9801d00a224bc7488969056222744b784c31fc2058c976924a80a30074489857100a2185c0248add1f0e25944a480a7006e0074489897310f225bc7788a3e814f014430b8049006e03bc4b38add1f0e25241b1897912ca21e42cc851b0c4e28f44358ab710e21f041698d2108ce029c282815f0c69029e0248a6080a30124028896d006e0d8c37c9527184e0f8c055894880a300747ce402f92ce007448980ef006e12b44b6401d803a014442b8964803b089c00e86d1009201444b2802f158222f4a934051844e00743688411044e00743688049117a029a00ec0510092007436c40a7814e24ba113c0491c2e3d4c4b2892f1cb2029e4b7870512e5014602480510dae089c4b380ef12ee25cc01b896d0eaa25e41568971014e2224963865312d630747e242ad80a23a42153c21112ed089e02488bd00a3259c0778977009201443aa82271cb225ba113c96701de25dc4b982af125e0a9c4a480510dda1d54156896504be18248e3884f0f5d014615782ad12ca24bc4b380ef12ee037c4b786c50aea25e200ec2af125e0ab44b282a712920124369822712ee007400c876d10f225cc9aa896f07c2031a00ec22712ee21e4157892f055a2594153894912e64d544b7801d2932014200ec2af125e0a9c4a482ad12ca089c4bb887912e64d544b781ef12d60b4c12f896d09da1c0c4388b310f8211e4640801d169e200c4b886030349089e11386c5055a2594157892f009223944bc896f0aeb25cc35191e2844f15d41d582268aeb012447282af0d962cb41d583868ae33e6c4b6456d875a228a2b5c6bf22a2414a2aec7511361096e12d8778869f24e400c8946826b0d2409a834e857b058c4e789a704fe3eea088cb670585011614180cb0c1a3a940f7886110b2219464f8ab70efe150415e804506920d3408882cf0dfa1bec3c48bfd185214cc09b8f770aba325c4be455d89e2151625089b6808b0a0c0f78ea510ca1dfc4308c9f0c1a0af40228b50857b0b54a0240458c1a0a0c7528861193e15040f788650efe216c5708dbf057a011409a834f0dfa1bec26745418c6e3a8215ec651004d04461418ea510c2327c30688650efe07bc1a486fd17fa30a41ff834d0222216452780cb057a14ce21380268a5705cc14682dd062e3682275c8a723450d2e136830d069615ac5a5434b91061dfc2ba834a897736e451e4441888226b425bc0ef255e27ba220c4b70882248a25bc0dd0dda1d547a5898681bb186c06e444186c619d44eb42518d221a5c543404783e2011c3dd422795d6026c80a406ba1da388a026c0c5042a01ac1138161009a3e12090cf27090e0484244406b82c21b8405586f9018a0b4c07780491c6a094496386990d2a1a7489b806a84a302ac37c80491dee38d412f80d301de02ac06282d302c21b84963806b04a221fc43e87c115c23e142738e7284a3331c0b0406b814e24644b390bb00d505f60be8e768243105c295812114e103160558997018a268c00c81630a6602ac0778991042a012412894ff16ca22f2128c6f901de264410a8e230756186c57887d72a52546a062c6f901de2644055871f06164d3a055c6f906c6058405580c5269e088ea7f83630092094445e41b98d561be453b8c19110214d488040c5815625941b1816108821be49a780c707c206e472f899d133603142a18992818b18ac35586e120ba32f4854877d10f902ae055836302c21be46dc8be910d62adc06286ab044609be180836302c222448804223818a0d8c0b080ab1b722fa44388cd5042a329477e94c8818b0d8c0b080ab0dc227840628dfd13d50316055830102c60d8c0b08db917d221ac55b86f90446290456c40ab86c6058413794ff044602ac4f586cd12e102ae1b1826f29fe4b1c024949f05a6058437080ab124a25cca2c80c481570d8c0b086e1088209bc024949f29fe4b1c11185690c564acc366887310d6244c063872d156e0f846e88c83015612ec25b9080818b) (q (ReplayFast.packedGroup 6 0x2e1457542518c4e06d44e88765139a058c4e781af0c96218442c8c9f156e09442c984490cee191c7e742518eca27340b189cf01962b1432081e4836b27340b189cf035e192c0a38953068615a412886011f9e272c87a81b484a31b841388163139e2894364885b10c221645708c9f156e1c0416b825086bb16a44d34353895e269a15ec51d0e390ad6239885a835f06bc4e6420b828224420d7c163139e082c4e889810de222a44e486291882082c4e88765035e051c4a98163139e09f413f8939123a0d8419d40d582c6273c06a89c884a31be48738163139e09c46478bbf04a2058c4e7827109fe0ffc4d3851b0cee09264e590f51f9d082e0a3895304920d7442d8ae11b862ecc16b84e7041509460a086310ee61e4c3dc888b084a45240f8424986a6274c3af82511fea063442d8ae11b8626044238b3c841718ac0b189cf04e206bc0a389530ad2032c1ae90c306a2216c42c89cb15c22adc5d98bf70a62163c0b9824908da00945ae820a84930af448e41af835e274412489d3056a0d760b189cf04e228ac1af42b5835e09244e98163139e274413884490686032c4308859193e2adc861862b189e2fdc33e9149028207c458787b68493058c4e781af13a209c422483530ebe26046f289cb0c562e320c6c163139e09c451584271d4a272c0c68938835f0d4c3b281af24fa1bb43a785790b0200447cc8a6f262906be0a389530a3e25ac0b189cf04ce0d4c4e981af0a3a058c4e787650892182c1bc81710b0e00fc38e863d21862d744e441af8892147c0b189cf056a051c4a9896b04ce1d941a981fd158a1a04305835d0e3a17ac1248627035e38e45c689ca8d03115c45242b5828e254c0b189cf12d6099c3b2835313021bc417188a906ba0ad228fc76502c6273c0a389530a3e247413f86811272183435589d31a022604359c85b0de22c44454879d13911aae35f92628d030d4c14884570bd71d944528f0506ea05c4576451f8eca0d4c149817306ee1476171898086a7058c4e7814712a60d4c0fb826704fa09fc4e8896b127224743b2831f02e60d8419d84370b210d863b285190a3e2b1428e82f520590d7e2f589ca86a7058c4e7835f13a60d4c87483090196273455789cb06c217ae4e68163139e340475285f91f9e24e42f590f528ee4f8a1a9c9cd0d020d7c4e9835306121aac3738163139e1d9455789cb0d6621646808ea51f9e24e499590f68d67058c4e780cb25591aae3b288a506aa14742cb468188aa13244c0460b8a3a105438e44c986324102213c163139e27347528a2b0d9224e44e58fcf0d7a38e21aec1ed02c6273c4e68fcf1a02218464f90c30cfd0d4e1a9835d03da0c240b189cf028e254c4e6860b13923f3c35589d10c66289c42d886110b21efc64f8ab7149e260433c8681062e0c7484b842712d6274c51985cf09920ffc01346ab8d56445438c92e10e2d1aae4e68163139e032c1b08d008c17182c4e8864791521bc44c0460b86be0c244e9860b03fa17aa305c163139e273449c8ea510b22adc8618bbe828f051c4e6435f863a2602105d0f51391051e1af82150686051c4e9820b1396182c0b189cf04e2340442d8ae1218618ac6e18bb31e4204641ff82d88c17058c4e786471f9d15c60518fb68417051c4e9835f1dfa27241058980828f0d7c30589c90dc615c44b58981028e26dc35e81a9139519d635e875f19ca350433a8a868d231af43af869704a233946a086758cc200122b8c75f040e0a24191806f058215c448e464782c6273c306893908430a74210460b86be058c4e78271077f289c42d8b1117050d7e4e8835f13a21d9417983bf0e3a3b3c30d43bf877e191c34a870b03b2190c20c860b0906269a323c76515362a340ec8646877f1d9442989808227044c281427182c6273c12f81f7077e182c4d38621132a19d449c828704e224744b5809d046a02cc4608b0c8d07115c19d467583ee0efc30589a70c4226540b189cf0cea25ac139891d013a01a434e918f05de2d0a33ac1f7077e182c4d38621132a081c40685170ccf119c52380a6845708ac645462182c6273c141826d050a24e44b5891d040e01a22d4c4af123912c604e92cc877f058c4e389cf077e12ac4d343bf938e26040fb825f041216a448e84670e5107de4a986210961078606081f7004207840e8869908ca540420983be83ef059c0fb462182c6273c13c899504ce25ac12f827d127209fc48e861b0c42260418b883d139627343008b111566358c4e446218dc605cc43e86670c4208043af91068ccf05cc33389cb156603043ee89c9139a00fc77e81fd1742274a333c18f0c4705cc010861901821f740e5803e8c43058c4e780cb0a6249b44e990c30e41186e4d3860b82c615144e744eb8c3e05fc275907f173d17ae0b189cf136e128400785b180d6269a2c5d26d0ee115d60b189cf0c0e415c9a1420b96da15c448e925f0a56082c4d3457182c6273c25489b68a37058c4e78a2b10b62b843008653115a3c841ff806689871bc43ab86bf24e601dc3a6866324d912c60b1800f139d0f0625089a6864f477c93a42ad90c229dc02e420b82c6273c25780291239074e0b184a1139d06d62a289a6835300640b189cf0e3e19340d48a4d12a62db41a7414780321c7c4238981063a26dc6e781470ebe3f246a086e30aae49b47da89530352) (ReplayFast.packedGroup 6 0x478c49d433981de00dc4eb84ad124627ac02489e123c6524c49f432f8092119489b8217870a120a031c211061e018c3b1820d0de201243888523065d018e1878211041a1bc40248063042e2b2429182eb065f44dc2cf82cb029a041a10bc7a1041a014c37887151a52346410b430f8de201243aa8076842f387c2468049042e167c89b42c98ad244c416482710a6e011c10886b8859306043aa899e857b031c4c542b98ab60922138c16113f5025656480948493122c5b583ad0b7a4bd2100c2071a2a2fb468341f78b363ef20f4c317041a35520f1c2e30eb20c7446c85210a460d120dac6ed0eb21a240c0c6ed0eb2472a0bec381145505d616e8209046608bc14e818482c7053c085401b8dda0c8c3ac801b02a615aa023c163139e011c007414582f6290c562862714c50356187854e808f058c4e78545008d03367ed86c880d70a3411a4047819a272c03589cd12d619340b189cf0c02011c4ca826d0107367c515406b819a272c4d38047132a058c4e789cd0c0201ac4e48083028a14640b189cf1302298c4a9827901a905160a289d0812b119c3d280948107273431f8519019e020c3218147874e2c0a041c047132a076c0ec881913a64dec4c08163139e1bc416287270612254c13c8aae80d703344e58163139e27344d3806b0c4e16c431e81db13a20d444e98c97130101ae03583ab1396011c4ca8163139e055449c828302ea020c2e2868d0d36166c2d793db028e404a041c047132a058c4e7818108ce254c8508e99222e2744041904682eb055449c8047132a2cb473b8699030242844a9873d13a1055630f817c828b058c4e78271020903360aa89a721ea27240b189cf139a3f3c0ba81b5019a24e40b189cf008e26544e68283112e218464f90c30c522ff2066c981031e186428c80cf0d82033402381e3226a1f741d38457028a352c8d541e38de2011c066851903c6063c30c80cf0d82015c22a83390b1e443c19090d70795078e06782c883a70ba412041b582c6273c0238995139a43d44e489d121ce09c48c28a3312a606a6273813082eb058c4e780cd13a605d44e88271031b415c51341758d8244543ab8b1d23a905564d38155139a05d40b189cf008e265487a89c912d609b45138859156e15d44e88ecf0612032c0088c4f13a505d60b189cf008e265487a89c912d609b44e68a2710b22adc18480cb189e43d44e48047132a15d476789d113a64454814875707fa2604694848c82ab011c4ca896b134e43d44e4817502aa27420bac163139e011c4ca896b04da43d44e480cd139a289c42c8ab702ea274c88a86bd200d05d60238163139e032c73d8c4e82ab15d44e641478122025c15c413188ce05d2066c9b702aa058c4e780cd13a649b409886bf094212a44d3891d028e254c3a181a8828f04c406689d324da011c4ca89cd02aa051c4c084c313a24acc571818c835340fc04e9361051a43bc0eb8235030904c60b189cf136e04c423383c08263011c4ca89cd12d604c44e88575139203344e9926d028e063442d8ae10c363164507413182c6273c023899504da03344e9926d139a05540658757222a06a46c989c91f9e272c7c58a26819b074c0b189cf0262272c4db89cd0c0206d41e08163139e14c40658ecf141e120c4e483930199074e4db81d308ce269a098c047132a05540f181b513a204c44e641e382c6273c136828304f225ac49c91ad12a504c60b189cf0a62032c6178163139e26dc2508a27134e04c44e441b582c6273c4e689b704e206d42508d01145609244d341b582c6273c4e68531180106be10682c902e30f7c166415582aa05c4197898082e3055402c87a882ab0554023926d067e26dc4e68163139e051c29881af02e218347e78601127216dc4e541af808e26540b189cf04f2254c31083c082e3058c4e789d3019631720a3c445028e07a490041478c96011c4ca856902c6273c065814702e2274c93689b70cc627344e58601035e274484b82710c561b24790885b10c22b8453b92e31e2506be0b189cf008e26540d489c928be113a0d4ca9f130105c638f81a8828f1cdc4e986e70c96058c4e7873713a614c42bd8445008e26544db8201100a19b40a393d509423f3c71189a6828f058c4e7826d05060a140b84047828e06bc02381a9888a0804335417192d624e40b8891c828f058c4e789b7028e12a448e4147835e011c9368663139627340b189cf03c61d1c3af864b02e60b041bd896b0552293449c4047828e254c0b189cf008e274c0d481f704ce2744410896a8353058c4e781b5139606bc32581a9188627220d4c981136e011c4e9875f0e0e25ac93e89d1036a272c4e69097035106d602389d3108e19d2023c9cd008e274431581b484a30a4c106885e808f011c3b282bd02c6273c1288173123a14641a94251939a058c4e7825106ba24e44c086b31d490d760b189cf06be14641b0835c86bf1d9402382bc84a31d94023871f035e051c4a98163139e099c13e827f12d624e448e910706c22e642c98453000a0c7c3368171831e46ea023c163139e051c4a98627036a27443b2804706be09f413f8939123a05cc1b08590808f189c0da89d1139a058c4e781af0c960d0c065885b10c221641288b11193e2adc0b88aeb13923f3c3ce8bf7189e19e48218141008d0d7e31381b513a2058c4e78d011f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27644cb893b0c5643d44ea89b91a461ad423092f8801b3e1c597800c809b0214a19400d802600341b1816102be34842b280ff0c6a21fc61091b31bba013400e400d81fe037c8d980730aca004c00e8033008e36e411188710f823774064800d0d6a3d7c4c940c994222552006cc21047e00349a089b8801b36e402384ed1e4a264c48d80c90019037e87a804280e746cc0098ddd0aca0074108815f00e61d540b08d2101bd0396009801d1bba1d540b0815f042234842b280df810a18d2039c0490c2e1b4a021c04300e603bc08d404380e603bc01986f1006e0afc00980490086037c389876305c613240de85990c1e2a3a06fc043002600740b086af00e603bc01982bf008e117c2b280e5133a24cc7b080df133103960398013003a0584357815f057e011c22f8565061a1c8c43f8fe300e603bc019803706a6335402180df14a9010e009801d02c21abc03980ef0066057c15f804708be15948648e11008501ce15f804700260074072899100e600cc01b80531352253c130812116be0582090c073023700cc01b87551f9501ce0728991057e011c2b2804900e6046c1b189a902be26bc3158d8710e6327c5fe8935134a129ca49891882370584009801d01ca264418686af00e6057c4d78c3d0c561b34440894f193e3e1c5fe893480e7004c00e811b129e03944c8889b135d014637a8073073e014208dc11b1f0e24d208dc0e50092066c08d894f135e18244d5815929460d8c48c89a9094e269208dc0e513220b4c009801d04d21be415f85650d8a240c138836304890396009801d0172269435a82bf1a7a24d42b28049135e3d844d5856f15fa486a042c87f184201365a3823f2a82264a009c08522c2013410686f702360124231869f002616645d14013810a0a3c14d811b009a118c37b8d910072277c8b0820d00921a7c009859f020618541668329048e00140408e6b09022ee2042c04d0422083437b811b0092006423f86d91b2200f431f92551dee0c5c541406d8296018e08f8c96809b013419686f502360834031806d1f820d7c564844502c60bac7f5800480db018c026832d06fa0d8c1068b4f192e04b40368aef0296473a036c12d060d018e02686f5065a046c1068049226e018c23391cf042e2a4a031c04d0dea046c024820d08ce018c196836315de095c14d812080c70cb41b186f51f820c9c1af404d82360834024804d00661bc489b80630b3a457c036808508ce10ba036c04d0066046c29184e7006e380c036806302b61bc4024820d226e16746cd804702c21ba49118461148221f440984bf01da54840bc808505364a9404880e4810b01340198d9b00da056c8af8085006e0cfc2539222810b245c4878dbd23c62482031c06d009a00cc378811b0092083489b859f00c60cba036c04d00661bc408d8049041a44dc2cc84d8809b013414a811b08fe06c403686f9008e058442a83af09da058437483b4809b01b40d8826f0df21db43d08db90df2058402386e90092013443e8ae12002088a026c085245e1be40b080470dd2012439083c32002011c27681610dd248bc390804d26b50a66223800484df1be4036830b023506c60d882951d21088e6c4870112aa0b4c4cb41b18df21f3c036c161008e08dc3628ec700da06c452c8223133236e449e89e304de0a3c74b8b3f137509be52c89991b72011c3748957147a21ac55b89e30dd23f842604223a1ea046a0d8cec704463b1c055806d0df20584023804912ae26644f08b3713c617e40d8893d1b722d5456c41b180920102036c11b0df2011c02485a100da36e40d8834505321b6491785f917e609ba1a2c06d008e046c0d886950b421be40b088cb06ba2b620d8c5a11b721a547638161172a057c0d8835d068a264a1aec15f0b4236e437485430d5a2904279887f09ce335476d434582be16846dc89bf210a24da0d8c5a102c21ba42fc8a7518fe23a452081c110fa3d3c4ad406d8b42046c02381610dd21b140d8834522be0d744df806d12b636e451e886b156e1a8c520435da45e1be48af81610b42232c4488b2722010d168af863302c23bf40d885a1008e1b141a289bd146a232c59f43458c66168408d8ec700da011c37486c509c21a8c0e0ca4110fa22045708c9f17d24d2a0d8cec702c2011c4ce81c114b237fc08d8ec702c2264c997854308ce06c2187ceb3175106c6319902318723aba08dc11b006603bc15f820d03620d8c1968b1b135e0d8c06982bf1a7a03bc4d486f5008e1b946c3886b102238ba0d8c2bf008e0d1408d803302c203bc22c81b1134a24d44d78fe110fe33543ce86cb154506c6077882d02c1046e37c80370236366c1a2820d036233f41ae8755065a0d84187435d868a037a0d8c35d0df200dc08d85651b360d1415f81b1061e0584701922f0e4248540618e370a7652321b0cde506be058c93a435f8eaa1c1a1aec6f9006e0d4e41c89ae868b0afc1a98a59061e0d121a9d4ff006603bc1a9836314b249821a9c03301de53fc4d589af0c6602e415f80470dca0a6458d86ff10e2335460c83530eda35149304353806603bca7f89ab0c660cb460389ad0bf6337c1c983530d6226921a9c049053208341968257180e26b42e685d10c960ec48bf8561086e403a1a2c04702c21be401b8e03245e34f43748ca1228506c6077803703610cfe4ec899713aa) (ReplayFast.packedGroup 6 0xdc02180ab15ba17e41b18161012611845e181b9137d024e024800d006e010c0558add0bf20d8c0b08013242615946e34073806e03bc00680130aca0afc69e933080a7010c01b800d03aa02aa021c073008600dc00a8053129a1be41b18161001a01241f1934e80e700540298043006e03bc4c8894d001a266c4c9836302c224cc03980470a862dcc2ff889d133101ce021803701de005402989910df20d8c0b0800d07c24d3a029c043006e03bc1b18161001a01240ea805312a225644a78add0bf251ac2988543008e3aec744914e80a701247b24043802a00340098049008626744cd894d132e014c019862b160a239ca6a8073008d010e024804300a625444aa888d11c5010e02080430066159400680d3008205848a1887d15c20134150804901261b62026c0ef0aca0afc02689a68127004c006803301a601042b285f902be05848a1887f183250549098a910542497c23f8582808700cc077800d214a0c2c4a74041801a1bd43ae831d171d0056020801502be010c2d0800d0671010600a80ef00820afc01b8ceb1a7a00340218013242615947d44015808200344d682bf1a7a010c0098565003a057c00a89ae80e7464c4174041808616841a1800d0092024c0398363006e036c055804080e7024c1a1807300a60124540949301c901ce053804300e61684049830119d617ec0068013242615940198f430239029e02185a101260c04023846119d6057c03985650026005400e409382be01cc00680430b420d0c00992130aca007446580a701264ad410880472446118456940a786c600dc54b81608127003402188cb02be004c909851521d601cc02180130aca007486e8937014e00cc77e8093069d029e02180730026007486e89370aca0844023809388c20052039c043001a057c4f591f5001a01cc4eb89bd0092524c43a4073808600344f586290b420d0c0099213003a01241b1803701b602ac0b08205214a0c3455b9035127e30dc2fc8abe80870034362807304e2010c22089e08087010c362807304e20d8c00c8047001a004c0af80930066029c05f89b9137e18ac8c9882f01ba07ca05fc6c500e609c400c804706c6010c0498033014e02fc06ec61d1c4611fc1d58467037e357a05fc6c500e609c400c804706c6010c0498033014e0034009842d094e36f405f847903de180c009801d0d8a01cc1388019008e010c049803306c6029c0068b7d0e7a2e4a05fc00d01ba243a053c013003a01244dd8db913aa278c8c980bf105e248450494931279024e1b186f5001a004c00e804900a649ec3aa83091e9633ac4dd895704c229e449e8f53017e2482021c6c500e609c41b1800d0aca004c00e80490126010c077803300a649ec18480a7137640ec4ab40a781de4abc0194043801a1b14039827101260d8c009801d009226ac4d7804300a649ec3aa894f06120bb41308a791269010e00c83631352269402385650026007402480330086129c49a949f1231024e4d684b713c101ce1a1800d0026484c2b2871f00e600cc01b821103f200342b28073006e004c00e830d00664a7c43f8c210686484c7258053042200340098a5b12ae0e64711407380260074186800d2426029c43f8c2100e6024c72590d4812701cc0498db9001a01245be8b0508f1024e077821a80e7004c00e830d01de024c1a18013003a0c340538073001a4ac4009801d061a454c00692132a62139c71140a7801a004c909856523ad01ce0778013003a0c340398093857e269c67489a480e721f457088ad09ce159451e8343012617e402480730db1024e2738e2312ad01ce15280a70e3e0034009941a809b26bc6c389a88087361c6398a08801b037c02180730c4e01340068565002600746dc8033006e084437887870e2e057c0238755067e058429b86af0e4221fc66a922301ca118408d80308087185403980ff1b7200cc3788627008644d42908715002600743aa81610d5e15940af8211008e00dc006804d0f0e0cfc29b872111061dfc43f8cd5059e012407280310db2024c12f830d069218a495e40ff80e6189c026800d0b32183c72385c080e7037c07f933b01fe0844023815f00e6013400685650026007402481611a42380c390887f19aa089c30a92450062488c230811b90f6024a07fc073009a00340218565002600cc069861501fe006437b84631b22058469081df007a00e427980231d1e277c27386ba81ff387c039803301a6057c2b28013008e03fc3ae81611a4213cc3908f431e4a21fa07fc04700e600cc026815f001a1594009801d2446088c35a84611ea10326231804926e2491203ec9bf00fa0322039c04321ea185403940c9a506278a039c073008e004c00e836302c21abc0af8037009a00342b280490db22b741588635244600c443f81c119aa024e607893280e7010c02480db06c6141492583e11cea1aec31f85510b3a0dfc0499072809b010c1048073009a0f14023404d80260074039836302c21abc0068f0f00923d94611856501920132053c20f014d0326259807306c6058402480431eca00342a1889d13262d8449b9445137d01ce03982a11d21021629b91931c5501ce02987cf00e6014c0af8019008e00cc00680431e1e43d46dc9193108614e40428f8f1a46235a042c90f094e24da039c05302be00640238033002600340218565003a)) (q (ReplayFast.packedGroup 6 0x18044a6827f122e003c70580cb047a08dc12f89930556315453b8881054a082e9f8904923da174c801820a85570a840b5860105550abe2a68910855708f4705800f129a09fc48b8993054205ac12f82a527e21254a3542a58316016401080190d7e0ccc1298255254a500434d869d073a0e3446a42a1929a09fc48b8e0b047a097c14ac02105290a6e26e8046852b18640c780f70a5e072c4498cae851f098c0b5823d04de2584022894a84df256c86a835084c7257c0858279134100360068e78848b00342ae423d801a134a113c00d0d6d028600680a0844b00344584223801a1ae20bbc00d02ed086e0068346842f00342ed4187801a061a108c00d0b69083e00686de840b003471941f9801a43da058c00d016107ce0068c2a83cf003485941df801a4bfa0eac00d193107260068d568387003495341c1801a29720dfc00d247106f600692b88373003450941b7801a4b6a0d8c00d25e106be0068bca832b00349054193801a495a0bcc00d230105c6006890c82c700347554161801a2bfa0afc00d1649056e00682b682b300343b5414b801a250a0a1c00d13b504f6006899e825b00343b74121801a25d208ec00d13e5046e0068768821700344fc40ff801a1dc2077c00d1381039600689fe81bf00344d840db801a2572069c00d124d032600689ec818f00344f240c5801a281a05fc00d22b225d411e899e814f0034022898a80db49b47564063801a306458386c901610116021832d041a1bd435f8019008a0154031825d03220b141668af5023e041a031c0a70089014e02a8059065a083437a8019035e4422022c20d00320cb402286f5018d0116021832d041a1bd435f801904ba01140c782cd07162bd40318106808b003435f820d065a097437a80450d3e06542f1917f24da014c8b98b24808b1afc106832d04ba065400686bf041a0cb412b86f500320b34233807f008a0b1408f810702c61c1c1b28f83060d013622b83d4808b003419686bf041a095c12f80430dea00640238039020e058c8bf864b287201146e789fe808b4ad40499231001a22c467e80bf09e22892021cc970d7e0834196806d04ae097437a80c503b6191420c8043031e01340648b788087003400c86f5041a0cb435f82cd0716047c083807100fe03140ed86450832546c31382cf00da095c12f804301261a7c24580d309a21c041458873008a327c4f989ed1286487c4cf40d38d7e1bd410680c500320cb4166811f020e01fc06d806d04ae097463d836522e6034c85340db8b5a1a7a062c06d01b60314026c6bf041a0cb412b825d0dea17840c8804d06ca014a062c00d00da083419686bf01b606dc37a82cd023e03b4167825704be097402180190e3e024c1c58107032a01fc02c81e724ee44241f9917f06ca1dc4298857b0afe10745078fc70189036e106832d0dea0b3408f86bf00da095c06d828b052e47ec183815501bb00349f140db801a083419686f5059a047c16786bf00da095c12f825d0086006404980d301b60e2c0838edf22120324038917f06ca0b6c2bd85c1079601144f98943133e27b431581ef0c0634d2062ce65008a031206dc20d065a1afc03686f504ae166406485c081a71afc02c81950cc2166476e917e8193089467340c782e20b12022c09311a6216c5708703155a3cfc0228eb4818b003400c804713e648e479a8bb11b8502fe00693628157166c1c185c480870cb410686f5059a0034106832d008627e437a8019058a047c083807f00e23a6496a406d865a083437a806c814f0cb437a801900b206ba036c2cd003201b2021c32d0dea006402b81af0dea010c8ef917e80870cb437a80fd001a1afc106832d04ae097402b86f50b36058c085911d01e6050c02185e1014e16fc162802d03b60d9401f8771082a163a053c00d13f20e9496a4043841a1afc196825704ba01540ca82970085024e84b8019251d01ce09e831480a700345ed858b0ea5013635f8ff680930a144954043801a27e4020c9290952270a01bc00f04e100ce5bd89ba806311341bd401d8dda0722006c00d018d005600c804680271a6c0c9400d806e012401980d3002a014c0068013242615940af804102c2450c43f8c19006207cc00e89d7297e2a42018c037009200cc2b2800d002a01040b080d3228621f4570804d00a6004c2628031128227ac2ff857713c5007601b8049006600540208565001a0584069914310fa2b84026807309ce13b4023830b009200cc2b2800d006e0054020816101a6450c43e8ae10086013443f8c2100a6004c00e92130c7e28d406482631792065a039c037009200cc0068015008205840698013242636c2024c01500a600dc009800d242615941088a1f0e26057c02381611c060c24675872b10fe30640f98461213500560298037002600740218015001a01244c9899b018a265c499803304c62674a6a8a7914ee0c24440927b19220582029c037002a014c01980731326265c04982af20d1024e1088047002a01cc4c98461001a266c01b81c300921b5c3aa87c680e701241558ac080a7010c00a800d018a0aac208403780860034024803701561d9c3e280530086085403980930dee2ba2049c049001a00dc02180ab15ba17e400992130aca011c04989bd08c2029c6dc8bf113c1029e0068037008602ac03987671c31024e0238049001a) (ReplayFast.packedGroup 6 0x12fe22c87170e2a12fc452450784f6034a282c5a104a913ce37882bc89b7134c9e38046890b2c2c89a443d8b3a024221dc20d028603bc7ab80c920460de62ce835782060b321a3c20d05d243ba19ac46101dd0cce17482bc82af1a944df40ab81561bd437693fd0dea2622055c0ab02ae0ccc35f91d30cc23e8c0074333823a1afc8e98661066a0ccc3148485018d055e0558157005e003c12ac11d0c52031a017c757005d058641a89ae82af02bc0558bd9254603fe23380e481571afc05780ab01fe00bc3a6874b24ea334c0af40ff82ae1afc8e983350cc212140b040ab808a02ac07f83350e720ccc35f848482c336e4022898c80271674103828d254a45b400940ab808a02ac2cc80fe815702ac05740ff9b722632055c2550322189c1038015256a2f64233834724da1cdc07f816109b62ca403d85611c9e0d5c05584371dd2535a1a3c255256a2f6423386bf0ea6198476f8cd301b9095635f8207226e081c35f8255051a037217fcae11dce35ea0e4c62b0239058607f81c9087a2ca2057c40100a6256c06d892d0c1a058417f8859149e218464f885b15c2257c705894d0196005437584f321aa289432884f509ee472461494110a660114318894912a202bc3d341618a0a100402183790b3a05844aa86bd0dda1d5c1a39273005e1a9ca62843a8a0b1004496805301b6256c1bc816112aa010c35e894d002a192c331866124da0ee427986ed0eae1d3418491d312a214144ab8f191445141694e8a9f059e34241f78d1d179e1f94583818889e7253449681ef01b618344af90ab05fd10061bc80430772014c02186bd06f2167427985f3031e08f44ad80db0802289c4ab816b03f113ce30c804288771a7c1c485f686f3256c1bc8957008613ac06d402f8d7a00bc3a6437986f210ec62080da86f3010c02980db04be08f470580a506f232ba21dc5a12915010e021843b01b625644ab9071188510ee4a5805301b608f4147832d001d010e4ac805301b6256c15290710876252c14780431456367c4a4443b82c225543ab92ba82c3036c2b4800e80a7058421d875f09e649b4029894a89e710ec3af8707129510ee21d80db054a0ce4275d0f52169110e35e8661090910ee843843b12a2036c192926d044e03643af83b7094207f4865894e8877100436480da864b089c3af832503f60eda134d10704d201b2200c85b002a2544230856301b50ede12f8f8101b10e3610a83148543032ca8742698d161a5c5c48bfb000a003c0b9875f147222ca087ca17024209a40a540138b32004a00cc679080219fa003c94d04fe245c705823d0542003c12f80070032264c010810f000a0e341c983b707560ca21dbc0cb133626743008ffd13310e3622a83d307b6110c1db843b1bd2187c1c689a322fe25ea1c6c99b133226749a788af14ee22044bd8a530de20ca4231846909a5001e11e800f129a09fc48b825f1c160084087899d0762264c248838d07a611540038004871b0a844cd8329075626641c9894d04fe245c7058021001e0ec41c68993133a032c24a84eb19be208c55b897b09e6024c42644f396262fdc4d144eb8c522672037c28900dd0d961b2914489cb180c5aa40778d7e01da220c3170881138e19392e8884f1464213441b8072106a125c03d1bf509262338248848f091c12543518c560d421b7c66106dd0f562ce83d4898704540d0401d8eb20072196c32d09850e163ac838489c31bc47a544b38966159a26fc4b30a5913762598526820f12cc08344db896614921f8c4b307e10fbe25983ee821312cc08444d98966157a023c4e3008d134e26d804689a3137c02341038206011a1f5c3eb008d131e2868046898b144402340fb81f6011a080c101008d1306287804687d30fa402344bf8a26011a25bc555008d12b62a8804688ff142c02344798a12011a239c507008d11a6282804687cf0f9c023446588d2011a231c463008d1166377804688a31bdc023444f8df2024c51f444d8df2024c6ea43fd8df2024c519430f8c120c3a037c20700dd07d637481f486cb0ff4814406186ca0182222c6e7140101de37a807688830a4c6d0442f837a50ca042c6e50109108e3748422885b0c8c2b544278e1a223a212c3232585106e0ed9242882735d408544118e82042a1f9cf0302150f8e3788f9e849b06f49fb42499e8a0922125c24b04990f863568a9486df01641b743dfa1ea10d2190c0a506410f5634c8800829b41e40a643378dd20cda108c2e904210f163568d1087870a8c8b143c18c3e11421dac7eb01dd0806146820084a30c7c12843af8c322c7a1ccc61908250e2e145881c84c309845d7438585e6131a1c1c02d0f050dae3ac836a87031b0484e437d8eae4b7a1bcc61912010dc6375865a86c7187ca3b43618c220dc21afc2a309d50d7623580c686a7106c08e434f89ca0322086c10d01dd0d262a98120868f1d5c3554345a2de048219fcce101bd04ce2cc813286733ccc06d432f9ab603ba194d40102790c9e6ec810a862b32b415e430ba5aa042a183d38b018d0c063ec80de85db35f415e42eba63a09c215fd3f104e10ade7b1810a856337cc13842ab942a037a152ca1b01b5082e590814a82d70e7c7774019933a001e15283b113260a840b586010196315453b888104160064003804684170a840b5823d046e082a152c2a102d6))) (q (q (ReplayFast.packedGroup 6 0x72c01f809b09420c02032c227047a097c0b9808d054e089c010823d0242002422a825f02e6023400281990c320f5c032839d06910666113823d04be05cc0cc808d80420c92004c0d9034e089c010823d02e6097c0e682eb011a0024192c055204d00260108b6f02e642b4010817301d60024153c19902e600841dc8065204d0236010817301d62dbc04689710c322dc40e583d907b6409c12c9259054e188c095841709be11fa0e6c0d9047a0c9493690b6811b00840b980eb039a07f412c94e30c3e1ddc1ec83db007e0dfc04642598eca2b142cb41cd839a0dec30f876529c5069e12f8227004208f40b9903316dd002601081a707b20f4c09584810c3e002452f425590b22adc4308c9f10b6379c588846d0196193c61e8bf70282489431485a31fb2410c3f68f0a82ab180c300814a80bb057c12c804102aa008c87a825507be055c2fc805c876311a413ec463141d017612b86c910c229dc13e805d0c56111a13ec9eb0c5627ba12cc04102aa008c87a83ab07be17e41a782570d92218453b8c9f245e3a1c2e583b107a6112433b805d93ee01744a04257842a09f410541558082052c87a80c9245e055412a82591c45095685086951151055608e860304e203c6111946a8083119c16380412142057a038c6bf238901062338a0f0c3e119c87090f503260954078825908ce3a64349869b0b3601c412b843521da05540ed82cb131210d487a819304aa03c412c82c707c60102223c4a9125110d687a819304aa03c4007825887c743d40c9825501e20964273809321da05543138a250c0210d212cc4e7023a042c13880ef062a36c42a1846884af097c2cd84671d324f6c038869b0d261a3487a861f07be139c12a80f101260b1c0c980d904b2095c0d583091cee189c01682cb07c620bc43e91d7221a0d3c0a78a4a87c7024c570838d0dfe257a18ac11d0216088c6d842558c3e119c1d587f3143a1a6c2ad848b0f02546a078c01521ea024c16380af04aa03c418a843507c611844df81571456180442d877d144910d687a82c7069d0f8e18a80f1058e024c5d3910c862b43d405782c704aa0054049819308ce014407784612102139c50740f1815e0b1c1f180d304ca0c5407843e3815e4b4c18ac04506290d5e077827f12350b1e30f90f5004210d2078c61f08ce0eac09080f125a5095600a80930216270c4f7892913ea118413f8ba6829f282c4fb40f58126042c4f789f504c603d2028c05104aa0724085814f0f56037a0a7c1c9021613cc0a783e30a4a189c028814f04aa072408582c708f21c6c15e91350752115c20e83e9041a0d5a163c62700a2072408580ef08ba0b1c29d8271109603221f3c46517b10b1e313814f04aa072408583e30b322a141d4839f057a0294378902303be44d403f82c687c709540e4810b029e189c1f18599150a0ea41cf80a5057a1bc496c902287c7151413886a30362047412a81c90216053c02880c90a521b9c22a80ef08ba11b431382bd15a20f8c27384790af616242a18a4110fe21f45a48c19102612f41ee84470762199424e860301ba02a4517814a87c70af422e86271fca44d41d483e310960f9a2a2c1c902160144313853a8a3711e422c851a8a772c2405e45278eca149a29cc45109a514be22882c48a0b13c4282422188a2040c26840ed90263b4c15e80ed044114b61468d268a4f2a7c15e452583be0af2282c6ad0b2911fe239847f007d13860838070829f014415e814f08a2141412a88a909c1148e26483768a3f114408084b70a270b1c34e84d08a0b0484282823d029e00540e082710dce20fa282c62700a20af40a784a309c3072408544a388f2298a0a7c2bd029e037c02886270392042c251811d161209c469081c1189e117c65044a3857a072408586f100a222a412a43a381be128c07743879ebe04821b7c26501a506d626482bc830f44ec15e414f82420954028862721ea0eac06481c9023a042c326851921422bcc34c8765030e04f2028c6270a0a031c289827100a203240e4811d0216193407281b5027a0eac0a78121030e0e1c0fb4187875604740648ac3030e1b3c0a541f781a6050c25380ee829f0eac0af83870d7e119c0a791c48307484c122936a82f305dc0adc2e3057903fe03b82bc816f08bc119817f02b5014628f8505018e144c13886270392042c02880ff016e053e10682bc816f166431385c5016e1bb400a814f11a2060c01c81d709ba1c6a0a7c6ed0b321af489b40ff829e16ec0bc80a50dda166435e80fe82f307dc072414f816e1bb42cc80150b8205e405283a50746053c0c141798dda166435e80150d3e060c233803d029f00e426e8f5a816f166435e86130b6e063c51485bf0cc20dfc53291d3014a02dc12e40518a2609c40e4810b0a0a031c313814f057a184c2cc85bf075244d4028414f8a3e144c13881c902161bb428280c70b32189c07282bd029e1c6c5cd9134829f13840da86bd002a148c290871108ce40dc1b783a5233e0fbc1618adf020e053c0bc451f8a3e082415e451f8a2609c428280c70d7a072408586ed0b3203fe07f869e8a3b384464845138a26039228dc46509a5145607782232411144e28280c721ea050c06480ef044632f47ab887f183212442ea451184220af2287d0f50191136e22c84da8a1b07dc04b450b87ba134a284c45d01dd) (ReplayFast.packedGroup 6 0x2a401680d902a6056e29080e482a7002411e802d02b61c7206cc76501b24c6c340833a829347c457940b18e42222c39140098012099c4a5822701620b3c054823d04be05244aa81731aa205448fc82c282930024133814882a30084a40902680cb05cc0324149894a254206cc76526561c740fe8ac48163002413382270162100484840d1a04e054c0a887dd007e03e403093bc81631b1c058404789a2393402340b1844e066c068825f047a089c00480cb04ce02c40a4895f0802258405481730366347c04981b50a621c8406c887c836710044b090ed03fa06ca0dac0a9047a05cc2c7844921aa34ca0d9c4e721da31d44a5830905be0dca0a4c2270152066c11e80d10eca03e2097c76508f21c7206ccae1239102c6004826721620c02016c02d0153002406c836f01b5016641780b0805b052400a86eb025e016431f825f047a089c0b5814301de0654111846118ee202c05480e50eb21bb40108177114a0bd4016835506ce10546ce8b0b18221a3c1c486191bd21d32054c01508c2008424f80df02ee084c45280a9082a3cf46ce4149844e016411e814902d705cc0b5863e82933484175812f023a01641838627044e08f412f863f02921b9c68c8bf1066a116c01086270a12037c2608b0b090600fc1c981fd03b2168c0e788230c322a640d980c88293089c02c812f05d618fc08e825f0bf2083c0a486e70446348484682ea829303bc010845b08ba118406f84c10906052421984d2833f424c5888ae12672113401587f1072e16aa097c059001208f4113825f04ce100409790a5001e00840b98d51204e52040a9819f005a4ef4604419f8c3216442c7806108ae4ef4324412f80b2002413382271a3e08f4097895502e605ae3b282390c86105412c412f844e0024133840112c2032c02c83070c4e15a4097819f17ed04be43f8cd514850196595821327b60ee40b5405980b203641138065058e0c02032c32f094201660328d2105d6002406d826501a601643138227047a097c08e82a7025e046c17b8167000a07ec18e886b156e06d218ec10b01261c0415e82cf063313241ba42f7854e0194097811b0216024c02c8627047a097c17b887d15c21c0415e82cf0a450bde032812f023a348417581b584462fda097c2a702160194049811d1a420bac00480db04ca034c02c8627044e08f412f8173025e00140fd82f710fa06d43208372836b0af403282a705d6189c085802d04be08f406d809300120994069817300b204bc002822703f60bdc43e811d1a4206d489d42f795c21c0415e82cf06320dca097c065054e0bac313810b025e0b3c6d1886b156e076c016800901b60994069823d02e604746908645036b2fdc20a8ab4825f08f4113800900b2036c13280d300ca0bac08e82a7021606d40b9862704be4ef4097803f2a36106417b887d15c20af428f90d31606037a17bc2bd0a3e0b267f080ee825f0a9c7b640f38012036c13280d3047a05cc57088ad057a139c079851f025e434c18042a780b20a9c0da823c854f019417586e7047a002406d826501a62bac0b686a305ee18ec69082270686097c2f5837702861c340208301030e21f40e1cfd301dd061e373872105920af2032c23d030e08f402c81c30012036c13280d30c4e089c12f80650487050c085801509da024c0778195106101960b9875f06f60e0c0fd800524da10c202cc6270012089c11e8065015e099c13280d3030e01642ab81730ebe08e412181cb0e9d090e2ab84392a36164a11cc1fd03b64caa02cc009015e099c085809302860024057826704ca034c00a805900ae089c010861f07be0c0422184e908be484c840418795d60bdc0bb40658012089c1758d21030e019408e80db04ca034c010861f07be0c0437380ef039b38dc6484065830e036411e81cd00ca089a0e6cd1f0012099c06c82eb044e08f4575895f06a22564309802106c60f045ad803e830f089c02083010012061c133825f047a089c4aa81cd12be03640b982eb1a3e34847b6831d0486036411383630479073631d81cc830f34841758009044e08f412f811d01b6050c13280d302e60a9c575810b0d4608e4064804106020c740c38243807e546c229858e830f348402c80570c4e00f40fe81db030e0dcca9890c519360d0427384f108b60f7429c423985d61a8c575810b012608f400480db04ca034c0b98d210c4e089c12f8325007a07f40c387232a6221fc2738c21048608e41bfc467227d08e60048d2105d60c0411c80ee864b089c575810b047a002406d826501a605cc08e8d2105d6016412f803f2a36103c20c8b0306020c742cc8613023a348407782e1053647e442e80e108ca134c34585c30356402a11cc45d04724ca2170c54305c10c7629884ad05c313c46d842a7828608f4113825f007600e432281cd80b2015c45488950bd5061e184818706e5072e18e82bc834f18dc3b94199895a134a075c46705be0b8488540e98a62093204dc6ed0ce9023607490ad0b21019606084ab0601002609080d9001e089c0108121047a097c0b9800901d6069c22b85eb00ca25e43af83b706ee07f4094913b0609019638f80650242089c11e825f034e002422b85eb004205cc0758b6f011a026ca93816b27b5026e0108b6f02e6409c0a9862306910236113802104be08f40b9832f0242002422b80eb078e)) (q (ReplayFast.packedGroup 6 0x64612184a282e30ba437884a315d603ec847415f935e3f844d2412d88ca0882095c99913d2278c66b896e81c71af48cf866124e50046008812d027a43d4064811d00a20104326814b02aa1b6c4228c190326173204ac461137d004600880e2808f216c8ab80948023119c008401f94e6121a008c047025a03bc0c88011003e011c096813d01de05c40af811d018e02bc1138195033e052c112812a844f0054375805108c2047406387991ec220a40a58619004213bc24185211d1d05c607e85c90d6205c20c8c19302e3031400a8461217e0162095ce3d0f5e471a07ec0af04be002413a817111b9011e02380e3825a0af204ac0cb0931011e2338011008e00da038c0cb1f19011e09680ef03621b9c023887f1e4a004403840478dce004411181b10de21c9439083090382192c00690230b3a01c407e84d902be283404a8227254a0f5409580e3079a011a096c011001d02563788b0b226a04b2038c4c1090a1304378812c808f083481186c101fa4a9412e81910bca0a62008c01f0a3202540239029065a20640088d09007e190c094846700e102961d5901480e3122c1d285b3014a01c2003c007050a5122023c467008d067e14b829481234434513835c808f007c11982bd003e08cc28c8483073a21bc850898f012214642418393003e011c0cf887f19aa09240ff83ec8493255c78c83390b45011e00f804684671464241839d10de0244241839d074e3a2411942478b32408a121c0fb15d5089e21e902283ff09e4003409583fe206404a41ff88ce089c28c81ff10dd089e6908227027a04840e08271023a03bc3e880d284671bc489a8908844f007c02387ab1a42085c42c8ab7037a51fa10bd17906ba0846303910c808f146422c8463090621bc7448046839f3b8469081ce823f118c094811f03af011c24541cf956e10244c741cb844a0ebc06241b593ee305c4df401f803e06d4007412d825a1c620dec0c30076264a0dac519026106ae119817b042d069642c8ab7131e067e4bf8fe1131106661f5819882131b9c21740c38dd2150c217403b92d2335c4df401f8076146400f8ac905f22d140af403b827a007c01d83330f5640a40d882bd018e40a4138811d0de20db4061814b01c351f481a40c38de240a4103828b045e025c847814d020e072a059c667007d00ee199801f0076325c15e403b825a13cc38c401f81c209c400f85c70179007e08e80510166031c090813d0076050c0848ac908ce07dc061809d036a052c11281ef09120e4c2d3882b16221ed43bf8843034a2f14614801f08961e12084c0e104e21bb4059836d03ee02743a18809049600fa070c11d024204f418681bd189e21fc610803b047502ce07080b304e103867a284670dda4a8c12482b90422027c57592f50e360eb417e40b3824204f40de8511188e034c186811d189e21fc6108a6901dd00ee0eb803b02bd02061038caf22da35bc30c82468077073c29081d70076067c103825f016602741a38b45044e119c245840b07424a940408d9901c206ac19082530d161afc9af833d02120b6c2694227839e15b40cf8213840e027412f88c283af146433381cf839e067c103825f1a2a2d14117822d013e00fc0bd825a839f04f40cf81cf02960a0406980b3013a2d140eb8d15159220220e7c25f033e073c56488f9040e119c109809f15ae057a109c22f09160e9c68a41fba11e053408341cf85f22b520e5c09f08c6130422c82e9266e128c38c8097007e103c1d0900509a506d617c8b42833f02fc12f819f0366097c05f819f057906ce653897a833f0ba47aa410f821e286409e407f80fe0b320cdc6e90a6e4f520bcc6ed0af905b60f182bc82a714840a984631615054e37585211616116c077815302f2047428e827082a700f40a986a1032a06c414984250646208400d87590dda1a6c34e80a50e9617a4707415b82f209c20a9c5210eca05cc12c8415029105461ce88f6825710341f840d18bba2a2a054d2510d3a4082030c4f1187500b66e48fb4801300b412f823d044e02a4004806104e2034407280f3802a00840b9875f16560234813812b09be156422b90b681a3002403082710152089c11e804101a21d7c07c40d180120184138802d02160474183863304850186004802d0216024c06d80a9044e08f412f871f037a014435180f3060e06dc077806101be03040a18bdd033e21f2060c0c10c3200840b980d11aa1018600480a9044e00b438f80f3036e03bc30c8051021604740de8093004208f412f850905c2424c0d99081028614c4273817302a2164415e902700c2147a079c00900a200b4085811d037a02a41138021047a097c1b1861f00820c040a98db117ee13e443e814302e61ddc15e9027007e44ec18d80f282a7187c1b181bd004203bc11182e102e61ddc23f8b2b204e00fca4081290a3e0af2016c23d005a054c452815b0012083c38d415b801208f411380a9005a03640a1815b003a0bac26085371a42047407784610365056e0a9823d044e02a4016800904be05b40ad82ea82db229406c80150eb213740b681cb06ed056e180823d044e06f4054802d01b2002408e80ef044610fa0a9c0a90012056c11380ef033608f401680d90446054c3ac8d2105d604740d9cbf70dce38420cdc45b08ba2c2c06f415b847a089c054802d01b2056a0a9c23d044e) (q (ReplayFast.packedGroup 6 0x417181730eca11e409786830676190c22a84c903c902a611280010eca146400888d9025a21fc583914d0d920bcc0548df682f3000406c80dc82e30024096887f160e03e4048406585520192096d319049902e605c921c81b305ac06c40e397ee3f64298850a819f117c6eb402f819e0e648da915d0795004600087650a32236422c8463097e22a45b181db17ea229426d8f78800300440179423005e02f4000402f8022039401780010eae2a7a017c011005e039206ac0511be900ee0288824805f000401d81710002038c057803b0242002400a801101be117c063813d00a21bac01780c92426091442687990f92208c3de872d1ca60dc4064801101be04f400080e3015e03bc7f480d5023900be000802f057900ee09680e3000202bc0ff80150e3e00447328179094226f401d89be82f326b401d89ae825b000401780bc81c704b4000402f8dda1d5c071802e82e30cb415e4165a0d60322096c6ed002203943ab92a302590586103828b166505363758b3a828b1bb43ab812d85f602f40bc87570dda005417482090e322b143c08be5211e04a619884e0821f107c136946e8003000400880e4820f2f1c4b74101992203ba07dcd21038230f204cc95126b62902047c2d1043102361da89ba809f040425b84d0809b2b14046403b8dd62e9a00cc4450c610006026803b0032013c15e800103fe252a000c00100f74fb44bd40018c3e30c40bf94bb071604a46ef869315d60002027c01900760134008807b027a09c408e80df01de1a8c22e804f0192023c06d827702c6034c0a580210c3e1ddc89a884b041a1bc412e8aeb01f60b2a047c0510de20ba4096814b211e13940c8407b803200ec026801100f607fc85a407b841a1bc412f82e9025a08bc12d8099211e053411881070321006600c82bd0022006406f80ef08ba0474138813d007606c402686a3009e03244258011027a0474351804f0dce037c04781d510fd013e028820d0de203bc3088599044e091c520888100f2327c03d814b03de19f4224804f1c760ea41cf92d8809f166430886f105d205948478359009e2fb401183608033004400c928680f728a4678807a80f31b041c085ed16d20ee48304019803225fc00c801126cd006600894010de200ec0d8804d0ad2004403c9471021e12843278019028a21fc58380e110d90516327845f0dd22914184807b218221b203dc247145247f41dc807a825b0ba4a5d40198dd2043449b88d327aa42240f78018821f01340d8803b00f251c4113886d10b22adc373808f844e11e454f905d23ae14c4184823304ba44d422b83a9025a107203cc011135e36a44d28079044e150c135860d01c224d203cc6e71b5226bc4d682ab14564f544308a770b96126c5d3403b809a00ec00480bf06be043a01dc1b1007603bc0e0801101be04740d5827080770044a00808f00224a1c0088145036201e4a2694731456216455b803b08ba1b9c5d340798d0a259c1558078828b013454f81b10022099c0b881bd0dd221fc6108b0711a603741a483c30c9e05840a241718dce01340b882670022193c0a28899061a291443f8c2102c312849078950828b0d6c4b340ed845a05ec56240c3827a09dc0dc81630186034a06ac7e70f261dcc47f839519bd030e0cf814a809b013415e808fa4d200444be4059a88a052a026c5690022013402c808f0fa626fa047c04d002215a402c81610942014202cc1b101860314047827101be03bc22e86e718ee0162047c08f13ee27a450589f1057e310a047c0c503621a140478993137e26944de89510dce10a40ff911720562abc135845f01a9030e0d880c3027a09c408e80df018e03bc37394450296395443f8c4f038203860cf80dc8187023c4df89bb04862542047d2950942094a026c1b100220134061813d00a209c408e86a3018e03bc06486e701c2052c04784a3180a2902047cd19011e03140768bf50b4a208c55b905d14820962076c2e904121bc40ec80ed0495030e02680110186298c2518ac5250e03140088685065251cc1748209028a1f4c4dd8c4104be0a0c116817b126d0516374854327aa097c11684a102f607ea061c01101864a1a076c22d05464c3a061c04d00220ca43428627018a0ba41049473018626ec4de807912d2310412f8283050a08b449b891b028a080441184570832079c54c8e448187189ca3e84a105d226ac13a80c326f24fbc43f8cd50289013617482090022013453184a309ce2b140da8271023a037c07786e71fc2150c076887c836b004494380110652074ca3e81b1002206d455384a103f720d406141d385d20824008817b045a0a8c06e41b58dd206c400892651c2206d2026c1b100220134138811d28fa03bc06f81ab88ba1b9c7088c4e809b00449438011065251f4026408f85d208243788ac508f21e040fd808f261d013631381b10022099c0268aa70942030e6d489ab144624d2026cd1905d2082437880110c32074c0268217261e21640d58ab7211e00fc5fa803b0186040c20c846511ed013630c820905464adc010822d211e076404785f507720e6c02642759b520cfc03c896684cf0044a39426581f600fa12ec45908f21c6a12cc5310a3504b61f4812c84a720d44d5894f048707fc620401990c2152464f80190f963c72119c6f115d61c3c07d8512844f1bc4110c465048d) (ReplayFast.packedGroup 6 0x3bc0908d0507c21f9a0a4c011038500ee000809504e2031c085811d0c6600ec0df8cb482030044888403b812a031c06f811d00761f24421887d0201049e15e8003029502e609f80b8820300040088271021618cc06d809b1a42048409f8089017232dc07fc01109ae1dca05cc0110fce22ec58a8ec2813700040858633017203fc4388cd5013503fe0008011021618cc38082bd059e006a05cccb721a500ee04a803b018d026e0008ba9021502560728001002202544a789ab136626bc8ce8633132249246a48934812b45ac0808095018a026c05781ff0171026e0008011018a42940ff809a812b040407f8095002251c48ce8328812b0004008810101fe07fc0658327012903fe08080ff000f097c0048007052a382a07fc00112be256c1fe8a2710b62c4407f4101800200440658101002a049c4f392b500c1049e00081010ebe02bc093814904be002412b827f008a0c8c48a81730582441c1bb81fd24da3fd41828153955219a20a4c101002a024c27883fd28e5051600080451311049e08080af0d22049c096c25f0012292412b4127820219d437a8015024e13c41fe8988824f000419380b88203000460590b1022e04048b541178012095c36080030732063c2ce832107190406000830b28e618cc30383fd08ea29aa07fc475049103c600080a681db13fc31c408980220b5c2808089043d02f600882d715ca045c53e40b98022005422f8fac815301dc42d409b8196025615a86c8812700041854077802231da019c001131900760008011133212ec4f3401b841a0c5c29740118126000600880cb000202e4690820701520af2000c0110362000400880330329000600e8011019601dc069801b00020254376875901363cec0ca8293064610b40b38030812b06c400840778022032c06d80c70036052c13d81b100360044065814b023a00040bb82cf19e61e7200ec1930023000400e80110eca2a7c04a4011800200743b2801100ee02f2074c915095225fa05ec011018e037c00d8225000200743b280e904e2026c07f80bc81d3004408e86e70a12006c7b0814a812b004415e402f97e600ba00ec00f003a025415e401d81d2003c13880e50286006c0a5801d024200041a1811d0d4603b45fb81870a6e1302076c87f1832282428740e9801e006c06382710286014408e822517e6040204ac00105c605da036c7bf0c5d0136111815528d500ce0008181002205dc4528417003601b42cc88d08037000401981950362064c3768675003500ce000801102b600cc0088001009a149c373801101de037c08e81cd028501360208033802200040198011009a0314000809504e205b405ec0110242005408e80c90c9a060a05cc01100020bcc0bb40958022013406480c5012a03c400880010eca01da04ac011009a032406f81790a29021e00182bc809b0044000815b0022031c026805101ca18640a180ef023a0004648887f19aa07dc010815309de3a3a03ec4a701a50136008800100660134008807d0012000404d827101b61d9403b86e701de034c06f808708ba3b5203ec0010eca0a7417981c70d0e4b4434b80ec80ef146446c82bc806707a415e401d8022025415e401180020044019801d24fa051200ec0770002004401983850f621d6400a801d09ba049c096921480ef00040088033070a2a743d88759002a0a7403b807d09ba00fc11c841a80fb000400880330f622a741798eb880ef000454e87b106d6109a036c00124fa1d640364033802200cc000927d001d00ce00880010eb200cc0a48077017a00040088759029200cc036c6ed0d7e0c8c3a58c3324ea2082019c01100da089400a800f00661bac03e8627228a51ca019c00100221bb4007867500da005438f80cb003a3994375884d2662208c250803280db000400887590dda02e419186bf01d201b41be8d41101e2f8c16094d281d3000441086ed0d7e1d64191874b230e006e00082911042063c00d40b9817205c40b580e882e302e44ec83c902d702e400881490002078c4c440b9803a05240bc80c5001200040b586c910b62c4425580b912f905ae0628011002a032c4b689a913ae3c1c22f8c77105e22aa00ec01100021d64376801d001e2d8c28c88a508320d9424641498022000404d800e825f18640f040d9863e217a054cfff000102560f4800080ab025463b402f989e0c247da4011801e00440179286809b0364000402f802200043b2851911b2263a008c0110f5600bc00887ab000222a422c8765153e01340548054825b04bc00040a9805204b40048ab911a50136008805500020aa40b987650f160084026405580221eac06e401181520044017c00103d24da2008c0a900021d9428c8011005e05240b982931d7e165c21b831f09660154018414982e214640088099044a4434327816a813336ec105402f815205240178685018a05c40088519019644341a7816b183a0264529835682d71ba41f693d50726150c5c0402f8a3200bc00041498a3200043b2817302d605245cc41718a320004103867b05122a349688df903b21a5456b412f853e068a074c00101b244ca054c0010eca02a40bc8519002223640b8851900020bcc14e8a8d0d2e4f7466e40b9817226aa054c22500021d9405480dd02e600a48a6885b10b22adc0c88479025e03a42c8419181961ba40678c76825f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0207ac8bb062208ea058c01d0362088c1388143018e042c15e9095018e042c593810b018e4ce406d8051089a18c46c4845104360b3c86680b10612314409040b182de16e42ec853d0f25004600880b080c300440304001800203d212ec001062903ce00080f284b300446e941578002055a12ac00104c5094e000828e849b000493f404580020112125c0110695092600883e08437000410d424780220aca122c01111bd090e0088a248473004455742338022173a118c011099d08b600090fc844f0004a2d421f80023bfa105c00121bd081600883c4840300447a641978002065a0fdc00119a107de000934e83eb00443ea41e9800208120f3c0110cbd07960088ae483c7000473741e180024e020edc00115b10766000841283ab004426b41d3800235aa0e8c0011b4907360008326838f000493041c3802207520dec01128d906e60089142836f004483341b58022300a0d5c0010999069e008905c834700040db419b80222e9a0c9c0111a7504fe008813e826f004409b4191802236020c7c0111f5906360089002830f004471b418380221e620c0c0110f3505e60088d0482b300040ac411b8002046a0bbc00112ed042e000810a82e300044d0416d8002257a0b5c0011251059e00089b2820b00044f740f9800227f2073c0011385030600083048173000418140b58002279a057c0010c7d02460008944803b0044001801d018a024400a89bb08c23eb2048c001003a279c001805f93c2278c1a889e880ab00446dc8ae11bce237c31284b918ed00760078003003a02bc02a85fd01221b2442d87bf016a017c79c899c816b000c00e8055002200042fe86c910b600540658e931385024600180550bfa2c5c048801d0006015400a80b500e226fa05ac5fd00bd024600e803b012200043af89c3095224a40b9826901f1024600089f5002a2514901801101963d8202ac00100aa27ba00ec00300aa007202fd3ff0d9101560628104803b000400189ef0bfa00044f78fb313f900660088d0110b22adc211863105aa28c2001c00f0022006400180af002a032c4f1805f00aa216c4dd80b508c23d4400e405f83e61b2442d8055930a2b8437a86750039006602a8018804b000495a4019801e023c00180af002a032c6dc89bf08c200444c486f50cea039c4ce40038032000c4f48001077e27f2001c019000601545014003804a00640618055000621fc43e8b0715c202d400e40038002004401d80190006009402a8cb3256a11a423180cb17ee14c44c2845109a60f7496280cb012202d40cf812a80ab00048634025804a00640f986c904aa00ea012c055000600640618569000200440f986c910b62b84588803b08da4ad497388df05ae019c01284031e42168c65940558002000c00c80cb13ce289c42d88591622379c55b800113ce138c7ec8bf7189e10ac1fb81410ff5000e00c80c30196015402f80c1000636cc4ea40038022032c8ce860707fa289c05d84ed09ee218442c8997193e2adc52789830ee6000c05c896c818300440f986c910b62b846e983bf00221b24431881f10b22adc42d80bb019627543b984ed0a6e066c8c988bb0ce24c4205dc0110c6e13d451240558032030c02a805f0176030209ac01110b621645708ab71ba61c041f081a703e903061df899919660e3c3668921033e25ba05dc01900be0efc02a8619004211aa02fc0010032279c5138859156e00047f089c280ab004400c80c303e61b24844885b10ca2b843bf80bb1ba6063402a92bd00be2664965813509ea547202ac6c921120d0c0008859156e032c95a8bf7189e01542a48910817700044f3801903e61b2442d8b111b0900664fb8001002226fc4fa80c30032267416980bb25ce21c4435910d18422adc0cf842f092e345a027c451009d02ee4f180010032030c4fa8941133a36e4470401993c6006405d80c1001d056e000841081830044047803b0ad211b405a885b16222b846dc88ad0e02019c20185aa8177278c0008225020a27d202ac0010022279c065885b10b22b8455b8a4f1ba61bfc2e784f52a3a151c8df401993ee015400c8011133a26fc88684610a86067c8ba897280ab015400c800f016b1b242fc8091004300ec1548d51004203045b880b503a2001202ac01110b6032c02a408f800227d200cc9e300320ac400089fd0176251a00cc019044a0412036c0cb0889006600083f31b72000403680c3056e2684364885b162210143648859156e216c3df808f01960062036c0c300da00046dc82b680db36e4364885b068601b2061c00112be255c1df895a814f13d427b82d88137000c4a5409580220ff43198a2710b62b84380811910b22adc30380cb211213d416c8631066e1e4a01dc001012a031c01d81b70022000408580df002a117c064811d01e2484c3cc8829159d00ee072803b00121b0412f809501b6026c112818f01861e4415e409b800200ec0048095014e026c04a80c301b5026e04a82710012031c08e809b01bd03fe33a86f5057900ee0008011012a031c085811d0c66037c06d803b002a13c437f88710f8203fc112820f0cea04f4a7e80d3033e0e1a07fc00100220254063810b023a18cc06f803b235e005201dc1b10022025408e803b044a09c406f80db018e052443e80ff10e2395407740ff800200440858c03089e03fc09e82bd0006) (ReplayFast.packedGroup 6 0x2f7200fc003224a07a2008c4e709da09f2002c00304e204740648653245e00340a180db021603bc5ee818701be0b1c02e4003800a003c00880530d2204b40028011001e19d437a8033000a000c008800f0cea1bd400a80bd25320bfc42d806511a50046002801102da045c00280030022039c0b390f5000900460088009003e254402a90cf001e02640b9800500121b0412f894b00e32be412884412276119c95283a707ca23da02ac09b0009007e00881170009004609180f30022007c4ad896112a224b42a1860d212209aa00fc01f13ee03cc4a38ea510b6004403889c4803f004407980050006007c0a790f511a6216c42c8ae1156e09641a480a900aa04320a7c0f30022003c0b98005017a234c42d885915c22adc0a78441059e33240af40bd800a43d4001401f800a000c87a9472802300444a88005000643d48674011801e03cc00889f7128e3a9442d87bf250e118c234801e8023056c0a980f3000a000c87a88d310b6218442c8ae1193e2adc52783490466004412487e7036a24d430680bd0ee618dc12183ff1b5219da008c8d310b22adc0658a4f0466218464f885b15c204344d281b5117600440ab867682b7003c0028003040251ca0a9c0f3000a003c09f814f92fe000c87a9366827f0a4c360817315f209442208451227611cc9528465033103ce0798123800a07e400140f3800a000c032800e80ab29040b7866f00aa1dca060c6c92112216c42c8ae1156e293c0da82330fcd02a636480bd10b201cc55b8a4f027d020e6c48c8509e226a2039d0890176009a002c005011e04140b6807302d609fc5158859149e0304041804502b5020e002807302d6023c082816d04fe28ac07c886114ee023c091810480e70014047810502da032c1a1808304ae02441408859149e0304054804500e605da054c005011e05b404182570502218453b81050c022f0c07c4083801e03040548083008a01d2041c005011e0414300821f010602a4559800e81070024041817681530014047801d01ce03040048045043e03e405481050c02032c03b882f10fa074c24a85d88183001401940a9816a0414248848f115e306ca3a4075855201040794005801e02a412f8009000a256412b827f124605cc03a89f10ebe0c8c5d08045157a441c0fe926d1fea054c0604075800a003c054800912b2095c14880050152002413280cb018a278411b8343137a415443e824903720abca1a400584ca0014021817c800b09940548009001e095c13f800500ea08fc022892b138a11840a78ab313d1053e30080cb0c6604e203ac0a900ea095c004800f15660e3203ac2650c02340c30082a0800b02a413f82570012003c00a823f12562acc00a823f001e02a4004827b04ae09fc495831704ca180412f803b00ea118c2348633104a210c0a780050cf21e440f68adb227632fa0bec35112c102a613280cb02fa26f414c8461052e02a4140429982fa26f414c800e852f05f414b89bc8533007425083b113590a5e00e84a1008226b211fc35104c9063642c8ab70ca617640a0885b15c208fc0da89a5031a244211fc653047e1762147c2390c02194c13581411456216455b886114ee0a3a0bec17d04c906d60ea81b50ee508fe0a087db062501ce9c181c500e608fa148cab3069d0a3e0f3854e85033a94515893e84f700541328351131d03ae0b980eb0881099688689eb12b6099412b8e9f10b2293c42d800f019609ec4fb847b12e626fc11f849300ed09ee4f5895b04ca095c13d4265850200240a289bf019627dc132846100ee150c43e81b884cb27dc007895b050209fc492817300122acc01d825f049a0c5c228828f0a621f7489d93bd04c90a3e140800912b609fc492800f1566278c3638b2703710a0600e8281058e51ca140c041226509be137895884f725041568e9e84f3041411c808e84cb099436142779b76141c06d425383fe094a13ac4a902d5087610e894e84d30e8c069426781de465448d42638b322c8c514829719e220f20b3c4a102cd08ee0c08870843b14fc4c8421b8d82466210cd0f526d108062348463227d07c60e188708317059c25080e683070b4c42d8ae10f7e00d464484071b9a140a0bcc22912e101e605e850280ab13d4642405180aa21f452080ee809f007408580c701b6014403c813c800b08340278451031600141668199020501461a1801d04e202c4063810b007603bc0289055108621f408e86a31fc22fdc124867908c611a42a687930f6e07c43ce82bd1046114441b80e282df29040bc88ba829b03bc23081399cc6060a058c01d001a02c407881948163007400680150286042c276805121060cd400a400d803a0034085808b837e04f406d805118da00d203cc0510401003600e80ef04e2050c06d80c7021600ec236800d10fe21f43e08ae1267211343c687a301160872006c01d0076042c0a18271044606c407780db0162003423690cd0bb2192c32e816f10e221ac3e0881100f204840bc87930f3e087410c82d70117129c045407986120af42fc80ef0686042c11b8911027201e4276814c80f30834228837900f105be0d882710446176401d810b028603bc15e80db00a243341848d890b72118c228817908760482006c0ef0362088c1388143018e042c23680c900a200347ab909910fe21f427d84fd19aa379c51b802b0fe2)) (q (ReplayFast.packedGroup 6 0x3532028c01f001651cc021860d0006000494c819f1261010e00c82d3000607fc06586c903ca216443284f7156e1dfc0808072803f002c028801f28e61834975804280a300ec228820d00021b0400181ff003a247c2db4043803e002ca39860d007617e400181ff003a000449a826301b900ee00f800b000600044c4860d01c224c200fc00b000607fc364885b15c2006495994728033000c194800b800607fc00e8005a1ea00060018001002a0014909800b021606fc00c815d01bd006600580c9023a007c00c80c4803f000402180050016042c001813d242608f40e4803500c621c2005c001003e0414047803b0016010a00fc01f0076000c002823d0002010c00a82d300a226b42788c9280a30004021803b05a6007c0018005047a00540288601222e079442d84f10f7e3d7c4b340518076007c000804305a60014909801502ba26ba00fc05100760414000801f008501460018005047a0074029805500a21834020893e80a30004021800500aa01444b840558002010c01d8ffb00a7000c002823d003a27ac029860500822502029c001008600144b980518d5200ee001899b133a00144b28601047a28ac4198860800b00140788000803f023c005d11710c229dc082820b03b100160008045006600040228987001600040218ffb0009002e0a28000800b0004001804512f50006000800501be00040f880010216000c09e80c9023a09c4077865301b606d40058011838621fa005c05b04921f9a002c00104e20474064865303460044077800b000a21f200cc04102a9002e52083b0800b000c09e80db02162b840e480348003000c01d800101f225844f889f7134625e430086a88003000c01d823d002215a4002801f0002002c00c89910942014200cc00b0076000c11e801f000a00442b4922f02f20b4c001823d0ca6180488b8239003209ac0f2886109fe140453b88eb0b950146001823d133625944c8860101820a3a005c0010076000c11e801f000a27ac4ce89af12e61354237800a80330b4c001823d0c02445c0f2885b15c2006431b80348077000c01d80f912c227c44fb89a3222e216c570924d006900ee001800100760954082808f03c2066a01dc00304a6000411b947300761b2443682aa807748bc01d9473002215a4a27885b15c2216455b886114ee2c1c3008051191200d4203801903ce23ca028c18d047100ee00182a512b225344ad894f0d9208e442d886110b22b8453b8ab703aa079c47740018022000c01d8255043e007400080e70a860ec201dc26f08da00442b4922f000607fc01d805105a6014c140885b10ca2b843bf8c89006a101c00c89bd207a04d408940198c020062029c00303fe27ac4df89411d3e181432c826b0a86060a028c003009f266c1a8899c8077000c0ff80410039006600c8078802300dc00781a3245e0394064811d0ca6050c0858003037e088c0088c62803f000c0fd8278800b000c4ac8ccd0472256a001c003000a002400f805100761a4402e814b08f609da01dc051000a0024001803b009e09dc1c8814a809f00ec00180ef0362014400f800500120e4415e80eb027e013c06f403b80060144002800900a600ec002800900a21b0400f825f000605cc02a8071057901560018051000a021c0044051800a002400180f10006015400f800504ee052c04c8051001208dc0544055803e05cc00180c9023a09c4329922f00a20014004810b1566055415e844101de026c167913b01be17c400f84570006032413884732582163a028c003000a0024018c0f10345007e0288055000a002400f86c10006097c08d808702960af413b8317041a2be4128933d254a00c41de80d70c2234e202ac01f0006050c0028009023a042c0638055002a21444388cd500ea03dc02e4075823a031c3ce814a80ab000c0028009003e014c0018223036209c4063803b000a002400f811d021604bc187814a80a709dc0934051800600140788008803f0014004801f000603c200fc0030192050c08e810b04e2068c9178653003e037c077805317b9007e001811d04e2194c0a1810b0446007c276825c803f000c15e8451000a0024001810b0022007a002c003000a014407f805480bb0c8c825405581ca02c487a805180a2484c00180f10009014600180c9000a005408e805100ba03bc2308055008a04840c8814b00ea0104134405d800a0054001810b028613b407784610392420a028c003000a005408e810b018e0314319814c800b06c4002404f800609c408582e10239008603080de800b000c00280df01de09c408e80db009e15342a58020809f000c077800501be09c421f811c800b017487a80048043117408587e7047606d2002c00304e2042c00286a300a10016001811d009e07cc01d800504e201740438121018e17e401080d3041e118c23480ef0d4602b463885d901c620ec247818080bb000c06d827100ba037c08581c9019203bc22e810b0112420c65e84ff0a9a02f62a580268153000c0908ab301b9017600182710346001406d805d0137000c08e80c901de042c1008a5308c252c204cc0030082068a032c065113e2eca032d46b096a060429a405580060af2002c1b10006050c138810b000a037c27c825c80a7061c077400d83920212002c00d21ea000c0a18271023a042c064922f0ca600140aa80ef183a) (q (ReplayFast.packedGroup 6 0x684000416386be00020afd129000105760ba800082b72ccc000406b80d600020a9cd6f0001053e3ff8000829b2c340004145917e000209fcd27000104ee261800080d301a4000413590360002099d0fb0001025e04b8000826332ec000412fa1e60002096c1330001049e4068000824b407c000412399a6000208fc8fb0001045e78d8000822b2c640004113a66e0002087d25f000104169b680008203201c00040ffa34e000207ed1ad000103e67e3800081ef2e1c00040f3a11e0002075cdf9000103a65b6800081c72a2c00040e18512000204fc09f0001027604e800081b7081c00040d9845e000206bc20900010336172800081870b9c00040c185ba000205dc17b000102e60bf800081670a7400040b185160002056c28d0001020e15180008103014c0c5406f8406264202dc00108d2118c810402980020a3400282090bcd006e00082dd0035008e1b48000803300040028017005214ac007400581d2001400c802301020004002805b04be08d202dc0050032008c0408001000a008c00c80828047001400c802300b6022c08a800080b7000400280190342043a011c001001e081c0349368803300040118019000a02b46fb83231652097c007875f00de0dec1ba812522ce0bbc02d80dc815b001400c82ed0032008c23d800e80f705ac25480e6808f2b5c0074023808e008c03d40ab933a0a0c4a0408384262862023c04701060372023c001000a008c04180bf008e05fc61881ab0a19011e0028023010602fc023804903ee0a140cb40a986a60d143038b768107008c0418023033e00041af824c814f18048d2403d88a618441dd83a907a1008e9b480010032001412f803d1bee081c6fc80230ffe0296007809b8a2e002a011c0010032001401e8df7004600cc12f8099001e4b3404b800108ce081c6fc800b15ae145c177925d0772365c2c28587079d026604c952f050e17ba01ec019000200a402984b0803300f400b8018807b00f400b80dc807b0004103800f000a097c2338df9101a00f456b409981220a1c0b5408b869209b4194408982e209b40bb40838366001203dc07b0009020689584a100f30ca41418934809301244d1407392460a144cd403b82e20a0c04840358196552200bc017000100ce4a3828712550066002891504e6258a002c0050065002600086c117a9001600c8219007600540048005067e13c402b8ae3057500260398001006a0024261821710b62b840d482ba806b000401d801903960ebc01a403ba6d20004004803b00f2130c0394079842e073c42c40578d9251cc19f8a2722d500ee9b48009003200ec0238225034a1b22023c00105161864040936d048208b4115403b8002002400c846300760894364885b15c20aec273902109060e4c1f6403b8002081c145861901022a849b6822f02f608b408f80b8801300040048019008e43d430884210e660224001800101560a24191918d2252465c00a88d310b62b846968083059e1d7c1ba4009800200640238009005203740018047002a0d0c01d82250d92216c5708055014e091201dc0010032011c00786750d22175c01e880c801300ec06e8001075e00ec1448b2903960054233900d02a2436c02b83ef007a06140048054807700ec00740478002006403c8047011300a40fc40478002006403c80470ae607e400084cb0512108430887330b3203648e083bb0c5901e6057804680eb0f9c0004047808e01d406e404780ea006487a8047131e000c4c4809506b9011e00c90f50686011c5668078810f089412140798d92216c570803720ea090c69681191306261499c803880eb000400c8029040e004c03a80010c222a148aa85c080eb000400b8073844a00d6364803510b501c6876800a808f11a40054035926206744c2401d8482000200cc0330032005400e8047131225f42788d7b10e22c1c515803480c7032c09d403b800200a400b847a803b007401d804113120a044308c9f130e25ec90f8930803b00640078063008245a4000875f165201ac00e87ff007a016a031c3431312031400c801501761b2442d8ae1130a41d41fe8d2d00bb13dc01c405b8a2e115c56b8e4f0b1901563648ae30bbd014e000809d0149011e023803b0002261c1af86051261011e00c8015008e1b2201dc03b0009014600084672042010e27382428077093c4c2403980060b6201ac4af124500660198019131d007e1fa8940803b0004144820700720bc4a1b94bb24dd00664c383511311002e098800080130b3c4664007800205ec87680b2800b41143644003842a000600180010b92001c08580db027a047400c825f0012058c0a5800b01fa20f413881b106120014063844f10d62adc3518c3c8033001c08580030115002e00382bc800b00040038613057a098c00280dc800f000400180070016000427580c280170064005818a8033032c00c82d30016007473294730476370a00ec00b003a006400181ff28e6007c01a87e310fa0d241868bbf0ce63fb201ac01f001651cc00e8019000607fc57087bf191200d431b866f007613c410e403b85a60d24186826104961fa423b8502803f007c00c800303fe033200fc01d003208a44b9401d8016007401d8045250d007600f8019001651cc169800303fe032c02185f900a2007446981350219007600e80010b6e098c32582670a0a) (ReplayFast.packedGroup 6 0xe606b809b024d00a60018274801f003c013c00300f5003e001835d000a003c6dc80450006009c5d59178804f0014011800e8033030406b80b308ce04c4025400f8006037400c80031b7200a400780390686009c360803a8073003c0148db90006096c364824300aa216427b84f5007218c402b947e8077000c00280c101c20c5c0888af8804f37dc121804700a9003e6dc80190006032c0078027042e216c42c8b11156e1694095400f8006001406b80b101fe03f419590db012e041406c80c3000e003a014c003005200ec6fb8db900a100ee00284511b720064001803b0012096c0214029803236e42368003000a016c0128159017e085c121805510b604645888029035e00dc20185690a0500a6001821710b22adc6dc80bf0486139c231800508a20424298802903d61342012c0d7004a049a02dc46308a202c400490230262131c07c400988c6114400481530b3a040c0eb4057956e01b2028c2430067139c00540299b72000c8bc885b1622216455b85a5244a06f200cc0331b7200640018005008a37dc0148a2c806700640658db900be00cc02a8247145a046442d886110b22c446f38c9f156e168c83b80390c621fe40288685034e01b41fb8a3680a3251c4f886db13ed00ce00180990065011e27a805c807b046401c40198032000c06e403b8182330a00cc019004e36e40018005008a45e4014c85b162216941ae4019804e36e4014800322f2216c42c8b11156e16944f0801913d100a600280b1022601c4007402781660014233812501ae03ac0234025898e051a00cc1071331004e092815c8007001406b8003011e004c0e680a70c1a048c04840138006020401280190006004c04486c910b6209405a4013800600640028027002600ec3648861193e074402282268027058c0018093002600a2013c003004a01ac0494013800a035c034800e8007006400280d7010e009c00185f900a205dc009803d0b32045c0c4885b15c2018c642860d1e1100f6009817700a2000c0138019067e02a42788c8700ad004e00185f9010e003c00c800501ae02b400986c100b6019c0af813f012a10542de83d1043600f4678885e80cf000c2fc808700320014009805b1a5e05b202dc0ad052a0892028c003001e001406b806900a60892001c0270032014402d84a11322000c4b380cf04da063a028c00300ce003c00c800501ae01a450c805080b7000c03380270032264c4b489a504da01ba001c005008a016c943808700b6009c00c800302c201d4250854300f20eca03ac067004e00644d2912b00df13c41214003804e016ca39801900de12844d5808b00f2000a037c05b28e602b403380870032269414a808c80cf18ac0138087001e006400280d7133a26fca39806901561b2442c8ab700b625cc7b389f70d7a00942cc84670265016e007800501ae01a40358028804f003c02d806f004e043404e860d2811009e037800f00b600542b4801900ce28640c4885b10c22b8464f8075004e090c69680f52206003c00c806f00ce2864013824300b6062442d8ae11a5a01d42b48861193e03d40ea811910ca1dfc42c8ab7019600e43b992eb207207bc32b8083117503d608c8991126a1504281402780320054007805b00ce01bc50c818900ea009c2508156804f18dc42c8ab7132226944da8967061a092410281b7004d01d6007805b003201bc033818910b2293c00a89f7133a25046a9897280cf0014228808700ea005401280672206019c04e806f0942023600c80cb1376264c046912b126e0ff40f7885b10c2216443284ff0a022b8464f8ab70efe40e461486570a66020e47781370699019e04e806f001e016c2b48019132201e449a88d30486216c4308ae1193e34b42a0806680df003c02d8015010e006400280d70196020c0ad808b00de02a402b8859156e0274303812a80df022c00a809d00de440c25080190196264c4b4826d061a4d0c42c8b07156e293c0fa80f5240901be045800f00b6005400c80cb132226d44b3806f04da29449a1409d801e016ca39408b810e020c00c8294810f003c2b48019014e05dc045808728e602744c88079126a26b4469885b10c22b8464f81c50caa08c204ec09d0116029c0bb801909e212848958242813b021c0458019002a027450c818928e6502c0bc84a102f627120bcc1791369027600a8087013a05cc2508175937a0d444e24173935a0d444da409d801e001404e816d08e6006400a81590116029c4fb80ab0d0a09ac22b8ee4813b021c0458177000a05cc04e804502e905ce043801502f902760be80878116029c0bb8019010e01ac50c824309ce0dfa043c09d0116029c0bb80190052021c50c84e7145a123443083930f6629ac52b89e28117029c0bb800f0032001406b806902c605fc0c181730116090a0c1c163030505fe002804502c605fa0c1c01502ff003c00280d700d205f60ed84a1038d029e05380c482f725a44c989bd061a08e20bcc9ad102e07120bbc1770c5651ca0bbc0530049029e0b1801f814e007a0bac08702e7006427881e3135e259c90889aa8247020c0ad40878032286404340958656048a017c0d708a2118c34f400380060252000c02f000105860b08000805b00b40004171a61e00020b7c1cb000103460688000816f02dc000416d8a5a0002009c013000105aea20800082cf)))) (q (q (ReplayFast.packedGroup 5 0x77406a401f800603bc0a1816700f9006e00d80030046007c006813d019248bc1388653004e037c017803102962b9c421884115c22adc0aa80050046000c00680c90ca630f40ea813d085223ba018c16301b9009e0118003004e0324138801f001a04f402083b1029600bc27280ee803f000c018400d803e003200dc00301e1004e001801b057900360018023000a03241388653034648bc009800d024200d40aa8064806b000c00281c900820082006c023000a000c009800d04e2068c917803501be0b84077403581c2036c075809b029d004e0018023000a0034064827103460ec406f80ef005e0af40748155178620bc5708013190900be0028003039100360118005000603241388653245e050c006800302860324138922f005e008c00280030ca6072415e80c108a20072017c023000a000c0138121028603241388653034648bc02980d301de2f7443f8c21259200a6020814a804f039400180230346032413881450099008e001811c80131b04228802f0012167426384c50206047c01f401f8046003a00ec003000a035c06f84f9175a54c2009c01d002651aa00ec00509fe14043b9401990fe12e40c040138a9a152c3f3400f80060af2002c10b0007009c00f800303f20014112800e800b007c001800500261bd400c80b9025a038c00e84190051006600180dd001e004c0b7801f000a000c00c8db9042e216c57080331909004e0098051003d007600280b9003e04b4071841901a20402009c00301ba003c00180cb0026007410b8859156e0844095401d9b72003c00f85f9000a02c407e8467003a044c18482cf01862b5c0508035006d004e007801f0bf2001406b80c1024a02cc09a812701d6004c233813115ae025c08d83b902a2476c1f281bb063100a607c81710201007e00180dd0052003c020801e80532814007c00f01ce00a4007c00301ba010c002803b008a003c00180bf0091003e002800f0076011400186f5002a035c05b809f009e04a4079404f8dea035c1624049801e001416780f903ca0eb42738b0280870014011803b804e003c001800501ae010c12f80570076056c6fb805504b500ee02b8043001e000c01d804900e6013c1a88285124900ee12f8003000a035c06080e901b237dc07b803b20221a2c9ed816a80af010c007800300ae010c12f800f0006001406b80e901d637dc052814e80af096c0a280be80ab001406080030d82038407b814d07f62be2028c00303f1010e001800f03f2000c9b9800300aa4eec02a80510d92216455b800f0196069c3428a410762010a02ac175137d01460b989ae80873ecc91f403b800a030400185710299) (ReplayFast.packedGroup 4 0xaf406082710012348422886a3001a00740a1800701660304228801708ca04d405d80f308fe040c051859d03320ee408a802d035900360118003005e0af422880c7001234841388025000308940004009800a00bc011800304e2003400d800721ea0022006c0070012003c2288220801300bc0028007000609c4008813d0012003407e83090026037c0b480ee8027001c001802f000a004409e800d01fa0c2413886a3036200cca98400d8006008c063805904e10026003800300460014008813d018e003c13886a30012037c07781b1001a052c11281ef206a03b40c98d8d02820b5405e400d805e001401180070006003c0d882710d46002400880e5018e03fc07e800d061212b4a988dc109ce0f7414d819f16cd004601780050046000c00782710026004400dc0df21a621ac55b82c88023001c36080e115f20c5c060810f02210036003800303be03f2003c003000a001c06f801b2426072400680610029003601180030192193400380df00360034138801101f5001e00180070052001400180230392006c090800d02ca04f2003c003000a008c00d9213018e068c31980150042119c0118003000a031c319800d027a006c09080c90c9a43740a5801f034600540778461242604bc0038ad700ee000c011800f019a032405780c51086)) (q (ReplayFast.packedGroup 3 0xbc01180050002002469082710d46031c00681c101f654c400c8dc0801b000c002802f057a031c0048d2104e21a8c0008085028600e41129095000a000c0008343018e32a402385de8003000c00682710d46002407d887d1a4200040a480de8003001c87a8000801b000c00780d708a203040048d2104e21a8c006886b156e221a006c003000a008c00680df0686370c5d981d500790036003800f0002043c0fc40018006001401780230012348413886a3018e000409e81c101f654c46e0887f10fa0fe466a8ae10bbe0b5401587f100ee16ac23883968003000c0178023057a114406380091a4209c4000802f0006) (q (ReplayFast.packedGroup 2 0x58c0fc4009a33e01fa002c001000a000c0178009002205bc0ca80210006001c0008011044a03bc09d80d3094e050c00780d7001643b428b80bb0202054c23e804a80230004001802f001203bc23080c7001e01140ca8138801b000435e800680130054000c003005e001400080091a42008400390f50006) (ReplayFast.packedGroup 1 0x18001000e003400285990c22083c00780d7008a299c005906f07760ee4004400b800e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476681 : (runProg 6 (evenMask 217) (s2476681,get4 s2476681 0) p2476681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h64 h100 h107 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476681 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1213 u120 120),(R u6 Z1921 6),Z2652⟩,⟨⟨Z417,Z3884,Z417,Z417⟩,Z1392,Z2161,(R Z2885 u64 64)⟩,⟨⟨Z622,(R Z4008 u120 120),Z622,Z622⟩,Z1530,Z2348,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z889,(R Z4081 u29 29),Z889,Z889⟩,(R u65 Z1673 65),Z2470,Z3341⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3763,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1296,(R u7 Z1962 7),(R u100 Z2693 100)⟩,⟨⟨Z468,Z3928,Z468,Z468⟩,Z1414,(R u44 Z2226 44),Z2999⟩,⟨⟨(R u70 Z668 70),Z4025,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1566,Z2372,(R Z3232 u64 64)⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4100,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1724,Z2541,Z3415⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3826,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1347 u19 19),(R u71 Z2002 71),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R Z526 u107 107),Z3964,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1466,Z2301,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z706 7),(R Z4044 u120 120),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1586,Z2393,Z3254⟩,⟨⟨Z992,(R Z4129 u107 107),Z992,Z992⟩,(R u100 Z1826 100),(R Z2589 u122 122),Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3862,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1376,(R u57 Z2076 57),Z2849⟩,⟨⟨Z574,(R Z3988 u29 29),Z574,Z574⟩,Z1510,Z2326,(R u57 Z3106 57)⟩,⟨⟨Z755,Z4062,Z755,Z755⟩,Z1624,(R Z2430 u107 107),Z3302⟩,⟨⟨(R u71 Z1144 71),Z4147,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u53 Z1866 53),Z2627,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1249 121),(R u70 Z1935 70),Z2660⟩,⟨⟨Z440,Z3902,Z440,Z440⟩,Z1402,(R (R Z2167 u108 108) u122 122),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R Z630 u69 69),Z4012,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1534,Z2358,Z3187⟩,⟨⟨(R Z896 u81 81),(R (R Z4086 u29 29) u120 120),(R Z896 u81 81),(R Z896 u81 81)⟩,(R u65 Z1681 65),Z2477,Z3373⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3780,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1309,(R u7 Z1971 7),(R u53 Z2754 53)⟩,⟨⟨Z474,Z3938,Z474,Z474⟩,Z1418,(R u44 Z2233 44),(R u57 Z3003 57)⟩,⟨⟨(R u70 Z676 70),Z4030,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1571,Z2378,(R Z3236 u64 64)⟩,⟨⟨Z979,Z4115,Z979,Z979⟩,(R u100 Z1731 100),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3443⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3830,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1355,Z2011,(R Z2805 u120 120)⟩,⟨⟨(R u44 Z531 44),Z3974,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1478 u85 85),Z2305,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4048,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1609 u64 64),Z2398,Z3258⟩,⟨⟨Z1000,Z4133,Z1000,Z1000⟩,(R u100 Z1835 100),Z2594,Z3574⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3868,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1380,(R u121 Z2107 121),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R Z578 u108 108),Z3994,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1514,Z2330,(R u57 Z3117 57)⟩,⟨⟨Z772,(R Z4067 u107 107),Z772,Z772⟩,Z1628,Z2435,(R Z3311 u120 120)⟩,⟨⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2639,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1261 121),(R u70 Z1944 70),(R u100 Z2676 100)⟩,⟨⟨Z451,Z3910,Z451,Z451⟩,Z1406,(R u44 Z2172 44),(R u121 Z2938 121)⟩,⟨⟨(R u6 Z647 6),Z4016,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1553,Z2362,Z3200⟩,⟨⟨Z942,Z4091,Z942,Z942⟩,Z1687,(R Z2484 u108 108),Z3380⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3787,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1319 u122 122),(R u7 Z1978 7),(R u53 Z2761 53)⟩,⟨⟨Z501,Z3946,Z501,Z501⟩,Z1422,(R u44 Z2242 44),(R u57 Z3013 57)⟩,⟨⟨Z686,(R Z4034 u29 29),Z686,Z686⟩,Z1576,Z2382,Z3242⟩,⟨⟨Z983,Z4120,Z983,Z983⟩,Z1746,Z2571,Z3510⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3837,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1368,(R u100 Z2038 100),(R u53 Z2809 53)⟩,⟨⟨Z554,Z3980,Z554,Z554⟩,Z1493,Z2310,Z3096⟩,⟨⟨(R u71 Z729 71),(R Z4053 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1614,Z2410,Z3262⟩,⟨⟨(R u70 Z1095 70),Z4138,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1846 100) u108 108),(R (R Z2618 u19 19) u49 49),Z3579⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3876,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1384,Z2122,Z2862⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3998,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1519,Z2335,(R u121 Z3138 121)⟩,⟨⟨Z781,Z4071,Z781,Z781⟩,Z1633,Z2444,(R Z3316 u120 120)⟩,⟨⟨(R (R Z1184 u22 22) u23 23),Z4157,(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,(R (R Z1903 u69 69) u117 117),Z2643,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),(R u70 Z1950 70),(R u100 Z2683 100)⟩,⟨⟨Z459,(R Z3920 u107 107),Z459,Z459⟩,Z1410,(R u44 Z2179 44),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z653 6),Z4021,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1562,Z2367,(R Z3207 u122 122)⟩,⟨⟨(R Z950 u81 81),Z4095,(R Z950 u81 81),(R Z950 u81 81)⟩,(R (R (R Z1716 u2 2) u33 33) u36 36),(R u121 Z2516 121),Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1328,(R u71 Z1994 71),Z2770⟩,⟨⟨Z521,Z3954,Z521,Z521⟩,Z1427,Z2281,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z700 7),Z4039,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1582,Z2386,Z3246⟩,⟨⟨Z988,(R Z4124 u107 107),Z988,Z988⟩,(R u100 Z1775 100),Z2580,Z3546⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3858,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1372,(R Z2061 u120 120),(R u53 Z2817 53)⟩,⟨⟨Z564,Z3984,Z564,Z564⟩,(R (R Z1502 u22 22) u29 29),Z2318,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z739,Z4057,Z739,Z739⟩,Z1619,Z2418,Z3294⟩,⟨⟨(R u70 Z1102 70),(R Z4143 u120 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R u100 Z1850 100) u108 108),Z2623,Z3606⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3880,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1388,(R u44 Z2132 44),(R Z2881 u64 64)⟩,⟨⟨Z613,Z4002,Z613,Z613⟩,Z1525,Z2341,Z3158⟩,⟨⟨Z789,Z4076,Z789,Z789⟩,Z1637,Z2463,Z3333⟩,⟨⟨Z1191,Z4165,Z1191,Z1191⟩,(R u6 Z1914 6),Z2647,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1214 u120 120),(R u6 Z1923 6),Z2654⟩,⟨⟨Z421,Z3886,Z421,Z421⟩,Z1393,(R (R Z2164 u108 108) u122 122),(R u57 Z2919 57)⟩,⟨⟨Z625,Z4009,Z625,Z625⟩,Z1531,Z2351,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z892 u81 81),(R Z4082 u29 29),(R Z892 u81 81),(R Z892 u81 81)⟩,(R u65 Z1675 65),Z2471,Z3351⟩⟩,⟨⟨⟨Z188,Z3775,Z188,Z188⟩,Z1298,(R u7 Z1965 7),(R Z2695 u120 120)⟩,⟨⟨Z469,(R Z3932 u120 120),Z469,Z469⟩,Z1415,(R u44 Z2227 44),(R u57 Z3000 57)⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1567,Z2374,(R Z3233 u64 64)⟩,⟨⟨(R Z976 u19 19),Z4101,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1725,(R (R Z2562 u49 49) u58 58),Z3417⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3827,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1348 u19 19) u25 25),(R u71 Z2003 71),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z527,Z3966,Z527,Z527⟩,(R Z1475 u85 85),Z2302,(R Z3050 u107 107)⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1587,Z2394,Z3255⟩,⟨⟨Z993,(R Z4130 u107 107),Z993,Z993⟩,(R u100 Z1828 100),(R Z2591 u122 122),Z3568⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3863,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1377,(R u121 Z2096 121),Z2850⟩,⟨⟨(R Z575 u108 108),Z3989,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1511,Z2327,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z758,(R Z4063 u29 29),Z758,Z758⟩,Z1625,(R Z2431 u107 107),Z3303⟩,⟨⟨(R u71 Z1146 71),(R Z4149 u120 120),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1874 u5 5) u33 33),Z2633,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3718,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u121 Z1252 121),(R u70 Z1938 70),Z2662⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3904,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1403,(R Z2168 u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u6 Z635 6),Z4013,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1540,Z2359,Z3192⟩,⟨⟨Z929,(R Z4087 u29 29),Z929,Z929⟩,(R u65 Z1682 65),Z2481,Z3375⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3783,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1312,(R u7 Z1973 7),(R u53 Z2755 53)⟩,⟨⟨Z480,Z3941,Z480,Z480⟩,Z1419,(R u44 Z2235 44),(R u57 Z3010 57)⟩,⟨⟨(R u70 Z677 70),Z4031,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1572,Z2379,Z3237⟩,⟨⟨Z980,Z4116,Z980,Z980⟩,(R u100 Z1733 100),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3472⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3832,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1360,Z2019,Z2806⟩,⟨⟨(R u44 Z540 44),Z3976,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1479 u85 85),Z2306,Z3083⟩,⟨⟨(R u71 Z723 71),(R Z4049 u29 29),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1610 u64 64),Z2399,Z3259⟩,⟨⟨Z1001,Z4134,Z1001,Z1001⟩,(R u100 Z1837 100),(R Z2615 u49 49),Z3575⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3873,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1381,(R u121 Z2109 121),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R Z579 u108 108),(R Z3995 u107 107),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1516,Z2331,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z775,Z4068,Z775,Z775⟩,Z1629,(R u44 Z2436 44),(R Z3312 u120 120)⟩,⟨⟨(R Z1158 u85 85),(R Z4154 u120 120),(R Z1158 u85 85),(R Z1158 u85 85)⟩,Z1889,Z2640,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1263 u81 81),(R u70 Z1946 70),Z2677⟩,⟨⟨Z453,(R Z3912 u29 29),Z453,Z453⟩,Z1407,(R u44 Z2174 44),(R u121 Z2939 121)⟩,⟨⟨(R u6 Z648 6),Z4017,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1555 u23 23) u29 29),Z2363,Z3204⟩,⟨⟨(R Z945 u81 81),(R Z4092 u107 107),(R Z945 u81 81),(R Z945 u81 81)⟩,Z1693,Z2485,Z3382⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3789,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1320 u122 122),(R u71 Z1988 71),Z2764⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,Z1423,Z2276,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z688 7),Z4035,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1578,Z2383,Z3243⟩,⟨⟨Z984,Z4121,Z984,Z984⟩,Z1763,Z2573,Z3512⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3839,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1369,Z2039,Z2811⟩,⟨⟨Z555,Z3981,Z555,Z555⟩,Z1494,Z2311,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u71 Z730 71),Z4054,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1615,Z2411,Z3263⟩,⟨⟨(R u70 Z1097 70),Z4139,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R u100 Z1847 100) u108 108),(R Z2619 u19 19),Z3598⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3877,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1385,Z2126,Z2866⟩,⟨⟨Z609,Z3999,Z609,Z609⟩,Z1520,Z2336,(R u121 Z3143 121)⟩,⟨⟨Z784,(R Z4073 u120 120),Z784,Z784⟩,Z1634,(R u44 Z2446 44),Z3320⟩,⟨⟨(R (R Z1186 u22 22) u23 23),(R Z4162 u120 120),(R (R Z1186 u22 22) u23 23),(R (R Z1186 u22 22) u23 23)⟩,(R (R Z1904 u69 69) u117 117),Z2644,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1951 70),(R u100 Z2687 100)⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,Z1411,Z2181,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z661 70),(R Z4022 u107 107),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1563,Z2368,(R Z3209 u122 122)⟩,⟨⟨Z951,Z4096,Z951,Z951⟩,(R u100 Z1720 100),(R u121 Z2522 121),Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3805,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1344 u19 19) u25 25),(R u71 Z1997 71),Z2796⟩,⟨⟨(R Z522 u107 107),Z3958,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1455,Z2287,(R u121 Z3029 121)⟩,⟨⟨(R u7 Z701 7),Z4040,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1583,Z2388,Z3247⟩,⟨⟨Z989,(R Z4125 u107 107),Z989,Z989⟩,(R u100 Z1778 100),Z2583,Z3550⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3859,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1373,Z2064,(R u53 Z2818 53)⟩,⟨⟨Z565,Z3985,Z565,Z565⟩,(R (R Z1505 u22 22) u29 29),Z2323,(R Z3103 u108 108)⟩,⟨⟨Z745,(R Z4059 u120 120),Z745,Z745⟩,Z1620,Z2422,Z3296⟩,⟨⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1851 100) u108 108),Z2624,Z3608⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3881,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1389,(R Z2142 u58 58),Z2882⟩,⟨⟨Z616,Z4003,Z616,Z616⟩,Z1526,Z2343,Z3168⟩,⟨⟨Z882,(R Z4077 u29 29),Z882,Z882⟩,Z1638,Z2464,Z3335⟩,⟨⟨Z1194,Z4166,Z1194,Z1194⟩,(R u6 Z1915 6),Z2648,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1215 u120 120),(R u6 Z1924 6),Z2656⟩,⟨⟨Z433,Z3898,Z433,Z433⟩,Z1394,(R Z2165 u108 108),(R u57 Z2921 57)⟩,⟨⟨(R Z627 u69 69),Z4010,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1532,Z2356,(R Z3183 u58 58)⟩,⟨⟨(R Z894 u81 81),(R Z4083 u29 29),(R Z894 u81 81),(R Z894 u81 81)⟩,(R u65 Z1676 65),Z2475,Z3353⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3776,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1306,(R u7 Z1967 7),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,Z1416,(R u44 Z2229 44),(R u57 Z3001 57)⟩,⟨⟨(R u70 Z673 70),(R Z4028 u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1569,Z2376,(R Z3234 u64 64)⟩,⟨⟨(R Z977 u18 18),(R Z4113 u107 107),(R Z977 u18 18),(R Z977 u18 18)⟩,Z1727,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3434⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3828,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1353,(R u71 Z2004 71),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z528,Z3968,Z528,Z528⟩,(R Z1476 u85 85),Z2303,Z3052⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1589,Z2395,Z3256⟩,⟨⟨Z998,(R Z4131 u107 107),Z998,Z998⟩,(R u100 Z1829 100),(R Z2592 u122 122),Z3570⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3864,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1378,(R u121 Z2098 121),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R Z576 u108 108),Z3990,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1512,Z2328,(R u57 Z3111 57)⟩,⟨⟨Z761,Z4064,Z761,Z761⟩,Z1626,(R Z2433 u107 107),Z3306⟩,⟨⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2636,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3719,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1255 121),(R u70 Z1940 70),Z2665⟩,⟨⟨Z448,Z3906,Z448,Z448⟩,Z1404,(R (R Z2169 u108 108) u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u6 Z641 6),Z4014,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1541,Z2360,Z3198⟩,⟨⟨Z931,(R Z4088 u29 29),Z931,Z931⟩,(R u65 Z1684 65),(R Z2482 u108 108),Z3376⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3784,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1317 u122 122),(R u7 Z1976 7),(R u53 Z2758 53)⟩,⟨⟨Z484,Z3942,Z484,Z484⟩,Z1420,(R u44 Z2236 44),(R u57 Z3011 57)⟩,⟨⟨(R u70 Z679 70),Z4032,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1573,Z2380,Z3239⟩,⟨⟨Z981,Z4117,Z981,Z981⟩,Z1736,Z2568,Z3508⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3833,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1365,Z2025,(R u53 Z2807 53)⟩,⟨⟨(R u44 Z542 44),Z3978,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1480 u85 85),Z2307,Z3085⟩,⟨⟨(R u71 Z726 71),Z4050,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1612 u64 64),Z2401,Z3260⟩,⟨⟨Z1002,(R Z4136 u120 120),Z1002,Z1002⟩,(R u100 Z1838 100),(R (R Z2616 u19 19) u49 49),Z3577⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3874,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1382,Z2117,(R Z2857 u120 120)⟩,⟨⟨Z580,(R Z3996 u107 107),Z580,Z580⟩,Z1517,Z2332,(R u121 Z3132 121)⟩,⟨⟨Z777,Z4069,Z777,Z777⟩,Z1631,Z2437,(R Z3314 u120 120)⟩,⟨⟨Z1163,Z4155,Z1163,Z1163⟩,(R (R Z1901 u69 69) u117 117),Z2641,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1269,(R u70 Z1947 70),(R u100 Z2681 100)⟩,⟨⟨Z454,Z3914,Z454,Z454⟩,Z1408,(R u44 Z2175 44),(R u121 Z2940 121)⟩,⟨⟨(R u6 Z650 6),(R Z4018 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1558 u23 23) u29 29),Z2365,(R Z3205 u122 122)⟩,⟨⟨(R Z947 u81 81),Z4093,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1710,(R Z2486 u108 108),Z3384⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3792,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2765⟩,⟨⟨Z506,Z3950,Z506,Z506⟩,Z1425,Z2277,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1579,Z2384,Z3244⟩,⟨⟨Z985,Z4122,Z985,Z985⟩,(R (R (R Z1768 u3 3) u33 33) u36 36),Z2577,Z3515⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3841,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1370,(R u100 Z2042 100),Z2812⟩,⟨⟨Z556,Z3982,Z556,Z556⟩,Z1497,Z2315,(R Z3100 u122 122)⟩,⟨⟨(R u71 Z732 71),Z4055,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1616,Z2412,Z3291⟩,⟨⟨(R u70 Z1099 70),Z4140,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1848 100),(R (R Z2620 u19 19) u49 49),Z3602⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3878,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1386,(R u44 Z2128 44),Z2869⟩,⟨⟨Z610,Z4000,Z610,Z610⟩,Z1522,Z2337,(R u121 Z3144 121)⟩,⟨⟨Z786,Z4074,Z786,Z786⟩,Z1635,(R u44 Z2448 44),Z3328⟩,⟨⟨(R (R Z1187 u22 22) u23 23),(R Z4163 u120 120),(R (R Z1187 u22 22) u23 23),(R (R Z1187 u22 22) u23 23)⟩,Z1905,Z2645,Z3645⟩⟩⟩,⟨⟨⟨⟨Z141,Z3761,Z141,Z141⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),Z1952,Z2688⟩,⟨⟨Z463,Z3924,Z463,Z463⟩,Z1412,Z2196,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z664 70),Z4023,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1564,Z2369,(R Z3210 u122 122)⟩,⟨⟨(R (R Z973 u18 18) u19 19),(R Z4098 u120 120),(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,(R u100 Z1721 100),(R u121 Z2528 121),Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3806,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1345 u25 25),(R u71 Z1999 71),Z2797⟩,⟨⟨(R Z524 u107 107),(R Z3960 u107 107),(R Z524 u107 107),(R Z524 u107 107)⟩,Z1457,Z2297,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z703 7),Z4041,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1584,Z2390,Z3251⟩,⟨⟨Z990,(R Z4126 u107 107),Z990,Z990⟩,Z1784,Z2586,Z3563⟩⟩,⟨⟨⟨Z315,Z3860,Z315,Z315⟩,Z1374,(R u57 Z2067 57),(R u53 Z2820 53)⟩,⟨⟨Z567,Z3986,Z567,Z567⟩,Z1508,Z2324,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z749,Z4060,Z749,Z749⟩,Z1622,Z2424,Z3297⟩,⟨⟨(R Z1105 u85 85),Z4145,(R Z1105 u85 85),(R Z1105 u85 85)⟩,Z1852,Z2625,Z3610⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3882,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1390,Z2150,(R Z2883 u64 64)⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,Z1528,Z2345,Z3178⟩,⟨⟨Z884,(R Z4079 u29 29),Z884,Z884⟩,Z1639,Z2465,Z3337⟩,⟨⟨Z1200,Z4167,Z1200,Z1200⟩,(R u6 Z1918 6),Z2649,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1246 121),(R u6 Z1925 6),Z2658⟩,⟨⟨Z437,Z3901,Z437,Z437⟩,Z1395,(R (R Z2166 u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z628 u69 69),Z4011,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1533,Z2357,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z895 u81 81),(R Z4084 u29 29),(R Z895 u81 81),(R Z895 u81 81)⟩,(R u65 Z1679 65),Z2476,Z3372⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3778,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1307,(R u7 Z1968 7),Z2753⟩,⟨⟨Z473,Z3936,Z473,Z473⟩,Z1417,(R u44 Z2230 44),(R u57 Z3002 57)⟩,⟨⟨(R u70 Z674 70),Z4029,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1570,Z2377,(R Z3235 u64 64)⟩,⟨⟨Z978,Z4114,Z978,Z978⟩,(R u100 Z1730 100),(R (R Z2564 u18 18) u49 49),Z3441⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3829,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1354,Z2005,(R Z2804 u117 117)⟩,⟨⟨Z529,(R Z3972 u120 120),Z529,Z529⟩,Z1477,Z2304,(R u44 Z3072 44)⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1592,Z2396,Z3257⟩,⟨⟨Z999,Z4132,Z999,Z999⟩,(R u100 Z1831 100),(R Z2593 u122 122),Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3866,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1379,(R u121 Z2100 121),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R Z577 u108 108),Z3993,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1513,Z2329,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z771,Z4066,Z771,Z771⟩,Z1627,(R Z2434 u107 107),Z3309⟩,⟨⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2637,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3722,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1258 121),(R u70 Z1941 70),Z2675⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,Z1405,(R u44 Z2171 44),(R u121 Z2937 121)⟩,⟨⟨(R u6 Z644 6),Z4015,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1544,Z2361,Z3199⟩,⟨⟨Z933,(R Z4089 u29 29),Z933,Z933⟩,(R u65 Z1685 65),(R Z2483 u108 108),Z3378⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3786,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1318 u122 122),(R u7 Z1977 7),(R u53 Z2759 53)⟩,⟨⟨Z493,Z3944,Z493,Z493⟩,Z1421,(R u44 Z2239 44),(R u57 Z3012 57)⟩,⟨⟨Z682,Z4033,Z682,Z682⟩,Z1575,Z2381,Z3240⟩,⟨⟨Z982,(R Z4119 u120 120),Z982,Z982⟩,Z1744,Z2570,Z3509⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3835,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1367,(R Z2033 u36 36),(R u53 Z2808 53)⟩,⟨⟨Z548,Z3979,Z548,Z548⟩,Z1481,Z2309,Z3087⟩,⟨⟨(R u71 Z727 71),Z4052,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1613 u64 64),Z2404,Z3261⟩,⟨⟨Z1003,Z4137,Z1003,Z1003⟩,(R u100 Z1841 100),(R (R Z2617 u19 19) u49 49),Z3578⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3875,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1383,(R u44 Z2121 44),Z2860⟩,⟨⟨Z584,Z3997,Z584,Z584⟩,Z1518,Z2333,(R u121 Z3137 121)⟩,⟨⟨Z778,Z4070,Z778,Z778⟩,Z1632,(R u44 Z2440 44),(R Z3315 u120 120)⟩,⟨⟨Z1181,Z4156,Z1181,Z1181⟩,(R (R Z1902 u69 69) u117 117),Z2642,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1290 u18 18) u25 25),(R u70 Z1949 70),Z2682⟩,⟨⟨Z457,Z3918,Z457,Z457⟩,Z1409,(R u44 Z2177 44),(R u121 Z2941 121)⟩,⟨⟨(R u6 Z651 6),Z4019,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1561,Z2366,(R Z3206 u122 122)⟩,⟨⟨(R Z948 u81 81),Z4094,(R Z948 u81 81),(R Z948 u81 81)⟩,(R (R (R Z1715 u2 2) u33 33) u36 36),(R Z2487 u108 108),Z3385⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3801,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1322,(R u71 Z1993 71),Z2767⟩,⟨⟨Z512,(R Z3952 u29 29),Z512,Z512⟩,Z1426,Z2278,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z695 7),(R Z4038 u107 107),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1581,Z2385,Z3245⟩,⟨⟨Z986,(R Z4123 u107 107),Z986,Z986⟩,(R u100 Z1773 100),Z2579,Z3545⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1371,(R u100 Z2048 100),Z2814⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,Z1500,Z2317,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z735,Z4056,Z735,Z735⟩,Z1617,Z2416,Z3293⟩,⟨⟨(R u70 Z1100 70),Z4141,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1849 100) u108 108),Z2621,Z3603⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3879,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1387,(R u44 Z2130 44),(R Z2880 u64 64)⟩,⟨⟨Z612,Z4001,Z612,Z612⟩,Z1523,Z2339,(R u121 Z3150 121)⟩,⟨⟨Z787,Z4075,Z787,Z787⟩,Z1636,(R Z2459 u64 64),Z3331⟩,⟨⟨Z1190,(R Z4164 u120 120),Z1190,Z1190⟩,(R u6 Z1912 6),Z2646,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3762,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,(R (R Z1295 u18 18) u58 58),Z1958,(R u100 Z2689 100)⟩,⟨⟨Z466,Z3926,Z466,Z466⟩,Z1413,(R u44 Z2224 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u70 Z667 70),Z4024,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1565,Z2371,Z3211⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4099,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,(R u100 Z1722 100),(R (R Z2537 u81 81) u117 117),Z3412⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3823,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1346 u19 19) u25 25),(R u71 Z2000 71),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R Z525 u107 107),Z3962,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1460,Z2299,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z704 7),Z4042,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1585,Z2392,Z3252⟩,⟨⟨Z991,(R (R Z4128 u107 107) u120 120),Z991,Z991⟩,(R Z1798 u107 107),(R Z2588 u122 122),Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3861,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1375,(R u57 Z2070 57),Z2823⟩,⟨⟨Z570,(R Z3987 u29 29),Z570,Z570⟩,Z1509,Z2325,Z3105⟩,⟨⟨Z751,Z4061,Z751,Z751⟩,Z1623,(R Z2429 u107 107),Z3300⟩,⟨⟨(R u71 Z1142 71),Z4146,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u53 Z1860 53),Z2626,Z3613⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3883,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1391,Z2152,(R Z2884 u64 64)⟩,⟨⟨Z619,(R Z4007 u120 120),Z619,Z619⟩,Z1529,Z2346,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z886,(R (R Z4080 u29 29) u107 107),Z886,Z886⟩,(R u65 Z1670 65),Z2469,Z3339⟩,⟨(R Z1212 u120 120),(R u6 Z1920 6),Z2651,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476681 ok2476681)
