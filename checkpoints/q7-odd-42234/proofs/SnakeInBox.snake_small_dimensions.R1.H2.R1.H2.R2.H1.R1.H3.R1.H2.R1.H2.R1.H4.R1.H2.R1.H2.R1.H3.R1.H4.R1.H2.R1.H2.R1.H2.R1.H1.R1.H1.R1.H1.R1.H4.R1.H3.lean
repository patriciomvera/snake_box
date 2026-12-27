import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 141841429446660) (lf 141304358772929) (lf 141841429446660) (lf 141841429446660)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 972891882211819656) (lf 1859683)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 12416606375) (lf 125359358771296) (lf 12416606375) (lf 12416606375)) (lf 8781650092566125297862) (lf 1621361843396968520)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 53332287332425) (lf 16040943847)) (node (node (lf 11745419427) (lf 14630821978) (lf 11745419427) (lf 11745419427)) (lf 97322144410151951708749891) (lf 121510733455517) (lf 1693419988264353848))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 1369121227842879504) (lf 136351522422836) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129206509461699) (lf 15504007363)) (node (node (lf 810733704834072708) (lf 3424579) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622837) (lf 138554169589866) (lf 16711622837) (lf 16711622837)) (lf 6107603027) (lf 109412288176132714901618730)) (node (node (lf 1008911880453079184) (lf 3359091) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 69823216705583) (lf 136354476007636) (lf 9372022478413690945710)) (node (node (lf 828759099802173604) (lf 11275395112) (lf 828759099802173604) (lf 828759099802173604)) (lf 55530505183301) (lf 1826911) (lf 8255135803))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12148170915) (lf 14631305306) (lf 12148170915) (lf 12148170915)) (lf 7315628109) (lf 130307497681093)) (node (node (lf 102814874558611) (lf 3342673) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550665770) (lf 12544200349672429731860) (lf 59930565189709)) (node (node (lf 8338730055520019054755) (lf 3375485) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325167) (lf 122610245001371) (lf 1007735)) (node (node (lf 129204227498147) (lf 12080021521) (lf 129204227498147) (lf 129204227498147)) (lf 8412634141899923931268) (lf 1144037465621479630) (lf 1153060608667254972))) (node (node (node (lf 1695889) (lf 3211553) (lf 1695889) (lf 1695889)) (node (lf 11363464596172608782372) (lf 139651399532616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 1108016365720846534)) (node (node (lf 4093911069) (lf 3178845) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 990910679573102740) (lf 16980484325)) (node (node (lf 125905692598437) (lf 1187845) (lf 125905692598437) (lf 125905692598437)) (lf 106115288670369) (lf 53332555767885) (lf 1728691)) (node (node (lf 11879686315) (lf 15435874321) (lf 11879686315) (lf 11879686315)) (lf 1035941177349128326) (lf 123710025179297) (lf 140204310388927)))) (node (node (node (node (lf 1204359) (lf 17249050849) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 6778806307)) (node (node (lf 12013756563) (lf 3506485) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270054) (lf 138553498501216) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 12396576851988690042896) (lf 61030211084363)) (node (node (lf 14966579355) (lf 3228009) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 5973385289) (lf 17114718439)) (node (node (lf 8486285992611741450374) (lf 15301910628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15235326147) (lf 139103322218709) (lf 1153058410315055288))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 12953460911) (lf 109963645616186) (lf 12953460911) (lf 12953460911)) (lf 1053955576194228418) (lf 8634112179769926238370)) (node (node (lf 270357) (lf 3342661) (lf 270357) (lf 270357)) (node (lf 106115288703145) (lf 139654889193596) (lf 106115288703145) (lf 106115288703145)) (lf 6107586627) (lf 130307900137643)) (node (node (lf 6644080675) (lf 3506547) (lf 6644080675) (lf 6644080675)) (lf 106115691405471) (lf 52233044189259) (lf 17248936145)) (node (node (lf 828759099802157192) (lf 13422878792) (lf 828759099802157192) (lf 828759099802157192)) (lf 97926681079912863791333380) (lf 8523620447) (lf 1711436586065690684))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 1466515) (lf 15705047146) (lf 1466515) (lf 1466515)) (lf 15906480331) (lf 129757741859012)) (node (node (lf 120407194820755) (lf 3473749) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559979) (lf 119311307530389) (lf 68726792429645)) (node (node (lf 55528894275619) (lf 3473789) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421873) (lf 990912328639266970) (lf 1007715)) (node (node (lf 129205167055019) (lf 1572881) (lf 129205167055019) (lf 129205167055019)) (lf 4899528771) (lf 1144036915530023070) (lf 14093884496544902529086))) (node (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 11363464596172608667668) (lf 126458065109076) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731143) (lf 1108016365720617126)) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 12618104422856315781190) (lf 16980484269)) (node (node (lf 8412490009117514285188) (lf 11275378728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933595545760) (lf 68725987057693) (lf 8121147495)) (node (node (lf 11879686309) (lf 16643981329) (lf 11879686309) (lf 11879686309)) (lf 48933703852103) (lf 141302345474265) (lf 1153061708849987774)))) (node (node (node (node (lf 1597587) (lf 17249018049) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 12886376500) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 3557007381) (lf 3440955) (lf 3557007381) (lf 3557007381)) (node (lf 135252682358950) (lf 136354743648356) (lf 135252682358950) (lf 135252682358950)) (lf 15101206735) (lf 61030076801099)) (node (node (lf 6509830173) (lf 3441003) (lf 6509830173) (lf 6509830173)) (lf 139100905971869) (lf 8120967257) (lf 17114718383)) (node (node (lf 89462576903014139050622984) (lf 15704563818) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161633475) (lf 139103053717709) (lf 8389615723))) (node (node (node (lf 9740205152083120300036) (lf 3547567) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12953460905) (lf 125356808634426) (lf 12953460905) (lf 12953460905)) (lf 5167996997) (lf 6778806309)) (node (node (lf 10330573028833030733832) (lf 3424585) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 1116998273120764072) (lf 14698569923) (lf 129207851638955)) (node (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (lf 17114341567) (lf 104576584825608357357961242) (lf 17248919729)) (node (node (lf 58827831894059) (lf 15301927012) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 8523604047) (lf 141304224653533))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 33538930286643) (lf 116561655005256) (lf 33538930286643) (lf 33538930286643)) (lf 14832738501) (lf 129757741613220)) (node (node (lf 981871590655615122) (lf 3408215) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 121510599237781) (lf 16980484331)) (node (node (lf 55528894341157) (lf 3383707) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 53332555817037) (lf 811059)) (node (node (lf 1053944578930204834) (lf 14227767313) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6912860231) (lf 12986944728738332016672) (lf 115457101795695841518534718))) (node (node (node (lf 1187857) (lf 3424553) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 139652204838996) (lf 103916265447573) (lf 103916265447573)) (lf 14966989007) (lf 6913040425)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (lf 11658617006051033448476) (lf 8120901717) (lf 1957999)) (node (node (lf 1368103) (lf 12483338298) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 105181121531399715726917660) (lf 974951)) (node (node (lf 15906218149) (lf 17046683665) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 123709622460577) (lf 17249067261)))) (node (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 16040583343) (lf 123157382692916) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 15772459235)) (node (node (lf 99516339626131) (lf 3277119) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 136354877866086) (lf 8120639541) (lf 8120639541)) (lf 15101206729) (lf 109412288176133265261609002)) (node (node (lf 123708011454623) (lf 3285391) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401632412) (lf 136903762026697) (lf 140203773485263)) (node (node (lf 101716705222823) (lf 16912523388) (lf 101716705222823) (lf 101716705222823)) (lf 55530236715075) (lf 9298167940976811344028) (lf 8523833435))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 7315693605)) (node (node (lf 155037179543579) (lf 3244363) (lf 155037179543579) (lf 155037179543579)) (lf 34638710399003) (lf 51132995625029) (lf 1062978719843958954)) (node (node (lf 12013854883) (lf 3506553) (lf 12013854883) (lf 12013854883)) (lf 12819325087) (lf 122610379350171) (lf 130857723101360)) (node (node (lf 96218878664867) (lf 16912539772) (lf 96218878664867) (lf 96218878664867)) (lf 125907840344261) (lf 140202833862863) (lf 140754468831420))) (node (node (node (lf 647215) (lf 3195163) (lf 647215) (lf 647215)) (node (lf 33538661834773) (lf 126457259802696) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 108203214782563297027211302)) (node (node (lf 2214830107) (lf 3359067) (lf 2214830107) (lf 2214830107)) (lf 855787295844221082) (lf 8117540287063797563540) (lf 130307900350669)) (node (node (lf 99517413499043) (lf 3506559) (lf 99517413499043) (lf 99517413499043)) (lf 141300197728441) (lf 68725718605909) (lf 2023635)) (node (node (lf 7315234859) (lf 15033171985) (lf 7315234859) (lf 7315234859)) (lf 127007486189767) (lf 141302345490653) (lf 141304358887647))) (node (node (node (lf 663569) (lf 3195179) (lf 663569) (lf 663569)) (node (lf 846777897163571348) (lf 128657491050586) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 8121000009)) (node (node (lf 12684861589) (lf 3391845) (lf 12684861589) (lf 12684861589)) (lf 139101174472891) (lf 794713) (lf 69826438324271)) (node (node (lf 127004935774371) (lf 13422862408) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 139103322218715) (lf 17114783975)) (node (node (lf 7449485359) (lf 12886278184) (lf 7449485359) (lf 7449485359)) (lf 119311039013061) (lf 9445746397716005191840) (lf 141304358969569))))) (node (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 972891882211803272) (lf 6913040483)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 126458870415456) (lf 12819308711) (lf 12819308711)) (lf 1712209) (lf 1621361843262521384)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 66526963769429) (lf 17114718443)) (node (node (lf 127005338427555) (lf 15033171973) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 139103053766861) (lf 141303956054201))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 11879702701) (lf 138550545711156) (lf 11879702701) (lf 11879702701)) (lf 129207314800843) (lf 15504007331)) (node (node (lf 954848892909928580) (lf 3178821) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526441) (lf 139653681234026) (lf 12953526441) (lf 12953526441)) (lf 5704933443) (lf 131407546245323)) (node (node (lf 1008911880453062800) (lf 3391859) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 174826577149998) (lf 136354006204616) (lf 17248936173)) (node (node (lf 792726454291169416) (lf 12080701492) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042054213) (lf 6510338139) (lf 2072701))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 12148170899) (lf 15033958496) (lf 12148170899) (lf 12148170899)) (lf 14027432139) (lf 130307497681061)) (node (node (lf 120407060603027) (lf 3375445) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665754) (lf 12544182333624451366932) (lf 59930565189677)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 999920078253867210) (lf 974947)) (node (node (lf 129205167038635) (lf 12080783412) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 1008928926708908190) (lf 2089087))) (node (node (node (lf 1302663) (lf 3277089) (lf 1302663) (lf 1302663)) (node (lf 11363464596172608782356) (lf 119860995244116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5302214727) (lf 1108016365720846502)) (node (node (lf 6241394717) (lf 3195229) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 5973368903) (lf 15906676941)) (node (node (lf 125906229469349) (lf 1089553) (lf 125906229469349) (lf 125906229469349)) (lf 141300197695665) (lf 68725987057749) (lf 135255098540210)) (node (node (lf 11611234469) (lf 15436226662) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 141302345490641) (lf 140203773386943)))) (node (node (node (node (lf 1335431) (lf 17249050817) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 58829979639883) (lf 7181492323)) (node (node (lf 14161240211) (lf 3522869) (lf 14161240211) (lf 14161240211)) (node (lf 135252682408114) (lf 139653010145376) (lf 135252682408114) (lf 135252682408114)) (lf 114912858317001) (lf 61030211084331)) (node (node (lf 14966841503) (lf 3309929) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 8120901717) (lf 16040911055)) (node (node (lf 1384489) (lf 15435874309) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 123709890928797) (lf 136905708208312))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 1053962173398212802) (lf 1876069)) (node (node (lf 466965) (lf 3162439) (lf 466965) (lf 466965)) (lf 136902151184565) (lf 14698586323) (lf 131407411962059)) (node (node (lf 2886000675) (lf 3539315) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 51133398278219) (lf 17248936113)) (node (node (lf 1400875) (lf 14228185172) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 69825498701903) (lf 1711436586065559612))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (node (lf 12550824099) (lf 16644571256) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 129757741858980)) (node (node (lf 120409073901723) (lf 3490133) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 121510330785989) (lf 68726792429613)) (node (node (lf 29140078370853) (lf 3506557) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421857) (lf 999919527894007962) (lf 1007699)) (node (node (lf 129205167022243) (lf 1573009) (lf 129205167022243) (lf 129205167022243)) (lf 5302198343) (lf 1843297) (lf 14093884496544902398014))) (node (node (node (lf 1695903) (lf 3309861) (lf 1695903) (lf 1695903)) (node (lf 103915996995733) (lf 128657088397396) (lf 103915996995733) (lf 103915996995733)) (lf 7449862223) (lf 9076870067985174806694)) (node (node (lf 10805813403) (lf 3375457) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 1777753) (lf 139104127590605)) (node (node (lf 8412526037914533249156) (lf 12080021509) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9445602264933595480224) (lf 68725718556749) (lf 991351)) (node (node (lf 12685025453) (lf 16644186232) (lf 12685025453) (lf 12685025453)) (lf 5436416069) (lf 123709890961569) (lf 1153061708313116862)))) (node (node (node (node (lf 1597603) (lf 141303956119745) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 7181459491)) (node (node (lf 5704491029) (lf 3522875) (lf 5704491029) (lf 5704491029)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 123709085556937) (lf 61030076801067)) (node (node (lf 1297089471455658000) (lf 3457387) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 7084401006900703232156) (lf 8120901705) (lf 140203773485287)) (node (node (lf 97318121824421) (lf 16643981317) (lf 97318121824421) (lf 97318121824421)) (lf 15235375299) (lf 139103053717661) (lf 8389615707))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7084346957107568115856) (lf 126456320278586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755211) (lf 59930162520133)) (node (node (lf 1269787) (lf 3457353) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 14698569875) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 3424633) (lf 12013838499) (lf 12013838499)) (lf 140200686117039) (lf 104576584825607806998102042) (lf 15906513073)) (node (node (lf 58827831861283) (lf 15436144742) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 123710025195727) (lf 141304224653501))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31339638579237) (lf 119860189937736) (lf 31339638579237) (lf 31339638579237)) (lf 15906480325) (lf 1892455)) (node (node (lf 981886983952629915) (lf 3424599) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911211163) (lf 119311307415701) (lf 15906726093)) (node (node (lf 88255274378863047984037892) (lf 3408255) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744817) (lf 68725987057755) (lf 679987)) (node (node (lf 1053944579064422562) (lf 14228267092) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12027736546106405347394) (lf 12986944727638820388896) (lf 141304358953199))) (node (node (node (lf 139273) (lf 3457321) (lf 139273) (lf 139273)) (node (lf 101716973625493) (lf 123159932829786) (lf 101716973625493) (lf 101716973625493)) (lf 16040730831) (lf 8121016393)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 729173) (lf 69826438324327)) (node (node (lf 56627600613411) (lf 1572869) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 105181121517887267174711324) (lf 17114800375)) (node (node (lf 15906349229) (lf 17046839422) (lf 15906349229) (lf 15906349229)) (lf 119311039013063) (lf 141302345441441) (lf 141304359002337)))) (node (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 8781505959783715651750) (lf 125356405981236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 15369789635)) (node (node (lf 117108525670547) (lf 3309887) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 138553901154406) (lf 8120639529) (lf 8120639529)) (lf 8265082710607389065360) (lf 109411845445267746617638954)) (node (node (lf 123708011454621) (lf 3309935) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 136904298930377) (lf 140203773485231)) (node (node (lf 101716705222821) (lf 17046683653) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 9298167940976811278492) (lf 8523833403))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (lf 7315529805) (lf 6778560549)) (node (node (lf 87421711769747) (lf 3342667) (lf 87421711769747) (lf 87421711769747)) (lf 33539064487963) (lf 51132995624981) (lf 1071985919098699946)) (node (node (lf 15235080355) (lf 3539321) (lf 15235080355) (lf 15235080355)) (lf 17114325179) (lf 121510733439179) (lf 1153052362329948336)) (node (node (lf 102816082665643) (lf 17046757502) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 140202833862815) (lf 140754468700348))) (node (node (node (lf 148439304618000) (lf 3244315) (lf 148439304618000) (lf 148439304618000)) (node (lf 29140480991253) (lf 128656283091016) (lf 29140480991253) (lf 29140480991253)) (lf 5436465227) (lf 131407143526599)) (node (node (lf 1946378261) (lf 3391835) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 990910679573217428) (lf 130307900350637)) (node (node (lf 125905692565667) (lf 3539327) (lf 125905692565667) (lf 125905692565667)) (lf 106115557105825) (lf 51133398294557) (lf 2023603)) (node (node (lf 7315267629) (lf 15033573472) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 123710025212065) (lf 141304358887615))) (node (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 828761849185206420) (lf 136354072559706) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 8120999977)) (node (node (lf 14832345237) (lf 3424613) (lf 14832345237) (lf 14832345237)) (lf 103916399665325) (lf 8120901705) (lf 69826438291535)) (node (node (lf 11745435815) (lf 14227767301) (lf 11745435815) (lf 11745435815)) (lf 5033746499) (lf 123709890977949) (lf 2089207)) (node (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 972891882211819716) (lf 9445746397716005126304) (lf 141304358969537))))) (node (node (node (node (node (lf 1335429) (lf 141304224751841) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 126455112319016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1663051) (lf 7181475939)) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 12819259559) (lf 128657893703776) (lf 12819259559) (lf 12819259559)) (lf 53331750412361) (lf 1925227)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 6510288981) (lf 16040943823)) (node (node (lf 15503515811) (lf 15033475168) (lf 15503515811) (lf 15503515811)) (lf 13624713411) (lf 139103053766813) (lf 140754200477912))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 106114751783081) (lf 139650057355316) (lf 106114751783081) (lf 106114751783081)) (lf 129207314768067) (lf 15772442819)) (node (node (lf 954862087049461892) (lf 3195205) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711688377) (lf 138555109113976) (lf 16711688377) (lf 16711688377)) (lf 745555) (lf 131407546245291)) (node (node (lf 1335331) (lf 3424627) (lf 1335331) (lf 1335331)) (lf 12953575611) (lf 136354476007624) (lf 16040960209)) (node (node (lf 828755251310133384) (lf 12483354682) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042086981) (lf 69825498701915) (lf 68726792364093))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 1532083) (lf 15302393956) (lf 1532083) (lf 1532083)) (lf 13758980293) (lf 125909316706469)) (node (node (lf 120409073885339) (lf 3391829) (lf 120409073885339) (lf 120409073885339)) (lf 94905178115550791936065562) (lf 12544200349672429617172) (lf 68726792478797)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588751483038) (lf 999920078253867162) (lf 974931)) (node (node (lf 102816082649251) (lf 12482723857) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 1144037465621479582) (lf 69826438225983))) (node (node (node (lf 1433735) (lf 3391779) (lf 1433735) (lf 1433735)) (node (lf 11363446580124630417428) (lf 123159530176596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989323) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3277149) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 680007) (lf 15906676909)) (node (node (lf 125906229502117) (lf 1187973) (lf 125906229502117) (lf 125906229502117)) (lf 7121298999747529801888) (lf 53332555767837) (lf 2023543)) (node (node (lf 12684992683) (lf 15704342545) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 123710025113761) (lf 1153061708850118878)))) (node (node (node (node (lf 1597575) (lf 141304224555201) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 139649252048936) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 6913024067)) (node (node (lf 945853788618653843) (lf 3359035) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 135252279705766) (lf 126459138850916) (lf 135252279705766) (lf 135252279705766)) (lf 14027448525) (lf 59930565173323)) (node (node (lf 999903581619609754) (lf 3359083) (lf 999903581619609754) (lf 999903581619609754)) (lf 139101174472861) (lf 66526963769417) (lf 16040911023)) (node (node (lf 2751782949) (lf 15436128358) (lf 2751782949) (lf 2751782949)) (lf 14161600707) (lf 139103322218701) (lf 140754200232120))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 11879686313) (lf 119859250413626) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 7315693667)) (node (node (lf 270345) (lf 3227975) (lf 270345) (lf 270345)) (lf 136901614280873) (lf 14295916739) (lf 131407411962027)) (node (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953575599) (lf 51133398278171) (lf 16040730801)) (node (node (lf 58827831877675) (lf 14630838362) (lf 58827831877675) (lf 58827831877675)) (lf 117111478853827) (lf 8523604059) (lf 14020088513050138345532))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 12550824083) (lf 16913006716) (lf 12550824083) (lf 12550824083)) (lf 14832771277) (lf 125909249589412)) (node (node (lf 120409073868947) (lf 3539285) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 121510330785941) (lf 13429720636300764741676)) (node (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744829) (lf 1810525) (lf 1007667)) (node (node (lf 837765199746654370) (lf 13422362641) (lf 837765199746654370) (lf 837765199746654370)) (lf 6912811079) (lf 12986944728738600517712) (lf 14093884496544365527102))) (node (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (lf 14027448523) (lf 8121016421)) (node (node (lf 10537361557) (lf 3408225) (lf 10537361557) (lf 10537361557)) (lf 68723570810925) (lf 6510288981) (lf 139104127590573)) (node (node (lf 8412526040113556504708) (lf 12080685108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602264933327044768) (lf 68725718556701) (lf 8523800679)) (node (node (lf 15906250925) (lf 16912449553) (lf 15906250925) (lf 15906250925)) (lf 99135164195684672269221896) (lf 141302345474257) (lf 1148553160883421374)))) (node (node (node (node (lf 873787397950718084) (lf 17248821441) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 106993846205060452603936802)) (node (node (lf 5704687637) (lf 3277117) (lf 5704687637) (lf 5704687637)) (node (lf 3825639465) (lf 139653278580836) (lf 3825639465) (lf 3825639465)) (lf 14027432137) (lf 58830516477995)) (node (node (lf 106113677910173) (lf 3309933) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401697964) (lf 123709622493385) (lf 131407411994831)) (node (node (lf 101716168335525) (lf 16644087928) (lf 101716168335525) (lf 101716168335525)) (lf 8338874188302428700867) (lf 9298167940976811344076) (lf 8389615675))) (node (node (node (lf 900799099506311300) (lf 3211529) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 128655343566906) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 59930162520101)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399027) (lf 981901281160872082) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 3449251) (lf 15235063971) (lf 15235063971)) (lf 140200686117023) (lf 122610379350227) (lf 140753462198480)) (node (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 140202833862875) (lf 141304224522429))) (node (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 31339638579221) (lf 123158724870216) (lf 31339638579221) (lf 31339638579221)) (lf 15906611405) (lf 7449927751)) (node (node (lf 981886983818403986) (lf 3473751) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816351084699) (lf 121510330671253) (lf 15906726061)) (node (node (lf 99517145063587) (lf 3441023) (lf 99517145063587) (lf 99517145063587)) (lf 106115557171377) (lf 53332555816989) (lf 13651140118577370775602)) (node (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 123710025212121) (lf 141304358953183))) (node (node (node (lf 270353) (lf 3506473) (lf 270353) (lf 270353)) (node (lf 103915996881045) (lf 125358956118106) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 8121016361)) (node (node (lf 12684894365) (lf 3309923) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 6510288969) (lf 61030076833839)) (node (node (lf 1324083581899038754) (lf 1572997) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 5033730115) (lf 123709890978005) (lf 16712130791)) (node (node (lf 8707709976289488486564) (lf 98967321215016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614601) (lf 9445746397716005191888) (lf 141304359002305)))) (node (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 15369789603)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 139653412798566) (lf 12953526453) (lf 12953526453)) (lf 1728595) (lf 109412288176133265261412394)) (node (node (lf 864779649745649808) (lf 3342703) (lf 864779649745649808) (lf 864779649745649808)) (lf 9298023808193998979228) (lf 1117015867454554312) (lf 140203773452495)) (node (node (lf 101716705222793) (lf 17046741118) (lf 101716705222793) (lf 101716705222793)) (lf 55531042021443) (lf 9298154428528259072156) (lf 8255266907))) (node (node (node (lf 237573) (lf 3244301) (lf 237573) (lf 237573)) (node (lf 1482931) (lf 13423345736) (lf 1482931) (lf 1482931)) (lf 6241755205) (lf 59930162274341)) (node (node (lf 102815008792731) (lf 3178833) (lf 102815008792731) (lf 102815008792731)) (lf 34638576115755) (lf 46734814781461) (lf 1941613)) (node (node (lf 12013887651) (lf 3187075) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 121510733373595) (lf 140753461969072)) (node (node (lf 129204361732267) (lf 11274616849) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 140202699612367) (lf 1153060608667254972))) (node (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 33538930286629) (lf 136352864600136) (lf 33538930286629) (lf 33538930286629)) (lf 5436465223) (lf 131407143526567)) (node (node (lf 4093878299) (lf 3440987) (lf 4093878299) (lf 4093878299)) (lf 846779546229620890) (lf 972894631594852500) (lf 139104127639757)) (node (node (lf 125906229436579) (lf 1105925) (lf 125906229436579) (lf 125906229436579)) (lf 141300197728433) (lf 68725718605901) (lf 1859795)) (node (node (lf 7315234853) (lf 15301640209) (lf 7315234853) (lf 7315234853)) (lf 927851487757353094) (lf 123710025179345) (lf 141304358756543))) (node (node (node (lf 1319057) (lf 3457327) (lf 1319057) (lf 1319057)) (node (lf 846776247694688404) (lf 138553095848026) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 6778593321)) (node (node (lf 14832607389) (lf 3457381) (lf 14832607389) (lf 14832607389)) (lf 103916399665309) (lf 729161) (lf 69826438291503)) (node (node (lf 127005338443943) (lf 14228168788) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 121510733455565) (lf 2023655)) (node (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 936859236700815496) (lf 9445746397715736690848) (lf 17249067233))))) (node (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 128654135607336) (lf 11879702699) (lf 11879702699)) (lf 58829040083011) (lf 6778806339)) (node (node (lf 14161191059) (lf 3473717) (lf 14161191059) (lf 14161191059)) (node (lf 104465954128038) (lf 136354475212896) (lf 104465954128038) (lf 104465954128038)) (lf 53331750395977) (lf 61030211084387)) (node (node (lf 12819095707) (lf 3211625) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 66526426865737) (lf 16040943791)) (node (node (lf 15503581351) (lf 15301640197) (lf 15503581351) (lf 15503581351)) (lf 14161584323) (lf 123709890928845) (lf 140754200477880))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 11879702697) (lf 12886425658) (lf 11879702697) (lf 11879702697)) (lf 981897982156300482) (lf 15772442787)) (node (node (lf 954862087519248516) (lf 3227973) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622825) (lf 139654620758136) (lf 16711622825) (lf 16711622825)) (lf 680003) (lf 130307900334251)) (node (node (lf 2885984291) (lf 3473779) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 1794139) (lf 16040960177)) (node (node (lf 828759099802173576) (lf 1572999) (lf 828759099802173576) (lf 828759099802173576)) (lf 97926090784102505085681668) (lf 6510338127) (lf 1711436586065690716))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 1466531) (lf 15436611686) (lf 1466531) (lf 1466531)) (lf 14832738507) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3424597) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124557991190806554) (lf 119311307530437) (lf 68726792478765)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 106115691421881) (lf 999920078253801626) (lf 974899)) (node (node (lf 129204361715875) (lf 12483436602) (lf 129204361715875) (lf 129204361715875)) (lf 43435608825923) (lf 1144037465621381278) (lf 14093884496544902529118))) (node (node (node (lf 1695879) (lf 3457315) (lf 1695879) (lf 1695879)) (node (lf 11363464594523139899412) (lf 125358553464916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731147) (lf 1108012517094375590)) (node (node (lf 6241361941) (lf 3342685) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 778311) (lf 16980484301)) (node (node (lf 6641602578041397330052) (lf 11274616837) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595545776) (lf 68725987057741) (lf 8523817079)) (node (node (lf 15906218155) (lf 15704662122) (lf 15906218155) (lf 15906218155)) (lf 4899528773) (lf 123709890961617) (lf 1153061708850118846)))) (node (node (node (node (lf 1335443) (lf 17249018081) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 6913024035)) (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (node (lf 135252682408102) (lf 128658162139236) (lf 135252682408102) (lf 135252682408102)) (lf 14027448521) (lf 59930565173291)) (node (node (lf 1318945) (lf 3391851) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 6510288969) (lf 17114718415)) (node (node (lf 2751782921) (lf 15704342533) (lf 2751782921) (lf 2751782921)) (lf 15235342531) (lf 139103322218653) (lf 8523849851))) (node (node (node (lf 4899282953) (lf 3514795) (lf 4899282953) (lf 4899282953)) (node (lf 12953460909) (lf 123157785346106) (lf 12953460909) (lf 12953460909)) (lf 5436448843) (lf 6778806341)) (node (node (lf 466977) (lf 3342663) (lf 466977) (lf 466977)) (lf 136902151184553) (lf 14295916691) (lf 131407411765419)) (node (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (lf 12953575583) (lf 104576584825608357357961290) (lf 17248919761)) (node (node (lf 58827026554915) (lf 15033491552) (lf 58827026554915) (lf 58827026554915)) (lf 125907571876035) (lf 69825364451407) (lf 1711436585126035516))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 1482805) (lf 17047224446) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 1062975421309026468)) (node (node (lf 837756402579759250) (lf 3359063) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 121510599237829) (lf 15906726117)) (node (node (lf 55528894308389) (lf 3359103) (lf 55528894308389) (lf 55528894308389)) (lf 106115691389105) (lf 53332555817045) (lf 811091)) (node (node (lf 1053937981860438178) (lf 13422960712) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912794691) (lf 12986944728738600517664) (lf 14093884494345342271550))) (node (node (node (lf 927837191354318982) (lf 3408169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 103916265447589) (lf 138552693194836) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 6913040457)) (node (node (lf 12684861595) (lf 3440993) (lf 12684861595) (lf 12684861595)) (lf 68723570810909) (lf 5973385289) (lf 9298226494919463764140)) (node (node (lf 8412526040113757855876) (lf 12482723845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9445602263833815416992) (lf 105180088500219139439820828) (lf 1040503)) (node (node (lf 12684992677) (lf 16912621692) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 123709890896033) (lf 141304359002361)))) (node (node (node (node (lf 1089541) (lf 9482770506747171569856) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 119858847760436) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 15504023779)) (node (node (lf 46732801187861) (lf 3162431) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 128658296356966) (lf 66524279119913) (lf 66524279119913)) (lf 15101206733) (lf 109412288176133265261609034)) (node (node (lf 123705863954589) (lf 3342701) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401697948) (lf 136904298930389) (lf 131407411994799)) (node (node (lf 92919941079177) (lf 16912449541) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 8265136760400524181660) (lf 8523833451))) (node (node (node (lf 237585) (lf 3227913) (lf 237585) (lf 237585)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 7315693637)) (node (node (lf 155035032059931) (lf 3195211) (lf 155035032059931) (lf 155035032059931)) (lf 34638710399019) (lf 1744981) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 122610379350219) (lf 140753462198448)) (node (node (lf 10994736874783114616866) (lf 16644104312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 123710025195679) (lf 140754468831452))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 33538661834789) (lf 125357748158536) (lf 33538661834789) (lf 33538661834789)) (lf 8707854109071898132676) (lf 61029808365639)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 990910679573217476) (lf 139104127639781)) (node (node (lf 125905424130211) (lf 3473791) (lf 125905424130211) (lf 125905424130211)) (lf 106115557171361) (lf 51133398294605) (lf 2023651)) (node (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 127007083520195) (lf 123710025212113) (lf 141304358953151))) (node (node (node (lf 401425) (lf 3162411) (lf 401425) (lf 401425)) (node (lf 846777897163571364) (lf 126458467762266) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 6912811049)) (node (node (lf 14832378013) (lf 3375461) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 8120967257) (lf 69826438324303)) (node (node (lf 11342766243) (lf 13422362629) (lf 11342766243) (lf 11342766243)) (lf 5570601027) (lf 123709890977997) (lf 2040055)) (node (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 119310502125705) (lf 8302034753247350751392) (lf 17249067257)))) (node (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 26941189365801) (lf 128654940913716) (lf 26941189365801) (lf 26941189365801)) (lf 120410416439491) (lf 15772475619)) (node (node (lf 117110136348821) (lf 3547567) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 136355146301546) (lf 12416622761) (lf 12416622761)) (lf 696403) (lf 109412288167125515646877738)) (node (node (lf 1008894837821505680) (lf 3482023) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1564735) (lf 123159866671304) (lf 140203773452463)) (node (node (lf 6789194545579406164104) (lf 1187975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 9298167940976408625308) (lf 8255266875))) (node (node (node (lf 630813) (lf 3260685) (lf 630813) (lf 630813)) (node (lf 12550840499) (lf 14228652116) (lf 12550840499) (lf 12550840499)) (lf 7315497029) (lf 13134568224772871192612)) (node (node (lf 120407194837147) (lf 3211601) (lf 120407194837147) (lf 120407194837147)) (lf 34638576115739) (lf 12544200349672429731908) (lf 68726792478821)) (node (node (lf 15235113123) (lf 3219847) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 122610245066907) (lf 140753327751344)) (node (node (lf 102815948431523) (lf 11275477032) (lf 102815948431523) (lf 102815948431523)) (lf 7822338331541218279556) (lf 140202699612319) (lf 139104060407996))) (node (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (node (lf 33538661720085) (lf 138551887888456) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 131407143297191)) (node (node (lf 6241361947) (lf 3490139) (lf 6241361947) (lf 6241361947)) (lf 855786745484361882) (lf 990909030104334484) (lf 139104127639725)) (node (node (lf 99517413531813) (lf 139269) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728417) (lf 68725718605853) (lf 1859763)) (node (node (lf 7315365933) (lf 15302008932) (lf 7315365933) (lf 7315365933)) (lf 1035937878814244998) (lf 141302345490649) (lf 140204310388959))) (node (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 846777897163456660) (lf 139652607492186) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 8120770601)) (node (node (lf 8117414157133615939732) (lf 3359079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 991321) (lf 13503516619794991923246)) (node (node (lf 15503532199) (lf 14630469637) (lf 15503532199) (lf 15503532199)) (lf 6644392003) (lf 139103053766869) (lf 2039929)) (node (node (lf 7449468971) (lf 119858042454056) (lf 7449468971) (lf 7449468971)) (lf 972888033719779464) (lf 9445746396616225063072) (lf 17249067201))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7453989db130a1f4c3ec87bb06060c0402987b708921f8c3b082cd0a911f8e3528a850f2e2a2c4d789db0f3a29cc3e98b050fc6085c3ef82908fa72bc43528a850f2e2a2c3c88a890f3a29cc4ed89af0fa61f6c58d84790a8e0b2c3dd47d395e21a94542879715161e44544879d14e6276c4c28b1d159e0c0c0298b210eb21f4c2a18b2388921eda590c6a5150a1e5c545879115122c7e3f887e8963b1a94542879115120c04567caf10d4a2a143c88acf15112c6e19f833d00dd2bc612286a5150a1e44544879d14e6160c4ed89850b0a014c180879715162bc416b81e716331fc43dc4af18d4a2a143cb8af0962718743b14b0f8e1e1fc43f24afd928a24c2573c0951431241648f890495872b0c0004ae5811e1302354c0bd05b11a9635286a915152b760a1864e8d4b2c3c54486a515ba07240e581c313b626bc4c2879915ce29cc2128423083a2b9400a806f00a60334126858516211aa63bd89db15ba1a940e18985161e2a24354830300a6111c3f88afc8d532c3c5448add0d4a1aa43df833b15ba1a943548b0f1512070c4ed8985088e014c0788b130d5e2c5e3f887e6961f1a9456e81c90396070c4ed89af130a1e3c3c98a8b14e61094211841d15ca00540378053161e0334126833f162b03f416c4b138eb61ee43eb82d896230b640858544961f1a9456e81c90396276c4d789850f1e1e4c5458a73084a2c1400a8b09819a151257ecadd0d4a1abc35481c915fa2a243de82c915ce1f9c5454afd93b626bc3c78793151629cc58287e495e70cec16c4ae9905a23f256bcafd119d1a964c289af15ba072c3528ae514e61e4c544875d15ae2b8e36886b295a705245694ad7930a26bc56e81cb0d4a2b9453987990e062a2a352cadd0392070c4ed89af130a1a945718a8b0f1e1e645448a7301960334062806f15ae1b7402986b30b0611fc2a14ae38d4a2b740e481c313b626bc4c28ae915121e4c53980cb019a03145828ae315ae014c2a184550d652ba656e86a505aa2bcc57487bf0d4e2bfe3bd876295d31a9456e89db130a03c416986dd15fd1a965848add15e62ba42a58a730f322a2c3c98a890d4a2c3c3d8833b0fd52c3e5848ae90a9629cc3cc8a8b0d662c363ab8b0b86761fb2584c9af13b62bcc574854b14e61e645458ae3067e2c1a352cb0905b21d6c3df86a50fd92c2616887bb0fae1efc353876295d32b740e481cb03862ba4539879915160cec5798b07848a0b62581c2d90eb61f9a574c9db135e26142a48b0515161e3c5448ae90b0a014a579cadd0392072c4ed89af130a0b3c5798a8b16062a243c98a7315ca152c582c5bf0b7a01ba581caf315162b7416489db130a2be457f4b018ef2187c3b14aff8fe21c0c3f387570d65207640e800095fb20cc4614afb8c922a0257bc09504c52b4e000815115a52bce56e82cf0396070c4ed89af130a1e3c3cc8a8914e60c0c0298ae98b061524572c4b30962005256ec9db130a2b74572875d0ebe0b745748af315161e3c3cc8a8914e60c0c180854915eb160c0294af395d22b74572875f05ba0b7c3ae89db135e261419f833d15c601bc35b8af915121e4c53985bd0a952ba656e8ae50ebe0b7416f89db135e26145738a8b067e0cf4037841708462bca572cadd13b626bc4c28ae515162bec57186bb15d20b7416d824b049a2bd400a4ae9935e276c5728a8b15f62b8c35d86b515ba261457c8af715121e4c539842300de0cf457482de95f72b945458add13b626bc4c2833f05b60b7c3b0824b049a005457b86b915f22a243c98a730b7e152a57cc3030db92bde4ed8985084a106c579ca730f262a24181830100a52b9656e89db135e26143c78799151229cc572842515ce0b74574c24b049a0052573c78f15120c0c5744ae58d721b74181858505ba1d842a44add93b626bc4c28ae501de2b7406580cd15ae2bb45718a8b0f1e2ba454486dd15cd2bb635a86bb03e611240294add95ca03bc4ed898514e62bb43c98adc95cb2b94066824d14e60b5c3cc8af186762a2a572c9db135e261456b8af701960314572801504960b5c57886b50d761b742118a8900de1e3c5794af7930a26bc539879915162bdc00a824b0dbd2bde57b8985135e2b5c12282d715e22bd435d4af794e61e64545833f15a12b964ed89af130a032c0628ad9084a1b7435d8a890f1e2b9257ac9db135e10942108a7300de1e64579c33d15152bc608389db135e261410c806f0e3211e45458ae70f1e1e645448a73018a1b72576ca730f262a2457389db130a03bc1808053088e2bb2577c7030d692bb6539879315121e645458aeb8fe21eda574c9db130a1e3c3cc8a8914e60c0420e805295cf276c4d789850d721adc3128627002a03340638a730f322b965458ae38e361c640374ae1908e2b7e020881f10752b7636e8a8895b7206c40c800095b3189421286b895af1894313801495ab0004569c041103224f441c4acb95962112568c24505ad2b3e3cb8a8b159b1fc43dd4acb927a22f236fc33b05ad1b7636f86dd00a52b2621185bd0a852b1e11f82f305b12b163af875b15712b0e02d881d127e211a560c84700b52afe4158946957b0e241c286b2957705e43334ab982fe199a55bc3bb14a92ad6555878095670eec558c1630c992abe27b84fb14a92ab627b8a8095572aac27884f714c92aae53684ed150d) (q (ReplayFast.packedGroup 6 0x24e44198829105e23fc4a7888310aa09945ab80b10ea225dc089885f1036211444b888b06460804101865909ce1f1a4bbc95f0b52302c3e38c370dfa226602d83231096246444c4873980e2f5c0fc89930efa262c3ab876b15661e020fccbd71326301c4b981f913362f0c10ec331172225ac00e801b003224c449b8939105220b4417888310e621541328269016208d4170810f05160a44151817112ce064410e87ff06d507e64b9876b003a006c00c80170f0224c449c8829105e220c4628855177a02c44bd81f912d609945ab823512de2f1419282a30522259c33a867b0cfe262c4c38977030a185c1dd864d0c9207c40b341f98ed61e0449b882d10e624bc419894f12e600f44af801d003208f45c8829d063e0a343e587c9181605c42d8811310be206c4228c4f00b6262c0fc817f1791316624c8b4e98af18643b14c558afe1efa629c16318a31864230c6cf0c95117e22f8460989f1d9c11e888b063e0a2c14f867512cd2e261548b88989b120c1f64ba5803e006c5d24c4b847e0bcc13b484f855208c41b2482780b6209c4274c4985261e1a623c2e70585311624f8b7098870a946074c41894a168c2984c3f8ebe1ad261ec2a50f1530ee18f8bae987323144a288ec986f1db437d87c6986b0a843c54c33819a0b7a618c6e300a530be18487ba985b1b3c39c4871926a21c2615cabf0f552d863ab877d13160a4c5b04ab3926220a44628ab296c3258400b8b61060e19b44c38163165130a63708c2787761922612c6e70e7d308e4b080170ce619b45b08977130e0c141838349091e014c610c6e30e7d307e37087b8983b0c9416c4c1b8dce2fba60bcc17133630663bd83311721305e3b58c190eae1df44c58c1711862ace5de897b0ce62acc4bb4c1997222ddc1a6817f16c2262a60bc833129e1f2c2d48815130530560588855105e24e45e14bd78eee2f5c4b94abf957e2212609cabf118d30461498c0f8eee1e1a5e2c325178930360bf866295e709145794c0b8b5230263b787ca980f13ac27f84f91326260c602c80f18071ddc3c24c0188fa1cf25ffc71d0fc92d86339866d16c12ff65b188ea97f708540374bf9905623ba5fbc2a10f112fd62d585d108c311843e34bf3928a220a5f8c94511f12fbe374805297db23cc42a4ab38cda19d44c38ab312cd2fae379865897d3161c5f3c3b709ad2f96415893290af24f442b4be38f9611ac3e44be1847e0b625efc05b0172211c582c93f10b10d661ac8331064a266c3cd896e86b325844ae8bdf132e1e4c3ca878f12fe25bc4cd824505be1dec1ac87e90522083c5824bdf92c225745ea896f0f361e7c3d0899b131e25fc3bd87f50fce1fa438d8b0497ab09145ea4bdd8a321e2a5adc77716b52f4e2d4876f17a52f6e4a78833125e2f0a5ecc77717af0a945a14359848a1dec145835905b12f5617c82d897a71e045b287ca97a313a423487c6979f25ac1328bcd910620a45e5c93117852f260c88966978f0a9c5e2c24505152f0e3b58780978309d43274bbf8a2e1e2a5dec01f00362ec25ddc77717730a843c34bb782c6192a5dac5b9161d2ece1de80529763127c2614baf8eee08f4150828a975b20b44394bab8eaa22044a8892087630ec426b4ba98dda014a5d3c2af0f0d2e962b184c496c325dc5b0898697471c243f34ba18b221eda5cfc931173b25144a14b9b9052250c3d54b9990261e125cbcb6311012cf600f801b16792e561958ac6972716943e54b91847a0a741454b8f893217f25c6c7ff06d9222e4af8781125e20cc4a787cb0f9211ac4454b8b82c609da5c4c23106dd2dfe2558b7e970f09845c2c883105224c43c04b83884a152a5c0c8070f0d2dfe2ba854491171bf402d48319062222a5bec231034d2dee370873e96f30c2c0294b77847a0a7c1464b75905e232a5b9c4c311fa247c4644b7189862dbe1328b6d91962dae479888896d325144624b67855a1e2a5b2c92f16c725444a74b6192ba005c0b182770ebe090c120864d075e00525afc5530f552d76124824700292d6e4038b59854a1e1a5abc01d003608dc1324b5585822236419888c96a708f414e828c96a31fd43db4b4f8776100a5a6c6d70f712d2e28c8784969313a43e88b4791a624d44aa4b4585562d0e408878696832124456c92d11592cfe14e8b38967b12842614b3b8e121cf257ecafd11052ce6184836e966f08f43bb82a105192cd6407878496670c243dc4b31846e0b9c1304b2f88a2014a591c44716452cb61ba8431081e0ea4595c8b5127a228a594c64d0c96114c3728052964f19343258453077d2b3623e8acc964b1c7c23e806e9643072c35d4b1d8e021aea58dc7750ec52c0e3b387c895e3181435f8696959f25444864acd843201ba3e9c7730fee1f92352c6050d410b363528a850f222a243cb8a8b15e22b343e982cd15e21a94542879715161e44544879d14e6276c4d7898506060c040298acf0a8a151c3ac841516361fb2567c6a5150a1e4454487d3059a1e5c54582cb0fe21faa3e9c6a5150a1e7453987d3018a276c578879115122614567830100a62c0c37387b696071a94542879115121e5c3f88a8a8fc7071416f47d38d4a2a143c88a890f2e2a2c4c289db0f3a29cc57882cd135e2c1419e87f116061f9c3db830306021d6402984490a910b3657886a5150a1e5c54587911512) (ReplayFast.packedGroup 6 0x34246858d0300c20174023804312ca1eec26880a30022021c04184290b8e152a681cd0313ae34462bc87ba9a07020403e806100ba149c68184d10b9217ea681c52713e6023c68189eb0ece18ac275808100fa01ec030805d008e010c4b289d30146128400886790786273c2e485ad0bf6153426088c31066233c687c4e9078a0ff2686c4d10b2d342e40589ca9a1313244f386bd0d7e27bc135880310121efc26885209a0b10a42a54bcd893e1302264c4c913d60b84047814709d634144e18299179a09a2682c27504e201fc03d867b035226fa264c2e1010201fc68284c90d7a341e401873e99d718a43b144c9811e051c4f386050992340c4ed44c985c2341467589e700c2011c02189650f3e1e744e389d705fe029c05084d10992004404184290a9133ae1708d051006051c040807f00c2017c675894f1066220468387870eea1dcc390873c99d718ac040807b00c2267c023804312ca33ac4e78519014e028c13880110f0e0f0c3ba83e107f9341e170808f052609c413489c299d718ac040807f0cde278c6758d070e793416047814713ce181431584eb010201fc023804513de1bbc3c886bf1a06276c68289d30a32273c5d889411066253c33789e319d61ce4683cce30de233544f94d05893e158c68084c09a0713ac28d8517139e274c24f83a316e72dcc31f4147828e272a680cc130f5933fe3f7878699fb0a844e14cfb854e26fa0a3c14713d633ec15782ab137e053c4e14cfb828e27ac4088c0e99f301fc03e876f13e60cc43fd836c99ef0a8467ac23d04ed051e2758147105224c40a1807f00f619ec4df81a919e70a4c5e14cf1894e2b6a5d8c79119cd051e0a389eb176233be33d89be99db20243db4ce78d7e1ea266fc4a315a90e6612082430029051e5d889bf029e270c4628143028e0a84275839913a6146433e89ce8743200c3c34399893e08f4261808f04f509ae040807f029b1af439f4147976226fc0a3814d118a13ac4b0807104d6273c28c851b13a6276c1d2839d093e0e64260856515a90e664b0807101262b52135c63d072e2ec44df814f1386051c0a689431246050c1d183a10732274c150851713b618ac030805d008e01140218cdf093a129467389d70dde15fc40187bb09be0bfc135809d019e152464c84290b8e0e4c3b9876299bf18ac67589e70c0a011c0228cdf0dde200c6074ceb8ede1dc44f98ce999c6278a673c96100e21d2c252800113ae206440d8839008233a44f7857f19cd33a62b487a699bf279c66f827b04ee13441708ce713de1e443d44ce790061eda66fc235047e1d543cf89c697632ec44f1814300fe01ec66f4ce58de21982570cae100b5338e040807f008e01143848cd319c31bbc39c4cdf82fe068a5d8c8c5176133763508699086a103a66dc2ad0351336604882629763050c275807f00f619b4337863b035227ac4e782ad0a32270c4e9881f812a2ec240ec81f1039335e19d829099ab16a43e34cd3810201fc3f88b3a99a30c7c1484ccf812a09a2666c8390081332e040807f0e7d33261498af6998f16842fd4cc58c76130a661c9bf1926278a660c299178532fe195836a997b127c65dc095098132e614d89be996f0a643c04cb589d2130c659c3c519630e5c1fe4caf863e0b841b54cad879a13a2655c6bf0f4d32a614982e106de272a653c095194b24e45ba84c099470cc41b64ca187fa273a48dc05b0dfe2134474891a993f06b40d985310a5e02d4206840915a932763a38095029e0a541324c9b927a22d218bc385088a0f0a18ac317009a0c5264cc4ab0a892e864058c9716f21b9c5d04c978f761ee42c98c1a992b180c3028a990e022a7a610c4971841324e1518c9182fe069a5bcc30d16f1323e227844b0c91323638681830cc5322e1518288990b3214644c58d0dd61eda642cba91909321e08d858f0bf132163db87b90b1e2de2641c45500a6163c3774c8188a20efa63fc451078531f6386873c98f71c244f14c79808a011c04086ef0e7d31c663686eb0dda31c263bc025004e25e433b867d131a262463ac6170c9931ce63686e90dce31c657a805318df0c343dd4c6d8f6e1ee41858af498d70a5401780b098d331a452c867d140931a6337867113f5319e2d28a7a95eb161457a4c6588f211b439e4c638e1e123c39e4c6186621fa262fc30904f131761ec866098b71c2439a4bef81ee11545f74c5584620d9a627c4f11779308e113873c982f1cfc1068734980f08ac0d448b3923e22ca5ebc6bd0c912f3e4c786bf130d2f265b48930972f07bc0294b6182e20a32559c833119e13a24bbc3310515257e3d3895d96c6250247fc7030fa5222e5cb87c6910720cc4a78c0a90e716a46058855968e13a2417c93511a50d6656b84e8843b2544467403d92c2005c6038bd7132600f4149829b0532259c4b58973047a30644cd81f906b21e6c3c787990f2e25bc4cb897f131e0bfc06280cd04f21b7462a80a283f30a4c5b0896112ba2ddc5c8817b02fe0c7c197806f1316305c611403d97ae264c603803d178607e44cd877b043a25ca0fcc74d0e92007400d879b0f1e1e643cb896f132e25fc4c78bcf0ed6007c00e82ff0f0224c441488c511f22ef44bd857f0f7e1af436b863f130d00f65eb899310e625ac60381f90efa262c3bd899b0ed600f44af801d003600643c0892f1262))) (q (q (ReplayFast.packedGroup 6 0xaac59c44b5801e004c25a481993ae21142f48043008e20642d689f31072343c2ce48499092016a41cc9d7103216b44f988450bd214544e7808100fe31ea40cc8450ed6275c25285e909d601c42a6881913e61e6441c8bc3126224cc4978945126a254446288db12462554467852f0a621f1c3e584e9040611a41bd805b108e24fc42c88b7167e274c2c48d4f13dd2cfe5e684bf01b610c405b8411057e1a443aa4839903227cc422876b0bd220e445ac29913962cfc4e14839852621142f4854d13de354c4e54819908a17a46b6884513ae1294275854d178624c44a288c5103216244e984bf072e13ac3b5892f12a2233c27483c50efe020403d83fd0a4520664eb84a509d61dac4978951119e13a449889451246236c4a1807112c215344f787930f4e1eac2978531086a0b8406e81df08c60dec059804110722bcc49e89c7103222d415d80010822184c3aa4c7b8e7a19cc63d4d6d9946272a422c9d70086011c2cb88450b352dee3bc87e4908b276c67f884513d614644e784a50b462dec4f987991ada27cc3b784eb13c60f3427488d711e6256469c8cb513e535b6401808100fe1cfc37089df1a1234b633e89be96f714644e787ef0ee61f94040807f0e12278c3378b7a9a531b8458c4d0f810201fc6964845908a27cc3f8808100fe34a469c4845899e15343b389db0b4a1dfc2758525094a0f8c687893511de25544224d0f810201ec4698d0e908b1e6460587670b4a1f1c10184a500e2173422f805b108a24f445e8d6d1262251446d852f085e12226b6c76f00fe01f46058cb7063e270c4e583091ad70a741b24d698536340c4df4d678fea3182478c8f311e104f619d813c905300440668d04827b20a467f804700861fc43fe859b0b3e12ac09e870315ff1dec3f6413d95a2017c02281cf027e04f457f4d63876a1922414c2450f6a011402188290ffe0c72414c7fd0086011c3da859f0b3612ac4ed89ef05c233fc2a6877b0fda1d8c5d789eb0e121c0c4f189e70ed21e443d58943105224c46b182931acb14443c04d6393c601fc03d805f133e0a2409d81890cda06a40b189de9ac31af43254d5f8ff601fc03e83311abb0a941b64d5985c21eaa6abc79505ce1eaa67fcd5719fe1ffc4e54cff99fe355c2a68d591395356e33989ce9ab327bc03f807d0ef60cc41b6836b05260a9417089eb0fce13fc3818bc313ce24c43c88b9a99ff33fc030805d0afe16242e14d5799fe018402e85c70aea17226a7c78f010201fc6a74d55810201ec33d84030776277a6a9c78f00fe01f41b6836f063e0b843e58d5192ba1eaa6a7c73f0e7a1af437887a71a9b25743e34d21810201ec33c8d209a97173c3d58d49973a23b26a3c87111dd351604e827c9a8734cc3b14d418d5a0b7a69fc6d11a17020403f8d0b0e7d34f64df89c31a77058c0d44d39810201fc39e87b10e71349e040807f10061cf25a0cb4100b5348e04a8264920724d44814b7b96f6277a59fc07f00fa2cfa67fc06100ba33fc69185c699ff011c0218cff0b3e16d42ce4cff9a46349c67f87730a4133fe6918d270a42347c67f4d37808a259409981669a6b08f44e14d33801e00443144d3191a225144914ad78ee2127c1e683a309d22b5c25f4ce7810201ec030899f008e25941f083c307f920ae3f786710f0e26fc67382ad105602544e14d238baa348c4e54d2f847a185c3b14d2d8e7a34a639f87090dc2349669589e29a4734944e98d2313d6153469484f10ed601fc03d878105260a6414d89c3137e340c0d489e302c634ae33689de9a5313c403f807d126220a44628943179a02544e1829d06da0dbc19282e10612271c4f787950f55349e69289d31a4627ac278854d00c201742e389cb19462f0c4988829118a2f3404a8c191385328e03f807d0526328a692c06100ba011c02185d90b8e167c3fa89ca97f32fe44994d2380c2017402380431a4617642e387ef0b3d348e68f87770f110d661ac8bcc9a43100c4e74bf78eee2fda68fc2a51395347633c89ce9a1b10044e74ce7810201fc38186d10e7532ce1d184be91fb1bc439c48c985c20982419c49f097d20b62d185cc905718ac41587730fee338c3c389e30ce233ea415cd0d0a36276c4f985a90ede14644e9849f028e279c30284eb010201ec673882b11862324419882d119e23f42748cb30c7d20ae275851913a627cc3b7851b13b616a441589e70f2e020403f8bcd0ac627bc4018d1b8e7a32d637887c69057127c040807b129e2554419882b1186234c65a4d13996613a2686c9cf0cde19f44f189bf1a130a9c03f807b192133a6153828c99cf1afc135880313dd132617087be83af051c31584eb010201fc02380451a12132437781d713d6243640d873e91f30ab43c3481b9022272a294c81b108a016a0ebc9ef008e011431586ef13ce33a44f987670f2218144b0808100fe01c433d866d137e278c39c86f11a061e044978931106620a4486894f11f2250c57886990f8e18fc67387a706ea10c40eb852908ca03a4020840f193620e2681c07f00f60a4c6484ce98c5619b467444c99a061fc431584c91a06010c4b287bb09a2029c051800f0022021c1218aff19c618a2681c9e7028e342468586050992340c6898d0d0f7534660c2866a9a2f06143334d15810201ec33e8ca09a1b011c0218d0c9a27279c30281470992) (ReplayFast.packedGroup 6 0x23a44204dfd8b5a37ee25284e89bf3154c53145f18be21cfa6fbcb9d11a137d608d836a9be71e3c3d44c3f987e0b5a453c92d114d37c645f88a5927e22926f7c2f90f7137b6098816c9bd7043c1b24de9827204dc16b4de78ebe186430e81cf05ad37961e286609bc31e4c2a987a6928725144a187a89bb31c4c3f64dd78de61f1a565c4891596016a6e9c1cb05ad37461d78648926705c40d3435f93a625f412282a31bbe1d5c3b2877d0eee1dec5348a6d14e219b43398dd10462299c5288dd51bc2374c50a8cb7126624d44778dd9021e274c4be8a650ba2120c6f182d905ee0d7c6eb4de3820203ac08f4de189fe29b26efc2a3178937762528a629bb7205424c873c9ba7274c4be85a91ba629946ecc11b102a12646ebcc310e7d3756151824505e62e2a6e9c9d312fa16842d485ad14ca298c40a836905ee0bd402984970aee17ea6e8ca6913a625f433686750ce6299c4fe8a5104620d9417b82f51862014c6e7c3b90c91373616f82d701de2bb26e5c2f306c930c63728c309a87022c6a148ab927a22aa6e4c17f0511371e3b78a9c9b8b12ac2bf87bb1932370e2a181f301de2c8c0294dc18b46285a147c61707b2199a143c28f0eb60a1a606c77d181936fe4a388ef0ad21eac07085ce9a2f188c3be8d169b7b0f74237847d0e7136ee19c8acc970f1d043a68b869b73164c2c880529b6f16342c780529b6b013c02883129b67042c1a24db189da20ca6d7c27b04ee03e40514b27964e36b6013864c9b57113c24d492392461d526d4c1570c952fee0158bfa9b4f1c4419e87e69967089c388873c8a0328ac5148a2f145a14042508cb29b4b0d0c3f44da383d60c4a6d0c9b700dd367e2a28547072210a26cec6030c0a2a5a6a7c0ef0a9134e61c284289a63008c07c8c1a9a271d5469884e89a07008c01384de91a7278c46989f30ef2277c13589eb0cf626fc3848ce30c3e3032469c9e3118e27bc13589eb13be1dac2ce854d0f1e234c4ed857513a613c433d89bf1ade1e9c4a389351266340c3c048d3918e09ac4f589e313be1dac2a685cb0b5227bc4f587c300fe01ec33d89bf1a9e324c40b48c784d627ac4ef876b0b3a33fc040807b0a9a15e42bf89db1556274c24f8d9d13c619e44e78cd31a7227cc37887010b52279c3cb87c712aa24d446388d31a2612fa6cec26b1a5734ac4f54d93846e09826bdc4c11a7f02a42e74cfd8b9e33ee0548bcc921b1fbc6c9426b8b3a24342bf89d304d6278c46589df19fa1dcc4158cfa99fb2434401826b1af533ee486877319f924362ce8d3f0aea276c13589e30a9a243428c89cf13de33ec4f9881b0b521dc46a74cfb8ee61fdc67d490d921a27cc6cbc7730fee1e12486c54d0b3a09ac69f857513b6365c4f189ef010201fc486878f0ee21af436789e70de6257c6cd4d979b2e277a655c7911955366e3c78cd49b331e3c3d34d9793c619bc6bf89ce9b2b1dcc4f94d3f84d633fc040807d0086011c2cf880f0bfa146c69f89ce9b271dcc3f24d3f93c619bc4ef808100fe017c030873f0e7a1b3c390877319f71e1c33b8cfa85ab0914148426b84d634fc16a4d8b830a0a421ccc965133e0e6216acd8b04d6187c2ce877519fe010c023859f09561d8c5ae861f084a152c46782d5163930b6040807f0e0230b26c8c519167d362e67f808100fa362c4e7851b0bfa204c4e54d8b99fe09ac2ce805f008a267c03083e30e02362a6c7cc13097d363649a88c69b17187c3ba866107ba004c25884250d76152c0e682d50ec509ae135877510361e126c4c2450ec533f6401878484d7206c68f826a91f724d447d426b8eea1e1c4f389ef0f2213ac2ce808100fe1534135873d0e1227cc6c489db0aea274c24f87a7128e24d446384c1012a33f26c4c76f13de15342d48d4e9a3f1dd44018d1f0f0d214e49a88529b0f20446bb48b1926a22c26c2c9db0aea274a6c1c09d04f135d63cb87c89a1b1ac416f48cf80ba010c4674b5d92ca267c5ae48cf8492033a462c23d0ec517a637886b48b3b33fc040807d0086011c2f488c50b2e233c2ce4cd38fe231ee3848b7a918b35d44f58c7b0b12276c27b89d70b461dac2528d83118a277c2f4808100f634e466986f113e61e643e38955126a234c27483c50cf234326c1cd7513d623146924d818cda278a6bfc08100f6267c030840108060eb41f04d7d96ca1f1a6bacd750bd2300a6aec07f00fa0c7c6ae4d7b810201fc39f805f00c21b443908d389af31bc46934d778eea1e126bac80318f535ce27c84e89ae31dd43c54c7b99fe02042f4807d0086011c63d4d6f810201fc35e86bf0e721c044f34d5382f2198a5a7c673169d342e30b8d078efa1982462ccff010217a403e8043008e231463dc59b0bfa2dae40a89ca969f273c59fc08100f62d3a558c3850c91253e5e484be919f20242fe48cb8dc2020403f8d06918b1b8468548458c2e2ac240cc8cb16d6098a2f4c8450bd213ac4eb8cff0086011c2a684a5103227ac28b851b13a616744e788c513be0e8c25f88c312a2253c46789f30f3216b46938b398ede32d2467c7730fca1c2441589e2918b20644f588450a2e146c4e789d313ae12942f484eb0a9a23144f987990b5a233c5dd89c2919f1dbc04a8bcd11862544467894f09d20f141e6877713c6185c65a8660918b20644f588599abe272a41cc07f00fa)) (q (ReplayFast.packedGroup 6 0x153c742862f12a93a162a78969137e1d9c3e386f11d0a23bc317cd8d10ca18bc25f4e858b9a173c241810f0e6a0da41868c1a9d070a5c33d8a1a9d031d9c73fc781126224bc49c8b6917e6235c10e8b6311e21f2c3e383211d0208dc5ab8e7f1402280c4fe89bd13fe1294274854f0a5e236423484bf06ea18245614e81942a286450b854f094235ea73fc7670f0224bc5b187cb06421f1c49c88f1043a24c446b82370cf6299c4ee8a8114ea1294274854f11b214bc23485cd06fe1a442178ac1116e104273ec5cf17ea15845704e799cf239ee4fc8297142139e63b38781126224bc5f988d716c61f2c51f89f91422290c5228a41093e08dc0a782610a9e39de15c85309ceb1e6c3cc8a2c9ce739cc2d485ad14e539ce54585a314fd39c60de86b69cdf2a1c2a98a7a9cdb11c423d84009cd7072c6e64e698f022ab433d84f71401399e1fc87389ccb027c18382789cc72a2c2a98a7e9cc32a5433d8a0c9cbf041408f4e5d9862014c72dc3bd0c9d39660c1866a9caf2a445d88a9e9cab072c70786b49ca7383c3594e51876a001c7278cff0b0230c43244e4f89b6137c1d685249c9b1aec4d081cc9c971e543c88a349c9311ec1f04e478f261e4453c4e4595461afc54a4e438212033a720c06100ba171a6d6c0251b5938fe012802304f5171631382410ec517062e2806b0b8138d603380630b8d37b63ca878f1475321625686250ec5143e5578a870a1e29724d9c4ff13652fae310866093772a042a98a7492cb26e44b289bb0f4d2f5656b859b09ad2b5e26e80fb09ad2aee12184af0ec526a667f857d135126ee3d482e71432154c50b49b98f261e5451649b783c21ad24dac4f7124d269e0078243134d26ce27c8a869363286427b8a20935f00ac14349ad805a00ac335499f8262267a4d5c14f166126a629b85811342014a4d3c09d134b09ec13c81ef02d125964b28a2d0f261e9a4d1c4250729268635981e70d75267e0f1816692cb28bc2a98a2c90571dcc4154951901a32124a2c4ef15ad24fe3b68bea802b25f400a492b92ea24aa494c9991251249e4c28926924b26544924923933a248a490c9911241247e4bc891e923325b448c4909931a242247ac98911e923ce4b488f291d325c447448e39302238a49ec77d1c6924d61928bd4925b1dd455d489d92ca2272014c021005101be0128dec806700840194035804200d2018c07300610036006806e8017002c0374009801201ba00ac9ab002924ae4d38014925326e400a4927935e0052492c9b70029248e4dd8014924326d400a491f9352005248cc9a3002924264d9801491eb26c400a48f393420052474c9a50029238e4d68014913b267c00a406580ca0052031c063002900b60168014805700ac00a402980520052033c0670029010644e804080032274000405b91d2016a41fc919107d209648c8824904724644114821925a208246fc92d121121a64968868906f24b441b48db927e238a45bc93f116d21e649f8878912f24f444b4877927a21da432c93510c90e0649a838091b325144914843928a210a46bc94511b5223e4a2888e909b2544426489f92a22362449c89f1125228647988de90fb23cc46b4205923e0812096c91f02591d56495875490cf24a43aa4865924a1d52426c9210ea9212e49387548c2b23d430a438191420e02102c87d040904b6433812c90872194096405b909a016a41fc84b00b501064218040907b20f40204825907e0102000c8250001208e4118000904320840004b218c4e2c8264fc79f193d38f63108d629c7718843244bf58ece2fd271ccab5150d2fbe03e8bee9b7b00b46de4d438112350a414c4b3105131ce4058c729c2b186470a4d9b8ede366a71bc5191afd31e603f8c7897d7182c5f54ba38ef22e8a6ddc02d1b7538d61238d8a9c5f1df47174dc98efa3722697c77d1a5d343e3f88d0e991b188c6464c87901a321a719c775174d2c960168b24844301dc1104b1d8c3e2c72089c0750225054e00e81528753007c1d44b2d803e2cb21d3c01f074d0eae00f83aa9577188c55d448980f21222018c019006138c63c78b0295e31e445784ded83c637b241cc807107136ae0408daa9903009c6404d678ef6359a63fc02718fd0f8601683e087bb00b41ee43df805a0f7a24dc0810935028601180a0814b008c05240a38046028a119c07f0465047603e811c824301f40904033805200ca091c07d024500d60148034823f01f408f4acd805a2b321dfc027077d029e01180a682df00940b74189805606221e1c02707850f0601383c082db00940b64169804a05a20b5c02502d5059e01281669bc701f46f14d39888a34e218bc027062d38be1228dc89c5b03f42cf8e2b80a20c721afc32506bd38a629185f49c4f1b443dc4e2588461aca711c47f08e21cf2710c73708e61cfa70fc4230c3e1c543594913923e244a4a1c9430f01387607b85969c372d8c3e34e1982c206a2442c9351109243e4a2890e9c071de43f348478ee61f9a41dc78f1c0e1bdc02d8847127e20ec70186c70d8a010270bc3b90ca1385636c86b3088a19224a1c9431261384e08482d89c23125c2fd4bef8f722fbc3dd4e0f8da61b540294e0d83860b5a705c0e70f5538260f381ce9c0f15a4702c2ef0f55380e3d487a705de0bb42b380409c03024417782629bff039c13148418082) (ReplayFast.packedGroup 6 0x3a6674c85309d4726744f98aa30c5e293a750c54d029e3a6e3dd82e11d253a6615c8e93852a364a5a5c4a511a213a470e88ed1d1a254c30386030eee19f45a08b4b14c12d0619087c708d22d041e94e8d80f201d42e8485b9886290a317cea50b2616441f3c6dd16f21ee206cc62f063e03641f38a391ace289a1f3c85b07cd238e54085a314e9216e42d85a3135d0f9e1f387a1135d14064eb800d0012002c47143e787ce2aac2808a671522261c5018a81143629d45bdc297046e127c2a78781126224bc49c8b6911b2087459ec8f109d222be6b985cc8a032aac28089fd14c6285453684a5046e0a5c3c0893111b2180c59e8b7b14d1140624f8501115e3a164fa867b144122be24f88af12fe27544ff8a7b029e0a5c3c08e93126122be11b849f1d322824457884d125e32da457ce990c0622bc5bd8a99116f19ec502450194022a1c50c8297046e1e0449888d90c0614045bd8a8287cf0f9c22dc4f309f229921f3c8b714ce2a4c4c38a81143629d4486854f046e127c74d8b6911ae236425f852f06fe10c41f384e9043a23ac2e6845b1d0900061d4800111510f9e2a784bf08620dfc4c384631d1a0dfc4c38a8d0e262a3c30983e71d2d3a6e24f82370a9e234447684e91d36153c2e6845d130e0df46b988c3113e14bc2178e859d0a3a36307860b1d193a166698a8c9d07184c74b4d7386fa117425f83e5086e3a8245bc8b7066228fa59ec6030c0a29a43898a6a916f22dc4d7c331148122de42d88b71446359c50848b78a9e127c11b8e991416243474d88af8c0618145028713140d216e1988a428a03180c30288b681b339cc06c8e1d115e2aac74287cb12aa254c6c6882f17ca14044d78e83094a13a459e89fd10b629b259ec8d7167a153c29784bf06f60e8c6b94e839522216c5014d739d5a3aac4fa8c49846e23624d7c9ff14f6216e7418e688a0328045438e831c7103667398a2f145628ec4b78a31141e28b42a784ed1cea1f2c06c84a112aa2da446b882f0a0236c45e685310a5e0f8c1ce809710b522be7398e1d115e274c538897d14ce27f44bd8a6514c6285453787cb094a08dc4aa8953147e20bc43288d70c06181c304860514d63a942a6852f1d4e35ca457ce731c3a127c4578a7f14e629d44bf89d513fe285c3e584ed029e254c14a8e92915f127c45789871502286c54a854f09da08dc3e5895512a625646c6882f10ca235c47884bf09d20df429785cd08620f9475148af89e6127c4578a2513ea28644b587cb0a9e25544a98d8d105e235c25f84e90a5e0e8c1ce8eac915f22bc3e58a8b1d322832457c237093e25544a98d8d105e219446b8b3d09d226bc2a7852f08c622ba4d7ca891402053c624462f8c5e26bc758c7730fd139e644f8acf193e1a624d7ce73135e28bc5158a3b12de27145188a0f145a153c73a84a10ede13b406c8b6911ae140425f8bcd0a6214bc1f1839d012e216c43e89590f961f1c2338203193b39e405b485b89d23aac46c80b70472208442d40d9945628bc276876f145a128473a854f138a2344476895309d217342e787cb0f8e11741018827107e230442e80d90a6223746c68501097e0f8c1d2848881b3036405b49af935e3abc7588eb3193a1dbc5124eb38ede29c264ecc9d0ede13b45454eb18ede29fa757c76f152932763b78a8b141a153c65e88cd106232724d7ce1d135e3aa2756ceab11b208ec3388e969d57180c3048e969d53310c5084e1d8f361e8453f49af846e39cc70e8a7114ce27f45328a6f147e13e453184a513a225ec4be89d3135e235c46c86030c0e18243028a6b1d4a1534297881d1d4e13a443e89590f961f1c190846715813a9e33e8e969d4b1edc3dd830d0db926be53184a512fa274c4d74e1d9c3a3a7a751c4631d430ea445188ab15b6183c1e94e9f9886291270ece951c3a310c4fc4e9d848e062270ec4f3029e12847398e99151226144ed8a43189226be46884e9078a1ddc152828b0ebe1d841238249135e3a745bc87bb1c3a0da274ecb23072a114c22887b6989327644c1823716d22fcc46c86030c0e18245418775189208dc1328d93012e0b8417188210f7620f42a68e8e9d3312842a78e9911a223b427485cd007a0a5403c845d029e128474e86070c1222bc46188cd113e20c4298852f1b2602d42178e76915f18243038603097e0e8c4574e9d894208dc74dc86716ea32f274cc54f16d232f274bc463115f0f4c00088ae9d2b310c5204e93846e2da45f988d904ca364c3038609012e0b8c56d8ccd1d231584747c3a5097d3a36208882111713a2e53a8e898cf627fa317c62f1d0f1dec3f44e7f94ca168c53148b795061c4c542462f955639cc7428e750c5e29b45438a09152229ec5528a210a9e22dc4aa8d8d197922de51b8a4b046e153c0a789e913d6265445b8293012a09945b68bcc8c5f3a0474287671cea39cc555862f052639fa742ce61154d39de1718ad48c5f2aac73a862f14da26544f58a87141227a45488a7b146e2a94510854f0942292c45b89551b1a32ea45bc76f0942153c0a782950f9622dc47788ed110a235c73b8d92916f1f2c19082370b9a173c22f810f15820da445b82e116f2364c2168881113e213429786070c0a1042317ce750c5e3a064fb867b146139e65828ac08c5f1d9c73c8e811d0628045058a0313fa27d44ff8237094a)))) (q (q (ReplayFast.packedGroup 6 0x186436b87b70f7219242288ebb81fa165a102c4a51ce6387475d88d116d2081275dceb9094a13a41e28e9b0de21f1c4aa8d8d040b310c1028a3e9d73310c5234205812a153c260412d802e04b41028e9f98862932102ce991d52216c27c8e731c3a081474a4b41854a1e32102c237094a08144fc8969137e18bc5038e9316822812749c60b0de62364734c9530f8d081674986011d3e182c10287750f0a14643708e690c920ed426787c103de059c75bc12f1a2e198c756c47d07b90816749860b131a278c1024e9f8dc2192474f8d77099e1eda74fc6e10c920eec1da8eb707be19dc74f8a3d14920eec36b86489d3f3a7c28c8d91077600cc1ff4e9f94b625e44e7862e9d27129411b8d1311b2213443388ed12a6220445087cb0f8e00f474981431d3e3ab275bc98d13c6291c3178a969d5b1b8473486510c960f341dd861914b53a7e3798e689d37185c3ba86609cd31b8446586510c96009c30b82059742291a096c0171ce638740968a7d1512288c5528a0b1552129411b829709ee1e04498892f17e6235c46c8b6301b104b60968a1112da270c5d0412d825a0812557c3bb14c12326370864a840b27cc4ce8ba1149d04b67398e1d025a23245008a0909ee08144aa89d797ca32da102c969137e18043e386f113f218bc503860b140a1df43708204919339cc096860113ae25545f288c9150e0a5c3c08c29155d342e3708648919325545f288c916970a5c6b248c98e9e180452588c90c1626cc54c8a4b12aa20bc274877d078a2a6468b83c515321984370870b0c9619240b383bb077a08bc24d873e93af387473488d717e61d3c30087c70de22d2c14b8d0b14e626044eb8a4109ee18bc5e18a79125e182c10e8a771d0b13a46f2c77d1bc9342e14b8b570f960c843e380d913b226144ed8a430c5e2a1430886130dee2b0a06cc29716ae1f2c19087c70e9e13dc5e1892f1272087447884e91d1a0df423480d8825b08dc70e812d140228244ff84f7094a344c46c83c512a61f1c32a86f11a162812096c2371c3a39a446c84a5094e29cc4bf89d51302275c53d84f7052e1e0449b892f16c61f2c3e383210de229043178a790de61bdc53b88490c2e1df44108663028a06cc0b8812c9cd324c44a98b4b052e1e0427b8aaf0cea0eec54186e116b3185c3244b4b8f8e1bc452588c90de62a6437086170efa081632487350cc20eec1de846f0935005e7398e1d002e286c54a8a75040a3a7c5484b418eea2d62102c4a5046e2a044ee8a03130e13dc74d8931125e24e45f988d711b208745b188f109d21f2c3e3846906fa0c8406cc8491d26051441040178b820acc06c8e731c3a081400b8a7d1512288c552899714162aa425284f71d36053c5a040179d0a39cc70e8b4b002e39a44ff8eab8cf629ea751c32115c139a611b84a5109a24bc7348aa71d362832734c237094a23644a9884d125e1f2c3e3831f0de23a8c50484f70cda39a46898a0505260f143be86611d4f1d7c1454ea3846e1294426892f029e3a6c4c989b3046e129446c89530f96219c450884d110223ac7498d129d370a5c7344017969639cc70e86051d46005c4c089d714f218bc52040178c0a005c4df89691d35005e3a7814f002e292c4b9829709ee39a45a0c931125e24e45f988d7043a2d8c47884e91d261f2a00bc60511920a5c27b8e6916ca005a464c99513d618bc54f40178f960c7c0a786050e9e08dc7558b4117e6235c00b862f00fa01fc4f5836b052e232200bc7cb002e265414b8e69125e3a9c49c4b418f96181c301874f11a223b42748e8d0cfa2d02755c7cb153e263c14b8e69126224bc49c8bf311ae3a9e10e88f11d2613a25a5c2371c3a26144ed8a0114e62a1c2528297148639a43178931150a181446c42059ce63a541028b4b1cef13e45444b4b969613e450c4b4b89d6129470e84f9046e2a2c4c289db148618bc542860511b2254c3e386f31aee2a0a102c4a51c3a216c5a5831f040a288c4f6899714162aa411b814f1816255444288650c0e182475385550aa239da102c31f094a3aac51289f518163adc4aa895312ae2564417886511ae23c4274823504763ab429785cd0a6210bc05a82049d5b15542a88205840a284210fc54d1d4108163bb89c1138625ac4b6862f054a287c3c4828d0a3205c450983c907962084424883d043e1be40d882049d570c7c25282371d563ab43028ea3029e1824303831f181625544ac8ea7110a23c42aa85511d1a00f473b4b4b96963aa275bc9c312da181450f862f14212d2e5a58a0b137e25a45d089f89d5b25a44df86051d37281c31789f8969708dc2528e1d16963a6c7568aa91816255475388649d5b08dc2528ead109a219c46c886511d622844a988911d1a173c3e5810f149e00f47518c9f05820b8475ac2a506d13ab63028ea70f963a8a753c6090c0e180c252895512a620bc46b84e90a5e00f47534e9b846e129474d8eab91b2254c3e58e989d3715442aa854d029e181c3048e9b13da265c5548c0b12aa221473bc2951cee364a74dc6051d362a8c750c6d10f6d3a6e0a78c0b12aa221474d4b4b829e08dc2528e1d1696213443388d91a2623ac44088a112a600f47498e999886293a749ce8d06421f1c23485291d3215542a88ccd05c63a4a5a5c60316962a6c3ba8b5914992d2e0a784a51c3a2d2c5f988d71d42) (q (ReplayFast.packedGroup 6 0x27cc4ce8c711dfa31b454a86dd029e2a8c776c2650c0a2eaa765c819179935e612382491245258e6bc89631d960a645044ecb852a258e6bc82371d963bb44b18efb0a061e044988bf31a453bee4f5899518e5258e11b8527003a053c0a2814b1e06140c3c08931125e24e45b48bf316c623c468189631dfe097c3e28321012a208c22f8c370dee17342b08ecf1082185646c84c306f21852411c5030f0224c45b48efa84bf140c3c0892f16c61f2c2d587c912622fcc681888f16d2051400e82371046223c5b4814b028a053c00e82370ac23b4c76788411582236437c86fd03fe18541bc82c104be130a4b1c96300e231c44ee48239046128c25f837911b1208e411882110ba212405c8f009e0726544f58c7115213c060ff82c69dff140c3c0893117e6340c4978b6316d21f1c3e485ab06423bee294884915823334769839b10413b2e6bc89f90b523b2a1cdc4a3073612fa77cc3970c9d3b2e11b8a4b1396140c3c0893117e6081404a8ecb1df2098a77bc45f0b993b2e4b989c9012a09940a28eca9deb140c3c04d799dea0a546218efb0b520acc7808ef51af21bc477f8ef70b0a3c0c782c6e114893c0e3dd82e11b26220410e8ef50eee08dc3388a4709da127c274884d078a18043304ef985c23be43dd4eff8de20acc3dc87b705c215342c28d93062622240f588f10a0a1734241873a9af3050c0a78eff1af21ee43db830b04d62bd4013865113113bfe0a58145029e00742d48efe9e03010c022826b06261eea77fc237139229143708ecb8f721edc170854d0a0a0254131888916ea23c465d84c50b9e17347658111086e33326bcceff1af231ca77fc6e113113bee2d48efa9dfb16146374efb8f8e255444282371df60b8457b4efb9dea1f1c4aa8885046e1eec2a68d2312aa221411b812d029e216a77cc5851def25d460d41c18c4e070435a4ef593f23bb64b489bf18e5353e24f88649a0708dc172809704c515ce00b82b30ae61e6c3cf89f3141a2aa45388aa30afe353c3db8aa70dae19ec54a4573802e15cc6818eed15513bce082836a9de30034004802a9ddb16a47764eef84c6036c1614eed94de282c55282971aca24bc5b187c70de23b8454986750cfe2a6c52f86170efa0eec3318b7b8c9a19240978b7a90f32c1443c8eeb836e3ba605c82c488c3185c2304ee58de226643798ee51536026c30b877d0cc619340c283b500553b9e30c86db0c9d3b964f789990de62a6c6188ee38c2e192a770c67b1549340e7708ee30afe1edc1598ee51dce19ec37084ab0afe340c4ef8c729dcf12ac2bf8d0313d631ca772c57f0f761edc0f984ab1a06272c1898dc301de03e42a484df08ee1b4469c4e43861a2de459184530a92390c26f4ee38afe12ac68189bf18e627e26e2c88517ca098c3c0808f09d6136a2b9c0171b8a3a7a21cc99713da173c2e884390082239c2b94dc5856637144f98d4f14e137166e28ee097bf07fc5ef4dc38f761edc6e185449dc325f44e98c73147d0f9e75285830b0a0f9a76ac6dd0f71371611b82b31daa353e2bf87bb0f6e07cc2558d031b8a353c36b86eb00a603bc07c854909be3b7e23b8d389dab15fc3dd87b703e60b8415980431c820c4c64c8d5d0166302c76a82c29a9f15fc3dd87b703e612ac6818dc51a9e03e40298b230a92390e0418e429a9f07cc255857f1a06136c26f851908a60f0402983851a9d329665287809dbb16bc7628ed98c26207476c8ac09db712843c08931125e2da446b8b63097e14bc3e587c70862119c7514ed986421be45814ed78e02198276ac89312b53b4e2b2856115bd3b4614b8205846e0812767c1450296337a766cb6d09892dbe04a8b6f19753b2e2518ada9977141465d4ec993c22b82763c67f14ad3b163088ec3895223622a8c5511d83121c2e64ebd953228146bdc2970f01329e326864916f707c40b34b3d991e126a102c2e302960982096c01b003a099200bc017025a08145378a7d1512288c505849f0a9e13b45268c43154a0a5c653878090b713b424f895512b236344178b3d10c908163158e731c3a0814555885b154e2a2c4cd8a0d14e229fc5bd8a2490b708145558e731c3a3af442d89f51442287c6bd895517ca3a0e14d8bc29af71f1c37886f31422287437087370c2e1df4741485b9c3a39cc1028aab1d7a08dc76084a510b628045438a85052e3a4c71c8d7b15053b0611b8a6313fe29ec53c849f052e3a4c3c08a771af724bc30b821d16c613a43e388af878a1bc4683485b846e18ac70e84a5115e216c7498a070cea2a7a457c4a512aa25646c6882f17ca219447884e91af62f0c14b89fd12ce22ba42dc4a5046e38743e386f110b6185c760854f0dc21cd43248483072e173461c84be95672acc4974ec18c2e28fc3be86e10e6e3a0e331864b045e06140b3485b9532216c50282970a9e1b8439a8781090624e447885cc9af700f453688af8a9e22ba102ce731c3a08145458a7114fe2894276854f093e08dc75e8aa31d06182c46c884d11da230c6bd4e83846e29c424f8a8b0a9e13b44cd8a9d0eea1e1428f809507c62f34461821d113e2134274852f0c223a0a75fc89111ba327c16042059d523af47398e1d046e08142758d7710b6127c2768a851d262a0a42dca6314d229ac2528e92840b3a5442d82371d7a39cc70e84a5040a3a4c6218a489d7b) (ReplayFast.packedGroup 6 0x2b0448a8f2d0f9225544a98885111e3cde6b082c29e5b08dc17386f903fe0b043668891110a26aa5aac23716a93b064e8897b0a4e29b414b8d651d7308dc1738931173a2fcc4478d571c0e242e16185671ac102b615980171bda02b44fc890b188628224adc5671d81242e293829910ff259c4de8321046e0b9c2888781126224bc5ce8bf3111e2d8c6ab8e070f52364c2b381dd0b52209466688410f8e217443b8915107602e436682c5029206da056c6330566005c6f6829501591a06117873e890f1bcc54c44078f8e30dc3788a990efa187c39b86630d6a08241178185039902b675e84f9015a310c4e440ad8a4e02b402dc2e7046e22147008d93028a26ac102812d0efe0c8443f89491282252c489888d16c623c420387c700b6358466682c510ee3cb4294405b8f8e0c8411b82e70ace0e6c2e6805b1582121c485868110f1101e190823705ce16ac3e288491582208456f8879080e1b14308869690ff0b9c11b88851c0226ac1028d93025a0c846ab87a90ace358466688411e3a14a448a85ab10fe0b14449895b0f8e20ec366487f910a04b47008567199a21dc0a2887f094e219243fc68f036d02b6293889111de251c4aa8f29110e22045d6803d0b521f1c10e82e70f52355c2b38e070642149c41d8f3508be30dc23480ad0ba1088620e849a815b1f1c3788321063e0b9c3bb82210296076c056819102e20a4475c875f0cc5088611b8ccd108220f442b887f122a0884366814f09d202b425380b90322208409582c49e6b0c8441f8ac110ba355c2b382e70f52381c11b8f3395be3cbe0ec8ee89e53251c11b812d1e413af675e894717ca3ca46b289e89e530b9c11b8ebd128e2214131808f1356252c478894116c622345f288b11e5213dc7974f3187761942797c4eb14da2a4425584dd0776143a796c6f7036d3ca611b8e010f020b9c6c98145135608dc102812d0a4e3cb42a685671e513cb6190823705ce0e6c02d8ac112162b7c43c85a90b9a1f1c24386818de61a0275ec23705ce355c703854d0ace3c9c75e888511622f94131808f1e5213ac2888f2b94da12ac26d4f299e4e08dc096820505ce098c0478adf13560c843c08a6d152212ac56084df072e0eec52e8485005e3c741e383ec9e4f08dc17389e913a219ec25589dd1e4e13ac2868f1f13993c9e3c0893117e6098c04784df07763c9633f89cc9d7b00f44aa82e70f521af46ab85671c0e0c842938f21106224ec4d987810b52366c378883b153e3af43658a910c321ad44cf864a9d7b25543e386f111221af41908527046e2b7c4128ac110ba30dc75e861f0d6a3c8e0d58ee89e4325544488d570ace381c190823705ce364c1028d61028a2b7c42082c5158221ec2d581b710761f1a78fc3bb09ad3c766c982051e2b051456a4f0f876a135a6b0c205170b209442e80b895f72e147684633802e18cc5458f0f141918ce00b82b31bda18cc78a8a010a4e3c7414a89d9130608dc1738d6115f61f226b0c23705ce1be437e81ff150a2a0c160861f1122224c442894d1b2626ac3d481431ac22a0278eca0113b2260c2938295046e0b9c78d8be315f725544a98885173a223c68182051aae0b0c2b58afb10ae333278dc23705ce20fc294885d1e36355c3d4856b0ada33345aac20503b22d544404f1b846e251c4a08885111a2bec1614f19940208dc1738a87052e19ec5408f17126224bc5ce888f16c61ea416087c90d7a1a2c0d586f11df61ad45424f17896e38e278ac5631aae220e441894093af16ac2b18d57128e2f944eb8a0905323bd24ebc4b70a4e2aac4eb4afb9a0602e24ebc5631aae251c4428d8d046e0b9c5d2821f052e27a45608b050172025c13384c1028a128a10fc5631aae251c6c68ba5129623c44a08b6317ca22141738ef51b26340c10289e9028a087a319c2b3002e37b44eb8f1114020a5452182a50eee18cc27587888c6708dc173809504c62204444883116ea25343d486bd093e21342618601072e18cc57d4bd18b622f42789c5b110aa30da788c5631aae251c6c684ed1979275e7888a011412158c2818d5713ae251a788c321096e149c787898313b22a1c14b8e391dd70a5c11b82e7126224bc5ce8bf3111e355c3d48ed11b26340c1318441028a12ec666883d1042213442b88770c223baa787c2951e0f158c77bcd57128e221411b82e715ed087e10f839b8b563bda10fc52907362b0200bc017043e3c1a721c57f0f6e1eec2558e431b853c1e7838a229e1b33341ce8ada9e171dd43354f098c0a287a783c9c312da31cc5084f038f761ee43768af49da7140c2948ac11da63c0c2518ca49e07024c1cdcccd07362072780c46909d13bfe0548bf484bf1824303881c843f005c10f8a8904be290a77dc6170c322a0c73ec6f3150915ce21e84c284bf276c4c28c72843f005c2b9821f14162aa412f8a4c8947128c40e425f84be310c55248238c32192a12fc095052a14143cd899713da08dc29382b3196e24c4497893917e619ec5b188f11a060814131826515260b840a2825f149a3bfc18f83210de21f144118e7d186e1bdc0878a9b15420dac30b877d045e08a436786b50cc6258e09b81cc843f15cc11b801712c61d2c3cd879f141a2a8c14a80951df622245ba821f19753bee131826505c2053c5a68a9492c7258c5068295141a08dc24f8095149e))) (q (q (ReplayFast.packedGroup 6 0x13a206cc511196e24c446b8bf30f3608dc25280d911b13d5e076808301413d3e33a867b10163d3c5228e95148d3d564058a3c9bff08dc6ff4f4f90161b84769c67b1489185630a8ecf9512005c429c80b1485185600b88530b523d5430a8f4e95f71b5c3df46158aca158476980950a0a0a543cd87cb06421f1c11b8cb700b624c449c8b6917e623c45ab82651d1a053c0a28afb108230dc37b8ecf0c2937fe1728dfe90a7005c2d488531eab282c7a8c80b13f1214e4298f4f94de202c51f48538f361f2c19088531da72a94754c80b149533660a2826490a70a54282809510a61e6c65b8afb127223c41cd4bf5846e0b9466c485380f201d403985d30162214c4774afb812a141414a8237196e016c4988b6917e62d5c13281451da502b614b878115fa340a02dc29715f5005e15980171bda016c5128bf51d5202b450a89f5144228647a78f51128d3d3e51082b31e9e25927a9c32115812fd602d8ea900b628644fa8a2117ea25547a8cbe5053635925fac05b1442005c1598ded144a02b450a89c112d628644fa829b0a221e04498893917ca2e7447885a90f9636fc1908a111e9615342b38bf515822b7c17487a91e9f1af474c4bf5944a37b43e386f10f960c7c50c87a308b22fd461b86f7021e287450f861f1e9e0b843d486bd0d6a079418d80ef1932171c034893d03993d3e30f89c312da0dac114822f0f1224f40e686b5163a383c21280bf00c63d3604d80fe9e971f2c19087ab0f4e17341cd82e908762b8274cc67b0cea19fc50d8a1d1d2a284a056ce99015a0a6c4fa4f498886126a056c9f5015a3a667548a208f13270c004800d00162462056ca190ac63bd42818931125e24e45b48b9d16c623c43d587a707360b8417482eb1422302c35e85030ac627044b582b3063e0c845608adf0d921b1421d843f1436287c2e984bf0c32043c251836b024a08bc11481cd0d6a1c0433a8a1c80b7005c056805b0f1137e63c0850d0cea29845ef8a9c8f13283414a8e631aae251c5f28a8b1aca3a6202dc0ad002e016c1498df9140227fc2a985a51aae252c478829914121ddc3c484eb015e173a6fcc29500b534fe2b18df880b702b411b801705ce016c50089ff0aa616946ab8947129627e44428be511e2098c6b08a090eee0a943c484eb1a7d35866b28a0080b702b400b805b1ac13d1e4328f458c02192a78dcb631ce61f2a6b0ca4318862d52319c2e70ab218ca5aaca7305662a1c33d8a8116aa3584418894d12ca1af433a867f1506295474ac617184d35861738a870cf62a045398b551b26050c33a867f150629545efc3bb18e92d5653285591aae251c5f28e3880b702b415980171bda016c7778f3d12fe27545ef888110622d8c4a68b550f952f7e79e89d512fe3bbc11b82e705662f7c3e58953173a223c4b28d57058611046b0405b9e36016c418894d1aae154c74a4377907a229c1bb405b9e360c8411b82e7025a364c102814500b6154c6ab89411296227c5b188f11e5a13e42d28e8d1e81016e4ea8a411e521ddc152878909d6016a78dc3211e3608dc1738dc50aa6355c4a38941129622145f2889f16c623c40968d93040a05146b289e91e873cb44d98f418b4a0e6c2e68ac115be207421784a90a5d371653d8dc51e7f251c790cbe51ac9371633d8a7513aa25fc15989650d7a3714418893b1ac937166ab854d046e0b9c6c98f2102863714797c75d0c953c6e11b82e71e5e3cf44bf89d514c6158c6ab8941111a2d8c16087c917c607fc78d4f3d8aa616946ab895d0f95319e2b18d57128e25045f28b631dea319c3e54f2f843e3c1c55acc43147d18ce6ab8947110a2bda10fc21f14c629b42a98d57128e2f9455a421f864208dc1738563043e355c2818947128229ec4c989e9110a227c5b185a50942364c3e3852f10ca0514233837f158502b60568a0d052a18cc0568a8b002e29c450684ab155e3a6674c8aa687571ddc3b143778b4e2b041e58b8509d218dc1bb83aa970b12141e583ec8b4f169c5604aaf94e208dc173867b152a2e144a3888517ca098c3c0808f09d6143455784dc970b19ec54a8a711aae15345c2883112761e04275850d1e3e29825c2c2e714e219ec54a823704c6023c26f83bb156f19fc53040ad8c66149c15980171bda02b45008a6509560a5452180e718862a1a472c56f104a2392073ca65046e0b9c33d8a8101ce251c4428be504c61e0404784eb0cfe2adc26e40e794ca0b9c33d8a8113b2260c11b8d570f5215346e2889111c2039c131883112761e04275867f1e3e2952470c441046e0b9c441c56f11c2239c42b8f2f008102b63198527046e005c17382b31bda02b444189bd12ce16a43e58953173a223c6ab8e070f520b0c160856703b22e1279dc00b11e5220e1598ded052a220a485c00b1249220e48584ab0a4e220c79cceef046e0b9c6ab854d0ace16a43e5895512a62564442888f11e204b413182c3011e136c2758e8d1ac13bbe11b82e71ddd3cde2888cb69e4f220c293823705ce355c2a685671e4e16a43e5895512a62214447812d1e6d242e14a890a9ddf381c4a38941110a2234777490b93a225ec293823705ce3cb45ef87cb12aa254c4428b9d111e242c6ab4f2d9c0e2afc7004bdf8b5608dc1738b55128222345b182c305822f7c3e44b558b5608dc1738d570f52159c5aa8adf1082) (ReplayFast.packedGroup 6 0x1e6c44889551f053e164408af69f070b0434587c89dd724c45ce8d570f360b9c3d4844117e60a5c6ff888f06423a8c2d78eeb11c13e0619082970f36016c6bd80ad1dd6156476d4f7f90462a7a7bec941113e14ba7bdc49f1565224e449894c9d330f2c74c4f7989863dde5ba88669eeb127c4fe4f73895615d426d4f71871611d41ee4f6f8b1e1eea5b8c3a316e13dae4098b40988b0a5404a83a318893da6409851b16813d7e4098c429d4b3a942c78f6a97531bac5d449919ebe29e44c88c709ebf3d7c30c86d7004a009c3274cff99fe3da27b6c023004e25f42c484e099ff01f40408cff0bfd3dae7528ed5061636da7b4c07d010217f27b3c5890f753d9630588d89ec701044604f618a6614bc05a855715a93d7e5a68aaf861a25424d8c0950985005e00b8aaf136220445084f5b8ad20bac3d54f438b9e33ee6c68cfa9e83192479fc3971b613cf66c68df991e233f26f5cd490f4d26c66fc87a3155e289450c8017102e16a46f5879b0f9625545f289f5144226c414d87809bd728642d48a2113ea19fc6f58a129d330c843cd88271d46247417486ff0d8e1ea26f5c31f14421e6c50c89f51e7a1bc4391872b0f8e3a644aa895312b228545f28b9d11e2158c2818ef50f56173c14982e11bd53cf64fa8a210cea28743be867b1436185c18f879b138225ac4b68a190cc619844d8818507ae26b4124828b05261e04498892f12722f945ce8b6311e236fc7a58563142a0eec6534df9955e37e45114f39870a11141e04f359eae137a6fccaaf1bf2005a790c67f142537e64058a10955f005c06c8f21141a293c5578811154d2abe54582970cf6359454a8a71155e355c4a3888517ca2cc40a18df8955f2a2c14b8d6514e2398c2558aae906f20dc41e4ef984ca13140a18ef89e5b128425f4f2981660b12793c61110413c8606c8aa9002e202c5274f1994c23a5454e4d6187922e1243fc4ab0afe136a1bbc6131041036600b80d906ee2044521437786ee036400b881113f10dde43f80d9002e0ddc6b04abf957e355a6b0c2e7046e204451f85631aae251c4428af7852a2bda5aacabf04c50dde43f80d9002e35842d4837693af12ac73943778f360a541bb8f3d0f96254c5ce8a4109563ce21bbc79b046e0a54796832112e627241bb8a410aa6355c4a389411296221444f8b6311e22cc4102814509f23d021bbc777139225cc14a84b705ce1e6c11b85270956275c5aa87c712aa254c4428b9d04c6355c047854d17ba136c51e84eb06ed2d563bb89c912e61e6c11b82951e5a12dc173878b09d6146451e8b55128e252c442882f11e208144ad8ea31e3a11a45c2c4a709d12d5601789c912e60c84173879b0f5220ec35e8a4906ee221c44088b3111a2d8c79a8c37170a291c33e83970c3e192452243779aae159c3cd82e70f5200bc1908237052a3cb4794820516aa22c4417837693af12ac4e5897505ce1e6c11b878313ae098c59889ab011e050c52284db0a9a16046ab8b291282185c30c8b631c37291c6eb8a4893af1e6c4408e1b0de2149c4e4897512e60c843cd8881106222345b1894d10763cd45248c3713ae291a78bc01b003a099a783cd571a921732777c4eb0f153b0625288d89d7b127c2744eb986fa0f4a6e2c249048e24aa6b0c0d91022005a633c77517b92d5614a8bf5040a2b7a4ebc61f0eee198c14081850ec63214257802a90ff005c06c8803102229320ffc4750851039e7af854281b303640738a09052a07fa10fc6cf0c9107fe5438a0905ce1e6c11b887f043e29b463385631aae25044468b6305860b043e481ff0f9521fe4f48993150e28243cd82371dde29ec7378f3d1aae0c844a389411296221444f8b6311e22cc410281451e85214e40e8f5281cf03643cd885313062764500829716aa149c0738a651e2e3c641908eea81cf12dc14b879b0a4e12ac07348538532214a0ffc1ff13ad214e4298f2112a9214e06c885310fe27fc2a98d57128e2f946b0487f8f36149c43f8c0a90a703646b2879b10a6087c79e8ec114c535962b18ef5173e355a10fc79b043e3c1c75e485381b21e6c42985a51dde37146b2897f13aa3ae2777c4b70f363af477784b70f363af47934853896e1e6c3e58ebd1b8a154c79f8d5681b3005c06c885315113d3e3278ea9933e1ae2464c4b304921d8a2aac617119110e62aa843896972a7c3028a9081b303644aa8be51d52282c5a58aa49d53005c06c8ea912aa3b3e5f28f3681b303647674ee5848e393e31387628c2b0eec2924439816a14c206cc0d9154a3aa400b40d99e9e282c2d486151c9e10e406c8a7c8873282c14b8511196e24c45f98bf5096e24e4478805b0a4e10e4497821d0f361f2c3e38e51052e2fcc4f78997133227b4378879b046e3b9455086f71ea602a47ad4ee58efa12ac30f87630492091c4d684250a8616047294e4f8b823d3c5058511196e24c45f9879b0b521f1c30a82371c9e394633a8a9a9c9f12ac14b89ef13321bc43be8e4f15423b9433d8a930c2e39443318661030a061c23d8e351de209247a8c10901193b9604782650286053c7728a929c9f1df425589990c3e26a43b18249048e24a42128e4f1eae15227a7cf4f1ea13d7e08485489ea33d4400b4f5d830e198a7a7c6151e9e005a7aac1870cd53d3e7a7867f1ea93d6e13281451eb3207425388d906fa)) (q (ReplayFast.packedGroup 6 0x2134253881c878f08144f489930f361af42208ee311ca3c747518a99094a0f1c7894e43852a0b9c3cd82371af6016c498892f173a2fcc5b18d570f523c5c5fa8b310d7a11040a18ee30cfe1e6c4e68a591d463e1c61b44e5802e1394525867b148a28fc4e5803318b219fc51e44e589ca172600b82b7063e35742e48c1f983e3b7452e4c1f8cf63b1a2e4c5c9183e15344a38d569abb3e645364c1f852a22145f289ab16e22a422e4c499102a33fc173879b0bea17fc2d0811b02321724440883116c625343e387a90de21af439a45c98b42266414a82e70f3608dc4d58263011e3dcc27084db075a1d7424e84af0b9223d423f8477127a394c5468e93151d2666011802709c1139600b881519fe00cc272897d18b231da272c017102a33fc0198295056e0b9c3cd89991062253449d8d570f52153435e8ab509ca29b452885130f01139600b881519fe00cc15b8999106225346ab854d0f360b9c3d486bd156a24ec14a84e51aba307a48ac4410f3621047c389150f8e1a1c3664d5d8f360b9c418894d0f52355c418893b09fa35ec01e88810f3608dc42686010d7a153410e8815063e192c32483b5189a023c7b984db14f61d6425785ad124a13a4092812f078a199c6854c4d906224ec6bd88b3188b19dc54c48b391122fb4635810f06d624f4117816689cb0adc418894d1aae153424e84db09ae0e5c04782b7106225346ab854d127622245f6888711660a5400b8c1f09fa00bc635810f09ca31342ff4c1f94ba2dc627f8780956b205467f8499080217fc39f8735156a11f408c8229045e002c0b34999802e205467f8033052a0adc173831f0f3608dc5988f1704c6050c0a2808f1332307c5b88c451e5e136c2a68d571e8e251a685c5ad09d20f341e483cb13c2214a622c81519fe30c42c58f94983f29b433f8a5096e3127440a8cff09b6162c2c38c311f36014a4ccc81519fe0c7c3cd849918b2100453689d1156a1af43678c311f2a26643d48a6b0af6046c2a689471282298c2fe8865113e2d8c2d086110a5e1f1c2338ed8956b3b8c39f87350c9608a423e86190e4126664e8881519fe0c7c3cd86bd0d9e30c47ca87a914d615ec08d894114c617f45b184a90b4220743e386f71ea50ade00b80ad101e0adc74f42b98a2e2d0215bc79b046e0adc17082b9180a13ac28d8f5f147a025457b849f110222244268b750c02130c1cb83a31a16291215cc80f0572301215bc237056e3014275851b133228f414a8095093e307c522814f16e1266628d84eb101e0c7c6ae8c1f133226244bc814f1889266640789991f421f024ccc80f1836046c75a42b7901e0adc15cc51715690ade7b38f88815b08dc00b82b9015a0b8415b8aa5052e3bb47c78a6e856f0b843cd823710120adc4ca89eb14962de418684970dce26645368e4315223be657b8881093e213464a87349db721347c24e4393d626544a8499993d626545d0488b877a192215bc2e109d608dc14b8d7b12622fcc131809505c20a5c11b84eb1af624c45f98261028a04b44978b63043a19ec404879b05660adc5228a67131227744ef8e4314ea3e7c44542b7856e202437087b6856f16242c685790b3a25f45bc8a3e815b13ac3cd8237015a27b44cb8aa5052e35ec02d8931125e2da45f9890f16c62fd47768a6f012a3e3c33d8265056e2a4c0a289991df23b6c0a1879b1dc62a6c7b6c5b1186d3b6e35e86cf1db62a82776c5151ed902b63cd8237015a292c7d18eed14d93e8e40485150b1229743e086e11dbb19f454840ad815a3e8a76dc6f70f8e119434e40ad8f3613ac02d867b015a0a5c11b8d7b12622fcc096892f16c6202418f8f930a9a17ac2bc858f0b3a3e9452089751392128476d8ed511b23b745244fa58af21674404836b045e36dc60f89889f4317ac7d04fa390123e8c4ba89cb192e28fa7d1c809063e3e4c2c485eb0af216744be8fa186d62abe1178db691173d643e342b98f3608dc00b8aaf057226544f58aa51496202477682e116f2163424b86e70bea17fc2d0835b0e761bc44458af69ddb202404a829513d626546398ea514f62a7c2508c1f1522053c77642b9846e0a5c15c82e11f1d15ce24b85fe85730a5c11b8f8f052e0b94171867b05722a4c2858d7b126224bc49c8b6917e62d8c5f689990a9a15ca77ccea31ea610f425184c29333142c65e4573863e025411b8265028a050c526881513de26643cd8f951dc62a6c2b987c70b4217d42fc8499021e31ac52f4573932e27b411b86f30df62a847518f530c32128c2b98ef89f2b20547ca8c30857319ec15c4f9582363e5215cc80919fe0ae460f8a45131231cc7cfc5ad14e9307e4048c1e930308bc1b542b9857213c46bd42b990120ae418f879b1262235c3dd854d0af23e7453a86e113013e762508530930329044c08f9c955f2abc4ca89eb154a29b45d08a4a9f3319ec5334aaf863e005c33d8f9914de274c4be8a3f14ce1b845578f9d90121f046db8f9b845e0dac2f7873e9f3319ec00b8f050cf62a4c4f7803318b23db633f8a5e9e0b20242c48f6d19fe1edc5d08f049f2f08bc39d4f6790123d9a7acc79b09fe12942748f5908d23d4a7cac36b0e6617fa7c9c8090f753e462c4857514f93e3e285809515fb32dc57e82629f1b02ac13341298252054a7c5c1430c953e267b58a3e9f0f23942d78ea29f07) (ReplayFast.packedGroup 6 0x3e3a74cc0e901ca2f3272bc5b50fd1390e1738942995b05ec1968286983f072435a4bb392ea1d7c0138025183e001c00280031766249472182a3195939361518e438cf623ca6d6c2650c7a1312656ccad12e9321e0108025190d32b6003800500062ecc492875f004200946d689890cf632b26bdc49908053576085810905b5342e1428662995b25a4643c231035131663ad875f189b0a043334c4586561fec3f44bb3800e00140018bb31255307e326898897670a943ad8b42972f0e947864b71909a2502597c4770a912ad63b88cac955f1b6c36c80529363013c02686ee929b0e3423783e092770f3c1e88ac291c30c3c188805291b71ee43db830f06222cba459c7b90f6e192c07e8b969163127c27989b09033127c27980951032130a457c4990801220e1c183e090f312642ff485f85b2079416f412b83f604ac0da48538ea209823e0c10502391a4e15089b28b9310c41d3456f93b6002c004892689cb182411c8864880f187c76b43ed85da1b2c3d443c98c1208e446c43c785ce15641c0c26316da13021bcc6210c46248215bc17f054e0692102c4db09ba03f45d941db8ebe393202dc81519fe0a543cd82370932016c0ed8095056e053c1328881111220c45b18b7512761f2c3e485a10de217d42fe811b06f2142c4ca820515490de62a68d7b09822a94250857914f50ade40a8cff15222a4c4c4850b1af624bc5b187cb0f92168437885f5190e08166db8c1b1f2d076e6ae8499102a1e6c0ed8205056e22045b187cb0b4217d42c48ee0856f0a5415b8f671dc1081627f8a9083b7126440a82950f3608140ed82b785c2364c0a78f0515250816440883116c624ec3e58d7b0b422a942c485f483b712647b38aa51af624bc5b187cb0b4217d42d68f9080b7126440a8cff18b2100c1cb80270772016c5528a6f012a142c6bd8931125e2da45b184c50f9615342d085f480b720543708b790f822abc39f402f856e1e8c00b82b303b60c5440a8407005e016c54882e70f3608dc14a8693135620c44708c1e80b713ac2e5867b1af6016c4c389dd1dd63e04349402f85661e8c18a881509ca27a44c984eb05ce1e6c11b85cb005e025457b8881111220c44468b7517da25346ab87a90ab215ac2b686bd06f22974635811310be218442b8f32805f0a544f4899309d60b9c190879b046e172c536851514ba00bc1e3894712822214458882f111a2d8c598820504c62fd40a2808f115e29ec255857509be0e5c1e483ed08be3d4c7518879103a10bc253861107010f261e483cb10a50f1e4f4899305ce0c843cd82371aae1ea422083c711022224446821d16c62fb42b78c6b0122172425288af0b5a2134274860f1d321f1a2e4c441110515be071811310be218429488db0b620f2c6fd856e878f1e6c17387a91aae0a545988bf502860f1a272c79b05ce13ac6bd8931173a1ea435e823717e63c5c4978b6300b60a5c2e58f8f1c86126428a873513a21bc477587c6880f139415982b70f46076c18a8017080e1722272c01705660adc3d181db062a205467f82e7064208dc2e58295006622cc7c7809515ee27a44408889106208745f6894d1aae13942a6856d14ba1424635810f022617e442f85a10a520f2c75e48b3802e0acc15b87a303b60c5440a8cff00660a541738237116629b462c8a5d156a251c4a08885105e2cc41318145011e13f45b845af8b5e30da5b8cf7314f6264c457cb630f3612942d6884d1a161f1c2748601115d2ad63cd82e70f521af415987a3062a205467f803314da316452e831f188a3b8c0f7893d02cd22ce00b82b3056e1e8c0ed83150b9622cc27f8e429167005c40a8cff00660a54272894717ca2dc2272c2e70f36005c6ab87a90a9a1af455a41db856e0b9c3cd8237002e076c27282951f1e2bdc4598a4b152220c460f881511c3253424c87a90d7a3be2459c4b705ce1e6c11b82951f1e025457b8881111220c45ba894d1aae1ea42b586bd0a460de65b18a4b102a27a431584eb0f360f8c24c8735093e1bc4261884d0f8e0de41d485b1114a3d4a272c1db056e005c272840785ce1e6c11b82b3052a3e3c57b899313d2292c54888811062307c40a8b63129a12646ab87a91cae15342b5856d0d7a1b2c2fa8ea30b42101a272c1db096e0adc173831f0f3608dc00b82951f1e025457b89eb149622244188033102a2fb44a68d570f5215342ac86bd14f62ad452e850918d63134087836b0bfe17e41148491092e16dc00683bf0ca1076e15b801709ca076c349cd5d0a2a307a0edc4eb0b96076c5258a3f0a2a390a0edc4eb05ce1e6c11b85cb052a076c53689d112f635ec02d8eeb126224bc5ce8bf3111e08745b18d570f522fd459887c711c205147ac41db852a205427582e70f36172c28a8e4314ba00bc349888710622eb44a687a91166052c36381db153e19dc0c88619153205c43be89158e02198a459c831129a355c3cd82e70f52110435e888116c627a44c9862b063e08dc33b8a991dc622cc04888e5122a12944264693852a0b9c11b8bf51662098c0a18145011e3ad46ab89411d3e27ac4ca8c310b161a4a75ac23705ce098c0478b31028a050c3cd85cb0a9a0f1c3d489410d263a7e7718c448d272d8c44689e913d626544c98815063e1e6c3678c31153e046c1b580ff0e6602cc2fd82c50b421f1c37b86931ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x192c1cb814320021e2440f89d3076a0f7443f808f09aa1324134487f80be0174030887f0a0216743cc85ad09b61f1c3ac8ce4a003273c5db867f137d19a63ab86689fff1df43b14ff99fee3fe44698ffd13be278c3b5808100f6100420183c5070635a43c0892f16c60874274874b0f960c7c3be8b5d052233be0bf8cee9ffb020403e85a10b5217dc4ed4ff99fee278c3b5808100f62cfc200840313a60f141cb8ffb10fa24e47fc4ffb893e3fdc4f1876b010201f427485a10b52276c2fb854d097e2da44988ff99ad21e027fbc653010201ec0308673139e220e20088830805372e03f807d1b953fd61928ff301da2b1a7f9c29d04f13fc611887369fdf1ddc7f6c2a70f0d3e961468fa505153fae3b68d749fd300440514fe783961ae27efc27b04ee03e47ef4fe5847e09dc7f1c2fb05fa014a7f0c2410c3a09ec13b864b0c9a03e42298fdf83e6014a234c76b0b521f1c274846907a53f763ad82d905be03f40f280529fb70ab40194fd980660ff27ebc4f319793f5630e864e9fa7115407e8052907f12a441040db91ae1e642978f9d0f96119c06d8203107e2124560885d1042097c05b823b11b13f467e7858f1b6e306c64ec3010f71037e299852f01be32727e7c7bb0f6e0c0c60d4fcd89be191c13e4fcb893214542fa4fc982fa198a44bc2e705da0c8c44b8ccc9f8f0cd43f44fc58fea1c7c19987e69cf31e7473c4fc390163ee6118873e9f1f090c30f875b048226b411f81db071619827c4c499102a17fa48bc77d0cc619841eb818500591b3602089170d992cbe2558b2f19313c563b0875905192536201894d07fd029604380a49e0703e40504ef184f6021c6d74ed780fe01ec0d1496d82a225b25c2c3731709236e02f805d00c2127425584e90b461402001c00311b5238600188e09753000c5d44aaf80062aba76ac0031da918be001862e9167000c4594205800608126e1c0031b853a960018f0287cf000c1f34c6d800631b2735c0031de139760018e5c9cab000c72a4e53800639aa032c00300c939360018e529353000c4d440638006018a033c00300cd00ae001802a805b000c01649ad800626b25f7c00317dd36e60018db89863000c6184db7800636da6e6c0031b99383e0018e0e9b5f000c6d74c978006325a641c0031905306e0018c1a9743000c5d04c71800631c24a8c00312a12de60018b7898e7000c6394af580062bd2594c0031651014e001805295db000c57646dd80061b7257cc00315f132c665884c29c7f114c1e04e358f3216b43e34e2f888a109a643c0031c6931de07780ce9767000c44e8ba112552e062c48cec95a7078c0e64abf81e60daa4cec0f7023d266614982868cd7187c3bc866a92eb000c4ba49958b5217324c4c7f30f6d26161d2839d15a525f6001802b005a19b4484861f0e0219924bcc49907f925d64068ea491e70a8c1928e2e85731dec66b4027829208e4132402385460a1a010c51b1aed001e28d8f16800b204c15c4003800613cc0104003804213ac0038005000600540118027132a2efc1538c7711e5009e0018005000e008400a802309d6009c7c7402392ea13ac011497589d625d44cc4977957e2cc24bac58909f226124b8c61f0e2e307a4b6c3ed05da2e1a056c7250bf5009640587b8804300944c48021000e001400180ad125525a628d8784923312942d184e8815b0a9472689248043001c001800500421df4484802513121ddc7e1402192ea2ecc0108977133900864ba8c87000e0014001802111e5016e78a8188804325d4003800500063f1c010897912ea25a400380050006016c4ca8e3f1e2e246428c851b046e0b9c4be89850ac6012202dc021004a26244b487670f0224c45f989ab1c7e25b2010c97912ea25a401289890042001c002800312523b5c48c8fb9133a2e0449287670f0224c45f98fc512e208dc64388f3002e053c056805b04ca14547c44fc5978a25d278ac2171e2925e64ba8979168626524bccfc512f13f1e5e288e89f8b009433c89889f8719b44924fc189221cd27dfc75319752efe3bb8bbe9f7b0c7c1454fbb8f3216b43e549698526001c00280031c7e246414a8969190e24aa7dccbb312ed3ede2b188329f6b1c143594e3f976638fa7d9c54308fe1aca7d8c7190b7a1fb27d7c56319753eb604a8f809f57251c5f28fa989e22f0a7d3c76d002d3e9610a8188804b00944ca8bd912e93e560c38290804b001c00280031f2a00944794fa38f2a1ea27d0c7e70e223e6e0c482909f331e443d54f918ffe3e427cac007000a000c49582a3190d3e4619887e69f1f144c4bc4f89812a25f27c3c7911ec93e162ac87930f553e06250855909813d9e4078d769eb30b8416c4f478ac6355a799c1c905bd3c5610786b49d97072419e82de9af7073c16e43cb82963c52025c5b1079613a2013c027004235ea024c09509e63b2a011c049004e008c02584dd133212ac2cd4f2f8eae1e1278bc8110f193c365aa87a8931b1bdc2944025804e009433a898c8eab219c3aa8b751062130c31d82649e0b12ac26f4ef981660b6262ac80b18a931de01380211af631da776c3a310310d1e13d834704f93bae1ba840e9dc32e7c77a489589423b82178c825112a0bc24c6cc7513193b8604a83c69dbb21344974ed985f20b5a76bcbb300460094184827c9d6b0bcc16b4e9f8532) (q (ReplayFast.packedGroup 6 0x2dac01389ef010201fc03e876f0f1e2f442fd85a11a36020403e8b6b17a217ec2d0876f19fe127c27989551b1a20bc5f284e9078a2f5c654cbd913952f5e24f84f3096e020403d89eb0a462f0c0558cb097a3009c4f7878f16d613cc03f807d0a9a09ac4f58bd112aa254c5f28b9d178632a43d54bd196d609ac01389ef17a212dc5b58cff0a4627ac01389ef0f1e13cc03f807d1786272c149836d1bb60c7c3788b0297a31534040807f12622e740a68d98967304dc16f4b0989621d8a4c2c2a31b9111ae2358f0091a708745b18bd0919f12cc58448cb82ba09f245ac95512a636345ce84bf106b1e9c1cb8bd69033304c7c0464383ae15143b1823f119d167643f84be828f0224467824b1139009e404802681c710942a14027828e27ac45a86430b3a1eec01389c30612272a013c14713d6277c67f802713a6145468e4027828e27ac67f84eb1786051c4f5859d19fe1eec170867912722fb44988bf316d2127c275807112c2025465e84c304d2009c1ce8985029e20740718835006202c2321c6e10c85051e67f851b139e051c74289e3119619bc4ef414799fe145c4e9851b139e190c040807d0b3a17ec2d088cb0da2051a3ecc2951031051e4ef83a313e61af4040807f13ce051c3cb86050c7e23dc39e8b631671190e3db859d8af216720ebc1d711a6277c32189eb008e400c6908d0f19c6278c46989df008e075c801864313d61f644f7808100fe01ec33c89cf07fa196c404873c9a1f075c321852099c7234c69548c7901630ba1c7c38f07c1075e0eb864313d61f644f784c91a1d075e02388d303ae3fe41cb864313d6277c3ec89ef0c0213ac28a89db118e279c0a3866d13c635a45e18931125e2fc45b1863f0d7a338c687cd0f13e5338e32189eb0ed6020403f85a90f2e3fea463c64313d6234c67189de83af1f644f788d3118e1d7426f89df09ae075c32189eb19c7187c6c04ca18afe1672469c6170c321f644f7864313d6020403f805f00c2343c37090048fb3190c4f5808100f601843ec854d19c6234c4f18d5b13a6361430d83e12012251c6c68833072e19cc65050099b0a1f64023861913ce1e4402187a311a6356c2cf854d010201fc3d386bd1396205439f4d858fb2234c69589e291a7194c30b88d29ab7190c4f589e31b0a356a7fbc52509b9361603089e31b0a277c30d83e11ec7020403d83bb07f936163218d3d8cda27aa693c0cd05b9338e2ce84f709e236123ecc7d90c8627ac3d1875d008e338c4e984d71a7a277c7fc866d13c6349c8044d3d8c8627ac30b8b4f969e278a671c7d90c8627ac67186171fee278a671c7d9096e190c4f5804713be400c69047d999c6190c4f5807f00f61f641498299053634f23ecc05d00be01843ae87d9008e338c30c861b0852150c28084a50c8627ac30b89e30ed2187444e8045039e279c27587a30ebe010c3c08f631262274c7c3900b09be020c04e8789046e271c16f82dd064a0c72805c64313d6185c4f183bb1ab53d8e25085590c8627ac30b89e30ed21d7c3c08ca51262023c04a8b9d13863e14170827d02c619d44df4ce38f46338a705cd9b13e534965f98b9d05de09a45c38e0a99c7277c32189eb010201fc03d8045008e19e4336867b139e278c4df861f0c46338c6938c790e72197432d81a703460ff40b690030552145440b47d98f46017403087d920163494693900f1995349632189eb0fb23d8c692500f8bbe171a806c75f0eae0a8c1454f638c8627ac040807f00be018430b861913c61c8433989cf1ec61ce2805c64313d61f6426489f2a013190c4f5808100fe01ec33687390802196c4f14d158a5e1a243e347d98fb21e8c69389e31a2a273c7b18d2b8c8634aa7b1c08100f6186c3208e4907f9349e02280470c3e185c3774d158c8619cc4f54d078a4a135a671c61f0c2e338a673cf630911338645f84889037017c02e80610ac615644ed85b50a011f66040807f0e721f6439f4643810201ec0308ce113be185c30c861b0c86273c1f083fd0c82339a321cce113be185c30c8ce70c86278c40d808100fe01ec683873d0f0606a433b89be9a0f33844ef86170c32017c03088590e41339e040807f00be018439c873f0fee1c82670c62b1036011c6738519139e3fe43378ce113c5339e315808100f6011c8018ce113c619bc67389ce99c318ac40d875700fe01ec30f862319c2197432d8d15137e341c3c181a699c3020403f8045008e349c6704ce799ce0e3c1fe50078a32029a40dc81b1e5d40163908738a0070e241e14ffd8ac636647fe8940a00303342a44ffd96c6366a7fcc389078132fe03f807d197d20ae74289e3119620ac4ef4ed7871238fa742c7091a4d341e02288f902da3b5a672c4f913b5132627f84c899b308e466c44c99ff2273c7fb89e30992185c67244c99ff2273c2648ce58cf2277a264cff90ed63fdc4f18d690f0224bc5b1821d099227bc3c78ce51ffa1f1c3788d0713a6127c7424d079a0e3c3e2568f0e9a0f01841ee8d0699cb13244f7878f0ed63fdc4f18d690f0224bc5b18931173a020403f854d0f4e1af46728ffb91fa1f1a672c4c913de1e3c3b58ff713c635a43c0892f12622e742a687a70d7a167410e85a909ce276c2ba89d31ff621fe1cb864889931b847fc876b1fee278c6b48781125e2d8c4988bf316d2017c02e80610c92) (ReplayFast.packedGroup 6 0x2276281851d97ca2f0a038c5631b321d9c7704045995227ac01389db00e2274c4e580450ac614744f987ff18f2271c3ca87a7128e2f94651807c8a3b009c4ed8ca913d601c44e984ed0ac6020403d8d991ada13244a383c50a3a363479f83fc8f5f22d46cd4147928e3cf44a5407d804e276c03f807d1dea1d9c4f9829d06622e32022c04513962f64030805f00ba1e2414c89ea827b01fc03d8c92808b01144f5814700e2274c01389db0a0a04f20a3cd8d128e272c03889d3004e276c2b18d5f1b3227ca09ec06100be01743c4807113a6009c4ed856319790116030805f00ba1e2403889d3004e276c2b1881b13be075c2818045138e1e5459f8e43128e1d146c68885097e2cc41cb81430c99011603889d3004e276c2b180451f561e9a022c02713b604f403889d30ac6011c02187a30b3e206c4ef805f00ba01843a0878f0f221e4c77a89f313ce14044988b9d0f5e272c170832b197e0b6416b81cb008a346c2128c570faa150a09ec14713d634d403889d3046a0a6404a813d098f1e541738f0c828f08f40a3802713b601c44e985631036277c0eb805f00ba01843c48d370a0a025432683971d9a051c4df807113a6018402f805d0f1208d42638af6828f01c44e9802713b6158c03f807b00be0174030882b0f12051c4e582af0352050c3d38947110a08d404a8267098f0b9c09e41478f2a04f612289c680e3206c4ef805f00ba010c030814700e227ac135882b027a1e3c3c887930f2a27cc4f38501138e1dcc2558c570496093444e80a1076a137a09ec81b13be01c44f5814704d604f449684df076a131c1538b5d1a1e22743bb88da898f206c4ef807113d609ac09e8147125a137c26d8773098d24b625684af113a343c15789ca827b018402f805d028e01c44f5882b0f12010c050801116ba04f246dc02713b627cc030805f00ba051c03889eb10561e24720828b063e302c4a98b9d0f4e2cfc46d89c69057206c4ef807f00f630b209ec07113d6075c021824f014212bc1d5407180e2278c01389db00be017402180610ed224b43c48511196e04f414c8931125e2e745f98b631bc214045a780a11eae021441587a9167e0b844e389cb16d60b642d0831f06561f2c4f9482b80860284042878f105627ca5a7c05d00be018401389db00e2278c3b48511125a1e2465b8931173a378428084ab1036277c09e877f09be185630a84da92c316ac61b492d9036277c4968071169d24b6013881b13be1dfc30a881b13be051c0b181d70c9904f601389db027a3b3c4a3413d8a9a36646ab87af13e6272c4e382e1027a32fa038c1471036277c013807112c200441da84ad108a24b47fb8043014125864b08071028e05fc3bc81d700c20f743334c2d82c6336a59fc2e70f5124b640d89df00c209ac59f84df076a22741ee892c967f206c4ef8043167e134c42280a0967f1dd40218b67014125864f98071028e258468489ea92c3009c3bf85250991236e01389db00be0174030854d0aa62dac2804071828e206c4ef802713b6075c038805f00ba25840308d91167e0eec7b189eb09d6193442283d70286055c3c4876b1ad2227479b84af126224bc5ce8bf31a4a2d8c59889c7049a38cc4f9878f1b32366c60589430ace080c44b41479036277c01389db03ae017c02e8061008e26fc6fb89e3195227ac33f89cf1aaa3d8c61684eb078a0f5c4f384290ed61e447418931125e2e7410e87a711b615342a985010a86152472081471c671de43b14df79036277c33a867713d636444e74dcb848a315a6c0c13102d135fe17f87be9a7b072c35a4cc382ee0a2263cc2f3197d2d6e19587e690571e544e3874d00c2017c02e8789011e3d5c13182e105b20cac4e5481b9056206c4f18b5b0cde273a5adc9e31afe146469e482b93a631e440d89e31a7a2d6c4f9882b1b2d31e65ad89f319861fdc5ad89f30c56020403f873d0e0631e2677c7730f0d30be3fa8c2e9037206c4f58cef1b01206e5ad89f30fee206a6c0c1d716b627cc6b7c7790e12198a696c07f00fa0a8c192836496b72d6c661c9eb139601fc03d867b0cda330a5ebc29d17ad2d6e4e588111ade2d6c4e789cb1c6634b26b7cb5b1b02273a68fc01101412d6e5ad89d31c6e2d6c4e989cb054a319a5adc02713b62d6c4f18d1f13de35bc2b18d99128e252c47885a909da3d0a68fcb5b1a3e278a5adc9cb1b962d6c4f74dcb9b961db44e5802713b6158c40882a50f1e01fc03e836d06de0c7c1708d510f91372e4e5808100fe1bc4408873c9b0b158c6cc4d818cde278a6b6c76f0b52127c2b184e91bee3662672c02719c9356e16f8d2b826e0a42690c169025e2cda68ec12f02d1346e25984b11139343e03f807b035204bc0d34cff8352069c097816c808b01740218045001e072c067404580be011444e80cd0399131e0eb84c7076a2d743b14ce3854e1e2a658c4a50b5a2ad25b5c0cd1931009e5b5802698c3003c0674027804e274c67f85170a2a27ac4e78bd113952f5e1928dca97a301fc03d86730cfe330a59dc56d0f550e7e2b5839f097d270e1458e9d050d21663bd8c609037020403f8b3a804f2f444f98b6b09e6009c40d89eb1ada2f0a40dcbd110b227ca013c93116d22f444f98b6b09e6020403e80270bf615344e1402796d22f444f984f3004e27bc40d89c3997a270c60c89ca97a3))) (q (q (ReplayFast.packedGroup 6 0xce0138032806b009c01a4acd804e2b32029c02700a52bb60138aec8dbb009c36e4af9804e2be2178c1df05e13b7624f8edd1f51404e385901187b21662807c02700be0024006800b005a1662805c7090ef235bc33083d900c1402636886b6a00b009c2c0857d00a53fee25285a315693fae0f7816c9fcf07c413e490b804e00344854da1804e16f42df8da09fc71f9c7eccad305213eee3ae8fab88a6115426f4f63804e058c5db864d08a63f7a7b0c7570eb23a0a7adc82b09fe2f6a7a8c0271fc53d2607e83189e8307cc0f8827e9e7f158c6554f3d804e3f6279dc0270dba1ad2056c72301593c5e013800d1e753c3601388e10dc2373a780c77d0519384e0858e129dc3009c2c3858b00a53b5e27a8ab49d9f15f42a44ecd9d9212cc25889290f1e248a764cec915521e4c53f4ec98f1e1e6453e4ec58d721acc10981cc91d3009c0058009001a23a274bc6b31d2e1ada3f0c7570fc21aca74ec0270e06393435b87e71d2f189c10881cc9d2703ec13c43e7804e201c1f34e85804e1b846e788b29d07009c1dd8f1f0c92193456b845503e2014a735c2af1e2d39663af875d1ea1390e23a838b084d39060098421039d38de013841d00a615ec05f85449c171c7c3f64df78ab236626cac66d143936463798a1e9ae708c46ed4d6d86860d043c44d698a420fea6afc70f0fc93556117836e9a9b009c39b8735045e125c6db8b790f790e962b185a9128a13b424f876d0f1e25544a989591b1a20bc5ce88f110662f342748d990f5626541d280e507a21b2c6734d3f91060676013819d006534ee2368f489a6f0f743304c0992822d8c6044d3583c208ca696c5631b3225045b186f31b35349646c89530fa1346e3c88d4d1955343e5b1889f0f961f1c297820308ce246a684c423084a0f7267dc0270932146c78b85f5055e00cc2018401070631fa67cc44708513396276882c9997127c50a4cbf893e32e65b887a6995b28c40a789f69953152c2a180f1019d30be026859e985b34fc532855914e52fee0bd828897af03e418e4bd190ce2dd465d4bc9854e0b7c09b8188971b0d045c3c71b0fcd2d76013800b001a00244944b3f829e2dba569c21700bf009c02f49f380560a424f7c7a113dd277e3a78d72805f093c01743c789420f1a06cc24f01b119a63b689de8ccb009c07680528b3319a433245958b2a013c2cc49ef89423d8244bc2ef112d00be0c5802e93d71e5472143c7846e0f1a4f1c4f319f503663e180d893bf1e5c74948d38ede234a44ac2371129276e4c58ec880971dbc02549d38f2a3d6a445c6e31115273e27f8e8288731e8421c49cb86f63a5a4e3c79d1d8926fe3ca8b3e92c71bcc7f5492d8e1a3f2241cc4f1179920ae3b78fba8b5f1e642d7481b8c4639623c0c6271fcd19ae389866a8ed30a8c65645c986ea172236fc2450dbd190e10789628a03190476b44c982622b4a1bcc61f06f10e661ff846f080509ae013800b0012003448441d7804e002c004800d125504f662e8081804e0024006800b135901fe32f829080f728240bf8a9880c3009c5fd405f801639aa022c1670c9d010e17c87ba804f009c65489ea804f009c66589d2804f272c02289bf004e02044f74027804e276c2818563027a24c45ce81d7008501760a183970ca1010e030805f00ba010c3c48d57138e01fc03d82a31a5a06a4170814316b9075e030805f00ba010c14c8788827b009c4ed850300c2017c02e80430f120a643c087690279011613589ef004e276c02286bd03ae274c281839912622da465f439980c2017c02e80430f120aae14b8bc283af2e344e7881b13be075c613426b93960206040807f125a30b2023c3bb09bd010e02389eb008632e402182931036277c03f807b1a75011e40d89df004e276c0eb826b139620e44f78045197e1af4461864b043a0574023881b13be2e344e78d9113a6010c149849f10563394040807b00be0aac4f1877109d20f141fe83af073232f426442ab9036277c5c689cf1b22274c0218293093e339401389db03ae1dd43c389cb107233e43fd8bd713de27cc6f68563116a01f63e5831f1721010e672881b13be2e344e7802713b6075c4e580431b2220e415589d313de33e465f849f11862d8c10e807d09d214041e287750cc21e1c37887fb1c15140640d89df0086272c41c89ef03ae011435e864b02ba20ac02f84c983122cda03ec81b13be010c0eb89cb107227bc02286bd0c960574135802713b6011e2d48d950a01010e4f58b8d139e206c4ef8027008627cc2648b8707761482021c9eb1036277c0eb86431396339440d89df171a273c1dd89d3008630bc4f78cbf179201f2021c81b13be2e344e783bb072e009c021804717a2167a66dc5631b6132fe02286bd171a273c40d89df03ae192465f83bb13a5332e40d89df171a273c1dd8b86997f206c4ef802713b6075c02285630d7a3d0265ec00f02ba36ba5c6cb8d1395328e1258762971b24b45c6881119953286184802498f316942a985cc985b202c39f4bd1804e276c2a68ca11786274c4988b691b612e365e889ea827b04f44f14b879036277c0eb8643925a1922280c02713b6017c02e80610b42168c2808d1b0c852dae3bd824506760a225aecb870f552d3e00780a0925b206c4ef86bd0dc224b24f3c23d1b5e003c7d2492d808a27ba46dc011019d) (ReplayFast.packedGroup 6 0x158c5415167855209ea8b2c6b304261ae28b1c53901194586537881f1445457e38d81bd0d6945760648062a0f7092483d4dd98ef237628a3d075228d456e3f691550a8545660af8276a2af26fc50c515588f234e28a9c1e504f93e2608c8f88a2a30b9c16241c78c4e071c35a514d817e03248a6805299ab293c52190d719a9453e2a191490a9145360e08062a2972a6c55a8a5ea29304248634cb596c632d28a3c05f05214516548914394ba19f450451419e720f042288542a27f1d843ac8181052144f6114873aa27700240675139948a32ac5244d7b866e09146bd5137848a3ffa89ac1c30d7144ce2d48a84a233042c88c5115847e4452449c795223e224c6ab5131946e355c51051178962445a897c77b1189445e0088425222d31c64038c70a25b283457b8a24a25715ec029512996d220ca893c49f14dd449614f90fea24708643f250bd847a42f2890c7f518e1224e44982c0a23f0b9c508511da08a09e288dc2470492019a88bd1170a95446603581071a72152a876c22f21d9445e0788107019d44567a8827ca227041c03184b30a89444646791010a85443e0048477200312cc800510d94c219cc54e4d4584863512885c4fb09e22942884c445070a0efa883d04504f9441611e828ca207005c51d4b5796ae25ba880cd39070a019a87fc23d04f536466c88a1ca1fb0a544d550fb8ed61afc4a14b4190222d0287cc52509b543de69c8542a1eb0e0c1ee50f395421bcc54d42cd96c608743e5874b059a1e5c52d8ed7152d43c63bb8d8898bf08f462f50ef896212cc03350ed90161cea875d0eb0f361e5c51a50eb94761e7c55150e98ed61dbc55350e78ed62a643b68aa6a18f020c86350e581d60472725ce4b14721e7c55050e3896212cc03250e180d201b42e350df94b6141c53550dd809e014418c50db838a050286cc33d067e002a869d0a921a5435e6f6879b1471435610c82110d69434e85a8aa8a1a3205439d50cf89e229c2866c10b020e151a865c3430682002a864c247217a027c0ac8052a18f03b406750c588f21cea623c237188d430e57384c2a18329ac3058a68a17f2de43df50bda08a42ee14e8276a173127c51550b78ed61dc454c509fa13e299a85ac78f0f2e2a82243c487153d42ce54786f3151942c64978b630f961e5c52450af955216a454450ad8b522a0a855c6231635371e3b68dc69b3b3674547860b151942a63c787911545429e5458cdb14e142963b88dc6a14716a454350a18b522a0284fc563150142762b18a4297ff1de45ff509b8606014a84cc3f9212f112c1df509580a610747264f6f809e014418d4ef58ed63bd2071c4b101c525464068f6f12a1418600590608ae720542b95093889611442ff4225844a0cb41b65091861e1ba43dc508f89562cbc69c854895fb1dac26f84d7011e13ac57e508d894a168c27b84e8a1171d7c13d50898c2e1982843c15f04fd421630b8662a10702d456a50318fe240c2840c61702792ece1248247176541fe30b8e82a0fb042412282df1c2607940e7507b848e018a83cc857016d2d465a887bb061a2ea283bc54f19752c5e3888b16a0eb05ec148507386820d0c006507189ba2b5c050506f82f60a1a2efc5df20dd2b161eb8ac4a0df176426b50118e3a4042836c095144e0f1c526506b95a6199a55cc617157141a672f836aa0cf05fc1518f00a0cb03cc08f5063880a0e52830c009001a248a82fc47f021608640054b53865e01845a9505d8e7a1cd40f68232a0b721a441e50598e121ffc3f54dc9847a0a7c6e45057847a0a7c8235055847a0a7c5fd50538cc6061c09e505188de0f72827c18706820a2271bc5b71c6d41361138738a097127c3b78d12a0931adc359813f0399263637c898ca08f05fc7804cb78a1632da822c307060a014a820d0410a89410e2558c992083150c062841d00a540fe3ae86bb1342190a81ec2a7006538361808e0ca07714646715039853e08f47ef47c18bfe1f042fa50378f3e1e7451650359e2a05dc0155031992e409c81850338a32365a818c7b90f6e1644470502f82ae1932816c58b1c1d40ae0aa8276a0531eec3db90278dce2382756c6631d5a199a812c3bd2047057432741c7838e002a810c76102b20c3c13e501f8e3e1f9a72dd01f061e0c4472d501f8ec209f480f84cd17521efa80fc761013e09f280ec2f705ea014a80dc3030602014a80cc40915c1396e3ae80531752396a7e8c7f11f9d2f8e4048fd092370c9414447678ece2c0c5f1891aa02f03440298107060206fc16b4b5f8a4e26e45af5015a02a280c33a8a8ca02b19b445b4fd3952619ec5054027804e3f4a7edc0271fb53f760138fdc9fbf009c7ef4fe5804e3f927e8c0271fa13f3e0138fce9fc3009c7f04975804e25d2001c0270005238601388e09753009c5d44991804e2642557c027155d3b560138ed48c5f009c31748b3804e22ca102c0270409370e0138dc29d4b009c7524c6d804e31b272ec0271cb939560138e549ca7009c7294e4d804e3932005c027001500260138008801b009c0064db9804e36e2618c027186136ee0138dba9b6f009c6db4dcd804e3732707c0271c1d34c60138d30992f009c64b4c83804e320a60dc02718352e860138ba098e3009c6384951804e25425bcc02716f131ce0138c7295eb009c57a4b25804e2c92594c0271651)) (q (ReplayFast.packedGroup 6 0x2bd429c885e993b2bd43748c9ca55b09348f6520b88464ab49058ac89e771b4479d50098422402429b8ea0a55f1fc438186d11e761f92956ce0f1f694aae3bd8343068247f448552a9813a3fda937c79f24dd4a9e18f87ea9f231dec7c852a5852e26aa951c4f114dd4a86005800d11e93f8e19d877b048a3f8a8f6c53923d94a7e78289a504f60564802529da35e2a82585c77b16154a6e3bd8b0e9a0b44ec0068d04a5330d043f3529786862d7294accf111b13cfe89c909f235e28fc79f8a42a527046c2fd511f867a394c0324b8d8ef62e327d1d11f1f453c5e0048f170cf623d2948c4ab0a8a431c26f44d98a4a136274ec009001a24aa110c2210b7a126a3f0c04f00a23a72110c7030fca1fac3ab87e11f6a088279dcf3b25213ece31284251f654a4657a8aea9e77013438187571e76079458c4891809a22428d1c75b04f13a768d18e9d00a5268e25889a29d3b1d5c20e8e9ca51f1b742c28af90f754a365b48fd6a5170a6450752898b06406c3dc52878f3631247345285819a019a624c79b18914a0e2c187b6a503203468848e78a222a0a2b8c04111ce15c281ac4b1096640d293fc1cb028149f607980f504f149ee0a49256a4f30a8c1928286a4ef2e748ca5275824e3ba2939c24b05b93bce0858ef2a4e3084416c526f846e2132936d0bd02b23e92698c57f192e3a843db8c1b1a6203bc935d08f1e0949a6374830b0f7915be006856e9ce3383c3838e70a4cf4074193836a833f0aa40af819e9baf1e5c6eb5265945e08dc50c526380f201d42e94cc3848e330a913d01d244d498625584d6a4bf142452e4ab589de2ad212dc25b0985274e92889d2a4bb08c41548815208a0d9a92dc5670d92366292ccd4f128d495e05c81b6a4ab13f452e4cdf898a12fc04b8cdea4a7287c1738a34a4a31b2c1748df2a49f0a646ff524d80ce10a2925c6271f6a002c38381c6a49312ac68352478c4a10944d0524581ea17ea921c0150ac6249a920c24d011948fe065923d90be4802272c4e909ca24ea729c6270496394a8f9c24d23e548ee19c83371215410e8029042a4731b4c20e8495076e15f422b52378b52276291ac017146148ce0048f16a463125422b509ba44e383484d522f91c21efa916c65709d1274e4e98ea2a45722f42444acb88ba2b2a914d16f13a2140c4ec522785b20b5c0629224934718944d152258386014a820caf520812cee1778b3a9b03078c6c052238ada3a643d5522185f21ef290fc8090f7948762ba8fcaa3eb243c5ce8cab23ea2bc2080c10121c9486e5a98b90a4332d4c1455039a07243748be521794661bcc51a5215813a3c12909d21302ca2bd457d521383de1b5c30c815d11c21074762521182ca2bd43df4f3589563cd2907c06b0b6e367a4abc91312ad33b6370857919d948365b28b02a41703c42a54add97e62e744df8b310d7a2b72904d201200a3cd28fbca290ce628ca448c4ab013e47da2f4c89112aa0b043e481ab0bd1481e17382370581481680e8c1ca4070bd40f382d6983b091460e5201a00a32628ffc4292001443e88788cea3fb16f46af51fb879a297a899c339066e002a166cb63059a42b44b191329a4f093469351f99afe059457a495f92be1f228fbd00509bd47d62a684050a8547ce06688cf10be0b642a59005225603f4223859ea3cb267c8f281669217002448551f18232043260fc707183d44ae2bb912a9f6b108c7da51ef9eae0b7a8e9c32723a520ee37c883aa3db217c80251cd883e0032617c051185d471e8e68503238d47ae5f082dd0422073a8f4cf9700a5479e46989daa3cb07bc16d51e389620034065854a9303260402951e18bde0daa8efc70315794776117901d03e9476e0f286b8a3b3407416d4807900e31b28ebc76f002d46be8d78a84a3ab0b5c1038366a3a708a41b551d194ae142453351cf84620a8c1b251cd94a21434532501f8ef2407a7aac77d1ea9472e50a814f13f9437e86f8a5aa39305ec10d51c78a0e295286fca6b152e437c55ac49f15694716238847f0e753ece25880e71f66459400651c38ee61fdc6d34d0d8ebe15046864dd38496374a8dac24b2369470650286f3140d46fe24f8668a27b1c443ff913ca37b150c2a28445018a014a4ccc02b133146ee06582dea1b7092c31190db0306002a8dcc8151c5146de0df8052a36b072c16f51b3948a1afc52451b1877a44528d7c56314d546b654f91ab8cf6281a8d4c0cb234f16dc2a350dba1b6002a8d2c4fb14b1468e3819094a34312ac8a784daa33f061c144519d8956453c8478d39233701ac8635199847a0a8487f8763026a26928cbca6922d345a454d4e578ee61fe472b51959bda1eaa8c9ce5f10b146463d5918fa23e289a492c24312492ece3be8bb30ec546362a380cf0966150a8c5c05f050d35f62d08d7ca27f12cc89f518984920a428c3c017145d461651c8a2f0ac628aa851d0a3154d460e24f8a70a30316dc2a381010bf53ece2118fb2a2ff16a4517517d847a0a7c13b517b818602327dbca3f149a3edc52151798a8a15242de8d38a27f1d843ac829100be44fc015481f94ca207c50c42c389fe13cc53641b7858a0b0c0fe81b6a2a31e548a851778012030c8af8052a2eb1c0c3f55173956a28ca8b8ca6914ca3b5c5284abf81f22afa8b7ce8d13b145b607c808ca2d7020440d89aca2d3) (ReplayFast.packedGroup 6 0x224e11b8892903f116c40f40d5a02e0352017c7c3005d3c4e1e88f12a3ab0c9c8ea51eb847e47aa98fc76b01b141f6034907c99f7204467d4edd8ed63b724f5c76b13d5250e3b58942994b1dac65253198ede4c62773c6191dcd482e2de920aa3bb01448ee519d89aa4672889c10b222544fe258913e97271e645c94ce58a9e33926a6c8151a99131e11b84c69d3f1dac74f4d658ed63592738c04d1ce1375e3b68dd6a23f1c6c88f4fc78b763f1a0cfc22b033d467e3be919ea1db1ba48765151846e454288bd11701c5311e3ca8c46a11b1dac8464cb78ed632da83bc4a120ed34663118d18a09f1dec8274225854608927fdc4f51ff53b3e2558ece9c171de47054cd9852e33627fac23d1fe9264640689909e6f1dac79b4e558c4e3952934c80b24d14b4e30e92d2a4c315fc9304c5f853a317a81dc47b07b92ae63be8ab89dd71ddc81d4e4180da3902218c4311dd53f163bc8fc49117185c44550d78f86435a6e3c7c31b8d38be1c28e2e804f07cc0134b71846e158c3ca8b711aad208e36b8822a63b19b4522531b953a19b454a53198b52375a981c3431a091f8636787e0a3032dc48c84e938c321b5c3248e930c95426630c86d72426192a486c1631f4913963d98e1711c1067648684e510064c0c639819d1d4215e48528fef261506762728c732606200c0ce85791a221edc6da91811835067627288030eee1e140ce8ea590063a9437092830f6e186c57a81ef03d6194484c873e833b243485284e510061ddc3c382931fde4c0c0ce854d0b0a2bd460d87b905c207ac39b8e210e42086410b8291046a005c5158049141d4c5e0f58c658e7e388424d419d90061edc6e187bb18361b9c3ac84b101de1e1c3c283c30a8e367c28f8c6508ea11b40ce83fc921b139448687ef1d6208643b991fd18e64b7298ac26324de2202941d2830dc222ca989c16322f93f860ae8fe0a32f114432444e597b213928b2d19721cb4b646ab4ea9a2ca3aa2845c3cf127d34fe2fd90e50a8d1396272880f211634fc7f79311948e28f4987c67713f13aa630c86cf0c92192c8848ea8a117203c3b9908b1cad139652684e5148d459630c86cf0c92192c884816102ae3b127d3c15d164d3a4e8848dafa2ca132435c44e589ca0a8411e8daf04f63a4c2a244e5944e3e9c85284e524b3116c51f8a431bda158c98792590c321b3c3a78649072e363a987c56324b2182c5244d8f9b1e46427d3c7f71d621f4c3878fa69a7f203c28d8d3f0f194bd61e2848307f5139697a82a5148a1ddc272880f0f0a4bd415384e50a3631a269fc80f093217f42fa80f72256047403580691a7e1cfc39e86d50e414c362a680489fd719c44fe45f18462069c0d4812f1fd605b41b781f10be14bd6272880f181d3a4e2a58c2f088e3d24749859ea58f36bc2a244e589ca4bd427287f71d621dcc845d1fd0fa63e9e38892dc89cb422c5ec90a5148e290c52682a1147e158c153801709ca3e9a845d08b25772f64521508b97b2291c5ec8a4d21162f648528a3f0ac62914301925909ca283a13dc0a304f209ec86e92c6a33307bc029508b97b24c343bb8daf047a15143b180a3211609e48cc815f257536be11e84b309623c549788dae8147020c07680a2a61b42949878811261a291a572c2350ea62b9413c44e5947e25bc4e28a3b147242e451884ed0b520e9486b91910f8e251c37e882f09c94c36987881126221ddc986878aa6231e0c513851f0a9a28fc9888a450c06496652790d7142208dc92c8a4ca62330bc7a4823d04f209dc07d80a30b3e003c0088451089a05a459b8baf032e08541fe834500d60f8292cd25923213b6e24f8edaa61f310c60790a5261b0a84153930b802e289a984c455089a1cfa983c30701f6468a982c6771405463600884b3259e152a8c0c0ef01ea367c2a3846d0bf53bf668885791dfa2de4591844f230246327bbcf77097d3d060f88f4126034c0413b53039006424457a9028a04f409c3dd5301810a028a7d3ca0f1f4e289297fc32d05154bf6031806700ca341297dc4ab0aea145c26b4cbd847a32f47d252f9848232f297bc1e903d609f271bc04f00a210742bb8e3723194a8600492a0a5eb1fec42c52f3825e3c52978c12f005521ce3b683cd10e5486611e9218a5df0a842e2823d1f494bb65d78a22a5d715347eb52e99b222892973ca5b0de62982972d0b315294b8e53586f314e14b860f481ef06d54b7e255857f1b854a0e3759282a5834b043f552dd8686075a96dc23d05214b664a38d8d1fad4b5e11d893aa5ab0ccc19a890a997f158c65f4d4fa16e353a969c6ed02b6193a968ca3f1a462842967c47908512f065e087bea59b058c89252cb8ef60d043f652c980d6004420f80cf0a954b1e0f780ef00a54b160af917ca587200442c52c18aea4aca7e3c8011f8d389638c8e249c6f44ac71b8542a2ef02fc2a34ff7a18e3fda0e3c1c722ee0192773c581200a2abc77381e30d69268621189a0a52f1dec3f48219252d4afe57681e506314476154911ca3e729bc7eb8a229a631fc46984fb5867e018c79ac4b323e51f8630c8fb484431c0c36787e104421cd264ccf3519314af60b290051a0d4aee0778318a573105402952b7888e152a95ac7030d9e4ac2903c795240d4ace64c8f05020e431a958c61921aa1ad4264864e9fa30cf458b8fd10eb6)))) (q (q (ReplayFast.packedGroup 6 0x1f2c78888d11ed319542744f1196d22e7474889d29d5335640ce8175183228826d9c56316d22e7441a8cda924b058c3268fe11ec60ebc4924d6d8ffe35b48fe8da125aa42fa6b6c7ff0fd247f496a4d59833a292a638c6e10c963c349084c179fc23e92608c7f121222bd48138aea843f186410f419d97b205d40ce4ae596d22e7446c8d5915c921b63ee906f231506760ce886d21c236cc5d78a1090db06742df85bd10da06742de85bf2652017c59b48798f2a42743d3486d8ee61e246b6924083b343846d98bae82eb07641f38a6d153228dc60885b70b66242c43c81750c06182c5488a9f031b205411486cf0e0e1cda0bac5b5154e1e6c11b8a99216e353c488894718e616d455385b70b66242c2d08aa505ce127c62488d1156a297411b879b109a22044a9890103ee27a44c98815045212646ed873f0de21c1c35e87d1153e1eb434c856b0ada06b40d988411d4621b41e880950cb2099c0c6817498230f9c51b8a6d10f231cc788487987ce292a403d009162d0f9e0ec83e7100e3d7c43c4b05855e1e3243cca47049e180c3058879148a3aa452448798b6616dc3058601049e21e458286cf14912c1628d880f0f1a12645c3873f0c96002c0f4819b02cd21e63018a44900f07641f385b5100e291c43c8c73153521e64098a69093e42945198a9d0f3608dc426888105ce02546088262900f07641f385b50b6616dc2d088791476289c4098b050af231c4403928114622de4337844f218228a2582ca2b11d2435c7b48a29079a13bc8258235160921e60ec83e70b6a168460b8c7310f1430628d85ff06ae1e32582c777054a4bfa43cc8050af21eec12787b703e60c4c07a8237214a31b436890eb160a21e424f886710fa2ad451e48798a3621e2582cb0514cd305e0ec83e70b6e16cc2da85a11ebe305a2f8c2af0be239aa60bca3f093e08dc852824f149a1e54433884d10fa250455a8fa303ae1af451e8b87901e126460b4991844e1cda1f3c1d913222e1c86083e7148d43065c38a691466459454d4b8797b22e1c5134d8f89921ad25c3cb870c061d0c1278d8f18da200c7f792349b1f093c522925914992e1e30587730b7a16fc95587fb170e363c1f3cc7107ce36725c3ca35170e23a26c7c7730ff6363c30590c106661f9c38d8aa1253a4392860c009001a002c5ae924321c9363e8608b871dd1277e3a787430e92093c27685632322363c7838947003e363441789df09d14aae2df85bd255536ae39e8dab0e6d4aae3b992ab03ad26460ec85a113222a0c534898b146613b424f8237148e4c9c54e90a50f363124432886711da254c4a38b75264a31cc8b48f4b15354c9e52387730b7a16fc3fd826b06664c9a994c77325570d04920499183b24aac4c84b8786662e1a993c7e715a60a9414352bd8ac63f5a958c7fb18854aae3b88c73255628e485c8a2b145e46149588a3b1bda32ec4618b63109a1ddc1528c0b046a3ef2958c5bd0b7e4a0c47452ab849e4aac4088fef002d4aae2de85bf25060a94198918aa5071dcc19992409dd300240068ee893231dc44c852418fee42fe38887e6923f0024006800b123d3ba60058014932326447748a3918da28c44018fef0ce227da7f5c6190d9e4352774c9911dd2093c52680171e5f200c7f74ee983b226442df85bd0ee629340eb8341162d3a963fb8fee98db200c7528f2f25052c167f78fea9323289c51f849f16e2290a2f4c4a7079e344a0ecc19d216e2a6485f9241160a18043018a910c162a7c9558aa70d9e205451b852713222a941738749046e29b44f48993049e0764440888516c6251c2f48f6d22622cec18f802f1ea615ac5048adf054608c40ea836718420db407a805283b318043018a910c162a7c9558aa70d9e28dc2938991154a0b9c11b8a6d00ba230c6c6888d128e0762582d241217e06746368a9112a20674552819d14da42dc51b8237093e1e54426888111860b9c6368a9125621b3c02ec0951162017413341d992aa28dc1738795046e27a44c9824f0a4e1ea48988b3b1eda17a42b58ea31ea607645828ee8a563067453690b7146e08dc24f879510ca25544268941153227a44c98a9f25624af4553532183de194295ec2e70f2a1ea459d89631eda1b1c3628ea2a56342fc9208815033a4482636d241217e067451b92b1101a31b277ec913109531b677e8c6ca56308dc85b8aa50f2a0b9c536849f109a22044618095116218ec13352ab8d9e1ff438187eb0e6a1acc9588499221144863bd92ab0fd142fe0ce8a6d146e2a6485b824f26421804301860b15222a7c9208f110f46448436b8823257a005c32483b902c22bd485f4f11950e3c445525321833a29b451b93212481309624a8c24a64b025c2b284c0a64342dc9905323812e1302990ca87093e2dc498fcc7315494af65528e93152149060ce8a4a81b7128406d4893849e224a06ac00f01a93c4e3b88f12a0fb172c98f4ff5821641f25c9c76b172534663be8d189e170bf47fa4c89901242446db902892a320344a88c8916f1084638987730ff21f942da861f0b721f9c08580611e16020410886bb21aa11247214f4b9d1a3d2a06dc01b01b5405e7468ae09a1f1e646874ebf8f3a3afa2f4c79b0bd111a627b84688eab1dac3aa45f1902a17c26e3c4ab257933560669240859b371c16648738f86335227ac4f510e5) (q (ReplayFast.packedGroup 6 0x146c1ee8d16a50b029c3ba8d751b11349e0e186d50d69020612590aa802b029c64e80810eba188c30f8015019a233c414854b185e01b420a8d269053033441488ce8103029c3ba928523c6020295bce2d1b3e38ae0278e2aa50b029c3ba8d7501021c2c9ac86610a960f6c94240818102029c3ba8339124d349e2cf81cf01fa349a8f1c18526ad46ee23c84751a3141ae0df82dc90534adc4144d75896212cc8b54927a6b60184566866286af1e5c34b89571ae9020664e8f35014e1dd400a80810e164d5c33083db030a019a00ac6210c46185c1bc8923124e0054015802d125223d42b185a90b321dbc3788d1a8103029c3ba91bb102202041258c8d0016032c16c878706ae0432040c811193a3cd40538775010245ac258906b185e4cbc9ad800d07ae08a43868daaa377029c3ba91e3049632348dd800b0e02032c16c935f009e03f46cf535f824604328f1cc9d1e6a029c3ba808122d612c4835935f0716478c2a5870d018a198c2cf820908aa113439c506b8a861514065935b071600b2040cf35217e41ac3808e0f010226b406290e317054d7e64e8c2f014e1dd4333866100561c3456984b1039e032c9ae8e2d05b54d7611f8b1aa2d700ac0168666a0d73cd485f8971001a002c016906b22d546ee3318183026e46ec807535b8cce2b4c330535988f211d433053578cc611f433352e7a5ce29629aac47507f5029e48680a7180b146c60253538066100a9a8c41908ad4d3e30d861d00c94d3630d861d00cd30ce3bb8ce287cf093461940a7921a1dfc05383e6a69712442d9873d045e0d4489585faa69317c4982cc69260a295a9a3cdf51861029e5ec80a6a68b16cc2db91648be300d42f84101820217ea982d30515194d0e3ad875703923732053c0a72317291c51e866f1489459691992a10cfa247a89fc23303c207ac16b4d3f901e3fba4f9c013194d113e3678619183d029e486880f0eee3fb45dd844f0b6616dc4928337227e029c4f9444f921a203c3bb8fed089e4594036849120ba11e469f85770af644ac618873f03d219445948389077d45964868be3089e203c3bb8fed22ca0cdc49251658eee3cd489f89f2924b247c135867724650f9e1f389249ed7204c7b58325054a17841b691650412462a9a0c61903862abc35c533f848a1ddc1538ce900c20a2a99ec22b02c24cee01a81a8a673442499bd1a90c921124029495f8f1e257a99ad109235127ce651824521e2186c4f951a98c9a07c432450bfa0de032c79a91b500c541be034806b217d113e065806906722f2208ec8050af2344483780430606406c2278b230bf646a408e533386561fa2944c229065a4a22971d2e314d1029e12680cd00120234053927095c3263c4f28ae0a663261c4ee8ae096870abc5a1532f80d601a4065806323c6073c22391d8a65b089c0bd81a6994718746515271a4e20b725cdc2e117354cae39f8735041a08ca993c6bf143d4a763d58df3253a1afc84f4e4f8496393a59bcb3700c22eba98fc1cf05b533e62a58cf90a894bfe09d829097f7091419b8bfaa5ab1efc22b901a814f03e405352bd83e60c72947d28f20dd4aae015828ca5130db41b380f5023d4a061d9864896ab2d543d54b3f967e283292cc42321de1522486c77f00b62434921c7771e230a945e2490d921a3c428fcd0d719ad47ae2e4863e987730ec605516d84661ce21acc49f06b13ed62df8fb498db1b8c6e7490d921a31b288fc04d1df705945944ea99ea2014c06291ea9c2f4004491490d8efe016c11f82a10eee3f843c5851f121a35667f286e31c2d335630c86d723f2192a636ca471e221dfc02d911f0de231b47548cd515161dcc8e187f70fa647f42df856e99ab1bc43798efb150a1b3c3f0864b183e1acc35a856f03c6032c6ac90950966093466a916d1c253aa63bf805b1e22447c6368a3f149a284475489c912e613b43b8849f149e16a437e878f0de6292430c821f1b660e5c4688cdb09d2230c32b893b04722132916d1fd16b9335e02f824519ad447e788877f00b6447c4aa8a4318da29346cd8ea9149d484642f81cea2cb1ddc1228288a23f28fc7888d8d1422290c63692bd1499435e2df8565867e1fa2088c5650222173a860c8311a4533a63bb824519d12f1e3bb8bc69a6734cc464506fa5121eda765d06f049a033476550bf884a478a837c71b0392447c31284250d753c463bf805b1e2232764018c9d1f9d3c465268f11149e28fc522877f00b60acc521906f148d42661268e1310be2f5c0464bc98eee09141458bc9052141be24f878f09da3c4c4b989c9074a302c6cd82031131409e1458291054e0622804c7cb0f8e0c7c3788e52961318945844f118efe016c754c77323861fdc8fe8ea90b7e075a754c7f706763ac266ac069019615142a584471c5a30bc2cf82dd01f633546ac84290026073a6acc4250396018a492cf5f02ea28420cec7950f362aa20bac80f1775016e0ba819d14da42dc54c8a3714422a1c555849f1d522a9c851879b00b61804301860b15222a7c84c8aa50ac636cc45a88d1245a1f1a02dc19d1d522a9c51b8aab02ea28846ac90a3150e42dc7888c730f3629b424f8a99154a158c14e8fe115ca23444a98ab50f964c6452e831f153e0a1c30c86cf124a016a788ca6d15562a6485b8a91263e127c3cd8f13150e27a44c983a50f8e) (ReplayFast.packedGroup 6 0x342c8bc4ff78b7a16d41048f350faa1f7c6d585bf260a089c48fc26b0ce6247a79ac5bf0b7a12ac9308edf20023cd41da8ca320e13cd610485bf0b7a0cec1229147260934de950866d04d5342e2de80c501f2152493891ff08510716125800b038a436416b48f58a3a251a40dc22124911a6e2df85bd23fe002c314466b819233e226cc7490d350826255820909b215d42da8b7f1592038c6ec810707ba018433544d984121c4c30f88f50ef212ac26c8dd9222e482c69b44d984121c4c30f88f50ef208842df89a909b2435a104c7790956082440d86170ec61de43848d0b0fd9206e10488f50ef212ac40d85750a863ce495987fd0fd1206e10487790956206c8fa91410e122faa40dc709103615fc2be854d0442143c10488f50ef212ac3f287ed0ffe3cd47fb932f25520d048e6900ea65f451491f8e7b17953fde25582091e6a4cbc7fb4f358ef201ac79a532f8ef21fb41a0817f201e11d42cc4ff784121de43f688f5044212ac2a581071fed4ab6310862300c5206e25582090a863ce41108d068413206c38485b50b7e16f48078209200a15f4111849b1b561ce43ee81e7030e086a104c5bf0b7a1c2480782210b6a1de447a84d907ba16641049249078238fc225873889b312ac3108c4517d6453c1c184d8a47f2e7489c8a4c989b19ec4fb4b258ef21c7c0be8663189a166240dc7790b7a16fc40d8617164a0ed486b50f9a33a43e28abd157145d2c0619e92ad00c923d658088f486f31de4310837891eb23d43bc8b0b0676091438e923f19ad4c7e24d8738a6072a7c54886bf1549371e33c867b13f52c962da85bf0b7a1de411086172352193486b935b1b8e059c8ff8b2502fa4212580c5bf0b7a1de466b871f030e2c043315261844216d492451658cf62802110d0330441435e2de85bf1f6942ae0be85989e6b1fb40838cf90a960e2c5f54c4d8c420f72580c5990c4240ea4d6c7090fa508861108773095642ac626861f0e262c0446490f1135a109499481da989b12ac11090ab0ee64a0c15382a1189a185c4648fdb22d53136941822109563cd479c90d7189a16f42df90f522ca013c2be8ecf234244ec3c19284a2cb0f047fc91ff0e3e3d52626c77323ea45043108c4d0ec5435e79c84ab044242ac3b990f10c423fe48a0857d0b7a16fc800907180ca335a79ac2a1054e088479a90710f06443c94290d70b7e459286bc221250a443c3b984ab24121fa4028804d260541c625582210ee6135c26e90710afa3d5c12490d70b7a16fc004918d86823e5286bd18d0fa53cd615082210ee60cec1228f350f06443c86b928519ad3cd6255926109ae41c48f68f34a50b0d0480f52838ee61fdc3c350ab848e42aa8e6cca9239a46ec92642218fee0882908c24523d92426300860b11922422904c4ab24112c4e1238b1290db16f42df886ca3ff16f42df800ca3eb0e0c8a050f7801200340144fc99e723f2435b49259346485403242219fde1dcc49288ff0b7e47f411091c319ad088649288ff0b6a40cc11093049f933ce428086ba924b24943b991fc924b40cc87b8fc91fde1dcc96e87e90b7e249287bd0f720661dcc3889241041636aa87bc4ab0aea4bec2da90f6a2f312ac8bc8f04a21f16f45ff50e18666407a7edc3b5194d3f267e487fb0ee647f49418b43193a1dcc19882a513853f263fd85bf066a3ac238bc7171f913ed61ee935a9c1705fc1538f00988b4d641c5935a8fdf152c2a180f1259100560538775002a382c03585bf067e032c86b8c451bb2395c3f78f6b04960b6495b82fd26bd3dae065833f0b7e01a40358fb5124612c411f8545256e30bc98f4e0b802a029c3ba87f7238647f464ec709201d206e009800b07ba1c7c40d4c878e3e01941eb8bea91eb0cf470543798e3a0f6c3304015814e005447a86210c46187c1bc80cb0216478a1bccbd906f2327405388f50c3e188c310875f002a171c8708c8708f611c423f80cd221e16644918c2f02fe08cc6bd80270e710de605388f50c2e188400a85b31ed64cfc1bc934507ba1c34716c1870b31255e7158e2d23fd17764ab86a086f3029c3ba801511ea17741bc85b30c2e187c31186210ebe146c3c2878b100a47d432d802d201e033480092711dbe10a42018fdb1c5547d620083fb00520c5c80048f597b223d28f1c06900c609344915099991a002a6a8c78f1aa21f1a494c1e1039d23d600a80a70eea047447a8c8d0016042c49e48f5814e1dd400a811d193a35d49ae90990e02101c6939095018a23d42db892891eb249c47a900ea133029c00a8ff50eea0474493909922d600242ec83e6a1331dd408e800d0b8e1c342f1880f0bba1cf22a0c541072924a6085892922d610940738e2d160d24a608590989247484416f48f58e2e072435d83e7084a00b2414c00922d5178e10682090cc517762ee85e30f09176610782130cc50de62ea85d90f09047623d847f0cc100560538775002a04748f1875d0c42188c30f8617101e1e1428d8379168623d4414806500c6459247ac0670e164d2c79a4379901e1dd43c2851b0f0e047430f90d30c2e188c310875f0eba4a1441483dd06f200ac494892311ea16643b786f123ea254c66887c8a50b203c08e806d00ce1c2c2488f3520ba0a0c67451e3a65e029c942877523c54cbe94290ef21e14a1600a80a70eea203c94280130f0a))) (q (q (ReplayFast.packedGroup 6 0x4004126833d05b210a424a8449227a38aa016c5bf0b7a0404110806f07760eb40768da100be002c950802d0cda060c13540ed81da01be03785bf0b7a0404448818123fe017c005802d21ee060c1fe849500a612140e8420982ca19420e8c4ab0d3644ba0c1c7090b3106060378891020206049a78c31184d060603788910b7e040408f8221136616f42d08d31095606042a690050a6e088c0c181d10ffe0ccc182836a83a31dec11e912f06820a2c5bf838f052600cc1fe848303a22f0c5438aa50b9a352489c41d1926224e45ce88f12272224a0c0c06f1e0a12ac0c0914f225e02841c9806483030cf411f877b05160a44138820f05ad01be2df85bd0202088403783bb03023684950866d193a09aa0c0c06f01db04041d6806501431dec1a08181048e0a42037c5bf0b7a16840808221095601bc6d091ff0ade002c3c489b5005a43dc1fe8483092a10a4660893911e217342a68549014203b4782406f8b7a0404255806f269e193463691a9200a3c147ab8f030a9210a400981670b7a40142558f051eae1524214801304120744388834122a508267ab8af280df1c441048581200a088c03781b98ffe0ccc39b802720d101be2558101041214dc11090051496060c1118711202a1dec1a0817b22a601bc0dc81e716fe068c03287390ebe0fd41ca4183838e1fbc6b7818300c9082638885bd0202088425580a104123c140268f0301da1524214801307260e2c57981d11eaa47243ff822906662afa8e4ca4b0e220d0480a9153844e47226a2c1f303e235124d4c5bf0b7a189c005871b13513f9e0138fe6a22f1dec772507580d6108c65450438c2e46a27eac475071633e2724c04f0832018c0674e3782ba3f52719c7570fd138568aa8b0a965706ac26c469d8c2e38ca26cc4d90d3910c62e48b2b086107167a881c49b1f0e2c7244d6d887a10dc2e64b7f868241d2586caa1147249bc511491f9542181454948938b9a2a223f7c3d707291f7e1a0828b20ea0ac2104c04f076e02820e3c6210c460192080c7ef02021c0c58682090fbe0884255857516fe38dc3fe8ac901c645343f292c112161d5c8a086cf038d1fbe0808703161a1fbc30c86cf0fc22cf435a864b0e72081c26447ef8442082408087df0e0612ac3f7806b229a16042be8e0f09361cd43ff8a4a8fdf088410481010fbe4abc5528703161a28dc2558d8f0a9a1604802857d1c1e247c211920b0fde1adc3ab8a21035635b47d8831f1125247e48f890a9b1f04043ef8b0d252108263ef8101095608242ba8b7f1592038c2a1841d0e061ff48a687e50eae385494886cf038e363a70acd2720852b66065881a84131f7c0808703161a492456c82090c321b3c3f0821f223e385432586b523be48040e384c895b312ac035914d0b0240142be8e0f0382126c39c81e103d607a456c8d4500c508269248b0d02021c0c3ef92910b02401470782090fdf0704255806d08461fbc03386b703b602742649152841304043ef8b0d2522160470790050412445c69b514d81c6150c2a2841d017e383c8a6524982021c0c58692490c321b3c3f08b3d0c961ad439c84c9044e267a924d0d92491445e08087030fbe445c3f6875722bd4a4625580e322824a4288bc4ab222e082c8a092b30b0215f4707931ea49308248e6ca59228f19e45464d8f9b1e192a586c1010fbe1c0c8218b0d1a4d435e30c91a88143028478245e98c1a17a23efc1010fbe3a1e3818f908fbf088408085bd0b6a1c0c10487df1b423a1c54c4fd99e720f0435b844b03a53a1e52e86770cde282454882270c321b3c59e873899af436433986750c321b3c5db89fa911b3b2c40dc77b19ad1f7e10491788b4f1adc0f0873883a7081c39c410183a61f7c96184ab0fbe074c2ba85430b4e1ff408084911a724acc74341018ffa2dfc2ba81008b4f12ac3ef81d30aea2dfc2a180cb0ef60914585833b08f23f62242c1650dca19420e9c221239a074c3bd8d6c83a7082411091cd14ba2a648a381d321ae16048028ff718620594328919d224a19dc50441d3844247348a382092492143c85b8a9f154a2a643058a5d0fbe12ac18a881b0a9a160480284850166152c3378a911862056c33b8a09045a058432881f51a7201b40e94485946e288411b8791150e27a44c99131230225044a584a7111a23c48a881b1036620742d38ac1090a1732930d111200949263ef87f125bd38661158e18a2230cec88851f5845a057c0d448fd890623f28e6c2090fbe45e48dec7ff10b145e652386731479451e40d900506761f7c888c77b048a2c2c42f87110e1e032c66b481b9036435e11084ab21ad43e64478c47144d206e25587df0a8a150c062881b09563ce488891bd1862056e30e815b0c954366336867314ad435e87c881a9e6b2ea402987bf03de192a48fc223263d1f7e2da85bd0fbe15f424d90050b02088410485bf123e242c52e8a990e22088c39c8c311e69247e10485b50b7a1f7c2be849b200a160448f8711044636ac39c87dd1862079c10d817b2029247e2df85bd123d342e3bd8b128fbf1f7c11085b5095643e468347df841208846858ff70b7e08842de8d0b121616d425587df1946492476f83b5200201927fbcff714b941c63378a989fef2a6479ac66f1521342e79a8ff70fbf1f7c3ea875b0eae16d42de84ab167a1cd43718c31018a) (ReplayFast.packedGroup 6 0x33c8a592290ac6336c3c88dbf1f321e9c6b682f08b4f43648e641e7805a060c0f342b9830600b415c853fa2f2016a15cca4b005a2aac29f82b903a114fe2de853f0c5200b47e885a10306079c5558931125e087486f85a7019d18a63ab824d269d169e2d0849f22961e446d9453f83063fdc0c18315a02a0ae6122817b0571079e53681b994d219cc528418383061c443bc81b883071de401685a103ce0c546468c8704862aac51f8a4b0ed6061c827818305260f147bd8bc2890b1c4419e80cd07ce2f841038f51092a1ce4013844920010c562de8b25062a2a441c9cec714050c566e3914285ab29b45358a6714de1e4487d41e78ef2079c6468c87030e0d048c4424d802200b419e80cd049a2c5c4ab927083cf00b43bc8aab0b7a2c940f382d506822c5c8a2876b03a224c4497849f173a3cfc48f8b0c85ab29b4110ca6703eb19ec4fe41e78ef20cf41228f948373061c842416ba1ea329a0accad305a904063b0853f0fc6438a067ca8314ca2ad452a402d820200b42da87fd243900b60168703037216048028e0f019e1ffc0ac40cf805a1c0c067816b0ef60d0c3f6416b805a04040b581b90e0640142c08e0f03ae123c21185a6837300b43818f91095600b40678703229a05ac56481d682d7033c01687032595033e0168e87019d05661178736819f16fc2de81d7005a05ac0168b8d0956033c080802d24721c0c3ea85c502b20eb40328243013a136c8bd8e0f00a6088c733415989561714765810109be4854492914f190e363a067c02d02b2033c0b5d0050a6e39c20acc10102b20eb41dd82210b7e16f40168da10012002c4be92a0819f00b40678b8c82b71cc410386b4819f16fc080802d02b20eb40908d31019e0c543ea84ab02d6079c0ad416b8442040401692391c1e014c8af875f0fbd05662df85bd044200b438180cf02b2160480289a91dce14dc70792471ce21adc6d0805f21ee13240f081a31e2d05662df85bd03ae05645c6802c82b316fc2de81d70fba34c406783150b7e040401692390e0605640dc8e0f00a6492c0de915f03ea18648a9816a83cf030c7a641b9805a033c25584df229e026c212815ba22e01920acc4ab0e62088c9258fb300a6019404d84de819f16fc2de888d005901be008866a805b01bc01681010956056c2c090050afa033c1dd83ad09aa44443bd823d225e3f9c97b81590e121c3c31490cb25fd05663bd810109564b2c3f687392232123c68240cf82b640142c0806f019e30c410440cf83ce0404037815b0afa40142c0802d09561dec89780cf0e121c443878d0506861fa4394838f07f60ff4268803302be4492067c23d0ef615f42c0810109564b2c3f683431a0a033c699809d2022086c141929e819f160425592c9091e15f48028ca9019e4bf47ea81b902b20ff426891250065079e0ad9005005a44420c0c1e90e71056e037802d020212ac2a1854502b60eec69c806b030246740f3877b1a86440463b823d225e04d413e41e7a33a12ac08085431a7211d48aa83bb0ef2346482b901122b608f414189a4830312ac01685431c2a056e255806f005a15142a192151122056c38487110e1e2b649598181266e187430d8e49249906063bd823d225e0a441c9813b0c51056e016815b25662bfa037c02d237a040403783b7075a0eec0168221095606040f3870922aa1c4438785430a96160489d80850cd6446497e877b20f60fd60bb829083cf0604080806f076e0eec1108d31005a12ac0f3854d0b021dec96587ed22320fd20f3c06f030234c408083bb044200b425585430a8a34e405989b30ef6456c18f8a4d1496079c34d8931148e43e424241e78436074449890f914210606037802d0956056c8aa92610a85056e0168b0a80df00b48de81e7030200b408084ab00de1604802857d112630c40ad91a90ca2186c0f492fd0cd61c3c24787388cd719ac682489380de15340168d3104421dec44987ed0e1226cc525869b12622e7489c89b59526239e3368a9a9127079c037854d0afa16040c082211a6200b408084ab06860fd668289b307ea292c0e8821b0d37291c66084858cda286a1fad23f1261086e0bf901083cf00b4930806e8373123c9aa4181805a03b638892ca810b4054076406f993200b6080802d0b7a16fc00480850e223b7c0378181076e423c80091a10186014c1118d451ccd01be01685bd0b7e0024042806f03034014111810107761c443bd83411a66061c2cc821b07de079c39c40898cda239a037c0851dbe04041db85bd0b7e00b40048711211e01bc0618053044602243ff873d07f24682076ca91153219c450440898b7a16fc0168009020202141db908f0186014c111808900de088476f871123420fe439e87d50fbd0216016808501da090c90a809d200a3f9c10440ed844200b404289b30b7a16fc00487110022003c2d08d3101da15342c09005160230c41118e4b0ca21ce439b8161090606043ff81b903a339ec5e141b9926224e45ce88f12322224a076c1010e22004400784ab00de3c1404d914f186210a43288051092a41340b34085805a12ac0428243242a02748b140858b7a16fc01680090e2202142c09005044606e40764181950e288451b8f07154903b62de85bf005a0024110877b04921f7a042c02d0b7a16fc0048f05010a1dec8c68d3280df00446988101019a)) (q (ReplayFast.packedGroup 6 0x3ae436805b0b6a448443680eb10da24943c485bf1241224e0b08b288e27016c2da800d00161c4a3c4c8930f4625f4725886d005a249402d85b5134a1dec2df88e91dd2003402f800b04d61c4c4848761051a0a4c76e82370f120a7c33a9232934b21b402d85b518f525f6436897c81d7016c2da849123fa1c3c39a873d0eb207b489585fb0a86151407592b893331b14363883c92fb016c2da89578ef60cec3f44921801a0024005892092570a6c4fc4893924a21b4449877b0b7e48b2449c9571126249402d892b176a33b469b492b92ae016c2bc89250b6a443c49580091a2231dc2a38b231b3d255e02d85b511261fa42bc8107219a2c8c907492ba21e224c8fc892580b616d4436877b06821fa238fc7790e3e1f92449c75900b616d42bc8dc290db1ff402d47e38ef64b6a3efc7570c9516fe3bd85bf1b491f5e388848482030fcc2cc405b805a016c08089ad014d1c661c583dc8e27002467c8ca90012392421440ed819633e2064c6e50e71016e01680c90fae03b402d87790e26187c43684230fc503b63eb80c9005a2aac07681010fbe21b438c842311263ec419887e1124a24ac3ae903f1c4a1af45238957178624c45ce89b5147e21e40f3495785263c52495c4230e3200b483a8ac90a9630bc0618e0f1d2d2496211861f0fc5224e21187570eb2268435d9075001e0732436c0c90202224c08080ed01921dec96e886c91270cc440d486d8e061fb240dc7ff22e91f8e4d086bb0c86198a3efc0c902024aba3ebc0c901da04043eb877b06763ec485f881a8faf032407681010fae0cec1228fb11c1a426c40d8af5083a032c2a347d78eb21d6c94790410fae38323eec1c30d6d03260648101237916f6198877917210dde41e861106ed08263bc87090ffe1f92064c0c9149507463848b0a819321b43f1810103a21f7401687df01da127c064820900d6224c523866d0cea29144fc802d0b7a058c6178f4922f9224e24f876b148e290c5248a271422182c5b8420995562f0c1498e4b0ef60714104823d1fc20a2c3bd834320e600249554209948e42743b59191128229243058314838b4c7452340c98fba127c43687e3020207443ef876b005a2aac49881c5173a291c79f80c900d608242a685630b7a223633a8a00841300b45ce8f3f047a2da472580ed020220e441987a714861c3c04783970d7a36cc96682090eba4d34617808d0466030c39c848d0b3d03260168b9d1e7e392c0768101148636cc3ae861b0c3a33e449580c91d390826446875d269a15142a180c3082a30c41048052911b44bc326815d21dd16f611e829f1ec64b343ae85bc83a31f743ef87e3005a2aac436909d01da1c243bd81010fda0d0c8078e4b111a1c6c842818521de34bc8c88b9f03a1223607687090ef604043f68343201e0de488d802d1e7e251c6c68be510722f0c0478293111a0744448900b1b8e2912448c623134922361bc911b208d21b63ef8a4c8fc700b43ef80ed02022c2c19d82450e121c3c40d8f6b01961f8c16f92b705fa04c409b813f16522dac14f9014900f058c32847e381960cfc16c47df8202359c07681010ef62c7c58792dc8f3f078c0e7471b82fe421234dc0cb127a248a335ca5d07462a42076c10101d918a63368a688b7b431c2a2456f96520584029453f8f3e18146894101805a16f42df81010a7e3274053453f8b7e16f4080800b23fe00242b7802d1dd2368429f8b5d10361dec47481d724360cc43c489991ac914fe08085bd0b7e31cc0eb4101820218a401680a70ee614fa314c62902021c6c7c84629805a2aac0808ecb0b4218a485b805b0cd61f745218a27149a291c24f87df0cda1a6c50889df16e11f7e5268a430307158c0c147dd805a28fa34dc66d178619d4149869a8cd7040479d866a8fab08dc74f453f8c3e14fa335c71b0fe2201a314c1010c3e1de429fc71b1eb9040608087111f2108561b3836d203a41140f980f50635060e498893916d237e2080c5bd005a1c4408080a70ee649043fb8215041635dc2cc8dab07e631f2080c183005a040402d90b71556168429f8629147e19ac7d48293148e19b433a869b948a27e4113816302f60682335ce4b126224e47bd88f1148e48a45248b69177a127c30588d9148619ac2b18cfc8cd707dc96b8a388c5300b429f81830202016c85b8aab0e2228fc24f81c503a23ea4149886d09090716498892f173a291c0e28a85146a287c7a38aa0838b392c3058b0d038a15062b191908a7f1c443f884858ef64a6218aca2724de28420f3c66d1461071650c926f145d040652581e7030604040e2831487cf19b4549424d94d219b453341c5890a16fc2de934f18da447c0e28ea8820300b455585bf0b7a28fc08081d11f520a4c4368fe2820300b42d08aab030642dc51f81e707c607dc498892f12722da410e88f11d7a48a452181010ac6336c2e68d6d159504060c190b71fa200b42d08aab147e24bc10e8ebd078a079c54d866d152616f4314833d02021dec12280a1049a0a44032820f075e150416f43b3879e2b6a0f3c02d0306079c29f42b9950619cc52a41e79496079c15c823f067a0acc0168c11049e060c55585bd0b42169c3358fa905263f8434d83e705ae0b7c9a780651ea214e459e86e307664d4234dc20f16d519ae24f8931125e24e45f28b69173a08744788bbd21be) (ReplayFast.packedGroup 6 0x3ba425784ad00c613f40ae8bdf14b93ba627f82c309d641fc92a4ee78c9619240b283bd00a53b362c584da9d9707c40b44d018ec23bc2622c7a71551301e603910b14d9301e885925e959b26e43d448459f021564680471786520b5a259c3290011090e25984b100c5019e30b8f6280cb019c0d2845308aa090c154806502f20554136c2310341090e04e84af09bd08ae3be8b531b910196115806380c60192115c067095a18847ff41a5855239948228acc80cf0aa43af875b0482090c8b581a51742019c1da8453136221b4136871680cf1d6c12182410ebe45ac3b082a90462019c22484550fde137c136933a80cf2e840d28845046226c43ad824304821d7c8b587610552411402991f5006a0f5c3f78661188a1c8c115406580ce0194004422b86de040c10a41a59d9609b4120875b0ec2027c04e861f055245ac38b81a500a608ac0d4803507ae1fbc35186608e2f114c1d68053006a301a0d2c75b0c3e1c5c3b084491f1e0e543f7865f006a0692765c61f1d9a3b9c3ad87171f563b2a773c2a904f24474013845309bd3b363ac8761095e12b48b3815522d53b2e88e87011f1d3b1e29284e09d5302fc2a44e9f8da6125c39a4e9da03a0ca41b54e978efa05fc48a4e718e1a1c2c0044e678bf617e424c8522922b187c48a4e638ede13a472bc4fd09e62942725c61f1c9939265528d51154d391640090e09c7b145478f4e27948e389633a89f89a2b24bc5b1893111ae345270bc4a1197114060018501225d37163cd87a11233293c0168a4086e7207425183730985086e1a0834304360022346c68d0a5d20163b88918870b1ddc7f6871b1c1609143918c3309d61d6c3b0875f118a28446e282471fda289c3cd82350c9619240b0839707060ed41c28ec5157228fc0538a49148e2904379860b0eda12849438f770b4a2d744028a429c2b1f1c10187ca8b9f13dc2e74e0d89fe2f0a6fcc6190dae37763db86491b9f11444594bab86860022485c7bb0b1e3b523e7c9f9049e291451f814f093e2eac96844cd9b72133481047cd88a6135a3a0c7cf0e821f32135cead071a199a005c30f0f7100266a4890b1b1e09ac00492330cf64a843be8d8f04d6185c0054dc38d8e0bb46f94da58ad636863628d989b3f35b425f48af8a2a22ba6c7c0092466352433a890a90531e747b241d78dae18647a740098012075a36ec2ff2625017e36e87be8053153c2508b6e8017002c0068828801308c4006800b001200a402f82a3034d359e6c69076987b146461e4d4997b2075a6a2c80f1807145c6014d438a3622ba389c71317b92bae3708aea9a6f2d9498c4d3389ee2f0a698c80b1c4d3446253861111b134165388563155133f611e8f6287470e8c7968a7c874336ac1d0905c81b71e6406d87c699db1d6c3ac809f1f9932a618486e100492c16409851b1609325e01380fd0c4a325a64cc02701fa18943278c9788a20e148ed8052991b3ecc70b4c67805a29047438a789877275401689f0968b145c7b94b1b854200aa1d0c49b00a208ca13dcbbd005a2c02088c04d0b3500ae941817500561dd45a28a430b52293a015c77502ea2d145218775168a21540159283074235c4275827b149a093c4e48973148a293c51f878f0ede2c6c2e7811113c6251c4aa8d990f563d2c36482f0966f06147804b1b91d62d8c3c78c3a84f709ec3ba8b4510aa319c4d3ca4503b327e433e8a3c838f188c95681c700ce403a015c2a110aa076413d89a7166e4ab411e8f01030a00ac2568b1a990f398c5544b37854221540ec827b134e1dd411e8b37051a1c2c0c2802b07b62faa13dc23d1c1507660ba82a10742277c00a92830eea2d140ec81750a9a1dd4150823d0742277c00a8b4504f64b1a63dc49f14c931de2d68ebc9823460c0168bd6922f0f74828806d122d2ef67228aa8960329d453e86bf14f10e8e52f83a31525245e385905c90ab21541508fe090ab185c3ba885500222eec4078bbd186a2c0448b851e96032eec40788550e462c025ebc49f1bb92ef65dd88550c2e447c44583b5095a014c3248ad7013e1e0c26f802716d708f413c4b5d949a156451f485590aa2eea592c5e318f9215640788030c2e1dd48b58abb04861d8c25989df0fee39cc766849d168a215484486f1175e116c18f8a4f0f9a293445a8a3e90ab0f1440788030c2e1dd48b58abb04861d8c25987f71ce63b3424e8b4508b62ebc18f8a4f0ede21543e54b0d80da08ca580c6170c921dd461a8e3d075e147a263c4c7144d2bfe42f8bd705b12bce3cb879914f12b66125906a959b45640294acb843a3fea564c16500a51ca626e84030eba12bc394891712992afe0a1826893bf30b453e8a890a9e29ba4dac7750f0d0fc61f883dc93534d6421449a58a7e2a8a4bec617181a2ae41978acc924b0f5c1d783fc9243014c5d48dce8b8f1254245870b08a61ce22e1c5c3005a171a0cfc19f00a5122e1ec848b07f921b6822908700a51c7e239847f0bf91c4e28c8f6087431dd41d0466b847e09e47f2809f03e2014a2dfcc970e461efa2dac5590091084651b84c7144106d60da869e81d713c451f405b8cd629b2016c0eb0ee6016c2da87f90fca00b4053910f0e3e00541088e570b7e1c4c5698acd0eba199a075c0eb10da016c2da877b0e061f92484c6d5136e1cda474c1ed03e60daa3c4c1650c95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c268da905f16413bb621191329dab127c27888d2929f13c424f894f1f5104f6004871502793aee3a9850309813ace5f28f369d5b013402882a902be4c044364e7d88aa0da41b380f703da014a72cc7570ebe0a3409d8fa4830713dc0c1407d8f3601f2070c0e101d2173a6e7c9530f952be66e7830115f236e43db4dcf8f76164c76a4d8389de16a42b18cdb11862da46c68b6311da251c3e58e1512b6225c3d54c2b98560982493c10b124d2db65b68fd68ccb12ac80284d709b6423c1db86649af72a0c6bace7d1515318e3af8d8318c532b66568519006a1dd46ba42b79ce216620b6c2a7056e05b46484d75854e05fc15b8c911d5a05b60f4816c9ae3146c7b34d55805a293a4cec36f06ce040c4ce4cad854e35c2641c17f0b31318e310862300c5316607c81ef04ea0c4a611cc23005a00a48694c4394921e5c5274c2380522bd67238af515412fbe16e9271039d2bce5798aa30f3a29fa5dcca11052a27e25daca3f147a14244d34b179372464257ac79d14f9269e51f8a1120da29024b4c08f259924362d28dd68a8329346f68a3f0a82290a47cc40b203122263b78a4e90071dc454647cf846e219a3a1c5eb1aa9066e5f7836e82031b4435a406f80a201342cb92688053066c401806f0da204047e790290f760b8479787770f0e1e1414984eb134e2c5c4b480290f8643ac47c87430ede1f0c00b8a0f217228ac65689c512de28bc2d4809504d222044448b63043a21344698b751c2a3af411c837315811d0e3a18af4861b01ac034872080533cbc401810120521ddc3c3806f18361eec1868b1712d2269c1498fcf0dd21b440cd8a4f005a1f5c2f38233121a36743e78a43142227e451f8a27148208dc0a780288f9f1f3c546413f976a04fc3eb8baa95eb2bd430280d914692c5e4d388030eee1e1c1498f2f00de306c08087bb061a0b848148fcf033628f45228b170cfa2cfe4fb823713e92c5e33e89fd1dda27d24d3c8030eee1e14797806f183604043dd830d033614644d345e38cfa284a046c08d00c5071e7388c23001104fe58b8fed163d04064018fef027e01bc37481010e4e306c07d80f110061dd44da82a50466178c3ae875f0c42071a57acf091435040640187770f0e0a9c08049a58fce042c3f248b38012170c38887d28f9f286c5188771046e1f3a3d0c33506d50406080813f8336200c6218a45148e19c44fc410191661d1c3a9806f0da21ba457a8027183603c43bb88030f0e04fc2f387a103361e1407d80f71b72320c373851f121a39cc2e08b49167e147c275831f0506040437887250fa2255441789a509d12d2651d8237144922ce03786d10dd2009c60d80f10eee200c3c3813f0f421e1407d80f71b722bd40cd8c830a9a1b9c28f88b3121b1f5c3848cd318c6002408587e69167147c5eb85e7052639cc2e088f9121a22cc59fcb4907e62cfc39e4b4998b22cfc3308beb0eba071e04681c6967f043473848b389d60c7c14181010de21c9445989a5878a3cf48018666921b24343b78a8a921b3acc3b78b3f144922ce45989a5147522ce4598d2491f33abc91a410182021cf209fc24505b20ce416e8d7b050639c409f866291671d245a447a190062ee22f3d037146a1e8453c42ad855a09e2037c77700de200c3db87b901fa1e1c3c288b300a607ac39f85e718ca14641f98ebb121a199c14087631a2e35d2037c8030f6e1ee407e87570eba1e14459805311c2406c0f5873f0e6e38842f38c650a32401c1f98ebb121a101c738870d255a396403748b390061e1c07e8051261216342c8844d06aa4cac7b588f90625066e40186e11166373c3ab87870f6e1ee407e81eb06aa014c228844d0ca2066c9954dcf8dc2200c6ee4b5b9b9e1eda459c6e110061cfc45986e110061cfc3ab87850f6e1ee42f3930901fa319402983f9264122ce64788b28ff71dcc3fd8b5aa0eb1fa419a8008a0e701a494448598fae21621aec73906ba1cd2835ca070d7e280a467c455004e233a820c29913e935566db830b1aa921663bd88591f8e4102834c589243d3ffe30f8ffea09b0ee401a480d901a1ef2820c5b9001137066e085a9005a28927d3c0130c3a3e9a81fc6171f493aee3db8ebb0f71262681f830f06222ea44c4503f8fe640fa4c4cdb7131140fe3dc87bb0dda36da04cc09900c540be3768788a0430fbc84b4fed8b723fb2808c47f0b85402e3b987f90f09075e591845103ad3fb62dd800898030f748288c009af33fb46bc90470546293a800ca950cf229827f6c77d02fe188433383d714c22a547f6817f0efa1884331866707ae3fbc153872b1fef00d46484fed8cf22a9a7f2c2451fbf36ec1484ead8026188c7564fd585322a9c5278fd190223fba4f9d3570cce3ab487a89f29f9b004c00792f10c953ec6382870700113eae08182909f2b08fc16e4f8f8cda2a927bec66d15393dee3ae8f738d6a11e435c4f33866e3cca1a2c06b00da0d127b5c0151e5e16527b2cb4719613d866b389549eab160405348cf85b2480c07880528137026c03140e381c6233c0314819903237da7a7c61718ea192c2298fde9e9b49f408f4b8389622e0a7a4c1cb24e53cee37e832116053c5e2a98f7d1bc13c5640a92929d8718347614d8f866a0ccc6c74f07895e12b4031875d1e070eec8174ef187ae0eb41fd4ee989fe49525efc2c309fe) (q (ReplayFast.packedGroup 6 0x4c0c706892f12722f945b1821d11e24234580802d177a348433d827a841b33dc3be8b1b13ce083461e91b2841b200c88084f90f4629ac00a849f1f5e2c04461821d041a2ef470191b28cbf316c019809d0d7a1e8c24c8c7f0cbe4c0c5c3851b101e3d9c0048403020a424c1e1465f8b4212641e287a318b600ac3be86bd0ed613fc32f87350ffa38345de90a9125e2d8c10e87cb09d20c7c25282911602061c2db800898ff126462d8033013a1e8c35e8c7f2606197c39a88152365197e3d18c5b00561df437887090cbe2ef48548291063e48347064c7f8932146c4078f67080631fc2fa4c5b8d360a8c8d9469b8492411a239c7a307c611cc5e1802b02fe1e8c0158293006a2df48d944738efa1dbc3c7892f16c62c0c3e3831f1f3e1a6c5228473140630ae1518ff696ef00d45be469b848a1a6a239c77f0ede2914518802f2436279a1a6d0d9228d07e60d2911d01f6167a0cbc2a3206a33dc3d1802d177a42a43b48c5b0de21c8422c847f08f2429427c8d211b3625544ac8be511e23a340cb87770a864c0c2a68c2b19822f0c6a8899513ce07e40ef80e10876339a0cbcc5b0de21e8c0168bbd19ee0a8c3b48d9b12aa2f9427c872108e611f411886bd105220449818c2b19822fdc4f3823d17222ddc1a68277032e100464e81a50a41327620083fd076e148262dc769046200b43d186bd1fa24c0c4148739102a439c67b851109061e8c5de82a3185634845fb8495091e0d1c62d8cc113ce08f482281a5109e3ab493e805298b714443d18bbd215224bc49c8be516c608744788dbf1c2a173413d84410d7e44847b68a9698571e8c8928bbc95971e8c40193030fab0b9c3ea48298e6e388439048038f4620a4015906b049e172c565802d0ee6316c4018b0096872a3435f8a9695971e8c5de8829049e172c8eb48298eee2d0c8d9480399ee154c4f382e7046e0acc252880310522fdc61e804914d520a611b88290d7e26ac54b8acb110120a62528a8f151a3fec3b8882911a1200e6ce89e70bce30ac8c0814f1005316e35e80210052475c5de40218fee4a1438489ad17461cd41a184711939001e0108bbb054a001c9a44bbb90222eea4adcfb920291a26344852e91c7005c88048c193ba2a3c36289870d8e1e8c5e18be50f2233dc6df8ccd127223c4497821d16c61af413d895b1f062ef424187ff18b511762d488e3005a2ef213dc76b151e1b14363879113ba261c3d18dbf008233344608f830912117422f908d04f53e0e4ee8a8f0f4617342a98b01005a2ef44c68d9a9d5f20547388fc1225d2e663be8b90804320543ba8b991d5e00845fb4eaf94d605d44f3877507c617c42798f11220113ce83587a30056127c2798a8f0d8a1b1c3c889dd130e2254173823716022bdc024802d110222142b68bbd1d5e2b7c4698f531f050cd619a9058a25f39c400482290e6d449633c83e30f464364546895b00560a4c5228ff784623fda4adc4fb1a421dbc67b878f178624bc49c8be516c623c46df895b225e0e6c8924cf799ee2a02897cd2109f62f0c220876f0f1e24bc5b187c70ad2449437b8679151d44963b7878f09f62f0c4978b631c2a44868628a8f0d962b82862c6c70d7e4cc2690c5a9214233de35f8a8494d729ac35f8a6697ef296c35f8a5696a720444da4347865a0cbc004402b805646cc015906b052a279c14d930305261af41a38bae93cf4c9c50d4347865a0cbc0048811136a2d043bb823d068d00ae14986bd14160a5414d8a23149a4c0c11e802b10221ddc5fb912116a60d1e8928d2119ee0d1c85e89e70692123426884d3218a115a892c777005608f4028926ca243282c14d9303052a4bb288dc815208a0da41b3811b223308bc02951179fda1faa888c48f0e69380e3ff87090656380a753c7571d4d1e8608c87a0a21f24544848642a1df2d94415509ba202426a474c22f11d21cfa0b6ce0b21de091c11e803502d944065ec8a269193187c4644b998a2e2e627b3c5171ecd17162e28062a1f7030c0464d778a3235da87cc12f02cd43de2d485d0a1df09247054b619bae25544818b61127d431e67e92cd1fc21fce30d8062827f1fcc09f45e7a18e179a875c17f0efa092414850e3847a09f26f8c3a91be21222870c33121bf0a8c1b350cf98421b845bc8ee30f7a05846db4e5b9cb60574068413f8ef604fa866c56d0127024c65250cb9f5224c45ce856b129e10fc6cc498592fa2612863c02d21d5427604a8ca4a1374a2c51b5097817602321f4c3e507d212fa843c0d10ec53d2e3c78f4a90f31e8c43c4d158f2e345283dd0b5253932360168c8c9fb31c1c7ec4f3b8efe00ba2f4c7710bd12ace3b58ab298ef1e6c79d420d8ede31da0adc20d02b5392e06391e29c6b1c047254ac58ede38d2257c02d219d0926562809c81a312b4124409d848e0342031c09d00c503060608062817702ec03140c7818e018a066c0cd00c5022e0458062810f021c0314249895e018a041c08300c50346124806280230044068400f801e0342836c1570341417e53e85a3151140de7888a3e9fb709247ed806295772aec6428062982f0a8460b4879a30a21e451f48c98efa232477280629d673acc4a340c38186018a80ccfe1013209e20cec19d1bda28e2803c77d0cc52ace24f84f115663ea2801c0091e6709147994f6b85c22c1a797c0f706d5) (ReplayFast.packedGroup 6 0x29c21bbc02d155200545538a710a063cdc4988e2d005a2aa400a8aa71a0a29c45b48b9d0f560ddc772c2591d750dde0168015154e29c45548aa31a0a2e743d386c71336149c61d85030ed630445b484bf11b210fc1bb4ead9c2642fa754c23d217539b64798c789c5b2da45ce8b3b0e964c924c2c2491309381607385c30a8537f635e8c269b1f182411d884c990f3b2464387ab1551357e12180fd01f23aa4212808c98f331e451d4d4383de03e402943ab813a0eaa690cec9002a06724aec95d1bed34361dc840299f713240368e2e99f336c427683970b9a4bd475e4cf7a3ae339a57fc61910461b5c6d786491c5e0ee41d7806d09922ef2394c2450e52100c7ab848f15fe3ccc677c339001133ae1e283fe99cf2f645274c9d91821ad263ccd5714492fde35e87ac97771ddc8788245190a03440e58bbd1ef62eea5f7c61f226d2f3e08c8e9c97832bb47a44bbd8d6a1ae423c8426977738ac5d3c2d706720cdc0044b9b90262e9a5a1c775168642125c3c21b1b912dae75e912911a12d0e28c907f077603440978c749683185c5db48918ebe188c310806311212c46310862300c52c261e284f2960b29042a98a4c96031ddc1228b0909561ddc8788ee501c603347998549165e00248898d0c95970d1c8cf800894d71c0435a49e78c5639843368e971539270e4e192710a8a152423b80089387032c58844fd89fa32c24adcf5715fd081687f8165040a2daa48cc5a30b522462460c5d91a6a1ce245fc8bf100736e41878802917f396c45f8ba9013e0c4426f864721c522fe46088bf17821fce30e87f29183396c26f88bf877a48ba401cdb902ca200c87148b3876a193a401cdb902ca164c5d484d50c9e4b4c3f947fb8b4602a42e7404580a21bac02245659fda159400447f98c9a194430e861b18621b9417b80c117dd1afe2af883c8be322046914485811633aa0a6c7e5090a3fb2083d00b020e0d041a180091fda1fe43b98d5e820f041c0a645059eba445a0a6c0290a2e13ac016814d0a09146e04a8a628a0b1fe4677414d85260a8415289a6820f1fe48e18fed1d61038630f90f101a21e048dd9133127900ae23e8720800f46cc08387a301c24c0c40880070056279c0a6851719ee200c88082a50eee3fbc1929073138505363d180e116824c0a015c7a301c22eec98140078f4603849818bbb14d61e8c0709303020e029c58085591846279c0a68bbd0a0a33dc00386bf012a146c8809253046e2d54752802a8a371dcc40891c31fda4cca282c7a301c24c0c0a68bbd0ee6279c53581071022172c56591010ff6470c19593330e1e22cc0cbc109179105364f387c3032e33dc5a1876d0f4603849818107014e2c04535814d1022308c35e851b0de21cd4241850518f2359c477451b9ec21f1a0cbc7a301c24c0c0cb8b050be1065e83587a301c24c0c003810710221af4019867d17ee12645c3851b19f61cd47368720829b1e8c0709303020e05345de8197014e16b458041978f4603849818197000a33da0cbc7a3029a16a45de414d8f4600b4580814d032e168c67b41978f4603840029302829b1e8c07093030b422d0c0a68cf7000e33ec3378bf6829b1e8c01685a3160103865a190d9029a1e8c4ad8bbd1a4233dc27b83e31686041c5e788c1202a19b41188a8f13ba4b943638dd708ba256414988f1032e0b843d280e1132a173c56f810f117e0d942448459068d065e3d18107029a40545a1866d12b62ef467b8d21151e375c4a98b9d21521eac2a981971601256e0a68cf71686041c6ce8bcf11821af43d1802d0ffe2bd4580855309ee168c15d8bc3202a256c14982310906123c2e68d8f11da2e6c1b342bb8b46154c4988939173a23c43d581df11ae1dac27b84a501c2498c46c8531199a0aec83c4c7f902a08c41a6414d820e053480a434d89321cfa0a6c107029a12641a68bf698b7157c7024b43820e2d0a0a6c231102a05324d5c7fd06c7369c7f687e4866b046440a872d092e3a72106c5bb0669041e3d186bd020e0f8c10691b3187a41ac1b189aa987b30341188c830c4236f24d5c67f2605230636486c5151d197e23d84750a8513ce3b78dfc88e715641ac420d841a0d8e5ec91b2841b1e8c3848bbd1ce21c3438586f1020e4c0c27d867908e5041e3be86bd17ee316c083806b0e16444462e848f0e7208341b18eaf23650d8e3d19303005633dc27b8bc3126224bc5ce8b6306c62ef401687ff1602154c89c43638f461f0c3c78c0b102e0c7c1b18ea6841b041c3858bf70d7a444440891b2820f2fdc62d877d0f46041c31083d717d64d6c3848bbd0ede083458d84f3002e4404122833905160a948d944f38066350a22ec4f717b6366a106c7a307ae1df45f58709177a4c0c3788c5b005638340198931125e2da45b18d9b1c6233dc18f8979115e0e5c53588b123662e444f3410797ee08340838e711c5a0022083cc5b00661e8c835810713ce197c61e930308ba22bc535867b09e628c222ec7a318b600ac8358cf71e6e24c48d98bf308ba1afc4d58a3488bb33dc27f87a308ba230261ecd432202200c67b465f9a2e0ce472544f99c1a2d945624107820e0a748d941078f462c6c9818d17013a316c015877d05160c7c0858343020e2ef47ad8b01048633e213dce7100c21662106c3c517ee1e8c62d802b20d6197c67b84f9041a))) (q (q (ReplayFast.packedGroup 6 0x1c4e5ce8795005a15045398e07000a0b9c3d58e6f025a26ec3d189df14f20a6430c897f173a1e5417387ab137e110435e8537111e2fcc11b8b3115ba07741de83b5199a2ef442b8f228a8300b40028b9d0f2a0b9c3d58e6f025a26ec14c82e705662e745af89830f2a1eac2af876b137e110435e8537111e2fcc11b8b310286077441e81271e8a2362162c88f138e1a3c16241278a5a20fc0939150825b00b45ce879505ce1e8c0968a730f5615043ff8b048a8318ac5ce89bf000e1c0c35e888f0e260c7c90381ab0d6a1d5c2a047138ef61f9a162d083058904b63158b9d05ce0acc4df8b5f000e1c0c7c88a42800b00140968b9d137e001c44786bd0e2504a60ee905b025115062a087e48e271dcc08387f711fe1c0c2a0c7e7063e042c90385c3035611dc35b412d825a00b4002c00519cd073608e8926825b07340028b9d05ce1e8c0968a7f190e3e1428b8a70825b4ac408387770fee3a943c3829314862fcc598814318a208dc0968537173a1e5417387a313f22c1452487ad0d8a2fd435e8f1d1dc63444157c771148d07360028d9719cd00162a081cd0a2e2fcc1738237101e00143898a450f1a0a4c59882630286023c1574713839a00145f98d3f21fa27e2002c1cd000a1502157c517166a1d5c3ac8ecd1651073695d85410a6e223c5ce879505ce1e8c11b8e07137e1eac35e84410a9a07343158713028600740ee8ee30ca2314442087d510d603640c582af02a62c140938f29211d1c4e0e68b9d0f2a0b9c3d5854d05662d7c2a08bf3046e364c133808f1026224c1498713049e3c141da8bd9177228f43bb809d070a16a4523889d879a2d82409c1cd0a820b9c5ce82b316be224c4098bd91491224e5ec8a409027087c1da84ab102507360e68bd9148907365ce82e705662d7c2a081cd148220444498143029e0abc4ff489397e60b9c6c98295113907365ce89bf000e1e5417387ab0a9a1af42a08bf3046e0acc2558fb31126099c04784df09b614641e08f391fb2450402780511c0a3b3c073847f18c207347e44893973a26fc3ca82e70f560fb434284411c0e0acc5af8537111e08dc00e81491082209443d885d24ad204e30c83aa8a832fcc5ce82e7046e093c40980a711262d4c2a08f471502185c4df86bd0c96050c57382668a8315044088b9d112618ac40980a705ce1e8c5cd861f20f52e6e40980a7173a18ac449877505ce1e8c15989bf20f61af43808b9a96a7224c2a08813014e1dd45ce82e70f460acc4df86bd16a618ac83d861f0e0220445cdd10f0d692d4e5ce82e7137e1af40538bf314ce185c32581431b260a4c5a948939ebe150640987c3173a1e8c12782b30a8228fc0538bf305ce08dc4078cc9136921fe173823704c62cc412780952395204e5f98b9d05ce08dc43f8a631482224c4098af7113b3fbc4ff48938f46277c6ab487f906a2f6451f483596d215647eb47d58eda2f6452346398c3e29aa29bc9c90a6e2f644f442af9cd60abc1188519267518d63028ec08a6f00ec01b805500ae00e429b933117e62e744df82990c722cc229bc53713a2015c02a803b006e00e45f98b9d0f2a0b9c11b82b30c6a275425589bf0f561af42a6883509be0a641dd8b31139a050c3ea864a906b023c13381430c96194430c919c8fab185c33989da8c6b12945ce89bf0ed61e5411b88d90c021af414c8bf31f162cc229bd28d17e6158c2ac89d913aa1f544f4809505ce08dc13184b7014e1dd414a89bd17362722094c635025113861dd851509ba13843ae854d17ee193a29ac3ad1a3e13721bbc02d19ce0dda257c6170efa303455c817f1fbd0dde2578377225605843728651072e00b42ba8a71154e3a642a6894e86ef12bc639802d154e3a642a68a8b113a0ddc802889302c2185c3288a9d077613163398a6086ef00b45548a710a063bd44988b9d06ee31e48ca816305c245f21bbcb9d16d200b45388aa9048a13143d582e106ed13160168aa90e9642a425f861910fd12be639802d154e2aa474c854d141a20d4545889d1aaa24c45b484c50e9637b485482450c32113c3f090610672032c85f91b50b4214d429b9211095e29c48538ca515660e5c04783c5072a0232262c02d1d3231cc5548aa7141a20d4545889d1aaa24c45ce854d0f560b8478c8a71098a09141bbc377089e1f8483083391d5913165458aa70a061dac881823d149e0a747f08279011e13143ab903e9e3300b441a8aa7141a227477dc6750cfe3c626aacbc31dea143433a8f1914e12276639802d15162a9c5548e990a9a30c477d8581128e22745384835805a283455388351aaa00b46398fd1155120d60168aa7106a3fde33a8a9c9fab033416e4fd19d321534016912b0aea15dc40a822f0dca29c439b873f1c4212642f78a610a0e2f0c4988b9d18f20cd493380089f8319d45064893a00a16044494efb805a3f0241ac617225615ec77d44c595162aa45538ef5194a24c43a58b69173a20d42624fc18d7a1b3c86987a69f730d1c0114f9f85322a9a74cc02d1d3228947ea8f8399ce283414b8aa69d3300b474c8f6d99ce2a9a74cc02d1d32058c7b0c29b14193a661498cf5005a009c3288451208a293a267c4d5099e0812639c02d18e6293a1bbc02d21a600541bb8aa9154e29c42818d0515460acc4cd852718762da45ce87a70f561b14178802d1d32) (ReplayFast.packedGroup 6 0x14b60c5899f09c3187c3678a6a8887110c4ee8df910162722222c82309c240bc36b86491b5e2bfc22291091b7248ba270ccd52425110e01482c18cf627a20e0c61f0e021b4435a86b30e6e1cd44848207088608cc5bc8d30837b07946db412999ce2a9c0948619036d04a60de812914762894017893119ce2a9c14c8e0c837b06f41608ce7154e3a5c5db931a837b0b046738aa70a5a187c38086b5037a267c3258e60837b14b430f82c10e021acc20e86b51c3e09b47d9904509c208bc0e081bd04860024889914d020a35aa270c52d0c3e0b0438086b504da3ecc6738aa7212a138404c8e610262192a270c7010c3e4254359841d1f6608f4270924b0a83090c87d452d941a339c7fb8aa689c3014c82280bf022a03fa25dc6190f11113e11e8ff284db0ddc13643f1823217bc7d890d0858b2a2c2818a70825304a4160c6cf04db2a5467389e7154d04a66738129154d07760e182dc825306dc1bb87e1089e04a48308245083a0ca491341b793ce2a520a9c2a91895052e28a875917d105160298ee117cd04a63c08c8c824f1c8c1c18e3a805f2fcc160802f024e3e0c5fa8bf305ce08dc160802f024e3e0c131808f000a2a9c50692a5152a21ac0a28ed1049e1dac00b801d028614dc5ce87950252052c41e883f11b2054c3d68559036d054e16286cc8297093c2ae87ad0d7a052c77d8a0c82532fcc1738237058200bc0938f8304c6023c0028aa7141a4a9454a824f0ed6005c4358143173a1e5409481530f5a15ac0dbca7109c22ada0a9c6c518a22a8a0a5d12d14e104a6160802f17e600145538127141a4a9454a82e7046e21ac0a28ed10ed600740a18537173a1e5466681290f5a1af43258601252904a6435801d17e60b04002802f154e049c5068ed10a6e209442e884110f6093c3b580170b960b9c11b8f8304c60514447879511ca1f5492b4127858200bc093814b149d049e093818b058200bc435801d0a6e223c5ce879505ce08dc1598a8b16be26fc3d581dd0882209442e812882970b040178005154e0a6411b8795000a0b04435802f17e60b9c1318b9d02862a9c0a982310295054e0478c7f1ae61af43d6854d012a29c42708515152a3e247388f7c829700d42a0412797e62fd4160802f000a3e7a017c12702961dac5ce879505ce02e43d58bf3049e41f473d80d9005e12ea093c14b173a1e5417387ab17e6062c927814b0ed62e744df879505ce1eac220886b03ba007429b888f046e209442e8127025349d4094414b800a02e4525412990d62e744df81dd0f2a0b9c3d584410a6e0074420887b107a21a4412885d111e08dc0a98bb124ad02e60a580b90ed603640c58127173a1e5417387ab0ed603640c589bf088221ac0ee801d0a6e223c5f9823705323804412883d025221744348bb124ea054a094cb9d137e1e5417387ab088221ac0ee801d0a6e223c5f982370532380441288410d9a217443d927a81732e74002814b137e1e5417387ab088221ac0ee86bd003a050c1608537111e08dc5438f471c0e29b4420887b07e22824094823104da236415181a9006a3cc45488149176202e40db426da1ce0a8c0bf826c87e3050c127818b029e005c5488ee321cd052e43582c1000a14dc3ca82e7046e23fc29686bf21d22e740a1814f15222fcc57b8a6d052a098c04784e114ba3804487814b085a21643d6854d0aba10cc53d8f2b1e0a0ed41f88c51153e10a44dd8c310c8219dc54c8d170efa030c8d38fb49377192c771860115321bcc34b48598d7a1b147bf414b829e2a440a585cb003a050c5ce83cb10b223943d68d110d99216676189c71532118454f46bf800a14b447f87a3049e0acc504881505462162296c5cb17e62e743ca82e70f5600bc14c84bb9bfe1dac3ca82370a6e21ac00e8b9d05ce1eac4df8441025223640ee85cb17e6098c25d812711c900be4358b9d137e07743ca82e70f5611043b5801d0a6e223c5f98237254a3cec14b8c4704c637fc366802f097614b2093c86b173a26fc0ee879505ce1eac220801d0a6e049c35f48ff892220544358143000a2e743ca82e7137e1eac35e854d1c421cd4117870508fe001c78a88ff0ca2014c1dc8e2891ff124440a88ff1c42194411783bd1dc23c5402948ff8dca30c47708f148fab006c2b584bb0faa20f2296c52d11c92166118834706da216408c8c7f001200d4996468f8922388439e8e23004e02b2017cb9d137e00144478795046e2364017868f240d21ae5f9823705ce21aa05cc82510ba14b405c486b9f1a364a093cb9d0f2a0b9c3d5855f137e110429b888f046e049c09488d88fab3c9c46c42c18faa21ac5ce879505ce1eac4df84410d7a04b43fe802d000a14dc4478237149625cc520876b11b2180447f82c514921ad40d589bb254e0b024ddc23705ce1e5409687fd173a26fc435800514961dac29b87ab088225cc0168a4111b20b145248b8d1fd90b163ca86130d8e0b1247fc7030e1229247c38a4690d700b42528a4090b30d9c7b782149027264c56143338fce1f941998fec829b1dec0a6420d841a3aba3eac12d0f1b1ff442c47878c322bba3b9c4a51f0d1c4e23b8e2f0c9d18561188541854606a2096c12d005a00145f98b9d0f2a0b9c3d18237137e1eac35e854d13be26ec737876b0a821c4c14c8b3104c6050c7718a771f0e023c24e861515f9)) (q (ReplayFast.packedGroup 6 0x44f459190488acb1594405862f05f20b840148a370f361db411b8edb14d9070640581c08acb202c0148c950c06181454c8a9f03831b447f881c08a6f16b4239452d8c9a0e0c59340318ad63a3a00cc037003220dc0184037806e19044f4451d8ef201ca284c2f91a61110e498892f173a2d8c6f98caf1c6109ae3b586f10e4a02b42ff85a109d62f6c3e341918dc22de483440b98922388c2fa40798eba09aa03bcb5b16b101d624c8cb31fda35cc63f82310e1e002408c87a1004e17ea039c7fd1356369c387856480af3c1c78f40558fe6137a021c16319e900ee17c875b0086233c3dc40398182014a01bc9c909fe00dc4ec8509032201d403c851c806f015401c8057006e00ec03b89bd088602e44c289db054614b44f68231102a308463f8073042902e603b89bd0546273401a867313c205fc5be4073888601cc4e08077137a0c7c1928331068e27144f880b912a6258c11888151c421b3c4f2452d888601dc4de8673139a1b8463f444380ae015401d803700724cc42218077137a19e433689cd04922782221c0390076015402b8037266201dc4de82a300ae015401d80370072411c22145098b4616a461d40738a5a274427f8077137a064403980750a122774966808f01622fb449c8fa88a1301dc4de805700aa00ec01b80390a1114b603b89bd00ae015401d803700720c3c9988509a0ae110e33689da861f0a7c863419183222722160c7970f9506460c882991381064660c8077137a08c4149819113c205fc1158c91202600d20c8c9f100ee26f41498191058227b43c7823d13b2144402b8055007600dc01c830f0ac62744863866d26610c3e0c889d9052601dc4de926311da2e7433687ab13ba0b845c542c18462317c184880b18aa0dbc197906483230a644e089c900ee26f402b8055007600dc01c8231102a06440f889db0cda27740b18c21217907c6385822a832301dc4de82311ae6273401a8673192627820c0c245123501de02a803900ae00dc01d807713b6190433a89e8826702542848c6a80ef272401c80570076015401b8bd913d20c3c0c08bd913d201dc3af818b0cfe27340c88133194e0ebc04e41918302270403b86bf18ea27b41dd824513a2271465b85371261060611e807682df0eb426b407780ee05bc4f480390076015402b8037061d05be0b78c23007200ec02a8057006e01dc9988ae10cfa27346b8802913b227b486281911aee14b44e840778cce27a4014885513da270432384430cce27a432382c10286174c0c081f100ed191e14989b5032320444e4407790aa1dd430b818b00ee01cc0c8817113e507c643a88f103e2361c4e445d3805227b43ba861700ee01cc03a80790f86041c38492831b2e30ec4ec8663052613ac2a981710c8e174a333cf2503031df40c0451d8ba21474477418182de0b040c086d713d2185c330870913e21e240c0816f05821b5c30b86670cc21bc4097870913e200e402b803b00aa00dc570879702e21c2c3d789e8907f4b840b347af93a2050c3d785ad13aa090c3b147af89e21dac03b80730f8e25544388be503220aac14989c12432272236bcc231ae200a43ea8e9b13b227b43d789d08c8f351c0c841818efa0f5c160861702de062c36b89e9184635c4014885513b227b43ea89d10f5e198c5bd812f0c8e40840c081668f5f158c276849f0c2e1bc438487af13e11f566bb8b430e463a5236bc6d71d2a30c430b83bb07ae0b040c5878913e235bc0978ca70132034426f879581e202323c4c78909d614544ec85a91d1a0a6c5fc8e0c8f1341fc25580d113aa057409789c1210a0a5c37884f88daf05bc1eb83d90c2e0b046368429078a062c4e886d713da1b84324839720421e244e082970f2a014c0f481ef0e7e2c6440489f1246e2aca3cac3d9078a01340b39099025e35bc4f88ab3129e16842d6854d22ee27523c4c6e118da05940ae8f0d18e2014c04c8b1913aa1e544f885ad15651b5e30b82c118da0f5c0a1807700e61b5c4e0816502ba014c04c87951f5224dc4978bad16c606440b887888f2b0a4c13c830713911e261eb8617210a35bc3788e7113e202ec562808d0486275236bc6170582050c03b8073052e32dc49b892f175a2d8c0c88171210a35bc37889f119a238c2160c64113d219ec4ee803900ae00ec02a803702de2b8432089e90582270436b89ed0f22185c5948ee318ea1af433f89cd0776274465b8931173a14dc4e287a90f4e2724170854d0ab2158c4ea89d9018a126478a82d9138616cc3ac89268daf19044f486bf8072015c01d8055006e1554187464197b22722296c4ed0ac637ac931444380e601d46b88f67139a274404a8509016221445b485371f02271400a89d485830b0458d89e8858300e402b803b00aa00dc160830f8cf64cc2160c2c1011e13fc03980751e9e0a4c60a42c1858227b413e830f062219ec33f89dd139a185c49042c1853613fc0b7803900ae00ec02a803715c21e4413e82e112861af4771800683e313ac4ec89f10b5245ba0b7c16f03e227a20b7c9c902de187c33d867f13ba2734367823d18da2d6477184bb208a014c1d7815d01323fca0f8cb1b02df05bc0f8846113b907c64e081f11392110c4f6891502e20b044378537138a19ec78889e88583053c03b8073052a06420f8c775058105be30f818b133e14b40b781f114d5) (ReplayFast.packedGroup 6 0x227c7ce41478fee2e8a010c9a702da4aec2b18147005a224c3c987a70d7a00824d3c9a70fee05b20a3cabd09d6315495d8563028d269e60782a1157a0a4c0b684b7256213ac01687a308ce269a55ecd9702d9119e3fb819682db339c3b78bd902d90e1612287770f961f1c18f86f11b22394c367821f0c32315c35a8abd011607245e4437f8df631ca0b6cce7096e0dfc44980a7002a2c6c8808017070a05b21bfc9732576339c3d184b71a42158c29384a10b4a32541598b1716c6227c3e587c71c2a14bc2988467057e21bc426869106fe246c307881c962f4aec3d184b71a42158c3bb88c312821eac58b82e1047a326a64ad2bb19ce169425087a3096e34842b187772202323412288c312821eac1708c951422326e1508279011e3bbc2604c95a576230c83b4c8d96c6227c3e58c8d0f8d32462d28b630f9638544b08898991b385429784671131321e175887881e703cc0914c7d8052317a06dc76f11a220bc5b48955106613041ce80da938325544e0895898f3031c16c4c739c2a21ba0b6c16d014d30a670781c3185131c6490886888bf117c294922a875727cc5bd83b5075531ae3788b631589049e30b8e0b181a2ae4093809c98bf2f645264c358a323bac019838e96a7146461a4197820e065c5a949ad825e06221d0c1070e1226b45d883a0956301a419f89229197186c55842418482232a62cc6e3232d30563af8c1498ab2f646034c47812e263261dc76f01b130a635b80cd0846400a5a9c77716a5305630d80cd2479301e52185a90b46339c016889296a71fa43f2833f0e1e2d4a5fcc20111312fde70e8e7514752fd6151869a8eff1dfc4d940d58b2236e42bf901b01aa2b625f4c75d09b50f661ec848f080115ae384856b20b90d8e7648af506c62fa45e7d343222d191e3138646975b43442488497179e00224e0cd8d105e27024ddc76f1375211e04d8bac8757185c3ea8b0d0755065e19d884708fe4ca40cb8fe297d31e8c764833b13712f9e11f8eb4976301b403485c2862303ec18882788323185c6148190901b185c75b864a8d7f2de440641918dc2202c4458b7903221afa5d6c0c1011923e60d881ad11f12eae097828c929b22b4424428d848e0a323e9ce590ec50e3e1dd83ff080611bc1c7894d1d050e863fb87d3074211c482e48bb8eee08fc0e59086882322ec2084b9b993621a25cbc5911b721ed498b462f8b262ea43174b8f95c20a2a266c4cd01a12e36036870f22d90446028811097170904311876296fb018c26d47158c3e1c5435d4b5b80da01a47da4b538eee170c00491231d611fbe31087ee9687164437383b72461267660d87bd1b7208bc4ce4b0d8efa03440c2807889374cac6328b0d093527c61de89f090ab28f450889f90cee21545234b3594aa19dc5414b05809a03240f48b2895df297c544850d0a4e417c8a5908d0e120f148444aed959242f2570c34117552b7e3ae902301a12b7662c864e95ab19d44fd4ac3830a0a32560c3bd08ad2a9e31386b88e371df438d40479e0e011a535c163053e35624f8c6e30ca1263e4cd898b0de6263a4f7cf5124e121d6074887481db27bc07684ab20de109431280e7200a070c89a81f31ab927be0768013019627b603482450672248a4f4c1c323b1279e00387a693cb032c034885f05b2248c6af831c81db032c0769201048a0ce442f40ed81da0914255810b23da277407340ed8956091403580ed021647b40738429009e032c16f8e4b026e423c70984df169e09c414349e1954a2ec454849dd81960b6442f841d236a357c02949d99946372c72549d58956372c84749d38c3618747ea49d1848603342a447eb8ffe0cc43f549cd8d8e1b1443449c9950e428c2d1802d14f5271e21c88f89177209c45d49c58fea0cac01d49c191e233e2376c5911b722de437687b8937f14a443444fd942e13f45094813a03a0d9a01bc03710251b3601b86cc937b00dc56148f9806e23e244cc037113126ee01b8d82879700dc1e540db806e036a4d5c037172d266601b8998931b00dc56a4985806e274a2b8c0370ae124ee01b8cde8ecf00dc3b34927806e420a490c03713190e9601b83a485e300dc178491b806e343a06fc03701bd246601b8e78912f00dc44b48ff806e27ba472c037127521ee01b8f5290f300dc7514875806e2392438c0371d7d21be01b8ac0909300dc4244529806e14a2413c037104d209601b8824908300dc4204041806e010241ec037107921ae01b8ade90d300dc666483b806e20ea42ec037193d21667d88e4c906f24645214811879a13bc1ac471785e61c5a3d7c8790f4d0e4e6e383928f4326e43d547898942153c2818ca48eeb3bcc2fe475b847a406236bc09b017603fa35fcc650f7a08bc6dc46678462433a021c2a9008619361548163046206a482286e3209a1942323caed03964afa320c16300061942317cf3102c236e221ac0370f26154c6f087ab0a5e14c40ef843501ba1b322e9c397043d15ae63e820b174515962758b8f180d0c2e6e08a18817b072c0e180c7017a106c02941c18da200a44058b33144215ac0e0856506161ee22b5c80b005237e4548456580522974014907086172de440586d1005212542b28a9103822a641858fc31411070638081c08acb1864742430b80522de424a830b0aca2a9a185c30b16f20be440586d10e06)))) (q (q (ReplayFast.packedGroup 6 0x20543b787bd1e2a306a01cc1c9038602f400484171c8200e21a9c69909b2184421984651736103a105c353102a082c39e435389220d1a1a4c3270965082e105889314f608c424c8ccd13fd082e1a4820b06a60c7c0308a17112629ec3b5823113fe1d0c2d08fed14fe0c945168bf719aa29d46148a7d005e373a614c76f0dc21ef23a1c23113fe0d441a78353112629ec0308a170bfa17ec275874314fa0aac498802f064a28b2030c7f7053a20544498a7b00c227fc33f86750cf6294c53b8a750c2e1df46368b2518523346197911a80c3224c53d823100c207c453b804319292ed64498a7b0cfe19d433d8a5314ee0a3c53a4bab84620aa41b34acd8d9221aa030c815112629ec39e8ddb14a619fc01a806113fd20060518c1c86671de44008e451f8e0ccc38e80088f43010c4ff4511912629ec6598bc317ca1e8c3b5897f14e6277c178441b912629ec4ff8ccd112629ec6598cd114e614445e18931173a0a7411e8bab04ee312c87f90bd05c20edc56687a10d7a153466f8063176a1af4003841b2461337e35e889314f60a7467a828d0eae1df466f4d09992a29da67ac6bd112629ec0c2813b19bf29dc3278c949757224c53d8cb319a229cc2888bc312622e7414e8cdf089e0b8482282f30f420edc2a684df0eb22eac0684cdf853a08f47328cdf0fe631b45764cdf91263a2c53d4cd3853a08f41a383651e9a01a490c82870efa26b2668c29d047a39944ff8cd304ee33445768a7519ab224c7554cd199a2161c4498a7b0762057433d8a7499a727fc019904519a2334c52983b70926100a669c8930cfe29ea668c89314f61454666c67f14a5332687f83b125e6136a3e6c67914a515ce11e81a50b0e1fdc40a85730bea1f341a583b102ee0a1a1d8c0d107622df23e6c23d034a08c41b38277068e05548e280d10f9932ce4498a7b19660a6c4ff4cb39966332453a804314813326149889314f619e43368a530d3629da661c67914e932de6f191ce9967224c53d8299142d273e44989cf14f5327e39f8c9f148132be88f932a993f224c53d8231139f273c4ff4c9b912613fc53d4b158ef62c7c94d8ae093730cec3bd82452022042458a436186b60d8413f4103820626e264ac66d14e931ce5e1892f0f1e234c86589be8fab092c93f428f8efa185c3ea828f04921d8a614ce71210125de7ab8d4305b925962d092091ce51f5630b83bb0faa08f41238ca68fab1df430b8763051f1d6478383bb208631d461490f9210a0a3c4cf84ab01a21d840a18617184e1af463986e10e02222c3ea8d6f21321c8c392872715ea3eac9a990e90526145400b82b1068e3a7451c89651cde28844bb8a3692cb1dfc5e1894312620b845ce82d712c931ce78083bb208631d40bf818521f230ce0688d2e98530eec068815d18e9303e30e8f02980b1c0439c4bc981a2135c26d83b70136014a5bec0d116f92ee649c88f1073622625dac7f30c9d2e2680f8fec8d1b24c446b8b9d0f3a154c6f0868d05752dee3bc908496c314bc206840907950bc63c788ef128e25546df85cd0f4e1eac7a5843b05e12c7611e8ffe90e31e744328870962f471494d4b0f8ef62b848e28b0e867b0cfc19e80090e1e1b4458e8b0f08ee2c5c35b4b1d8da21d5c35a8b1785921ee258acd5b1fe90de666987091746320c23d8ae086c7413c1bc8008833f0a4c67e892a82071e8c7648e470ffa1c0c1b140618922125c40a925d208a2e24081811b00c2067a580ce0f1f621cd2460c61709c21c044604abd8ffa08a4393911693ab31fc29149d38c3a1d7c4cf816713a604424dac3bb0a2a126402b840302c200ca02bc3bb0a2a1264770805726a5269e54d8a8310ff3acc6f045578812155c29747f7853a125c248834722351dbe8768db68e33205411893471fe1178e5028dd7140d13d64b086f7152d076e4ad84db03b61372157c1611e61076e228859b01e22c520cbc5671b41041e70a88990f950016083824f0eee1e8c01a8c55055e065c673878f09ea224c2f19101002e00144a987cb10e6386c153831f0de24cb4661828b013a10940ed45e3832e041c27a889319ce28f45238015147e0f3462a877703b209145248b61054e4c3a27ac19719ce1e3c08385e3055e31542758a3d148e290c2528ffb09ea3c4c468882f000a255470a8898832f041c51e8a47148600b43fb88931ff6234409681972201178e619931083b3091407684ab0eee393c7d88b01190a3d546149004820f351408341758a2e1ddc2ba92fb095627547878ca30199041e00a8a691a7e00544fe8c050cee2942010d3590e31005600a81750041029e07d85fe802b269c01084b70eee041c4078fef002a224c05381d923a2280c04a8295078e44047888a4483b3029c00a88930ab200844078fef25b2224c2ac89a71aae440492181d8814f00844078fef020e269c2f140158042203c7f78107134e12dc3bb80a7002a26d48808f5f05261dbc0038fa3128e221443f85e39436178c4fa487f896e21fc522476f8c3e1c0448a84071212190c6848b1c820f00847af8d3f157a2ee45088021020e339c3b788930ab212843d184b70042041c6908ce7162e16b47eb8c8d11852c5e4d384b70f460acc5da4abd934e12dc0108777014e005430b9101157a3d7c8c789f316f60e5c4fc8a11046e1f6255ecd3f0041269e602802082db) (q (ReplayFast.packedGroup 6 0x326c5e18931005e28b44d78ec914fe24bc5b1876b13ff39cc70a49cf80de29dc2de841b142e144453e889314f632cc64d8bc3126200bc51689af0e022e74764861f0f4e1eac35e82e10d661ad40e58039183927160378a770b7a106c50b851114fa224c0308a7b1966326c5e18931005e28b44d78ec9127223c45ce8a730ace1e9c21d8e730b9926be1958dd88f9b24c44978b9d16c620ec3e345118a2216f60378a7700c216f42e0451180de29dc4498a7b0836285c288829713fe05fc372897d068e29d480987cc8dcb05fc011451180de29dc2888a7f19361b944498a7b0836285c0308a730ed62f0c4978b63135e1d343a98237181638544698898935f26bc5d08a62935f224c53d806f14ee326c5e1892f16c61df42888a7f0dca1dac55983c5135e29e45798edd0f8e1814378908914e926be0378a770a22224c53d841b00c21dac30f8e970e021b4457180171a321ad4516803912691b960378a7700c2168473985118fea3f143bc8bff20e901be037851114fa202c4d7803b0dc926be192806e8dcb26bc030851114fa01bc3d086e514c614244498a7b00c229cc53f850314f24c644aa8be519e60a2a4d7c0610a2229f403787a114fe39cc3728bd705f208d4698866914f11e8640582f90656271458f87e720223bcc3938dee80df01bc53a88930cda29ea037c9af00de144453e87f5112629ec33a89ff0dc208c458c8c2516f101be372851114fa106c5168653112629ec030876b002e1e845298aff10161b84118806f1fe220a4612821916f2014c79787bc935f1e8452946ed8fea1bb42c947a1912619cc53d46e58a222e8453e45118836285c2888a2d005e24c437247438c961ce411881668e3f1acc69d87388a23224c53d80610a221b944978b6314fe29cc3d18ec912c20acc659871f08ba080c44c46e59126018453d877f0dc91c6670a8bb88a231ffc0308c671f22255c34289b888371c642de8a7f0f4229f43a18a79049e01844498e9708362aac73985108e871d0c3d0c719112629ec82b89ff0cf632a453a47438e32224c53d80610efe1a141278a7314fa2bd46598bc3125e2d8c2de8a7f1ce6302c288831f1b92106a3a0c6c705d2250a38cc89314f629dc33686750f4229d2372c89314f632cc5e145938fea2d4206ac59301a9040608089af0dc90406372831f00c229cc4498a7b14fe04047648cb30e311c7e659806114e6224c53d87198efe2f4a080c71903961b9431383391f62040238cc71914591b963728a77112629ec64a862700261c645168dd3236a03bc55780bd077a087a38cc71914fa2e84520471980c229cc4498a7b19661c640178a170dca29dc4498a7b176a19b466b89ff181e29d238cc9311a651c46077800e8dcb16f4030889314f61dac53f893d063e1b947648cb319362f0c78d892e8dcb224c53d80610efe24f418f889314f6018453f86270dca2f0c4978b63043a004c3b58bb3093a275c2748741078a1bc468c46e58526091e3be82471585199e0848ab08b7b16f45168e03148116f64498a7b00c21dfc3338a7d19662f0c498812d142e16f452046679482163e19887f5174515963f88ba28967185c586913682df03440b78bc8881f1b94798426b89321ff42b5406180c22902081c0d102de2df205ed2251779018605e881500c21c942b28a7d09661534081840f0bf5040e05e810314fe1c447f64103817a01842b28a7d096615340818cb3102a224c53d840f04d515963928727102a1b9c60d8b790b1e046c1b585fb0a37086426cc10b08fe0022259c103196602f403087250e4e1af440a889314f61e9c4a38be5178613ac20785ff0e3e17f40138ef306d60864004440f80c202f44498a7b023604646188e711a11018640a80bd00c2285c4498a7b0966294c63f89ff052e13642a68675176a29dc5318e7102322f5c20785650a363292207c89314f6103c53e80bd0966294c63f89ff0cea29dc3848a7f0206126440a86f10ed616843e38b65193d13662598a53093220542078a7d020631fc4ff80bd0de2018450b889314f61dac33a8bb514ee298c3848e710a1629fc08c85fb1afa3302207c89314f612cc5298c7f13fe19ec20744b389661362289c8151c221afa26cc893198629ea259c815017a224c53d8061142e19fc33989ff14ee08c43338e710e7e29f419a8cb3145a00bc49885131785082e1188c20817b12cc05e8a790d9e082a05ec0bd0415119624c87348417082c23284b30e3227fc40a889314f61cd424c8ccc817b082c23284b30e3227fc05e8a7d020632cc40a889314f6018450b876b12fe1af461880d702360dac55e8a7f176a298c27889cf2196250c498892f05da2e744878b631daa21a44358d99124221bc3e38b0303fa0d4a259ca75112629ec33c867b14a635cc4ff446580c2285c05e8a7d08ca125c80e8a2d005e24c424c8a53112629ec2898cc088cb0b8405e8a7d196620544498a7b00c2285c23286bd004e12cc53a8c3102360bdc2ff8a2d09d627aa259c0bd14fa040c659889314f633544ff8d7314a6144c4a14465902a1cd205ec0bd081f254453a40bd841602f440a840f08ca35342f2873306d5119620788150416224c53d876f0f7a306c08d836b04623a22207cb79092e1b9c1ae40bd902a02f45bc858d092e1b9c2fd835b0e7502f640a80bd1a9a306c3998df4817b) (ReplayFast.packedGroup 6 0x1d7c4d040818eee091423380830956020464288c903b102060418467048a00a40d482a1054a0a9c4ad808110be4014935408181060914233877709561d8c0408175054e051c148813b019a188498242a783520a84041802918be05d404081471846091423384ab005a339c076831f066e002415380c51eae2d1462a82cb0712197c0668d1726090a9e0148c5f184600b46738b2f0a9a15d462a82ac82eb020c12284670eee12ac3b18175054e186c30e80cd12462ec460a42a7810600b40148c5f08ce05d4122877709561d8c30b8147010206a4150861b0c3a03346118ce701da0c7c19b82cd001202344a08b2f09aa026c2a68c310f56194417089d2810306a481e8083048a119c3bb84ab0ec614640408617071d0206040808308ce0a9c122877709564bfc3b14081810600a462f802d0352119c15085190cca01341538b4f168a308c122877709561d8c5f4854d13ce25045b1808119ce0c7c8528c550f950a9e0d482a108ce146404184ab0cca013429a903d048a03b4066885f066e35240468b2f09aa0e620d4c467010609143bb84ab0ec62efc0a381a90c2e39620d4c0830052317c62a8c23048a119c3bb84ab0ec600b467380ed0352188c31080cd054e0c7c19b8d49165e0b2e2a682ad9812279a153c245233e248a0d4c14701060914233877709561f4a0a3c0830052317c0168ce708ce09143bb8eeb054e2f1c18f83250f1600d428b8837208e0b344a081470a9a40141168a49035232ac0b0835714ad051e5e3831f08ce3bac3bb82a701061e2c28b802d19ce0914076933f208e0b3447b84ab0ec633a409d90a5064a00a462f883708b2180429384b7165e031406682cb0c360e24003917d0286051c1568357951a227454742ad8cde291a0a3d2e714ae296c1ab84310c7d020e0a3808281c3189c3ea408398fa1ddc7888385101e0384159808305590b4e5ce8de0855b018460390a5000e339c3cc884112822d8c3e388891af5020e1c280e1101e1e8c23382450eee321415683ab1776189c0418e2b05a60edc79c844b0b820f7c1e082d703921ddc81343c186720cdc1e042d38106119c15687a307562eec3ae8777048a3214070880f09fa0b4c26b81db089a111c19c83370b820f7c1e042d38f46203c15684fd010638ac23383ab1776189c3ae8777048a32141c280e10b820f7c01a82d309be3d5c4ad8f3305ba0ce400486b10d5a1232169c46700a21ddc1228c85089a111c268808d05a60a9c3c1932a85a709143bb8fa505163fbc67f82d30e561ada1e0cfb102231204004408388ce0ab43d183ab1776189c3ae8777048a321440780e1078213f404180350222137c3ca859a8223119c3bb8245190a026c0298fa5038608b44bb81a88107119c5ea8777048a3214153878318ca126c0f5811103860b7404184de89fb119c3bb8bdd0a3240f439487848783119c15687a307562eec3ae8777048a32141c2880f07822f747758519207a076c19c83371f62002424784010e72390c3ee82328757203c67380e100c21e6435e8e0f108225045b184670eee09146428ce7214a301c80487cb210e030418f86a705bd0ab623382a1055a0eac3698f510cd50ab62338777048a3214070875d0c4e171497784fd05591236246848089fb09145d782cb01190eae23382450eee421c3b188bb1ef644cc5d743858f46119c1228777070a1b3c30c8bbb210e05746284385901e339c070806108ce30d41c28a8514aa2a0c1d584eb180e3d946eb43ab8eee338c59a8a00870b339c03085a501c2119c1d5830f214a0e121d5c77701c2091460b80e1214a339c03085a5070b00140308799143a0e145a384fc81c3119c122877701c20a3c30b8e0b16360eaa070c7771e220184673880f01c221044a082b3180e290c444c7990aa622242528c8c9083378452140e188ce1af40708006901f203c60184678eee00a462f8015206d051e19d814708cd12b61e2882f1cc50e263bb8013095a421c1c48d1f09bd18d68808a3688131034204898c89531dfc5e1437f978600740a4814f13f218d4497876b06fe21343018a4686ff24bc5b184a9103a293c3b585a50f8e0dfc523463592621dac74b8635149105be6dc816e8f6338bc324476790d633823a1c6f10b7b1b3c30c8c270b571acc69d87348a23189c69e441b8fe619148d840558eba200c1de8054867b35b41d343238c3622ca104c33b0ef61fc458f89b90fcd040657c87b1187e070c6dc406f8e061fc43688b19067a1f9c80d83030eae2c8c7264061948201bc53b85bd00c2082453f40618a2229f40808e471126018453d8cb319362f0c4978b630ed61f0c4ff806114e6224c2888a7d14f632cc64d8bc312622e7420d8a170202391c703897f14f2065c6e1886b0ed61f342d5886e8203106c50b851114fa224c53d8cb300de29dc2de8c9b178624c40178a2d125e2d8c5ce897f0d0a26bc53f8ec9138a04046f98a53112e1d9a080c0610a22273c4ef81010836285c53e889314f632cc0378a770b7a326c5e18931005e28b44d787010c3e349c7648b9d0d7a1acc19183ed14ea0a3c69d87428647106c50b851114fa224c0308a7b196601bc53b85bd19362f0c498802f145a26bc7648a7f125e2d8c53989c5173a381c342897f1082226c52983230ecd294e20d8a170a2229f4449806114f632cc0378a770b7a))) (q (q (ReplayFast.packedGroup 6 0x1c0c367810a8253186438186cf0d6601cc01680a18d9e18643258cfb043d0226002802d00c212944e4800d154a39bc29740738d9e1e1a034c00710810046076833b048a1dec016807300d20a44050820f030e0b5c16f848501de0042039c1290ef6377c039824506760a2c148817f052603b40168061032a001c420894717ca04ec5e1808915590656549819d153504ee0028a4a8253091419d877b052200b409d8129026e0a8416f810916161c8c4ab4129800a1dec076813b00e626c435e824506760a2c1498291005a01843e1800d1246062470480b302521c245d18e0305ae1d8c5858731257a0b842d08ff50b8609c47a8869300663eec2e38c1113be0b5429888dd114236344a587a9074504ee3bd824506760a440ca876302760624310865d1c962c2c80784711c0644fc39c4195800a03b40428129848a0cec016893d1246022c0ca81cf05ae03bc09441d189260ff20cac33b127a0914016804d0253004433381d081db091419d877b052203b46f486df041e38240e78051009a0784122833b0ef60a440ca856f0eba186c4ec80090e1e2c2c238873881db091419d877b052203b409b820f059e248a076c24506760b7c07780ed186204a43bd8073048a0cec14881db032a085c5d88b0a83b71dec122833b052218747e641958ef606243849089161611ec7fa900e825300140778c310ef601cc05982e1048a0cec1458291005a003414f8ddf02ee0654328831d072e26cc09480d1055e14940ed4129805a01843e18c2d18221eac4a389411b1a227c25f8e7f0a6103b619d82450ef600b407682a5067609143bd82910252248c10782de82530014122833b0ef60a44552812916fe061c13641298ef6091419d82ad161603b4004847b08e20b2c16b80ef211230c409442cb855a2c2c076800908e21dec122833b005a073c704804d02520044045869c855b03b419d82450ef60a443878ad2854b34ac150c2d70e220b7a076c33b048a1dec14880ed16163fd40848b3881db00143bd824506760a4455280ed1c9605dc49e826d9ca2282a076c06b048a004c33392970ffe2932006c00d15ea00b4869400d801a3b2438180ec836f091463c419d800a3e3a0ccc6b500721aca094c28b052206240cc873882171acc23b87b081db003403087931d923e4452640e7800a3f4c55240e3904e2472041c7fd179e01ca006c02d033a00340418245019a072c31380e30d763bb46e640e3805a0674152800c810700b40ce800d018a0a847078fb2801b00b4041800d0f1e3db42588425036e1522041c005005a067412280ed01060b747a481c30486270c89590051556039c016819d048a020c7a4824313861e3c1364083800a03b4016819d01061e3c09480e305f63d4417e841d0c8e2744013912b089a205c39a40e3805a067407682cd005a0674041878f0252091415680e324b23ccc004810b13c90ab6041878f055904a6016812881072934076802d033a0bd480e841d164227441658082859b2c8477691b481db00b40ce824501da108c35586af0d460b7c86a8cee855b00b413641b786ee06da076c02d033a03b42a585470486072c55380271e9103b6016819d048a03b4784824313a21534802808d055a1e3c0948a4e81db070c42f82dd043207cc35c875d09b2152a006c02d033a10942588b830a9203b4165800d248d0b2e0028aa522564014544850314dd003623f8625038644d40f982db1aba086400642a1805a0674062853d054203343128e4d005a0674152c0cb1f610a8629e802d033a032c7d88b2081cf03b4016819d01ce033429e8b2081cf00b40ce80ed048a039c07e80fb1e921502073c02d033a039c0e58627178103b6016819d0c4a109407680c501962162076c01301cf2934041c02d033a0a9404180ed01cd020e80280830afa27a2076c54d0595039e016819d048a0014152824314de00b40ce874b154a1dac0468625084a2e0c2d080ed06920b645638c9705420e5443e83c51272039c55940ed805a03b2165c02d055b00145378aa5011e20e45b48931254606743a58ca501ce29341928ac681cf00145528a230556039c82042a5848600b40ce8549083a09144e1901d14990a8612185a109d20f144d18245011903b60028ec9155242d455287e11fa62aa485a80e7800a1d240ce8ec901ce3ec41508009154a3a5c54d87e107cd039e0028e9715360914552876b067203b406590bf14de0b648da885f0b4216dc121877f13ba357c0738e0f00a6114422682a515663af414988d5050e3a9c48281710d661bc432c42a5800a0f146b491fa8543072419b9152824f1e6429940818e120532014c005132628dc54f80b5081100566608a10800b2f641658005002a40cc75283a0802b0ab41508081220233dc0148c5f002a28fc00282ad195a049c7f7400580520b2c15282ad18be3bac0028a10854b0a9467382cd0eda291a166c2a1054a0ab404088e2854b0b2c81982a5055b0d5c1668b1b05421ddc5b382ad0a3d0e26252886512220a9a1c2c02d00c10d5e58d82cd049e215498242cd8eee2d4c165c02918be005451f42ad861e462a153c69911f21a5a152ca11000a31f2150cc7d002a351451f413182621e7a0ecc5a505a639a20d4c149081105d651f854f1485051e1228d411b11020e255834924b2108c2be90050a9640740e1851b05ba) (ReplayFast.packedGroup 6 0x1ddc30287850efa118c0ed8f6d067e127c345831f172204ea345c79710ca25542434463896e3db43cb86c30d82181416782cd08c61bdc37c845b067e127c3e78b75264a26fa231c68b0d861b0425b8f6d0f2e181416782cd08b60cfc24f853f10ca1f3c692891116ea1a94992846310f11a2e7b686c30c0a0b3c16686bd0d1604ec405833f0f061e2e3dc87b70b062de23c3c80b1fe11e1631583a1059200a41ee86bd0eee06748df8f6c8f071e5c250854f10ca349446e8321138e14ba3bbc13b0ee308dc65081da87bb18ac1ee83a08e3b150c8a480608d573b7c69c919b0a89191e337819c89db248c5d88544805318ac1d0802907bb083c1c6cba1027500a631583a100521fc435e877b0fca26945d8838c873b19c416840298c561c2418e82cf070a153c27684a505921e741d086c30c0a119c31b88331eee230c44f852f1f3a00a4323813a805318d411d8028871b0024238873486830f3c1ce8b6a84e71ff488b41058d7a04e4082827306622b841a0800b86f21fc4355800b046509ce2b28105807204145d1877b06622b8438e8bff08f642241394105807204e408287db071a2b8419886bd0ef609cc330846f1682447c5c6438d8662185c139c0071499041601c81391b92041430b8108820b04e46e480390d7a1dec1c287e3030e061438487fd0fda04147718109800e039a082c5a1047a198408e83c500120a2c0848105052609cc137876301a20e342ca874b07ba03fc0038c6d15911d2e1528ab314dd02063fe80808e931de45c487e88e830c2c207c67314250c2e4da840f00ad04e6508878d03b60c2c3bf8bc3027246f2185c3850f1a00e450f8741144628640ed896b06161a323a0c93911e224c45b4878d1432076c1c28ba1142a116c2a787fb17991cc65e181da8273076c25882930ffe2ec4198877b0e62170c082828705160db409c823117460622398c77b06621ffc38787e68d1b1294498868d0d8a0b4a395c70f0fd51ca611b93148ccf13fc09d401b8f3a006a06dc5ad01b5060e2d481828b83013433341998a2206621bcc7f106f1155e3ce85568b2f01349a045278a4e165a007c527001d16562938594896b149c25a44278a4e109a215c5270855034e29380d28a93149c2e040618a9201822a1c54300c115162a280608e47457403040cd819a0182061c0c300c1107e20f80608afb15f403045818b0201822c2c58500c114f629e8060817f02fc03045398a720182062c0c500c1032e06580608a7714ec030457f8afe018220cc41900c1160e2c180608b6f16dc03045b38b6601822bdc57b00c115e62bc80608aef15dc03045758aea0182211c42300c1105620a8060884b1094030441d883a0182121c24300c112ae25580608e2f1e8c0068e068e271e8c00687aa8037006c5b0410b8ace042a06dc4a501b50aee3c982ba854f1e7415347118f1e26ea381c61713e51b7e36788c08db7004c40646bb843e1fe2282c77d0a091ade3c98f168d63245c1ef46afa4b62612356c5e71c35121611e848483b31e4c0ec46ab8fe22c5a353c2e9190d1a8e3c887408ae70aa42b9469d8ee22042349c50b219919ae0068c448ccf07cc7a0466588b63eda094c1290599051628a8144886f10dc6f845578942155a32fc01b188d197604e9096879700f44de413d8c3e04f200ec01d0795007e00f89aa8003007c000464797c61e82222c6190889133e26584ce8b8f08fc38b40798eb201e203ac7ff00e917161228ba68b371c2c888454b8c2e2242013c0271cf9151e3be8f5c8a831c2c62e4535853e33f2292c2a910d9148e3848b7a849713fc0ca40d584960352290c4ff033912ee36d84ba85730ae4167451f81d604ea28dd1a5033914667308f6c87070e0c8104517a0820b42287cc4f05991236738848c89fb00e400844d98a8e0182258c2991421126e2a58060891b30343af9046890f1e6c3e5448580a60264883911d02d100160028486890300144ea4467800a2722218c00513c110be0028ec6806f001401b4421800a2d2a1f3c0051ccd0f060028e488757001477443a3800a2f7a108c0050421016e002805a874300149814395800a48ea1c7c0051a9d0dde0028d0686af00148dc433f800a43a2161c00505850cee00291ac86570014898431d800a42da03dc00500f50b56002850e8563001415842d1800a2822167c005150d0b3600289928597001429042c9800a2a7a156c005102d0a960028aa48543001452e4271800a1492136c0051c71083e0028a6c83b70014510419d800a2a620cac005152104b670a85288253261c336898a810b001404241219446154c50c410b8d920b4c78b88ed085e1732010c0210cc100b65ce802d00c2463c5af8a2f025a286205eca810cda2a0a050c005136500e6002870300723e44525408797624122041c66d148d01ce33c8a3c80731c0c7c88039263a291c3bc8a450cf624540bf89f880df0014291403980721ff430c87030d9e1acc0168735092238bc0378feb00120cfc95a406f80721c0c36780730c321acc0168083014100e6094806f00e61c0c36785110c321acc01c802d06561ffc7f88b9510364794389406f8ef61c0c36781290a2201bc0688dca80df1c0c30c86cf0d6604a403780730a2200e40e4802d0b2a042c3f6833f05920b44004812118ae108420b808701fe02f2085c02d0c32)) (q (ReplayFast.packedGroup 6 0x57411481cf17cd11be2bb857b22322054710873f06924782236c81508c716dc1fcc11907cd0e3624885b30bf50e2e06585b705b21d842a240dd8c22037210bd1d3001107fe40a82310232308474e41a3817e13620b9c38b03fd0376309865e805320541188ff1006a20a410b81a2804b0b241c6819d0c1605cc7b683850f3a009401480dd07f1113644a81da888f1dec3ff875f0c3a3e8206ec46702e63db41c284a502e63db409d8029032a1bb415282c90d8a1b1c012838d070a0b3c1528553033a182c3ce82cd063a2134433894111d621f44508f991ff6022429880dd08161d9c05085cc87f30b3c107854f09420674233838f063a116c1fc85e911de344c67283cd07a210da1fcc31d08b63dda1c6c029032a185c0b98f6d0ef21af41fc8ee30a461c243249089088e11bc1c64447960a1ce40c990f887f305cc7b6824f02090e361f78b3c835f0e5c5ac4173805200941648173041e06bc1c681db088e1af40ca845b0c2e19241cb84670f860cfc24f883307f2230a223c195059e1af42a78ee302ba1b021f2c23f05fe35fc3528c5901e2149a1c6c029071a18d40b982c9004a0f92220c49b0a8a111c4d443e58f86083c3cb82cf059a119c19f845b093e11041fc88c311d611346d8885b0b9a1f1c70a845f07ca1a1c689444d8d7a15342b182a50d1604ea1fcc79716c6213434387c6871b30ec01481af027605cc10780250592119c22d849f032a1f0c19f86bd0c2e1e5c16782cd0c920e5c1fc82a50ac6216c1c68f7687f3185c32487c3067e1e1c7e1880b0de21c2c59e83f90f161f1c2a789c0871b1a1c6cd417d8c2e1c340be82270b321ce41c1864884331cfc41487370432084c16d82d7018a1d7c647856e864714e406687bf0c364a0480d42898ee20a2406280cd0c36232c324856f08a2150a144c545093616142c188cb08524b3c029846d045a03220d7c2c9004a05cc107819d0c161e5c1c7895508c505ce0148195059e0b2435e813b071a0a940b98635035e0a24613832305410a263e190a5033a0a94144804303b600bc26742898f86005c3af875d089a0a22191c19d2632254c33b802f05a2010c0ed41af851e1d340d782311b7a2ae20d7cee30c6a1f0c0d7815d067e005a0d7c74d111618d43e1833f002e018c822844e82e704ec01481950d7a05cc063c28f11161d3480e8ee30c2e0c943be8b5b0db604c416d80c7018239c47da8053211211bc5824173871a0a9409d8029032a1f0c01282cf05921af40ce90a50ea212ac2338173064608fc1444173a632254c5ce895512061b143638797059a076c38b8d110cd227344cc8cf111be05cc1688683079a24fc0b8927882e74c644ac88f112aa240c4a9860b059a00740b98843127e06bc27183d1202d1dc630e8da88ea306743e190a5054a0b3c486877312a51d3630d8d628d87185c89b44b3851e12ca360c2431a5d106e0b18bb708361942344c5850d8117760668060804b009409d4595802218d2220c43b088210fc4ca8c391b610c8e2be858100a605948ee81bf222a078e191806283c3169417840258e8e1d4c3a882350e9a00a40ca82c90d7a009415281e3053a07842a6844d0b2a083c22d85dd070a34bc7b6819d15ca133e4a9846388ce375a226c29d1cca133c576844d11163164102cadf061e00cc14e861b0fe6113c102835d04e20ff423e83e083c30a7415282350d7a028423181e10eba177473280d1204a2bb22eec75d049e0a943a3874d059e0b3410784670bba04147b68db305e223b47a145dd8d7a1d745db87591979078635e8235053a0b34697819d00860b44019828925f21774576904501ae3c2c22789cd0c6a026411d81e08bbb0b2c33b82a10a5312546864289853a0a22231c29d059e154c2b1820f09560a267328aed077a07de26f84d70fe6309c13841e3804a0a943a882350e9a00a40ca82cf0592076c11b863500220c947b681e3014207dc2a98563041e12ac1ee920500c20b7c2a2888b080a06ac2d0819d000a17746eb41f783c600940ed82370c6a00447b682a50e8e1d4c0148195059e0b2414481f71976083c25583dd183a48142a282e1111616840028d5087bb12ac7ab84df09b60eec13841f78e8e1d3416782cd118636345b189471076119c3e341e3804a076c11b863500223db419282a50e8e1d4c11a874d0052065416782c9059a1af42a681e3041e116c7d788c316d236345b188ed128e0e6c7cc8b3b05c2273460e82d70a5203c40fb859f0262114432841e38a9a076c11b8635046a0b3c35e81e301420a220f1c3250afa160480e920500a60b5c0f181bf06460332144cf6d047208dc15286c70e8e1d4c3a682cd0b4a0a24204852f11ae23b44a9839b020d0a2615287470ea61d3462d82ef12820f0444f868883c30dc456d40258d7a00943b88634804b0be4012416d82da230a014c2cf05921af431583a100523db43cb83dd08c618d414482350ea604ec4058b3305f21a2c0ed854d126a0c9405980f105ae378c65d836b1186078444f80530b0616947ce4181864a0b5c0c091d506ce37a449446c18b06014a352cf9524e204c219bcef91f390a2623186350c560f7416480291eda1e5c1d086050d7a0cfc24f884d118604ec4058b330d164bac0ed4187848a24b419b818705620a22345c80b2441118e23386bd059218ac1d0802907ba) (ReplayFast.packedGroup 6 0x349c20e80528bcb12ac3a68771060916ee3e388fd0b9916362ac838c84bb32fc5f88b9d11b20fb43d4925b0e2e129c020825d11520e9c31f451388fa090c27bc42309d716cc2a144cf883a150a240c0c500c111e6252879909ee1dac5628e1508d211ac4a644599fee2832226c575095638f2200c24f052e145a1d0c00d173a0a643d38a22871724c4706435b802228e21a5c34905b10cde30b8ab921ea19220b6c55b016a05b425f432d8616084a182c0cd0a8905363bd87e9029a1c3c5704287976e1264657422585420eac658420d8e9a1b5a069c6170efa3034844913f07061ce2036c291051605fc158405d8cfa0b4202bc5ad1569009609d800f80da009402e820f001e3b8411785890742162c35e830503de015c3008b2880db009402e820f001e3b8411788150d7a3882007c05d041e089401286bd001e0834036832d068e0d2c1a8849120d243441d084791582034a036c02500ba083c35e8b81066e1af4012820d02323abc02e820f102a003c31a806d00121e341148f6d06ce133c14e81da80db0cdc35e8025041a0464757805d041e089440a800f0c6a01b43958f6d099e076c14e8ea9175626b414343378d7a0094106881506b61cfc16486bd004a083408c8eaf033a182c2488056841b01741078225004a20540078fcb05921af42fd85130fee12441d08347041a015c305819d0efa2d6477186db21ea2ae441f420d902a17ec2488347092e0dac11480d280bb08940128815096e08341f3805d0d7a009440a820d0f7a0e841128119001e18d4757833706620cb41a88828866f046c25b833703b60a743fb8aed06ae3a9c63643378592067430588150f7a0a9425b802f05ce214419b85f509d612041688295112a0e14852849f0b750cde08d810f102a126424b82a100a604cc11790df05a1083602e80250d7a08346db822f060b205439f8e210bde0e2a106c54d00ba12dc01288150d7a00341528401060a083475783471eda04641b58369045e0a4c14e847d03b60b0c2d68fd7112a230c31a889f048a0cda200c05d004a1af420082a1033a1164226447d8aee15ec0294459892217bc1a391cf0a7111360ce88150e7e08c429c4401833a0a9402e84b7044a009440a82c90d7a126463f84650e7e00cc114831d058610042f58459068e1c841b4838512ae3064149844d0c69116637886bd18fe126415286c50d8e00342a682cd08b21cac23e8f6d1e7a16341cb80d70af620cc4e6886b0b5a230c42b8b63113e1f447ce887b016d1006200847d1105176e01a8e1900a5175e63f8035265a20a22ddc095052a1ca202ec225004a1af402e84910b761af4012805d01fa0c140ce858d892220547108735046208bc23e82d100a6114479e8212860b009424888150d7a1c2c39a405d896e089401282c90d7a015c30084210c16067402e80fd1dc631648cc405d902a0fe4757405780ae127c02e4057804a083c2c68309208a0c141d080570c9a222c15082d10cee06722c6c20f0b1a18d435e80250f1a3db40ed85d70b123b841d084cf03de3b8a2ebc1db041e163431a86bd004a08943c68f6d102a3f2c2eb86bf0742133c3be8b591dc61b6c87a81ef1572059a2ebcb811edd1636012901d0b0e003a267c19d004a0b241d082a5061600bc1508901079a19dc49f82d102e20a8c5bb405d868e08940128815099e255c60c90590c6a076c18e805c899f089401286bd099e076c18487f7208a0e842c685bb902a17ec1ad873e8b1b20542288b5918421cd41148720899f0cfc17080250d7a017431a901d05f20e8410582d1001e025414a854d08a23f5c4668831157e194202ec2e1044a009416486bd046e49bc4618881099e01741d044cf896e0b8440a8b79092e16342fa848115ee0b42112c025102a1af411283a1099e2de42c687b689c7025439444cf902a1ef46db85db0bae1dbc117847f07170d1c1b542258d7a009440a84e307160674267800904521cfc24c85e50542089429cc67705a1138e248847f0e69133e0ce88150b760c347f8846504260b421c5c8150c2e3abc3be81cd02322e4449e86e5107e192a0dfc8950c69034e40a80d3068e12442fd83511c41034e06981be84e7205424884791e2a47a20dfc81523e200242488f1500a608bc71040d38c6a20540df80d302320e2c1b585fb1eda1cb413940d38012034c2488f14871720543de82a502320dac1b485fb0bf208bc149829d093213ac02981db05422254017820f11a21d3482880bb1962345c0ce41bf902a06fc08c80bf130106fe40a800909223c540298c6111b63e5c12192cf0a85003e01288150d7a0914192868b0742003c271838b183a0b5c06284cf00a608bc0dd81bf175a0024121847f08f2150a267c325048a138c16b881500a2125c105815905a2073c2678de90521138e1928245203a082c16884cf102a0a2c1aa8c20899f1d5c3be8c6d033a084e33b82a084172054105400f8d7a1a2c1d08025102a003c80e82130eae1df4636819d054219dc610823105a1084e80e881518420d545e241598452084c39d400f804a1af434583a1099e0c941228c1d05ae003c118822f0452267c6f3864a801f0c9440a836b06ce046c08c82a3001e267c3ef8325102a0d9c151836b0232138c39b806d02b1138e1928245102a2eb4004870b1f35133e1928815053a0bcc625836702ca))))) (q (q (q (ReplayFast.packedGroup 6 0x40240e589530da2235c3c08f73080a44cc29980b32369035602a816f01ca0f8c159805f13ae0cfc06f8195059a12ac3cc80d1024a1d843ae84b7004a0b2421080d5033a00146eb895512a623ec48786710d321a5c16881ab081a05dc0a08adb0286228c8f540d581ca017c25580d101aa004c3ac875d030a150421586631686406c2df40df89561e640688125093a12c43bf8bc3126224bc46b8b63043a234c70a84f310de037c01e881c80bf017c080cf6d152a3df4079cd790a31017e09d80f300aa05bc258876b01ca0f8c3bf8549178624c44978b6310562b140e981110202017c36887bf20360c0c1db849502460c8426f4111978624bc10e8b631262235c159811104061f1410e8b6311ae1e643b584a509e6234c42488ad01be11a432990b3131e0f2447240df86f6037a088c2030f8a287c98c86f70f321294088847883a71e645b18ac504061f1410e88d713062a0450c84a509e60f244698849115a074c5f788e51505074e10182b3150a35d41e98111881a037a079c16f01ca044402a84b10ed61dfc0798bc3048a074c18f90b083a704442bf805503a6406c18183b709be3d5c5a784ec83a715fc3d180c505b104462bf86d10f7e1afc80d40f38afe01542d08545018a1e8c180901b076e2592072c05502de0394527813b09560b5406884b1178624bc5b1821d158a13cc3788a3d078a0f3468c8a4681cb293c09d81d30da204443cc80f302de0b5419f8055096216445e18931125e24e45f98b63043a23c45ab8ac5105628f452282030f8a290c2a881e506fe098413282e101ca1efc2a68db9073607544df41e5846a1d4c11b8fff22e5074e088816f05aa015409d84b10b222f0c498892f16c608742d68ac514921bdc51e8a45067e1e6470a84a51ac20bfa088c1110afe03cc0b780550da21efc6da83b10626079415f8376822315fc079816f04e21332080c57f1b720c0402a84b117b62b1441586f1063e0402079c0f320023db2079c13b01e615fc6dc83010a9a05bc02a82d509622f6c415831f0f322b143e28bc31262235c252853101662c1a079c16f00aa074c36887bf20360c0c0798195054209147ff864681e71afc2a482d509622f0c497821d01e62a2c5308ffb17de2a72079c2d509622f0c4978b630d7e20ac562831f0de21d4413880f31eae347c26b810d1e72112c7e48e3503920f7c08846bf883a018416fc6bf01963ec20e9c13b200205bc3a8816f00aa0b542588bc3125e2d8c3c3882b063e2b143788fcf04e23d5c26b824505b20b7c80d83030f66112c5a781d312451e1e0b7875102de01541388f570bff134426b45df818a13441bb4591943613ae33c8a1282df05bc27586e1170116265098673143905be40485890a2a05ba275c77302750ec607c80ef09be3ce403043218f7e406c7ab84d31e664b5420b80090672043217fc3c907950afe79c8ff90d7105be24c87c10bfe03d47c9405f8f32017c26d80d10b5a402202fcf5700be03e41808b4f02dd017e02f8f49009a05ba12fc4ab01f203bc09ac4d109bd049e255854509a2177a02ad031026a23842c8805505fe04ec3b58787191202841d88973148a293c5218a271b8a20dc5e18f5b06421294498892f1b1e234c46b821d10de42341e5825f06f6213415f81268763322409a88e1076202841db859105fe04ec3c384ab09be1c7420e841900c613ac5278a490f1f290c5238d3717851c568bf86ac8763322416a813511c2164417f813b0ed61e1c13883b1024a1c545e1892f16c6087451e8a4f144e371441b882b064212944698d6107951c562c884ab099a1e3c26d44cd89561e8426d413582761c544018135047a13347ff8db9258a405238ac1350da21efa217d1bb0e2904d681881351b7215fc2a6842f191222fc09d8787014208f49628fe725ee39845e187cf14922914302879901421dac498892f1272235c5b188f110562b143e284a50b7614c442682bf145d04d621788bf02761efc2df86e9047a09f413c829f1d96347409a9007202913460308edf0a8910be217813b0f0e322405088bf0f7215fc6dc84d509a24b140198e6117860284497821d19d613ca3e7c931125e235c5b184a50f3220ac2d6831f0a6202cc5f047b9813e1e8a3d8c8370d591e8e60d87be8f4312ac3cfc71d0d56135a217c42f1b72200c09d92c507251e762d286ac8f3724bc5b186ac89d71df45c5441f883e13aa217cc89085d1e4e338819c8dd719f4150405591c20bfc72d86eb077a015456e84de8f230ec4029442f917e09c43df8c1b013e10bc26d83871c7d1e3e20e871c8f0f0a4c09d892b0f0a0c3c0e24785847a411a3c1c66f05410a363ac80d102ee0a323bbc41900c51dce0398a448edf1d4c15f8530854f083c250879d0d0a0094166884b10ca244c46e8699054e156c42e47678ce20652372c97d0dc90eb61d687ee8ea309c426d473f8846150a396c245064a1df46c5472b854219f40ca40a780a609e403780a68dab15dc23e9045045e1b541f8836e8e1b08f4815806284ff36bc38e827e8ddb107435c46db8ab2385a363c199158d1afe06286251caa0332312c4250c4a1aca352c6231aa514f60e19135069214f48ec467788460d220abc15702f20382326c4230b2e1e04289451192e2187c28886b30846109420e83490012187680e81b68bdf16842a145eb8d66) (q (ReplayFast.packedGroup 6 0x3be09d8a4f0ed6030c00a8685037a015451f8a4302ea089c0698bc301de291430c819e81df19b433d8a471d2e27e2069c5a509421e64498892f12722da446b8b63123623c405484bf0a5e38542d783750821030e00a81bd00aa070c077844501860cfc00b8288818703bc30c86d10ee23a4c4118649048631b46d78161075e15bc211858501861efc0698d430cba170a144c01501de289a12dc4e102fa13220e1c13b148a1dac00a80ef144e06f404186d10e02187c74b86b3002e107458e853b245d03be36882df01de160c20e86bf0f02090a077cf33048a406c7a482d905ba090c19c81c30012014c21185850901034e12d85450b0a014a00ac015027502a62b08d9e802b06f402a845b149e0054077876b01521b840de8055147e128418185a50a9e034c5e184b114920a243ce8a4712aa19a433a8d8d1d7625a44fc4289847a0a4c15f8067035f28f433f89f881a71284498892f16d22d8c25f81af0f61005652780ef015218ac00a80d3051229242a785a509421e641b9890d148d0a2606980ef015206f46bd8a83158a25545f28bc30cea12c436e8a0081a703bc00a84a101521b840de80550aaa185c5ac80d307ca0e5c2588bc312622da4861401581de1e643b580a9037a015453285a501a64b8c53487c70cea19cc4aa89fd14a22f94535801481a703bc2d28799048a1dac05486e1037a01542aa861716b20f942588bc3125e2d8c5c987c7063e1bc42a380d281df06f402a845b14920a2430583f50152291c3a786010dc21df42aa8b5901de050c1cb84b1178624c45b48bf3097e15343df82e110a62842144c31507ea02a42138a9d0512179c7e0843707be1b845db9313259a201c3ae87b508550a2618a83f5084e2a740de80a908d612c45e1892f043a11e455a8a611f821b843b8828904863fd419185c32022123c23b873900c208b434444798b420a247e0446b8dba3f02213c0a90efa155430b842701de179c21bcb4909623b7218ac3f5015206f418a843709621e3a225ca432632291a21bc0a907ea0c545238673147a0bfc712442b8d561c7218ac76b0efa155430b80ef09622f0c4978427093e0c52213c6170efa44dc12181851a2e3f9480342898dc20a243b8824287eb015451f40ef82ba03ba054c0a9027503ce5f98b691a46025466240a9815203cc98d43eb879e239441081b10dea22e466e40f3815203ca1b9c95512a625646c688d711e212fc29785cd06ea102c1f58436815302a40e24125950a375c54140a9837a015451f8a43148a140c054867b1786109c4fc40a9948a29243028c43037a290c02a8a3f12e60fd43b58931125e24e45b188f105821f1c37b876b16c6385410e8b690a06127c75e88d91d2221bc44c823b024a0dcc22f80a90ba1109e149878509610fd62d4830287bf40a48488688860706f4521425b8b06133a113ca3f0a06290a0dec1bd027507be02a82c2838f2fc45b488d904b618fa0dec1c703de07140de81c683df1b4440481ef07bd071e0e38be310121b841818a47191219d433989f9147a0d341168227093211946db87210f7a11fc9228da287bf15e43db41c7838e07121e9d2e515890ec6250855b2645071e0e38be30bce01546448a3f149229145088a270962147c2508605075b08dc1bfc0950ea9071e0e38ed313f10dee50d83218cf627d20e3c17f0af220243db81c709321c943998c0d0b32188460041bd8da21c0430f81bd0d6907be64486d110122f8c30c8b4d0f6e06f46da81ef1b6d06f64048ea1037a242a189c6f108ca4b9a182cd95143507be0f78f730d72326421343038dc2202403bc61700ed071e40485790f761edc60d80f5071a17ec2db81c68603032c2db8544806f103401b42ffa59a058c98980f909ca2ea432042bf85261a6c49541d389260ee40e9421b85862f0a0f2cbf90f91074e20e845682df43bc7d44141848a49c2092c21d0a0e1dac24f8d611b1e2072091c5b7001104460e581b681c7038c37f40938ab6024a077c24311890396361893d0485036616c91330b6646ec26c40d584860c1202fc56504362b84247856a80ab04ec02a805f01aa2bac69486e11b7207bc79840d582de015402f8aeb1a521b845cb405580aa05bc258876b00be284452780ef144e08dc06c80e5147a03541dd828f0c5e2bf43bf883705c22f0c57d879a81cb05bc3b580551422293c0778a2701b2371452184b100be14345e1892f16c6087407285a50f8e1bc438d8ffb148d0396077805f01ca0442077c16f1486293c02a8a1100be1b840778a47024628f46138619149234dc79b412381de04463398a46820308e441040ef8966017a072c6e10e9a15544458617051e15fc25587bf1e6a07bc12f80ef0c721c042a2903b0c86166202fc13b148a017c04140df8cda28ca02fc05f0fe22c541bc8ba315c211c42b5405f949e01540b7805f0276035619f84ab0f32275c06887610eb212c43bf80df1786005c4978b630f960c7c1fa405f827601540b784b10ed6017c07283e30efe2f0c498892f16c6087406a8799142220ac5628a451486080c5138237211a129423588d91092180c4568eb881ab01540b784b10efe2f0c02f876b125e2d8c07280d5148a020c7ff809d084a0eb206ac16f00aa179c41b87cb0d5a0c7c51390eb002d017e080805f067e05bc4eb80d1095612743ae879901aa) (ReplayFast.packedGroup 6 0x6540ed820f1eda025407f82d1014a19f430f8701054215043308499068e0f141eb89150a8e1cd40c2813d1c1e02ec08c810d0b4211cc2db40ff902a08c415183150919029600184210592083c24f8095032a0a941668815058600cc16882950cfa0a8424c80ff0e7a1cd411782290dde04dc22981d10c6a122c1e28245064a002429b80a481ff205416186530de239c4197811901fe16dc1f388e908f903fe04a82950cfa053c2d68f810ab2230c0c88359159e08e44e58af0814b032c236885f08f90076161801d1d2e0e4c74b805500661c0430f88150efa12642a08661122a3a7c2a3873d0e6a0d1c1eb8185027a1af4707809d078602ec08c8403021a0a2c2ea85b706aa03fc04780a517de073c0eb8221078e206451d41d780063f4a0e7c0031446289440c8a14803b007401a8393033708c4649401d867e2fd41bd8e6104422fd402a801d23562a3a00ec003001a2fd41f182c3003a066c4c38a931406432c1558095093e250c34989eb126224bc40c82e105da28c45b4890f11a621a4122832505ae22c459689211655066e001800d0586181433d8a0b1eea2f0c4a1893105da071c084c00d01fa00ee3498239003d00760018108801b0034001c01d0076000c19f403b863a0072001c58f00050076001803b12a200ec6448373003906465b68d22803b000c01d8975003905b61f8836a803b066c00e82d103b6083c0ca8421052a00ec5f1863503360b44164849f026f053c11b926f0be10076181803b0336000c00e816d0cf604dc506416d8336007401d8003152a04de199901481fb142c1bf401d8f3200ec0cd8055003a280c50389f513fa1814250850b012a1d545f18b3e803b007433d8a8e803b00ec5f1819b00aa00cc3cc867b130e286c5338a310942142c04a8237072616b407e88d109e60f144bc8397098605b446188cd113e49bc41885570c220074132404583220b2201dc003007608f414e804480ef0a742a09218808b0114001880b07be231c650831108aa149a022c0030612202c732899c8077000c5d0803b0006202c3708077008a0b3c01d8303041e076c001880b0dc204dc31a823703ae0b242f3819d0c160b1a0c8c19d000a182c15340458076000c40586e1026e066c0228139023d01160018ba10336100401d81910006202c370813703ae179c18184a5008a1df42aa861702860afc0e78b4914e2153c5b741cf880241f41bc8a2a808b0644001880b0dc204dc181819b039e0cc42c98d29088e2de42288045096a342a0c8c00310161b8409b819b1402286493282970cea2a0c0c8855516b229940a18397103e430446641d78006202c0cd8b4d1d42075c5bc41cf88b241f40e0c9f70cea28ca09bcdef0005047e00b8a0e8077000c40581c1023e0be41928935048a082401d8de30522474c1b58137045e073a08fc11f0006202c0cd83b106622e8c80a43e5a2ca2a021d8c19b002e3a020e0c11f00062e8401c83030a12066c28c819b230e1dfc0cd8017141e28ac20083b0823f000c405819b05a207040ed81950842047c7b6833117461e4a08fc11f000607041648797059e0f9431a8935174202cc107854f1882359c46e43e5823e0b3c00181c105921e5c11b8ba1058e083a08fc11f07ca18d208fc00310160be41928935018a032c60d811f0d160dac117868887cb000c5d0820f093e116c233819b05a2053c0e082c9001e08dc937853f11ee0f1433e863f05420e5c01982cb07fd0ec62d687990a9e3ea40b78bdb0e310de62d48ab31f520f144978cb50cc1066e00182a30462000c405819b16f21b9c98487b68337000c405819a8607000c405830286e72e8400143238532287a18ac119065e0db2181c78b0dd2306c3448c6e85ff0d241b542c78942153c5e842bf80061fd46ee42b98a2a100a144c6190a7a108c2cb422782e61202104c003064a3b620f7c2991429062639f85450196002209fcf390e3903f611b85ad0ed62da45f9888f11ae312468883b11da2155c30988ff10d6249c205869510f60b1a061c2991435015614d8516802b3bf434c4003818600546948aeb01fa00e4001838500aa04fc29382091b6903be30584e28187030c09d405f812a1e22005c65f0c620992001cc8900be002c0778055041e119c00a8385059e153c0f7823d0ef61fc43eb86e12122000c0c4400b8016017a0f7d2cd05fe019c04782a10d3a067202fc0ef032a017c0ce839d01de01541078195002a0e1464482cf0a9e119c02f819d128a0a8414f823d002a1dec1c280550fe240a418885271836125439a870f171d017e077801506f20b4439587f100bd070e3bd85b91fda2b8482a40ef83de03bc0e141899c6e08cc0c48b0f0521070e00a80c317860a4c495823d259a4c4c17f8f6301f21d7460d87f10a02201a0cfcab5170a0002077c055002a0e143e18c110386067c49c88f101de24c20cfc0150186067c4c48a83111a00544c482ff0571070e0cf80c300aa29a433a867313fa0bfc52841bd8cea27f20cfc00b018503be5b4854f01dd002e370800a80cf08f414f806681df1fec26040c381862912005c0150fe21f5c2b2800b15c1030e00a87f10cf228f402f8082802b04ec0de805508b603bc0de80c300aa00542588bc312622da45388a8b02eb41dc512401580aa03bc2588bc30ed6030c00a8685060628fc069c54f01a5))) (q (q (ReplayFast.packedGroup 6 0x126415c40fd823602ea079c2bb1785030e0618a10803f2d8c00f89211589036e24c8c9c8187286c190805b97ea30aa01fc5151f1200cc73883d91bb600ee1148008803f08745b184fb094a20ac562804b0406038a00cc0950421002e01d8003001a002c152820f00320b3c2b181db003e0e1401c84fd0942009431a82e70f5a251c6c68fae803f007c852800b033a00647b6820f03b6065422d8003001a180c15282cf059a119c24f83a51e262dc4083401f8016083c00c805b003e002c0ed8bf5007d007e005801f027500ee005813a803f002c00c8195003e0a84061866f033a19f401d82d081870064005820f003e016e02d80031eda0b3c15082a503b60b34388401f8016083c00c845b03b6007c0018385054a13f40df401f832a076c167801f033a42947b6867105a2030c001800d054a0b3c2b1809516aa0b841738635064a32dc60e40c380060a942b181db0ea608dc31a8faf001a230c6c68c91128e279c3d580f30f4d007e00182a503b6007c1c28e03037d007e0ed801f17ea0b4200fc195029e000c0068f6d054a0b3c2b18195003e009421089e7128e23ec6c688850c7e0cfc00685631f7e099425e8cb8803f064406d81ce8017002c533801f0cf22942005c00b0186002c00f829909d500ee3bc87090ffe08c46d5873d08e21f9200fc01f0186006400f8299060a04e43b5803b048a092408f403b896219ec83389f4803f006422d800b14ce28fc0018a6f142a2f0c498802f14560d7c0fa400b8006003400c803b0016261c549909f15023bd42818931173a38b452287ab13ce1e9c17686851d0e1b348658a948017006422d800d003203f45e1893117e62e745b4803b021225b400f800b1db9007e0068003178624c45b48b9d167625b411c801f0cc904260018a4d01fb006401d80fd08b600343b58137070a00e46ce828b000e1b6c084828a826f000c5e1893116d22fcc14581090cda2a0c8b48a9d00e202546d64109801a000c5e18931173a2cec4b68b690ea608e400f866d22d212fa07ec01908b6006401d8109070a00e470184a1026e03f409e41378006003411b926514721e2400382591285042600c803b178624c45b48b9d17e6042409b896d04a6002e3a786090015094e0068edc84031c0428841378212006401d8003001a2aa45e1892f16c624c43b590af224e1d2c70a83c911b23b541be83ca8017181c018800a8213003400c8bc312622e745b4803b0ea608dc11c8109026e25b459d801f097e130c2b18ae6826f000c4798a388213000c5e180e70cf614640c18a008077286477a8003144604e40c18a2480330b0c00c401d902a0c9463f8d7304620a8c6458027062a02e456940198076065400e819d0f06000c01d820f03b60a9400c838500720094008863505ce02540e34097800608dc2ca4019803a00ec0ce820f03b606548528019012e127c149820f03b6000c0068603109a2204152867105a2025409b863b04ce04ec17082e7102a08c41b383250c69025e001819d041e0a943a982370472094c12a82510ce2025c36581c70276000c0ea847d05a218d41498815064a31fc6b9823108da08542248108838f003442241099bbe49e43ac8ad308fe150a04bc003033a19c41688603054a025c35e8c7f0275025e0068097128e1eb42b6801f16e5025e47d8d8d0c7e0424260403f852a0b4200cc003001a0074852803b032a0674301820f03b60a9400c803f0d960bb40a88261110e22044428ae9109a251c31f84b90f5900fe00c803b003a065410781db0006003415282bf1eda42940ce8603059a0e3c24f8f1312aa23644268901118600c4435886f0dfa38543e4820109ce196200cc003001a00ec0ca820f03b60a9400c82ed02a20fb44a38885199d006601d81db003a06740ca867100060b341528195041e006400682390ea600fc59d856d012e09a41554019a14a06540ce8603041e04ec001800d0472007c11b86350ea60b441f1881518fe08c419282a30d7a08541b681c7085a043c4288095003202c215fc00d05de15b404b8b5484d30034177856d04d21302155cc1312750a9e177856d012e0e02134c8cd1b1a20c44a382690c7a1eb201dc03b003a0932079c6bd05c20b7c60e403b8006003401d8a930ed603cc1c28039000e00746ce86db052f000c09c8237002228c2079c01d01e6169a104c0c51c1e0b7a079c01d041200ec54a901507c62a3400184f11526330414c8931125e432c5b4821d116203cc306860f000103ce001800d152600bc5188b69116213c414c849f012a32942ac854d21961dac46c823900020dc45c285a101aa05dc93c8a448077082400e800d05860a2c14c8e0d093e24c45b48b9d01e622c41f6803a8517000c4734209803a0c1208ac81518fe08c46b986bd1c1e1bc47d881150885075e2a6858c839f1df4380861f03222c2433041918efa1c0430f8661122a0f5c0c2809d04863ffa00ec081003903f600684a1112a28c451a860501f904f6001800d1526247c51c8299075904de0068f7881770bdc17f401d803a02ec09d41098ada007a05dc0bb14220b0c2588bc312623a5c052802f05620e4c380861f0efa19842a383d7027a02741458339144d02ee5088a3f058612c45e18931173a29145b480a512da2924458849f0c0a0422052c00314990076001877d067e0b0c40a801d054a) (ReplayFast.packedGroup 6 0xf0600183c08967003470a44a780062d72249c003224d12360018d04842b000c10a447f801a17a223cc00d1b6511ce0068ae488e30034804446d800647ca235c00d167511a6001903888ab000c6174451800642ba223c00321e5111600191608887000c4394437801a464221ac00321b910ae006904a884f000c7b74411801a32e2206c00d11a5102e00688b487db00341f64401801a250a1ffc00d1f390fd600189b087e30034789439b801a0e6a1efc00d10b50f4e006884a8793003443243c7801a21321e1c00d11b10ec60068dbe875b003458143a7801a302a1c7c00d186d0e06001899686ff00343e3437d801a1f221bdc00d0a610dce006869e86e30034297435b80062a821acc00d0f950ab600182ac854b000c15243558006288a199c00314dd0c860018a9a8637000c544431980062aa2188c00314bd0c26001859e8607000c18d42ff801a1a8217cc00306310b7e00186ee858f000c54942bf801a1e9a15dc00d0d310aae0068696852f00343d44269801a1eb20a7c003141503ce0018a3880eb1b2c566406981e62914001800d01e62a4c0a78039000e01a46ce8297070a2a343b584a510ca251c134901500ea4362134c00315263784540414f81e6291400180f315262a5450d898700d21dac134814f25ca367454783d30556254a0a7c14f01e601a4546800b202a43640dacc7f205a06d2155c00d000e2e744878c5b13ce370c34b855d107a1034295810111b1045640a811484d3053c40a80f3152a01a4546800b0aea405486c81b51f962a3c2d08e0d16ca375a12bc4ab0412092433b8060829f03cc5228003001a03cc5408a93152a01a45468a1b130e1dac005877f21422f0c22e8931125e42cc3798b9d11ae00bc5b18a310f96402418f80d1029e09261038209203a2c1a108c5a50421073e1038209240903ce001806901e6073c1c281390cda2a6c01c8007134d073e33681ce840f15f436986be83e7003464841ed8b42126a0e7c1cf01e601a400584b7143a2a74006898b15061dac856877f178624c4497893917ca2fc45ce8bf316c623c46df925b07da385441e8869114e07b43a78753094e33c40a482610cf2405c1d3839b0f4a18fa0f6c00d23cd03ce03480f30cda291c45b80750b4d03ce33680f300d2291a079c66d01e504568688bad092e072480e8c3e821313ec65840f3839e01a454e810901e6169c08a81f2821319b400680f30462073c034876b001612dc4c58a1d153a2a5c0f98931125e07b45b185ad1c2a04220f9c0690a422f0a0f6c00d000e172c5ce890f07da279c6f985a710ea376c21986f115e104266ce876b094a04244a98ac50b4e1bc46ed4109801a001c5ce890f005e0f241f689e718b6157408441cf800601a447341b58a2a35cc7c48fb0826f20547d887350e6e124401d4109801a21a42048877036903ce0349014807f145424c803f02123b840f981ed0e7a39c408c87748187000c09b8aa080d303cc0e780c3037e01a20e7c081018501a61c28039000e01a46f08e0322ad03ce00180c302720e143b58039123e2a840798e77094a2f0c09bc92f24de0d6a079c00300722a8448f83850ed6147451c84a524de24bc70640c3818635e473080c3839e291409b81cf01e6030c13482071d2e002c25b8679001a1dfc5e18931173a0fb449c88f1125e08745f8876b000e279c4a182ef12e6290c524824924b6181431f825510d1081e00582ab04ae081a15cc4fb1479081e2558575060239c4103425784ae002a155c00b00e6145424c8ef10aea12ac3be817f1d2e02741558e71181a1e7c5f442ab8b6e3eac2fb4269839e029212bce970a2a126477884ab0aea0c04738877d0d4a03342ff42078efa303464186a50c423dc42ee4137839e29140e7813684071ad44848737040e08ca0fac61f0e021ad424c84650e72056c69a41cf80b6000c00580f301861dac0fa8a931406073c00b8a310402000c0068a811526261c3b590a10efe2f0c4a18931125e24e417682ef173a2fcc5b188f11b3238542b3820310d233c466c8eff202d080e00688d32661080635e8201000d07d63b581f5002e03cc0618653001612dc07382030cf200343bf8bc312622e743d48d9901d20fb449c88f1125e08745b18bf10ed619ec4b38a010492496c43488ab04aa18fc3a7860708d1095600681490c62095c94a424981d210f443a883d0b52229c5c2833c84071af400387010a2231320fac0f30016073e2ba803f072503ce07981cf148903ce0798d791c1a07d407980c3126224bc0e78b9d001a0fb462d8b6304921e9c4b9855d040631c456242499d2e001a101c6530ed6199c1014211801a24e4478892f16c624c45ce8de10aa61af42dd4203801a2d8c25285ad158a234c70a80e283eb02940e7c05b01e506460db8008827b24bc25285ad1a2a246a079c00b01e62a540c88a4500062a4c1c9813d150237840dfc94717ca12a209ec003027a2a4a0c8c0031526194c00586bd000e1a141c98191021229120c8c0030b5a1294549876b15021dfc2a98bc3123624ba0a7c4a5086903ce28c80c3001603cc073867b0726053c09e89f8829f21fc500413d807e15347708d99045e25046358dda81e703cc09bc67b13f1039e00180e681e7002c00186bd01ce19ec1c9862d0d92259c084877f01e62802084c815007e12643408ee0820f)) (q (ReplayFast.packedGroup 6 0xacc1af845b178624c449b892f16d22e744828b630a1e034c5418a19063631ec23590cb098220d40cb8d7b150a370c7c381e5107a422c08041978c321b3c0c8c3250321034e040812b06be116c5e1892f16c601a406981830401034e192892f16c61a1430c86cf01a606460c582090de248148da837f083a090c0f6418b841246d435a86b30bd618940e4842305ee0642098c2090936108c122834a82570204098845b178606240958a1503060d52095c45b178624bc10e8b63046e04ac190845106663af41bf865704a50626515818301e504c650c831b145e04ae017893108b62f0a040c0810276020403481db0256005c31a82d1033a0b3c7b682a50262003c00281d90422084a098c2d10c321b3c613821281831b3c30c837f01820d62095c13b0113062c0ce82cf1eda0b34152862b02620acc0a582c9001e001498c860b12aa254c4818b9d121e1c5c0cb8dc301120aec4358877120e04ac49f83cd0d05022638b8197011104c6118819d059e0a9431a802f12a64c646cd82c90de204c2040c08108b206a4040801700d207043bf8bc3125e09545b181a7028f0ab40a380d113ae11c20a3c5bd0de21c1c1bf83ad0b42169418f8189040e08247ee8146835302040d48458842304bc3ab824883531dfc5e1892f16c6020400b80690422095c18d81a90401095e040801704aa01a43bf8bc3042224bc5b181a904ae364422e42578efe2f0c4978257131642b427e8a9684af2d8c33a9319140d06a636781a90956095c10382890b02014a12ac88d150509261dd84ab1946329c3af861b0d7603344cf816705ea0b72108c92f16c645fc519835909660e3c44c41a98b4a1b3c30c8b9306fe0306238831f0de2349c0cc81671cba091417b82d8810301a404082ad018228941aa8a1908ba1bc42de8d90818302045278081014a06a43bf8bc3125e2d8c4988081055a01a4017821116c60ab40d382450c321b3c10f80c10c9616ac3b8874d077a1d640b08fb100a6026c32e421188861d0c38a41a98efe2f0c4978b63010206a40344201864211446eb835a83530eec10f81a788962922040c069046202045128355143211743788d91026318643678c270e3d0206034808106320c84228877f178624bc5b18dd706b618643678c27024b19cc18840c18d9e315c3b880d08113370c4344081846201a4151808901020c94122814b01821dfc1dd8f07181e2f0c35d816112ca00f40928a8b15461a3409787570c362fec0668922825f309c6368c31018a4812060c14b064a0a8c118803504e2069c9968615025e04c406881a90c8a0ef41da901d0ade030416d41a995ae30c4806864882971864367821f0ee21d341de856f01824812092c92f16c609141ac84b3024a13cc108854d07ba13b2040c081011300bc49884a8810328cc5178a3b0ce628a41dd821f242e1172034c08900d2052c040831c82970cfc034c0690276052c3c680888297052c034813b011201a40ca800b00b62054168803f0dd505b65698fb8829702240058069032a067433782a10a2a19c41688f6d03b605b431a813b003b091428a881518fe08c41518325003a052c10a416d89320a940178953027620546b98c7f05461bc41bf837d0b420c7c01385f482a312ac2ba8301041213dc80140b7864a2b4205ac8151dc208bc17a816c811301a416782a5016e0e142a981db032a080401c84e5128e2504442889f05921d1416782a5070a154c166846701120dec0088635166202d40a881a8840301a416782a5016e0e142a981db007200942108097094a104205bc0b700d204ea096c3ed24b61c5c43540b780d20cfc2338f6d059e076c0ca82a5059a002c05b86530a6218d4100852f05921084096895512a623ec5ce890f08620fb492d871705c2010443488a904aa18fc0ca800b096e016c192824505a20b5c33e81ab0b920dca096c06900160a941678f6d08ce0cfc0ed80b70ca614c431a82010a5e0b2416084b306fe1bdc44c40b7867e119c7b682cf032a0a9416684b7033a180c33780b7004a0b2400293191a3625544a985670ad223ec5ce890f08620fb457888690082095445491ea816f0f2c31a833f08ce3db416782a5059a14ac36586c9025a254c5ce88d70e2e0b3443488570c6a0b3c15281cf0aa602dc1d0412d86b211c418f80d1025a092438b81f312810f2e19f84671eda0b3c15282cd046e00bc4a984cd06b212cc35780a1128e11fc44283cb02922cc2297c6850a5e25045b1835908e20c7c06882490aa6129448d4201854a1af401282010c3e1c042a984a503321acc202837111ae22844a9894b06b21c4c18f8f6a8a63016c00b452b856614ac297cd991bc2153412b452b92822d8c1ac8471063e03440f98248839f12ac0e7412d8d921b2c43484cd02590de63b68955099a12cc437400d801a0de200ac00d00290fae00683ea8a4f00343b74509801a1b6a12ec00d04b9141e00685ba87430034620400380060e820f2c00d03c914060068c5a825b0034096412180060482085c00d0215022600180888023000c00840ed800603b21c4c00d071113f600687cc88bf003422f44f5801a13d2279c00d17710d4e00683528863000c21844eb801a352a273c00315dd139600689e689c700343d744cf801a488a0fcc00303f1133600689608983003476a44bd801a349225cc0030cd5) (ReplayFast.packedGroup 6 0x65e10782a503b600bc468806901ba0a840ce8ab50b422054173823700de01242a685f90232005a0bac81504620c5400b40dd854a0b9c0ce81410592127c07740bb806e02ec09b85892216037205dc037001a02ec0528a1102b3289c0a8c02f028d02ee2e5806901760e041aa83210666124c07982370282111c1ad860b24de0f4c46188811226340c33a814f18fe1af415d82ab035a11b42198570817720540348499028e2da45ce80bb12d6285450e8a0f19963ea427884cf125e2d8c63b8c7303aa1a8c23e8a1f002e04642db85fa817700bc05d41479262086a05dc81514563ea44978b630282485c05d8e31041608c463f82a3063e08520a0c8150932186436780170c9604642db832f25c211f42fd40bb926200bc0e0405f805e2f2a01bc03702760034034830b221a00dc006806900be0c2c05d8a47024f19d433989fa817715d4255830106160eac5e1892f16c6054405d8c31018a097c2a285b30282002205dc57509560c042f287710e9a16842d980cd06fe002409386f11321017e01b800d00d20c2c1d58bc31422017c0524037801a01a418580bb033a0a8401b8538817701a4006830b017604de092832081770034034830b017604dc2c4830b00be04c209bc815026e15d42558301001208a407e8325048a20546188147092e0ef40ac91ef09bd051e80e80530376171209bc575095612442d98f150a8630c420a827282632f0c28d84fb15a9047e1d580dd80be2f0a05dc00d006e01a2040c2310416205480e82191862046c1c680ba80bf24c401791f6806f08c4105857506160a8c00c811b0bb5006640a838d068e0db200bc6cf026d003619f800d0276017c0068017041e12841678f6d0b4a0a940ed808100d200640c482c9001e03740ec86b704721bdc37c80368033003400b820f00be0b3c04088f30031037625085a5054a0b2400781d90a121a4435b401989423db42d282a50aa6076c329863506560b9c5b889410782246c3438018802f003402f8069010204ec1678f6d0b4a0a94069801703120b2400781d905a61bdc37c895311320d6202fc00d0276003415282cf00be083c2b18f6d03b601a404080dd0312003c96c8d8481bb083c0348131001e23cc00cc1db00320a9202fc00d027601a4006808101ba005c0c481a70c69003602f8a4300be02040068a4f014a194c2a9877f178624c409e82d2801b017c5278081023e01a430b800d023e116c5e1805f030628fa08fc0690102047c255805f0c2e44dc985411f80be293c08f805f00d2020430b8147001b003419941479422116c5e18931028e01a474b845b178624c45ce8617181a091455c81a91ce236ec38980cb1eb1051e5ce84371422158c080411f80be293c02f80a500d2020444586170ade1604255828f00be1dfc5e1892f16c6047c0a385de823f1dfc5e189311422031e0178a2680bf017c50c831b018e047c532826d025720d4498411f80be01a40408a8b018e047c0c48a8513060c6c50c8653051e1dfc52a8bc3126224bc5ce8501003f370c00f89cd10d2157415f411f8636286406e8a6508b603962ac84a12139031e02f831b143201a404080c708b62f0c498802f01ca28ba009c77d019627b40098440818f017c040806901ba005c0c481a7145d017e0638355023e04ac02f83328257031c18c811f0b4a01a40408617051e0c442868bc3125e2d8c10e837f0de23794846411f818e01a4040811f06320ccc30b800d8efa003208fc0c7010201a406e80170312069c07940dd81a601a2063c0810ca6031c06e845b178624c40718b6902ea29c206ec069010204ac08f8189018e116c5e18931173a065c538848d144a2a8c6088ca50e260afc362825903be03741e1419788b62f0c0cb806908b62f0c4988b9d0c2e1df4122832503521c4c1708c1d05ae032c2ec8e710e5a002484483db019906a62b191af12f620ec22e40e5864a0392063c12b00d202043bf8bc312622e740c4811f034e378435e80c681c7154c49c88f1125e2d8c5f285a506fe12cc1cd803d01c613f417841a7851e12ac0638c310b02177a08fc069010204ac0c480170efe2f0c881811f12de28d48bf84fc831313844cf846082570204095845b178624c45ce8189091a39b20c4c45b178606240c1835e83132f0c0c48197830628520c4c931005e0622098c7010d9e144412d8460825701a404080d3851e30aa040c0690102034c00b812b03b63db409d820f059e0a940ce845b02620b240078d2c82630b3c15285630c6a0b34315819712aa254c4ac8d8d173a38b44788d850e260b841768130832f18d4167819d099a065c2d2835909662262095c0d308b2034c12a80d302560c840cfc675029d04ae04080d3033e140c095419f837a29a2069c08101a63db409d820f059e0a940ed806908b6069c0cf800f000a3ff20cfc19d03231b3c30c8231059e0a942b182cd0c56119c24f819112aa25641ef8d8d105e23c411c8cdb0152067a0c8c2b30322141c0f988ea834f0b3c152856303b63bdc31a40d3810201a431580d3153a29c418c8a8b1336123451282c51aca3bd451d89311272293c5b48b9d1c5a23c425c871303be0b847728131154630447c341318d0a1b3421d843f0b9a12fc2d0849d094204c2069c0d314860204069845b147e0294095c18317850406199802f1455034e04080690256)))) (q (q (q (ReplayFast.packedGroup 6 0x46c151836e806f0034034830b001e000403c803701030034194806903fe046440a80811f5224c45ce8f851bee0b8435e836b08ca08bc1868dd3036e059c1d7865081030c2c0de40798616012c01bc03714d1012e00b830b07c620540098fa9126224bc5ce8b631bee1af41898ac480270d7c0de400f801e18d415281db005e23440ce8f6d000200341128635054a076c173823700d20c2c2da820e801f004c00780a48027003c5088013001e003402f82b900be01a418580ea8027289c007c001001a01a40078a9d0632289451d8b4905ce131418c830b0b6a29c2007c001001a003c4b58355143a283c0098a15004312842ac84f121963ea40b783f112621a9c93b4013943a1d04034400f801a0004034802100260544190812500260544190800f0d9e31fc0cf40138616004c09b4049986215bc30c882880270c2c009402181e60084515803782563ea2010c069061647da009c3ab00bd003e161800f063228ec44a8a70801f0b0c252800f046e017c1c083210666111c1ad85ad012a182c2158729079212f41e882e505c623742ab8878801f485c27c4001801a01a40008617006e008404080b100d616dc0658245001e0e54009885f00f211f405d4021806e076c152800d0c6a08dc17380210a9a15d4024820e8043003401085b7006e0314000803703b600340108069018e04ec3be80790b6e185c40a80150096046419787030bf20614653883f076a134c32e8b28818f0a9431a82e7046e0a3c107930d051e16dc062c13b102a0fe2010c03700d2000400680c5004215ec6188eaf027500860008e7100d2185c006854700f2002403486170b661df40108542818b39c430b80bf8efa414a01bc0690002185c0068037016216dc06580bf00f20c0424d8575266a11f205fc0cb0b6e01ac034808109320a3c1618bc312622da45ce80bb0a9a15dc2bd847d08da1c4c61882e115b2090c24d80bf006607d44928428817f08b40b08c051a72194205dc0cb0b6e185c18084d90eb2090c1c88c6d13521b3c0ab81f4816339c40588079017615d42bd847d1862031c0808008817702c473880dd0c2e12442d980bb0a8a222c0628b0500a502c673886170932035405f80b081ab1d642a080ee81631264738861701aa00cc4928c6d03122c1402980c5090202c42a240d5851e39c406a800902fa42ac3678c310dc6089a06ad0130b66107c0bc80d48203088c39b85ed0e7103be3ac90990485037673886170a8e0022063c617092216cc03c80bb017f2c1423e40798486061403c40bb8c2e15142a180c5267102c62d984288103020408c85b70652032c0864081902a39c4040811b0161020640a8e71010202c661887350e6e125c88c4081902a15ec17b838d042d00de01b8319144a28ec017838a806f000400680371422283c0348015143e13fc7068931125e2da45ce80ff13ea02041478f2081032d8c1aa86a312d6285466590cb0982133c63988790df238c201bc001001a00dc052800d000200dc04083ab00b10206034828f02b101665e180c7126100de034803701020c4433f80588103205430b84990efa15045928009023216dc2fd857b08fa30c434040599856053a025c575102a222c30b856f02360e3411884ab04be15142a1836b017e05cc13d40418cfe053a01bc037028e00dc03480150b9618ac5b48b9d121e00bc080850f08d628d485c8da51b8613c47d48041104a31cc49789391152218c02c86f916c62fb40898e3103fa03fc4fb88b10266037201bc069051e00dc1d58bca806f01a4017828f145203fc33f89f6802b1384367818d09923b8a000c0bb000204ea007c2450c321b3c104864d183e0e54004885f236a11f41218300800300dc05d819d1eda076c00a800d00d20204002804b05a2084c10782d1093e0204164860b001e0a9431583e309320b0c019809500022144468890101de0ff41e284e90b4202c2077c3b9075e407490280b7018a46dc06640b1864a091416188150cb205c40c7829101621d5c0878c6d07ce4074467846e8003127c3058b69121e3e1c4588fd7055608e421e8375000102ee00a800d00d202ec5278a9d0102012c7e040bb802a003403480bb14222874040804b0cea27d205dc015056600dc05d80ef148e029451f89730a3e292424f90cb1f52182c37983f1126224dc4978253173a24145b1823908d6370c0f28869076624fa077c069017600dc51f8fa912622da42e988b08177005401b800d0b9601a43158081009602ec4c58321152e2814534849f219613c47d48931125e24e45b48b9d121e2d8c2608bed08d6370c4358869008231cc43089211152044c71881fd01de04cc52c40ef87c622c406ecb2d0752184417f40bb80d2003400a80810096049c00a8069001a0204025819f00d2003400a8081009600dc16183e3056606f4315814716d2243c04a8675178624bc5b181bd0bc647047ba8a070b6238c4261860b11322cb40fe82fe8103186436782090c9a0d240c591b51f62090c1808577051211f2025c20b010240742bd8c3108dd005601b800d00d2005454e8a251476293c5388f6d063219cc53082e7028230440778aa2802b00dc006806901760a9416681db033a083c31a8237005e2344480813b01ba0a8424f84ef079a012c15381970592003c002860b127e00541e381fb035a230c437839f10d5) (ReplayFast.packedGroup 6 0x2d8c0c89319059100be0ed8001033a002c0ca866f032a180c25b813b059a0a940178635008e0b24012931912a62e7412e8251086100be3018237005e0b9c23f88ed12a60d641c7887b0d5e22944a3833d11f6221440e81490c7e099c0488074808f180c0e78553094a07cc4a0812d0e260de412883c8805b006c50e840f0002429400d8a1d144a19b450d8055096228646e0835512d61dfc01683bb043e0c8c974931912b223c4023800109620c9450c80af201a173c090812e808f000402a83bb043e0c8c98c8953121e2554481909b00b2129402385810afa30c41578052808f182c7838001052608c40098f1f008e3d5c0368069078a0fdc499865880db1c742a28477068e4032034c3bb184e1af461882ab20c6026a02cd31912b223c44a9890f12aa20bc30583f10cd213a411d80af07d6154c2e7402d943237041aa896b0efe332c16581ef0ac60bc44e0882f1ed2366a00dc2990001004e0bb906c801f1b3c7d88738800301a40008385007204e400787650e8a1d1c3b582c9004a004c32987090c2e148c84480110e3601ec31a801b0ffa1414198834305060a1413583630d61006e15282e7059e119c2a98269128e2504442889f04c2098c21c801a80270c74007c01302760004034800f005a185c3fe87090ef21d240e687e4805b004c0528013000204e401c8069005a0b0c0768058805b003c000813900d20c2c01c8011023d003e009800100720e14034800f0e121de484483c50efe2f0c497821d005a423418d402d8efe2f0c49880ed0059003e000813900720e14034877f178601b4076800e80db0e141ad8321094a182c061405f8aa6299201bca010cfe295200fc127140a19fc52c4013800204e401c83850022007c00982a5012e18d4319820e8027000419887ff17460004198803900221ffc09c806900260c8433a814f04620a8c1b3836d084e03d4753856e80271e34009401f800200e40088139070a00dc00f82a5033a025c16480250c6a129430582e7078e250413485530f1a0b3a00fc069000204e401b80390022007c07982370f1a0e14252832100720d6c30583c911ba0f0c468801101e60e04198877b0efe0c6c27386750b46201421c814f0caa0a8c1c48ea71bf900de034800106621dec38486170a464164147871b211204740c2816a803f00043c680010272004e01c8011070a1dfc5e1800f92622fcc0178b57145e28d4006c5a30d19000619f800f000201a40068013048a007c1588a4f0efa04ec7de8f5a803f091425740159ce202fa009c00d003e00041618a11014a004c01b400d802a007c034800d001e2054014832f023203fc3be86170e06061441f8ca71dc62c9c296838717d61d8c393828106290056034800d001e007c40a8029065e03fc0198499124a00540c4893d1c950056006849900d2003c07f8033124a027400f881500520cbc08c877d0002005402f80d7093201a401989250c2e0b0c3b184b50116329c08683970b4201e40368037806e18d203cc2c3094a0e041aa80f306660d6c0a78445046e1f6446183c705c6227c3088613081223fa036c013142a15644a7405f80d20034007801f102a00a424c80ff0066249404e832f0efa30c4232834d045e014c1dc807f12f100de0ed8895041d00a63be86171ce202fc2a3908900de00241ed847b20a217d42fe873501ee30c200fc01f001e1df40148245006e0ce40364037803e01a40078617001a1df40148187051e2c34122888b1ce200248039089092206141ed8b05108e014a014c069001e0a3c006801f07562c343be888b0c2e00a42b78c0d1572162c378870b1ce20cdc87a81170ec61af405684df18ea08d42d0808f028600dc4aa8a1106fe131c18c4037910a2f941328730803f007c034800f00530a3c30b877d161a2c4c7ed8762803f01a4069800e802f23d4389401380be2f0c00f8a2a801f004c09d8013033a3db40ed82a5001e000400680690b5a00a41078559002e0a8404a869c802f0a9410785591eda16b440a81db058602547eb803711861b3c00b889f18fe04641ff80b306521b3c8da883f0ca20ee41d7861c809725741bf402980260674007800d00d20c2c150802903fe14e2014c30b054206740148538806f0a947c088c3159e12840ce82cd05920094002860b038e0f1c15582ed05de08e42044013802645e40098001001a01a450880a50616147c0728a3e803f02ec4984013801e00340348013153a205433a8a0d041608c480e832521bd004e0078001001a01a40098355143a19cc50980810095004e0078001001a01a401b8137002607fc0988931125e087400f80c5021220d4528401f826e01a40ff813112622e74280892f16c600f400f832903fe046440a86190d9e030405a80b1198d004e0008037026e003c03c910b178624c400980c5906a29a203cc001006e04dc007800d00d200a403483ab178624c44978b9d16c6140401e8079003f049c52c801f152d01e630c86cf1f62030403c8d270d661684770841704e500a640a820b029608c4014858b0236499c0624029841630c4029816100510316118820b102a002402484911c463c5205dcb691f5902c624b833503324812009ce57002501e67d8881500120d2411480fd18620452009cbc312622da47d68012806f0034007803700d20c840cf8815041631fc118901d1862)) (q (ReplayFast.packedGroup 6 0x24c44978939173a2d8c478803d017244e40038297149203a451382e9149e290c41b84430ace12cc37b9016817300043be861f0e023a5c48a84070a8e06141eb905d01a2018c1f983ef09b902460068091016b0004165877d016600cc1ec921a8167415c00040ad80021df430f807681230034000828f0efe013c17090450802125435e80070e020d72027c001047a0a7459b877d051e415c6318ea90a8205a40f48cd2803712842ce400d801a006c052400f812201b2006c01b1c4e003c0278001003602b4006801f02c60c3c29a931308d2186c21a83bf100d003600d80ad001e00e41c280b10efe2f0c523803d0cea28040068a068163000429a92cd26260a7c21a80f91d4e014c570822d0e1e123c06440af9ec60002056c01b0389013e00081c30ffa0532010c2eb04d1006e007801798320002007c00f009e0292007c04f148e003c02780210036000451f84a70cea27e498982e10a16005a00dc00100420c3c0278e24801f013c523804f0ce628f433a80af015a013c01089f90002003c0b1829f26264b3468084690ca20b0c17080a3002e1534268400f8002126430c86cf0036087c25d82870c960ebc029815d0132090c289865d0012056c00740af809e293c02782ad015a008452380010ed61dfc5e18931125e2e745b184e308861af437886f3149218646298202815b00040568021089a0c3c00f40ad804202b454e8001061e3f02056c04f148e008402782ad0ed61dfc5e1892f16c6110c37886f30b7a2922027c021009e00041908043033d013e000804f0042010c22c407f810e01fa04ec001084a09fa04dc0a30a8902564038000811f3b9c000404f8042023c0008095008600ac00f404d8002013c026811b060e029a04bc50f12f500ae00087f7053a010c019802b009e0c1c3ad911b075e0d1c1ea83fc8057000402180330fee20546188aed08ca0d341dc822907fa087c015403b8002205411e829d0fee39946188aed077a161c56f8e3709be115c3f980630826193c1a3827506d20d9c08c803a812b0004021876b0efe2f0c498892f17ca2da45b1821d10562b143e280950122007a04ac001008601b425280cf22e22e940174091800208f414e8e6515da0ef46188c27092a0812047c0010042010c00f808f01030224040408f80020084021808b803e01fc03640898002205414e804f023615ec88d838d068d02060008043006602043fb881518622bb41a684650aee0ee411481d108ae11d4390408780021fdc14e823d095639942ba8c3115da0ef471b84570eee137a03dc00100f62bb2036c2cb006614a40008033053a411457690bd0eb6186c1d78403073201b4324408180020a747f082430c3212ec10f8c6d118a014c1d790450132468a03fc001053a08f42558e6518622bb41de857d03ed01ee0288619155e1074762406d8e66334a017c02d005d01a633682c68043008452280830043008414582c680b3000428a81028043000414e8069151a2a54518898700da299c7d48183004213c424f8931125e2a045ce8b6300b231dc63981d505d21a8c23e8297151e1fdc35e8055045201ec88d8053068e16cc78a407b902a11f420e904908c63ec2036c00100d22a54546806d0ce6295c03d85150ae6405203dc02d0b5a261c3b58a810efe154c5e18be505e101b6000829d047a399403484ab00da405403cc5a700eb14542b9406d805a261c54a8a8d0ed62a043bf90a108ba2f0c37886fb0dfa42cc5f28e0f07620bc42a6856726620754029841d010e150a034c001053a1dac06f866d13162a740348a691f52432c0c184f1093e24c44978a83173a2d8c206925100b221e4639816f06b20eb437c85a1152e20543fb86d50bf63c5408c8b0080d3000414e823d0ed6399403490150b4e069414680510a42051470680e3150501a6000829d047a39943b584ab202a169c11881a5092a01442168521028a383454190ad126224bc5f2845d07622e745b186f124a212cc39c89db0da613d202cc56d05d61c4a02ac0010fee205414e83150d7a001c7d8873a808f00040af81551dc21e42017c55303c100b61278000803b0c7c4af401b8aee1b640e9400b9bc20afc2ac8a6480070c0427b80088003000400d80010006016c28b800b052a076a005c0010006016c02a40038002006c005878d0005002e000801b001600040018139003a0a5428b401d80020a4c3ff83310072004411890e106da109c07a856f1cbe38ca005c0010016006e258813a8017000400182930ffe0cc4005819d032a19c4168823121c20db407a91928017000c00082990271000e0008293005a000c0ed829505a204ec1188815001605d410585d7102a30c410a811b068e1a3c1b7400b805a000c0ce8f6d214a065430187830016076c000813b102a0a541688231059a0a9414981b51ae631fc28a801d0592426c11b82e7003602e42a68575004e12942d6831f10e1006e0008293102a08c418a816c800700b400082930036289450e8055096208c440a804702ea082c191802f0006258c18f836d06ce085408d830318fe4cf2001c001052612c402a8231102a082c1aa89530ce6284c1858c7f03de1af461882150006046c0eb8346808f006c182402f864a204a016d0a5000200b415281db1eda0674167846701420a54168813b005e022410780950ac62f3487288c30c6a) (ReplayFast.packedGroup 6 0x4c4c9668757086a441407c817b05f208b4024400d8002002c00683210536053c02180688033000411e81a50b0e15cc1468231102a0c5400c85e10ed201dc004401d80ea0002006c01d003e0074006802b2029012e00085750956145402c84d709b60edc86440278b66048a00ec0010086003400e931b0002010c11880550ed6009c2d38ddb0de20144336804b14cd0146534804b8b5a012a013c001008601e200ec0010086003498d800100160a4c021823100aa1dac03185a7102a35cc63f86f100a2153400e802680a300046b986f118fe024440a8051089202245d583470b6601f2044c09105c237cc4a08b630bde0dfa028c0010112497402885b3068d018e000800b0526010c03185a680fb02240288077882a150a028c00101361492006c00d202a003c00f400d8002010c98d8001005a0144021877f00161dac05e85a30aa6003409482f11b1a02ac7c0824c801b000411e81a500160a4c732805100861dac2d185530b4e129424a800d1b3a001c272841103b20b4c4a0921712a6227c293882a801b00042a982310ed6383c00683470e721bc45628d5112b20b84478884f021e173a028c051011601da03dc001048608f4367861900f62314183930704f2027404c4077a02a01460008043017a0004021931b0002010c2d380010086002c1498067059601dc03e841d00a101f62d4876b0186251c4a0894b1b1a20bc5b188f11b364b8c2b18cf880a3014411886d3001a03143ab86ed1b5e190c0d040778002010c005829300ce01dc16582310efe1dac82280b9018625044a58b6311e201f40b9831707f6120c2478347011a0d9203ec00100ce0244118823d019e025c03e40cf8a9a115418480f105be126c2d085068187001c2728d850c52427a03ec0910002150c2d0807c81730004822804300ce0244165823d01861094211831707c20d1c1fd8bab0e5e03143ab81f90171031690d800081870004822809101861c7422740c3800208f40fc4097800241148d181f90e39023608790f680ef079c5194067800208f414681a50afa018c1388377027e3322031c001047a06942be828d04620edc26f807704ea06840bb806700c501de000828d047a06942be83b709be1c34033c4190e39010614d8a00801b123c3828738801700040068077011a002c18880670081023600580a500ee0034372828f005201b203bc00b001a02cc073403f902a00fa00dc0010efa0a742a580768017006c005808d0186442c5e18931173a025c25382be812f003406286bd16b20e5c006808d018a030c00d800b0c2e034c24e910b012d030e00080c5011a006c071800c806f019c000401b8002031400680c11116014c04f80370036000414b82e1048230ca01bc001001a031435e8ee302ba30ca00dc94717ca0e8c5e1400b818a023400686e5006e005c005805f0036030c35e80d7178624c45ce8df714a219fc4fe40c3801a03140058815010f3abc08c80de80bf2adc506401b818211f4067400b801a02340628037002e185c329876b238e2f0c4988b69010e017c00580c30d7a006a043c08d006e003407280c4806f000400680c50182185c445904500a6027c12080d1006e3b8408d84df076a08f436b876319da3aba01bc00d011a031437280d7010e2f0c4988b9d01b61af46f0803681bf000414e80df065e0da2072c00101c73e9c36040df80021df430b9045191e0d7406ec70b2435036e000888b208a0304029809f0482036c7578ee10236083206dc0010e9a08f406880c11116014c04f82710f2a136a06bc3a30001021e000888b208a0304029809f0482034404385810ea100862af802081ab2e6400040d380021df446240c5818a02343b940cf800208f414e87f706ae16dc2d98aca8017471c00540c5811a03141c940c7800207c461e40c5811a00d40cd800c818729c40718a6480bf156402f4097894e025a05cc0010552411413b809d02aa057c24240918002090c0aa8d00811b00040068091017202345c3826a8183000430b911e812f2f0c4988b690185023600080b901221264006877d016603041618033178624c45b48b9d011a185c36f911f18da249400a854100a610a404b84a5094e0afc35e8b59072e030e25f8a3e812f11f42db81a2811b02e4006809101820b0c5e18931173a02cc04680072272030c5248a4f080203a45e1893116d2025c4978b63121e1dac51382e9147e127c63984b30df206c41a9408d818202cc3be861f0e02023406182bf0d7a036a061c55904410236000877d122a061430f8015080e0f5c059823d048616dc39181f50a8a023407d8e0e81830004059823d0efa126428a8033020e22bc1ec80bf1dc2132c26a92f71fce1d8c32d8738817f000428a823d0efa126402c8623030a42647d585f7039a24f205dce711d5e376c1fa8229045e014c0048453091500fe000803f00ca31fa05cc091001a02e4014c001102a2fd401f829d0c2e00a46368cd0817320545fa803f058602b4003840105c2000411e829d166e1df413b921b1d96166a005cbc3173e002a048c02d001a02441c28105002e06fc420409180020244156800d0ed61df405c877f178624c44978b69173a2d8c27186bd01763cfc30b806716b2447c1cb932b214e0fbc22186f1211102ee30f87011d2e151c39b89b7046502e604882ad001a1dac147877f1786))) (q (q (ReplayFast.packedGroup 6 0x28c072401180d2205419280e28013001c0098007007a002c004800f041e12842ac8635001a20540ce81950c063db48528049046216b44a282a100aa0c546b982c30de23ec41a082c9008a246411d88c312822084018826900420ba441e400f810a001c006819d032a001c00e8782801b003c0038009033a429431a8011000e002c7b682cf041e12842d2819508b6042c00640159b1a00ba008c0110109004e168819d000e1d9a008c007001242940ce80070c6a01e405c842d001b001c005803d1eda0b3c2d28553032a180c05084a5005e0fc441783c91bf63b5c11d83cf15b6207445e887b09120e9c5fe882c8007000c0348073102a022460e8181014602aa004c007002200340ce8195073a001c0ca866f0542004c3b48815011208c418a8091004e01f4004401398fe0224058847c802300340038195011200640258c68801b0034007c069064a307465b8096801b001c0068635000e00f400582cf041e158c0ce81950c063db4852845b08ce127c1d2802d0792121c4f182b509d50036003819d001a001c1ce8194801b0224033400b854a001e00380410149001e003800d0026035c007865300161dac069803700c224ac0088bc312622e7400a805f004604f46cc40238026129a00ac007001a002c060861700e631b400a809b00a60ce43544013801601cc00680071116026c00f80750112022a003c00f001a002c00383851c06147401c892b009d001e00783930a32008c003803f05860884020892b00e2100400983e505c215342ac800d0016019431180d901960052032c00d0016090c18080d5002a1884066404180160324006403f801e00fc4958023000e14641c98033001a002c03980410a2a041c1ec8397076e02fc04d854d09aa36640098077128e092c0a188fb0676181431f40418082003c01f892b0046013e3bf80130aa60f92020c023001a002c0638023001e00fc495854d0aea1dfc009403f801e0e4c006800b00d200fc0274023801e146401182c304420194495809300822f0a032c0d100470194006400f81660036005806d0046002c00683210cea19cc0a780cf062100360418e2700d6003c04681b90ab2128401180bb1cae00d40738083001601cc3b580bd015e00349968601014602b44918953063e293c52389631491023601180cf001501ae011800f001602f4057875d0c36028c035408381a2003e00780230016016471340638956018a00fc083018630c4047400f8046002c046801f0616003a049cbc3007a24c45ce8b6900161a1400185591e5a3e146fb8093087e18dc0ef86cc8047071406881c500464052035c0eb00d630c4073809481170a3c0058059035d018630b80730116090c03081850176345c59480c5200e01ac6dd82d8806f00dc3be86170e021b7c10f83830cc101060208a3e812b033c04a8c8109a1016602c80ef13e230c4041809e81a3002c034880101a1036e1048c1c80c7018c26f40938942142c049406d80720042001c00300da01cc10481dd0005036603980d881ab01cc93880270a8903263be80c881a71df400580c981122f12032c00b00e6187c3be80e903960614123842f01c201942e240c789561df406980db01ba18840668134818b032c80982b721b60f5c06640a780d203141948110812f01a405b8d81018d011e19381c901a9008e00580730092025c0648069064a3074011819306ce0d946f185f3008d018e2be8581013e018c0294001814e0002078ce37000103be20d800081db1b1c00040eba6260002074cabb0001039e629800081cb0d8400040e397560002016c02d05e1037e3fb800081bb2c4400040db9716000206acbe7000103462278000819f29ac000404380860002064c1530001031e7548000818b171c00040c38fe6000205ec535000102ee7d380008173069400040b18b820002057d2cd000102b623980008157468c000409fa22a000204ed2f90001026e7a8800081333c2c00040979cca0002046cdd50001022e697800081130a740004083813e000203cc23d000101de13e800080eb09e40004073847e0002036c2fb000101ae17e800080d30bcc000406584de0002031c165000101860ae800080b3058c000404985520002006c29f0001000e23e8001047e082400680028083060c521400384860184001841d13dd004e5e18b9f09c90036000820903963d243138f510da61bb2005c00100160a4c0068041125601240b192cd262611a407c82f903d6004c02c8001259a4c4c07c8fe9086a058c234880701620efa02cc1e3000101260208a4500e600040058041001a24ac5c38082801f01b4147800e8083000460c800d801a002c02080b312550106000823d001a1df40058293008220543fb804900b200a40268c3101ba1cd202cc00d0082016c019839300a300043be80ad017601ac90d4041801a002c02d8f61001a016c3be800b00920144036804101ca12942d280d5063e0cbc5c98e7112aa12b484440518092003402d80b507250126000823d001a002c1498e650092222c5764049801a012400d8392809300040bf822b2026000403280c6801b0034005892b0002012411e800d00160a4c523866d0ce628f424c8a45015e4c4c62992cd0eae10d488280f900a63a9c0bd822d01920d143904049801a0124495800a8093000400682ad047a002c14981c5015e) (ReplayFast.packedGroup 4 0x1b3c30c806900e61acc69380ed175a11941a48351069e124420b80008023001c09d800b000e000c0048f6d214a067402182d10022009400281d9059e00ac10940118016001c0018f6d0b5a0024006820f0ab21284852819d0c321b3c00882a109de015c1e688d116d6235c1cb837121ae03c42028ec4802342940048003001a00ac007c0071eda001c005803d059e083c2ac821f072e116c00a8f2c801b001c09d800b000e003c00180091eda42940ce8043001a0b4401281d9065a0b3a007c0071eda001409d800d800e002430c86cf184e000c7b690a5033a00ec003800b007a16b425282a1059e0b5476b882f005d000e003813b000e00440078f6d214a0674009801905920094003860b00d2003400182ce8033003c03480da8027001c00780091eda1bc400286190d9e02642f54011800e003c004819d00b20b4410983bb003e018a007c0070276001c008819d00260b247b68005004a18d4852800f059e001c004804305a206740408212802700440048089013a01ea008c07f00110036003800b00e6083c2b18d8512be252418f8913001a0b5a007c007007a002c305820f0ac636144af89491282244c5b182bb099a06cc15e887b09461042006c1ab05750026003813b001a20540048011001e01a40448325016e30741b383691b02)) (q (ReplayFast.packedGroup 3 0x1e4014808901be013461880868013005c003803d0016000c10782cf0ac6000400286171eda0cfc233845b093e11e4016840b11a223b46c684b31d7a265405483e908bd0016003813b000e0004002805b05a200cc028872a800b001c0ca8001000a0a8401a819b00b9001600180b50001000e00080030c2e1df41478b0d00f21d8a001c0070276001c00182d10002006c395400381660006003813b002e001c09d80070012067402182d10426002c00380031eda000401290a5000a0764167802b001100060088069001a01cc0018009214a1864367800f102a00047d880a702320cd47098dd100de17f2000c815008e) (ReplayFast.packedGroup 0 0x3813b0012205400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h52 h58 h64 h91 h120 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3300,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1850 u116 116),Z2488⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u91 Z1350 91),Z4140,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z2005,(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,Z2234,(R u120 Z2833 120)⟩,⟨⟨(R u91 Z935 91),Z3922,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1661,Z2362,(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4060,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1890,(R u121 Z2528 121)⟩,⟨⟨(R Z468 u76 76),Z3625,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u91 Z1405 91),Z4160,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u57 Z2070 57),Z2726⟩,⟨⟨(R Z790 u76 76),Z3833,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1549,(R (R Z2272 u76 76) u107 107),Z2858⟩,⟨⟨(R Z999 u116 116),Z3946,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1705,Z2382,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u121 Z1251 121),(R Z4093 u32 32),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1925 6),Z2573⟩,⟨⟨Z612,Z3696,Z612,Z612⟩,Z1450,(R Z2140 u58 58),Z2759⟩,⟨⟨Z840,Z3873,Z840,Z840⟩,(R u91 Z1578 91),Z2317,(R u57 Z2919 57)⟩,⟨⟨Z1037,Z3983,Z1037,Z1037⟩,Z1742,(R Z2429 u107 107),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3470,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1291 u58 58),Z4112,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),(R Z2641 u116 116)⟩,⟨⟨(R u6 Z647 6),Z3742,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,(R Z2169 u122 122),(R u120 Z2790 120)⟩,⟨⟨Z884,Z3900,Z884,Z884⟩,Z1630,Z2340,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z1086 70),Z4003,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1798 u107 107),Z2468,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3304 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z411 65),Z3569,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u91 Z1370 91),Z4145,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2034 u56 56),Z2703⟩,⟨⟨(R u71 Z727 71),Z3795,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,(R u12 Z2238 12),(R u120 Z2837 120)⟩,⟨⟨Z947,Z3926,Z947,Z947⟩,(R u65 Z1676 65),Z2367,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1198 120),Z4078,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1901 u69 69),Z2537⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3641,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨Z1412,Z4167,Z1412,Z1412⟩,(R u57 Z2081 57),Z2736⟩,⟨⟨(R u1 Z802 1),Z3840,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1563,Z2278,(R u120 Z2893 120)⟩,⟨⟨(R Z1003 u116 116),Z3956,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1716,(R u43 Z2388 43),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4097 u32 32),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1941 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z619,Z3712,Z619,Z619⟩,Z1456,Z2147,Z2770⟩,⟨⟨Z854,Z3877,Z854,Z854⟩,Z1615,(R Z2327 u125 125),(R u57 Z2923 57)⟩,⟨⟨Z1045,(R Z3989 u32 32),Z1045,Z1045⟩,(R u43 Z1748 43),(R Z2434 u107 107),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1295 u58 58),Z4117,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1977 7),(R Z2645 u116 116)⟩,⟨⟨(R u6 Z653 6),Z3756,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,(R u43 Z2191 43),(R u120 Z2794 120)⟩,⟨⟨Z894,Z3906,Z894,Z894⟩,Z1636,Z2345,(R u57 Z3001 57)⟩,⟨⟨(R u70 Z1095 70),Z4009,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1804,Z2473,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z3308 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1150 71),(R Z4050 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u12 Z433 12),Z3593,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R u91 (R Z1374 u75 75) 91),Z4150,(R u91 (R Z1374 u75 75) 91),(R u91 (R Z1374 u75 75) 91)⟩,(R u120 Z2045 120),Z2712⟩,⟨⟨(R u12 Z752 12),Z3805,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1526,(R u12 Z2242 12),(R u120 Z2841 120)⟩,⟨⟨Z972,Z3930,Z972,Z972⟩,(R u65 Z1684 65),Z2372,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3339,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u120 Z1207 120),Z4083,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u6 Z1912 6),(R u52 Z2545 52)⟩,⟨⟨(R u12 Z553 12),Z3654,(R u12 Z553 12),(R u12 Z553 12)⟩,(R Z1427 u76 76),(R u121 Z2107 121),Z2745⟩,⟨⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1567 91),Z2299,(R u120 Z2900 120)⟩,⟨⟨Z1019,Z3966,Z1019,Z1019⟩,Z1724,(R u43 Z2399 43),Z3198⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1270,Z4102,Z1270,Z1270⟩,(R u70 Z1949 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3718,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1465,Z2156,(R u120 Z2781 120)⟩,⟨⟨Z863,Z3881,Z863,Z863⟩,Z1621,Z2331,(R u57 Z2927 57)⟩,⟨⟨(R Z1055 u69 69),Z3993,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u43 Z1763 43),(R Z2460 u64 64),Z3237⟩⟩,⟨⟨⟨Z315,Z3510,Z315,Z315⟩,⟨Z1307,Z4122,Z1307,Z1307⟩,(R u71 Z1993 71),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z668 70),Z3762,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1502 u32 32),(R u43 Z2226 43),Z2806⟩,⟨⟨Z898,Z3912,Z898,Z898⟩,Z1640,Z2353,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u70 Z1102 70),Z4013,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,Z2479,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1156 71),Z4055,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,(R u121 Z2519 121)⟩,⟨⟨Z453,Z3610,Z453,Z453⟩,⟨(R u12 Z1391 12),Z4155,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u120 Z2054 120),Z2722⟩,⟨⟨Z775,Z3823,Z775,Z775⟩,Z1531,Z2263,Z2846⟩,⟨⟨Z982,Z3936,Z982,Z982⟩,Z1696,Z2378,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),(R u52 Z2554 52)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3665,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1431,Z2122,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3863,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1572 91),Z2306,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z1031,Z3976,Z1031,Z1031⟩,Z1731,Z2416,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3443,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1275,Z4107,Z1275,Z1275⟩,Z1958,Z2620⟩,⟨⟨(R u6 Z635 6),Z3733,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1477 u125 125),Z2165,Z2785⟩,⟨⟨Z876,Z3885,Z876,Z876⟩,Z1626,Z2335,(R u121 Z2937 121)⟩,⟨⟨(R u6 Z1067 6),Z3999,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1778,Z2464,Z3245⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3519,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1318 u122 122),Z4135,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z676 70),Z3776,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1511,(R u43 (R u12 Z2230 12) 43),Z2821⟩,⟨⟨Z928,Z3916,Z928,Z928⟩,(R u1 Z1650 1),Z2358,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z1120 7),(R Z4035 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1836,Z2484,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3301 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1851 u116 116),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z399 65),Z3564,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u91 Z1353 91),Z4141,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2011,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,Z2235,(R u120 Z2834 120)⟩,⟨⟨Z937,Z3923,Z937,Z937⟩,(R u65 Z1670 65),Z2363,Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u120 Z1193 120),Z4061,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1892,(R u121 Z2529 121)⟩,⟨⟨(R Z469 u76 76),Z3632,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u91 Z1406 91),Z4161,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u57 Z2072 57),Z2729⟩,⟨⟨(R Z791 u76 76),Z3835,(R Z791 u76 76),(R Z791 u76 76)⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),(R (R Z2273 u76 76) u107 107),(R u120 Z2887 120)⟩,⟨⟨(R Z1000 u116 116),Z3948,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1707,(R u43 Z2383 43),Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u121 Z1252 121),(R Z4094 u32 32),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1935 70),Z2574⟩,⟨⟨Z613,Z3707,Z613,Z613⟩,Z1451,(R Z2141 u58 58),Z2760⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,(R u91 Z1579 91),(R Z2323 u125 125),(R u57 Z2920 57)⟩,⟨⟨Z1039,Z3984,Z1039,Z1039⟩,Z1744,(R Z2430 u107 107),Z3211⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3472,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1292 u58 58),Z4114,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1971 7),(R Z2642 u116 116)⟩,⟨⟨(R u6 Z648 6),Z3743,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,(R u43 Z2172 43),(R u120 Z2791 120)⟩,⟨⟨Z886,Z3901,Z886,Z886⟩,Z1631,Z2341,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z1089 70),Z4004,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2469,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3305 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1866,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z412 65),Z3570,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u91 (R Z1371 u75 75) 91),Z4146,(R u91 (R Z1371 u75 75) 91),(R u91 (R Z1371 u75 75) 91)⟩,Z2038,Z2704⟩,⟨⟨(R u71 Z732 71),Z3799,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,(R u12 Z2239 12),(R u120 Z2838 120)⟩,⟨⟨Z951,Z3927,Z951,Z951⟩,(R u65 Z1679 65),Z2368,(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3333,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,(R Z1904 u69 69),Z2541⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3642,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1414,(R u121 Z2096 121),Z2738⟩,⟨⟨(R u1 Z804 1),Z3841,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,Z2281,(R u120 Z2894 120)⟩,⟨⟨Z1004,Z3958,Z1004,Z1004⟩,Z1718,Z2390,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u121 Z1260 121),(R Z4099 u32 32),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1944 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z622,Z3713,Z622,Z622⟩,Z1457,Z2148,Z2771⟩,⟨⟨Z856,Z3878,Z856,Z856⟩,Z1616,(R Z2328 u125 125),(R u57 Z2924 57)⟩,⟨⟨Z1048,(R Z3990 u32 32),Z1048,Z1048⟩,(R u43 Z1751 43),Z2435,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3495,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1301,Z4118,Z1301,Z1301⟩,(R u7 Z1978 7),Z2646⟩,⟨⟨(R u70 Z661 70),Z3758,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,Z2223,Z2796⟩,⟨⟨Z895,Z3907,Z895,Z895⟩,Z1637,Z2346,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R u70 Z1097 70),Z4010,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u52 Z1811 52),Z2474,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3309,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R u57 Z2506 57)⟩,⟨⟨(R u12 Z434 12),Z3596,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,Z2048,Z2713⟩,⟨⟨(R (R Z763 u15 15) u32 32),Z3806,(R (R Z763 u15 15) u32 32),(R (R Z763 u15 15) u32 32)⟩,Z1528,(R u12 Z2243 12),Z2843⟩,⟨⟨Z978,Z3933,Z978,Z978⟩,(R u65 Z1685 65),Z2374,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3341,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1210,Z4084,Z1210,Z1210⟩,(R u6 Z1914 6),Z2547⟩,⟨⟨Z580,Z3656,Z580,Z580⟩,Z1428,(R u121 Z2109 121),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3860,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1569,Z2302,(R u120 Z2901 120)⟩,⟨⟨Z1022,Z3968,Z1022,Z1022⟩,Z1725,Z2410,Z3199⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1271,Z4104,Z1271,Z1271⟩,(R u70 Z1950 70),Z2594⟩,⟨⟨(R Z630 u69 69),Z3719,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1468,Z2158,(R u120 Z2782 120)⟩,⟨⟨Z868,Z3882,Z868,Z868⟩,Z1622,Z2332,(R u57 Z2928 57)⟩,⟨⟨(R Z1056 u69 69),Z3994,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1769 u3 3),(R Z2461 u64 64),Z3242⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3512,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1309,Z4132,Z1309,Z1309⟩,(R u71 Z1994 71),(R u52 Z2655 52)⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,(R u43 (R u12 Z2227 12) 43),Z2817⟩,⟨⟨Z902,(R Z3913 u32 32),Z902,Z902⟩,(R u1 Z1644 1),Z2354,(R u121 Z3026 121)⟩,⟨⟨(R u70 Z1103 70),Z4014,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1830,Z2480,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1158,Z4056,Z1158,Z1158⟩,Z1884,(R u121 Z2522 121)⟩,⟨⟨Z454,Z3611,Z454,Z454⟩,⟨(R u12 Z1395 12),Z4156,(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z2059,Z2723⟩,⟨⟨Z781,Z3824,Z781,Z781⟩,Z1532,Z2266,Z2847⟩,⟨⟨Z988,Z3937,Z988,Z988⟩,Z1698,Z2379,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u57 Z1234 57),Z4089,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1921 6),(R u52 Z2557 52)⟩,⟨⟨Z607,Z3670,Z607,Z607⟩,Z1434,Z2124,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3864,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1573 91),Z2307,(R u120 Z2909 120)⟩,⟨⟨Z1032,Z3978,Z1032,Z1032⟩,Z1733,Z2418,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3445,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1277,Z4108,Z1277,Z1277⟩,(R u7 Z1962 7),Z2632⟩,⟨⟨(R u6 Z638 6),Z3735,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),(R Z2166 u122 122),Z2786⟩,⟨⟨Z878,Z3886,Z878,Z878⟩,Z1627,Z2336,(R u121 Z2938 121)⟩,⟨⟨(R u6 Z1073 6),Z4000,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,Z2465,Z3246⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1319 u122 122),Z4137,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z677 70),Z3778,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1512,(R u43 Z2231 43),Z2823⟩,⟨⟨(R u91 Z929 91),Z3917,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1653 1),Z2359,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1846 u116 116),Z2485,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3302,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,Z4042,Z1132,Z1132⟩,Z1852,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z402 65),Z3566,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u91 Z1359 91),Z4142,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2016,Z2700⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,(R u12 Z2236 12),(R u120 Z2835 120)⟩,⟨⟨(R u91 Z939 91),Z3924,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1673 65),Z2365,(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1194,Z4062,Z1194,Z1194⟩,Z1895,(R u121 Z2531 121)⟩,⟨⟨(R Z471 u76 76),Z3633,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u91 Z1408 91),Z4165,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u57 (R u43 Z2076 43) 57),Z2730⟩,⟨⟨Z792,Z3837,Z792,Z792⟩,(R u91 Z1561 91),(R (R Z2274 u76 76) u107 107),(R u120 Z2888 120)⟩,⟨⟨(R Z1001 u116 116),Z3952,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1710,Z2385,Z3178⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4095 u32 32),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1938 70),Z2577⟩,⟨⟨Z616,Z3708,Z616,Z616⟩,Z1453,(R Z2143 u58 58),Z2761⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,Z1584,(R Z2325 u125 125),(R u57 Z2921 57)⟩,⟨⟨Z1041,Z3987,Z1041,Z1041⟩,Z1746,(R Z2431 u107 107),Z3231⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3479,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1293 u58 58),Z4115,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1973 7),(R Z2643 u116 116)⟩,⟨⟨(R u6 Z650 6),Z3746,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,(R u43 (R u11 Z2185 11) 43),(R u120 Z2792 120)⟩,⟨⟨Z889,Z3902,Z889,Z889⟩,Z1634,Z2342,Z2999⟩,⟨⟨(R u70 Z1091 70),Z4005,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2470,(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1146 71),Z4047,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,(R u57 Z2502 57)⟩,⟨⟨(R Z417 u75 75),Z3589,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨(R u91 (R Z1372 u75 75) 91),Z4147,(R u91 (R Z1372 u75 75) 91),(R u91 (R Z1372 u75 75) 91)⟩,(R u120 Z2040 120),Z2706⟩,⟨⟨(R Z735 u75 75),Z3801,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1523,Z2240,(R u120 Z2839 120)⟩,⟨⟨(R u52 Z955 52),Z3928,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u65 Z1681 65),Z2369,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3335,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1202 120),Z4081,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1905,(R u52 Z2542 52)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3645,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1416,(R u121 Z2098 121),Z2739⟩,⟨⟨Z814,Z3854,Z814,Z814⟩,(R u91 Z1565 91),Z2283,(R u120 Z2895 120)⟩,⟨⟨Z1013,Z3962,Z1013,Z1013⟩,Z1721,(R u43 Z2394 43),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u121 Z1261 121),(R Z4100 u32 32),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1946 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z625,Z3715,Z625,Z625⟩,Z1460,Z2150,(R Z2776 u56 56)⟩,⟨⟨Z858,Z3879,Z858,Z858⟩,Z1617,Z2329,(R u57 Z2925 57)⟩,⟨⟨(R Z1051 u69 69),Z3991,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1754 43),(R Z2456 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1303,Z4120,Z1303,Z1303⟩,(R u71 Z1988 71),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z664 70),Z3759,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1499,(R u43 Z2224 43),Z2797⟩,⟨⟨Z896,Z3908,Z896,Z896⟩,Z1638,Z2348,(R u57 Z3010 57)⟩,⟨⟨(R u70 Z1099 70),Z4011,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1821,Z2475,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3310 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2511⟩,⟨⟨(R u12 Z437 12),Z3602,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R u12 Z1389 12),Z4152,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u120 Z2049 120),Z2719⟩,⟨⟨Z768,Z3816,Z768,Z768⟩,Z1529,Z2260,Z2844⟩,⟨⟨Z979,Z3934,Z979,Z979⟩,Z1687,Z2376,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3352,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1216,Z4085,Z1216,Z1216⟩,(R u6 Z1915 6),Z2548⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,Z1429,(R Z2112 u107 107),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3861,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1570,Z2303,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,Z2411,Z3200⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1272,Z4105,Z1272,Z1272⟩,(R u70 Z1951 70),(R u52 Z2600 52)⟩,⟨⟨(R Z631 u69 69),Z3721,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1471,Z2161,(R u120 Z2783 120)⟩,⟨⟨Z873,Z3883,Z873,Z873⟩,Z1624,Z2333,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z1057,Z3997,Z1057,Z1057⟩,Z1773,Z2462,Z3243⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3514,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1312,Z4133,Z1312,Z1312⟩,(R u71 Z1997 71),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z673 70),Z3773,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,(R u43 Z2228 43),Z2819⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R Z3914 u32 32),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u1 Z1647 1),Z2356,(R u121 Z3027 121)⟩,⟨⟨Z1105,Z4032,Z1105,Z1105⟩,Z1832,Z2482,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1163,Z4057,Z1163,Z1163⟩,Z1886,(R u121 Z2523 121)⟩,⟨⟨Z457,Z3613,Z457,Z457⟩,⟨(R u91 Z1402 91),Z4157,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z2064,Z2724⟩,⟨⟨(R Z786 u76 76),Z3825,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1533,(R Z2270 u107 107),Z2849⟩,⟨⟨Z994,Z3938,Z994,Z994⟩,Z1701,Z2380,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3375,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4090 u32 32),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1923 6),Z2560⟩,⟨⟨Z609,Z3689,Z609,Z609⟩,Z1439,Z2126,Z2753⟩,⟨⟨(R u65 Z835 65),Z3866,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2311,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z1034,Z3981,Z1034,Z1034⟩,Z1736,Z2422,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3446,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1280,Z4110,Z1280,Z1280⟩,(R u7 Z1965 7),Z2633⟩,⟨⟨(R u6 Z641 6),Z3737,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1479 u125 125),(R Z2167 u122 122),Z2787⟩,⟨⟨Z880,Z3896,Z880,Z880⟩,Z1628,Z2337,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z1076 6),Z4001,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1794 u107 107),Z2466,Z3247⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3540,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1320 u122 122),Z4138,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z679 70),Z3780,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1513,(R u43 (R u12 Z2232 12) 43),Z2824⟩,⟨⟨Z931,Z3918,Z931,Z931⟩,(R u1 Z1656 1),Z2360,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1848 u116 116),Z2486,(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1139 71),Z4043,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1858,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z403 65),Z3568,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u91 (R Z1369 u75 75) 91),Z4144,(R u91 (R Z1369 u75 75) 91),(R u91 (R Z1369 u75 75) 91)⟩,Z2022,Z2701⟩,⟨⟨(R u71 Z726 71),Z3794,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,Z2237,(R u120 Z2836 120)⟩,⟨⟨(R u91 Z942 91),Z3925,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1675 65),Z2366,(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u120 Z1196 120),(R Z4077 u32 32),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1900 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R Z473 u76 76),Z3635,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u91 Z1410 91),Z4166,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 (R u43 Z2078 43) 57),Z2733⟩,⟨⟨(R u1 Z798 1),Z3839,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,Z2276,(R u120 Z2889 120)⟩,⟨⟨(R Z1002 u116 116),(R Z3954 u32 32),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1715,(R u43 Z2387 43),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4096 u32 32),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1940 70),Z2586⟩,⟨⟨Z618,Z3710,Z618,Z618⟩,Z1454,Z2145,Z2762⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,Z1614,(R Z2326 u125 125),(R u57 Z2922 57)⟩,⟨⟨Z1043,Z3988,Z1043,Z1043⟩,Z1747,(R Z2433 u107 107),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3483,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1294 u58 58),Z4116,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1974 7),(R Z2644 u116 116)⟩,⟨⟨(R u6 Z651 6),Z3749,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,(R u43 (R u11 Z2188 11) 43),(R u120 Z2793 120)⟩,⟨⟨Z892,Z3905,Z892,Z892⟩,Z1635,Z2343,(R u57 Z3000 57)⟩,⟨⟨(R u70 Z1093 70),Z4006,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u52 Z1802 52),Z2472,(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3307 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z421,Z3591,Z421,Z421⟩,⟨(R u91 (R Z1373 u75 75) 91),Z4148,(R u91 (R Z1373 u75 75) 91),(R u91 (R Z1373 u75 75) 91)⟩,(R u120 Z2043 120),Z2707⟩,⟨⟨Z739,Z3803,Z739,Z739⟩,Z1525,(R u12 Z2241 12),(R u120 Z2840 120)⟩,⟨⟨(R u52 Z961 52),Z3929,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u65 Z1682 65),Z2371,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3337,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u120 Z1204 120),Z4082,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u6 Z1909 6),(R u52 Z2544 52)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3651,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1419,(R u121 Z2100 121),Z2742⟩,⟨⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1566 91),Z2297,(R u120 Z2899 120)⟩,⟨⟨Z1017,Z3964,Z1017,Z1017⟩,Z1722,Z2396,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1269,(R Z4101 u32 32),Z1269,Z1269⟩,(R u70 Z1947 70),(R Z2592 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3716,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,Z2154,(R u120 Z2780 120)⟩,⟨⟨Z860,Z3880,Z860,Z860⟩,Z1618,Z2330,(R u57 Z2926 57)⟩,⟨⟨(R Z1053 u69 69),Z3992,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1760 43),(R Z2458 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3509,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1306,Z4121,Z1306,Z1306⟩,(R u71 Z1991 71),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z667 70),Z3760,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1500,(R u43 Z2225 43),Z2804⟩,⟨⟨Z897,Z3911,Z897,Z897⟩,Z1639,Z2351,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u70 Z1100 70),Z4012,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2476,Z3291⟩⟩⟩,⟨⟨⟨⟨Z35,Z3313,Z35,Z35⟩,⟨(R u71 Z1155 71),Z4054,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R u121 Z2516 121)⟩,⟨⟨Z440,Z3606,Z440,Z440⟩,⟨Z1390,Z4153,Z1390,Z1390⟩,(R u120 Z2051 120),Z2721⟩,⟨⟨Z769,Z3817,Z769,Z769⟩,Z1530,Z2261,Z2845⟩,⟨⟨Z980,Z3935,Z980,Z980⟩,Z1693,Z2377,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3353,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),(R u52 Z2553 52)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3663,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1430,Z2117,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1571 91),Z2304,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z1027 u5 5),Z3974,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,Z2412,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1274,Z4106,Z1274,Z1274⟩,Z1952,Z2606⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,(R Z1476 u125 125),(R Z2164 u122 122),Z2784⟩,⟨⟨Z875,Z3884,Z875,Z875⟩,Z1625,Z2334,(R u121 Z2936 121)⟩,⟨⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1775,Z2463,Z3244⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3517,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1317 u122 122),Z4134,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z674 70),Z3775,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,(R u43 Z2229 43),Z2820⟩,⟨⟨(R u91 Z926 91),Z3915,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1649 1),Z2357,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z1110,Z4034,Z1110,Z1110⟩,Z1834,Z2483,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1164,Z4058,Z1164,Z1164⟩,Z1889,(R u121 Z2525 121)⟩,⟨⟨Z466,Z3620,Z466,Z466⟩,⟨(R u91 Z1403 91),Z4159,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u57 (R u43 Z2067 43) 57),Z2725⟩,⟨⟨(R Z787 u76 76),Z3830,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1534,(R (R Z2271 u76 76) u107 107),Z2850⟩,⟨⟨Z998,Z3942,Z998,Z998⟩,Z1704,Z2381,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3376,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u121 Z1249 121),(R Z4091 u32 32),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1924 6),(R Z2566 u58 58)⟩,⟨⟨Z610,Z3690,Z610,Z610⟩,Z1440,(R Z2138 u58 58),Z2758⟩,⟨⟨(R u65 Z837 65),Z3868,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,Z2315,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z1035,Z3982,Z1035,Z1035⟩,Z1741,Z2424,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3469,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1286,Z4111,Z1286,Z1286⟩,(R u7 Z1967 7),Z2639⟩,⟨⟨(R u6 Z642 6),Z3739,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1480 u125 125),(R Z2168 u122 122),Z2788⟩,⟨⟨Z882,Z3899,Z882,Z882⟩,Z1629,Z2339,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z1077 6),Z4002,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1796 u107 107),Z2467,Z3254⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1321 u122 122),Z4139,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),(R u52 Z2667 52)⟩,⟨⟨Z682,Z3784,Z682,Z682⟩,Z1514,(R u43 (R u12 Z2233 12) 43),(R Z2829 u56 56)⟩,⟨⟨(R u91 Z933 91),Z3921,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1659 1),Z2361,Z3052⟩,⟨⟨(R u7 Z1126 7),Z4039,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1849 u116 116),Z2487,(R u120 Z3299 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
