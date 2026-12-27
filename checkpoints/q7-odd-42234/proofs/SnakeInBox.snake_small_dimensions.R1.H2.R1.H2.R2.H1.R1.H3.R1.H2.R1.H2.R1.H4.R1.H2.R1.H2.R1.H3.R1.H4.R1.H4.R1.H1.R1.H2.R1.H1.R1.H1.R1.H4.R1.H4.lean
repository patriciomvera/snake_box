import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162383) (lf 286725) (lf 286725)) (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405471) (lf 14967070927)) (node (node (lf 647175) (lf 3178813) (lf 647175) (lf 647175)) (node (lf 129205167038635) (lf 139650191573046) (lf 129205167038635) (lf 129205167038635)) (lf 11953940561512800755716) (lf 1071984270166769830)) (node (node (lf 6715326495144419672198) (lf 3391851) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953460905) (lf 6241755205) (lf 17114718443)) (node (node (lf 6375612447) (lf 14630821978) (lf 6375612447) (lf 6375612447)) (lf 105565532782744) (lf 6510157849) (lf 68726792364093))) (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 10200973336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588483047582) (lf 141302345490653)) (node (node (lf 139273) (lf 3195205) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 128655746220096) (lf 4094009381) (lf 4094009381)) (lf 15503794375) (lf 15638012073)) (node (node (lf 828750302635278472) (lf 3473779) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363464596172608782372) (lf 5436465227) (lf 16040960233)) (node (node (lf 14966841503) (lf 1187847) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 104576584816600607743361050) (lf 141304358887647))) (node (node (node (lf 1122439) (lf 3309863) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744801) (lf 6778806307)) (node (node (lf 5570256915) (lf 3211601) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 14630715482) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 120407194820755) (lf 3473789) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 16040714443) (lf 17248886961)) (node (node (lf 123705863954585) (lf 13422878792) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 68725718605853) (lf 70926889590881))) (node (node (node (lf 630829) (lf 3375413) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 819252) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 1892455)) (node (node (lf 702645114753925252) (lf 3440993) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452263) (lf 15436054630) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 13429720636300764741676)) (node (node (lf 85837127663781805736280084) (lf 1187973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023605) (lf 8265082710607389065360) (lf 8658034745)) (node (node (lf 3422871587) (lf 17046757502) (lf 3422871587) (lf 3422871587)) (lf 35738356211743) (lf 53332690034719) (lf 3326211)))) (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 92370051022980) (lf 1187940) (lf 92370051022980) (lf 92370051022980)) (lf 140200686117047) (lf 140202699612319)) (node (node (lf 9961593105864873607174) (lf 3277119) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 123157785346106) (lf 129205167022243) (lf 129205167022243)) (lf 13758963909) (lf 57731273498697)) (node (node (lf 2214797335) (lf 3195245) (lf 2214797335) (lf 2214797335)) (lf 3557187619) (lf 14027432139) (lf 16040911055)) (node (node (lf 4228112407) (lf 1089636) (lf 4228112407) (lf 4228112407)) (lf 94902964506261946789871642) (lf 189124053631000) (lf 14020088513050138345532))) (node (node (node (lf 172037) (lf 3211553) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 109961363914776) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 141302345490593)) (node (node (lf 1187977) (lf 3211591) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 8486430125394151096454) (lf 61030211084331)) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 6375989323) (lf 17248936169)) (node (node (lf 35736342749209) (lf 10201653272) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 121510733373595) (lf 140754603065566))) (node (node (node (lf 1122313) (lf 3522857) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 11275108392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557105825) (lf 7181459523)) (node (node (lf 10403111059) (lf 3342675) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (lf 1044945627757707400) (lf 130857723322538)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 8781650092566125297862) (lf 1153052362330144944)) (node (node (lf 123708011454621) (lf 15033491552) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 12839492374438441746460) (lf 17249067233))) (node (node (node (lf 1679505) (lf 3522869) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 1015860) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 56631493189671)) (node (node (lf 30238650327059) (lf 3342691) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737416622121) (lf 139653681234026) (lf 35737416622121) (lf 35737416622121)) (lf 129206509461699) (lf 130307833036972)) (node (node (lf 14832345243) (lf 11275378728) (lf 14832345243) (lf 14832345243)) (lf 35737953443865) (lf 1810629) (lf 8389615723)) (node (node (lf 11208532131) (lf 11275477032) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 69825364451359) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 15704662122) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 1843297)) (node (node (lf 1302663) (lf 3408193) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 12483231802) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 57731273269289)) (node (node (lf 1677893641) (lf 3211631) (lf 1677893641) (lf 1677893641)) (lf 3691405331) (lf 14027432133) (lf 140203773485287)) (node (node (lf 10805829783) (lf 15704563818) (lf 10805829783) (lf 10805829783)) (lf 94905178115550791936065562) (lf 52233044189211) (lf 70927023595583))) (node (node (node (lf 1220741) (lf 3424547) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 126454038577176) (lf 100617059360931) (lf 100617059360931)) (lf 96718788228421268288241696) (lf 1013431976714698912)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 128656283091016) (lf 15906250925) (lf 15906250925)) (lf 4899528713) (lf 61030076801067)) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947558) (lf 7449862223) (lf 16040730801)) (node (node (lf 53328528777241) (lf 1105972) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860085) (lf 122060556427418) (lf 140203706269886))) (node (node (node (lf 6198790635083801870468) (lf 3260715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 11275305000) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 57731139264549)) (node (node (lf 29139004465171) (lf 3440987) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 139653010145376) (lf 11879702699) (lf 11879702699)) (lf 58829979623499) (lf 1941613)) (node (node (lf 4093878299) (lf 3506559) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 12396576851988690042896) (lf 1153051262549885104)) (node (node (lf 8265006124671624773776) (lf 15436144742) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864795044787617948) (lf 14832853197) (lf 141304291655872))) (node (node (node (lf 1417373) (lf 3473719) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 109963377180726) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 13208364209916567142438)) (node (node (lf 10268893331) (lf 3457381) (lf 10268893331) (lf 10268893331)) (lf 106114751783085) (lf 1053955576194228418) (lf 61030076833839)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 94300641436780481776779288) (lf 14765555860) (lf 8523833435)) (node (node (lf 1351717) (lf 12215001142) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 123710025195727) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 1187964) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 6510338081)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 119859653066816) (lf 7315234859) (lf 7315234859)) (lf 13490512067) (lf 66527500509225)) (node (node (lf 101715094446217) (lf 3482023) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834773) (lf 15906480325) (lf 140203773485231)) (node (node (lf 12819095707) (lf 1089660) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 52232909905947) (lf 14093889002893577404478))) (node (node (node (lf 73735) (lf 3309861) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 139648178307096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691389089) (lf 1153045214430625952)) (node (node (lf 5570207763) (lf 3457357) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 123159932829786) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754491495030974873608) (lf 109411845445267746617638954)) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 14966989007) (lf 17248919761)) (node (node (lf 87046200935750735069642768) (lf 12483354682) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221977629) (lf 53332555817037) (lf 70927023841345))) (node (node (node (lf 368657) (lf 3244337) (lf 368657) (lf 368657)) (node (lf 101716168319113) (lf 12885426228) (lf 101716168319113) (lf 101716168319113)) (lf 1597507) (lf 13134568226422340206628)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 1015908) (lf 11745452199) (lf 11745452199)) (lf 58829979607107) (lf 68726792478797)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 123709085556937) (lf 811059)) (node (node (lf 2885984291) (lf 1106040) (lf 2885984291) (lf 2885984291)) (lf 35738356244535) (lf 1008927827197264028) (lf 3219847))) (node (node (node (lf 253969) (lf 3359035) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 126456051843126) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 130857454854342)) (node (node (lf 100615985488019) (lf 3424615) (lf 100615985488019) (lf 100615985488019)) (lf 12953460911) (lf 5167996997) (lf 69826438291503)) (node (node (lf 1302559) (lf 12885991488) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 1622166) (lf 8255135803)) (node (node (lf 29140078370853) (lf 12886089792) (lf 29140078370853) (lf 29140078370853)) (lf 96114251527134608856825886) (lf 17114603743) (lf 3244301))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 15033171985) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117051) (lf 17114587355)) (node (node (lf 385055) (lf 3277117) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 105565599039546) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 130857387475110)) (node (node (lf 1253401) (lf 3441003) (lf 1253401) (lf 1253401)) (lf 7084346957107568115856) (lf 7315497029) (lf 16040943823)) (node (node (lf 2080595991) (lf 15033171973) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 8120967193) (lf 14020102025499227553884))) (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371806279240076607646) (lf 123710025212065)) (node (node (lf 270353) (lf 3227973) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 12885884992) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 128108541313192)) (node (node (lf 828750302635262088) (lf 3539315) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464596172608782356) (lf 6376005711) (lf 17248936173)) (node (node (lf 8191210140627843104918) (lf 1105937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103366643761306) (lf 104576584825607806998102042) (lf 141304358887615))) (node (node (node (lf 1237127) (lf 3326247) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 109962437656616) (lf 57727649128487) (lf 57727649128487)) (lf 106115557171377) (lf 7181492323)) (node (node (lf 82814444134824463330082835) (lf 3162451) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 14630748250) (lf 7449485359) (lf 7449485359)) (lf 114912455598217) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 3506557) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 14966972615) (lf 15638077617)) (node (node (lf 123708011454623) (lf 14630469639) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810909) (lf 68725987057741) (lf 70926889590849))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 15435874356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 61029942616163)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 139653412798566) (lf 16040583343) (lf 16040583343)) (lf 129206375243971) (lf 13429788191944845393964)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 6107586627) (lf 8121032761)) (node (node (lf 6644097059) (lf 10200743953) (lf 6644097059) (lf 6644097059)) (lf 69823350956087) (lf 69825498701903) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 15435874321) (lf 94569074278532) (lf 94569074278532)) (lf 140200686117039) (lf 17114587343)) (node (node (lf 1302673) (lf 3309887) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 12483067962) (lf 837765199746654370) (lf 837765199746654370)) (lf 918844288368394372) (lf 57731273498665)) (node (node (lf 1677910025) (lf 3309933) (lf 1677910025) (lf 1677910025)) (lf 3557187603) (lf 13758980293) (lf 16040911023)) (node (node (lf 6375596055) (lf 15435874309) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665770) (lf 1794139) (lf 14020102025498287898684))) (node (node (node (lf 303109) (lf 3277089) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 119856968712216) (lf 100617059377319) (lf 100617059377319)) (lf 35738221944865) (lf 141302345474257)) (node (node (lf 1319057) (lf 3227975) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 123158724870216) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 59930565173323)) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 7449731147) (lf 16040927441)) (node (node (lf 53328528793625) (lf 11274616839) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 122610245001371) (lf 140754603065534))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 126455112319016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728417) (lf 7181459491)) (node (node (lf 84672462880915) (lf 3178841) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 128657893703776) (lf 4228243495) (lf 4228243495)) (lf 1044949476249747592) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 123708011454617) (lf 819207) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 15101305051) (lf 17249067201))) (node (node (node (lf 1286277) (lf 3359031) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 17046683700) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 13208364209916567371846)) (node (node (lf 10256524826167014998022) (lf 3375461) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416605737) (lf 1015928) (lf 35737416605737) (lf 35737416605737)) (lf 129207314800843) (lf 1957999)) (node (node (lf 10805813397) (lf 425989) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 14832672917) (lf 8389615707)) (node (node (lf 11476967587) (lf 426001) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 12913153249393756454942) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 983057) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 6510338141)) (node (node (lf 1433735) (lf 3440961) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 12483264570) (lf 3288703019) (lf 3288703019)) (lf 56630151012419) (lf 66527500738633)) (node (node (lf 3825410069) (lf 3285391) (lf 3825410069) (lf 3825410069)) (lf 3959840787) (lf 14832771277) (lf 131407411994831)) (node (node (lf 12819112095) (lf 983045) (lf 12819112095) (lf 12819112095)) (lf 94905178124557991190806554) (lf 51133398278219) (lf 69827243663455))) (node (node (node (lf 1351813) (lf 3178789) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268019740704) (lf 1153045214564941984)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 13422755912) (lf 12684992677) (lf 12684992677)) (lf 7047028805) (lf 58830516477995)) (node (node (lf 87421711769747) (lf 3539321) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835947542) (lf 100949364644900102929465414) (lf 17248919785)) (node (node (lf 53330676293661) (lf 12214255623) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860077) (lf 120960977551514) (lf 2105473))) (node (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3178845) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 15435874404) (lf 11879702695) (lf 11879702695)) (lf 50033081278531) (lf 68726792478821)) (node (node (lf 6241361947) (lf 3539327) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 14027448525) (lf 1007715)) (node (node (lf 8265006124671624741008) (lf 15704342535) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916332482716) (lf 14832853149) (lf 3162371))) (node (node (node (lf 1679517) (lf 3522871) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 119858981978166) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 111063963566275) (lf 13208364209366475784230)) (node (node (lf 100615985504407) (lf 3539301) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 1053962173263995074) (lf 69826438324303)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 106115288719529) (lf 14966907031) (lf 8523833403)) (node (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672815) (lf 140202833862875) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 17046683665) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 6510321745)) (node (node (lf 1695919) (lf 3490115) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 123158187999296) (lf 3288703013) (lf 3288703013)) (lf 127007083520195) (lf 15638257865)) (node (node (lf 720660063086346376) (lf 3359091) (lf 720660063086346376) (lf 720660063086346376)) (lf 29140480991253) (lf 15906611405) (lf 140203773452495)) (node (node (lf 14966579355) (lf 17046683653) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 104576584825608357357961290) (lf 14093889002893577273406))) (node (node (node (lf 188423) (lf 3162407) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 11274715176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744825) (lf 6913040483)) (node (node (lf 1812127763) (lf 3490125) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 14630551642) (lf 1433647) (lf 1433647)) (lf 114912455614661) (lf 109412288176133265261412394)) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 16040730831) (lf 17248919729)) (node (node (lf 106113677910173) (lf 12885426183) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311925) (lf 68725987057755) (lf 70927023808609))) (node (node (node (lf 630801) (lf 3260721) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 13422362676) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 13134550210374361710628)) (node (node (lf 10268876947) (lf 3342687) (lf 10268876947) (lf 10268876947)) (node (lf 12819226795) (lf 17046683748) (lf 12819226795) (lf 12819226795)) (lf 12175256455500821782594) (lf 68726792478765)) (node (node (lf 4093878293) (lf 1106053) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 14027432137) (lf 679987)) (node (node (lf 3422855203) (lf 1015815) (lf 3422855203) (lf 3422855203)) (lf 35738356244527) (lf 1826911) (lf 3227907))) (node (node (node (lf 385041) (lf 3391803) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 128655075131446) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 130857454854310)) (node (node (lf 10671546515) (lf 3457383) (lf 10671546515) (lf 10671546515)) (lf 106114751766697) (lf 6241755211) (lf 13503516619794991923246)) (node (node (lf 2214846491) (lf 13422362629) (lf 2214846491) (lf 2214846491)) (lf 105565532897448) (lf 14899789974) (lf 68727732019261)) (node (node (lf 55528357437477) (lf 13422362641) (lf 55528357437477) (lf 55528357437477)) (lf 96114251522628260181950494) (lf 15101321375) (lf 3260685))))) (node (node (node (node (node (lf 286727) (lf 3244303) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 15033573472) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372719) (lf 14967070879)) (node (node (lf 647199) (lf 3309885) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 109963645616186) (lf 129204361715875) (lf 129204361715875)) (lf 13490495683) (lf 1908841)) (node (node (lf 18143619768341) (lf 3457387) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 7315628109) (lf 16040943791)) (node (node (lf 4228112411) (lf 15033475168) (lf 4228112411) (lf 4228112411)) (lf 34638710399019) (lf 8120770585) (lf 14020102025499227553852))) (node (node (node (lf 1089541) (lf 3522845) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 102264782405656) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 141302345490641)) (node (node (lf 401425) (lf 3293509) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 12885917760) (lf 7315365933) (lf 7315365933)) (lf 15503777987) (lf 1925227)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 11363446580124630417428) (lf 7449747535) (lf 16040960209)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 104466155389082) (lf 122610379350219) (lf 141304358756543))) (node (node (node (lf 1368199) (lf 3408169) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 119858042454056) (lf 57727649128485) (lf 57727649128485)) (lf 106115557171361) (lf 6913024067)) (node (node (lf 10134659219) (lf 3227987) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 139652607492186) (lf 3154468903) (lf 3154468903)) (lf 1044949476249747652) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 3539325) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 16040714439) (lf 17248690353)) (node (node (lf 106113677893785) (lf 14630838362) (lf 106113677893785) (lf 106113677893785)) (lf 95507501207548606221221916) (lf 68725987057693) (lf 70926889394241))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 15704342580) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 61029942616103)) (node (node (lf 30238247673875) (lf 3514795) (lf 30238247673875) (lf 30238247673875)) (node (lf 8781505959783715651750) (lf 15704457322) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314784459) (lf 15906726093)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 6107586579) (lf 1693423836756508728)) (node (node (lf 6644129827) (lf 10201735192) (lf 6644129827) (lf 6644129827)) (lf 69823350956079) (lf 69825498701855) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 3522835) (lf 548899) (lf 548899)) (node (lf 94569275629700) (lf 15436226662) (lf 94569275629700) (lf 94569275629700)) (lf 140200686117023) (lf 17114587295)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 126456320278586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 66527500755017)) (node (node (lf 18143619751945) (lf 3342701) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 14832738507) (lf 17114718415)) (node (node (lf 6375858207) (lf 15436128358) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665754) (lf 52233044189267) (lf 2089087))) (node (node (node (lf 565253) (lf 3359011) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 96716463925156082222497824) (lf 123709890896033)) (node (node (lf 1450129) (lf 3342663) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 13422592072) (lf 15906218155) (lf 15906218155)) (lf 4899528773) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (lf 34638441930791) (lf 6375989319) (lf 16040927409)) (node (node (lf 53330676293663) (lf 11275395112) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504365) (lf 122060556427466) (lf 140754602934462))) (node (node (node (lf 79791760533807327459983364) (lf 3195179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582280) (lf 128654135607336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7121298999747529801888) (lf 106993846205060452603936802)) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 15033368672) (lf 7449468967) (lf 7449468967)) (lf 1044949476249731208) (lf 129758144315562)) (node (node (lf 2214830107) (lf 3441023) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 53331750412365) (lf 1153052362329948336)) (node (node (lf 7084274890716363292816) (lf 1106020) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105565801365676) (lf 123709890977997) (lf 141304358772929))) (node (node (node (lf 1417349) (lf 3408183) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 102266795671606) (lf 58827831877675) (lf 58827831877675)) (lf 13356277955) (lf 13208364209916567371814)) (node (node (lf 87421443301523) (lf 3391845) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 17046683768) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314768067) (lf 69826438324327)) (node (node (lf 12684894365) (lf 1089588) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 1810581) (lf 8389615675)) (node (node (lf 11476983971) (lf 1187892) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 12913288357932668928030) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 1187960) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 53332690051105)) (node (node (lf 1695879) (lf 3473729) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 139650460008506) (lf 3020251173) (lf 3020251173)) (lf 12027628456416746422278) (lf 66527500738601)) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (lf 92484965266054652776169490) (lf 15906513101) (lf 131407411994799)) (node (node (lf 14966595743) (lf 1089656) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 51133398278171) (lf 69826438225983))) (node (node (node (lf 1613957) (lf 3195173) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 10201530392) (lf 127005875298467) (lf 127005875298467)) (lf 96718788228420168508112928) (lf 9445746397716005126304)) (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 13422788680) (lf 15906218149) (lf 15906218149)) (lf 4899512329) (lf 109412288176133265261609034)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 11437233557518980268054) (lf 14027448523) (lf 15906709713)) (node (node (lf 53330676293657) (lf 12214919222) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860061) (lf 122060489179290) (lf 70927023841401))) (node (node (node (lf 7379454313395251101828) (lf 3178801) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 12214255668) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933327044768) (lf 59930430971941)) (node (node (lf 10182728842672787832836) (lf 3277149) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819243183) (lf 15704342628) (lf 12819243183) (lf 12819243183)) (lf 58829174300739) (lf 59930565189709)) (node (node (lf 2214830101) (lf 57349) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 14027448521) (lf 1007667)) (node (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (lf 105565801250972) (lf 15101305037) (lf 3187075))) (node (node (node (lf 1679533) (lf 3211577) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 123157516910646) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 131407277777095)) (node (node (lf 10671562903) (lf 3359079) (lf 10671562903) (lf 10671562903)) (lf 106114751783081) (lf 1679437) (lf 69826438324271)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 106115288719513) (lf 1818822) (lf 8255266907)) (node (node (lf 55528088969251) (lf 12483436602) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 123710025195679) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 17046839422) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 6510321697)) (node (node (lf 927837191354318982) (lf 3539267) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 12885721152) (lf 4094042157) (lf 4094042157)) (lf 13893181639) (lf 15638257833)) (node (node (lf 828750302635278484) (lf 3391859) (lf 828750302635278484) (lf 828750302635278484)) (lf 33538930286629) (lf 8707854109071898132676) (lf 140203773452463)) (node (node (lf 12819095703) (lf 17046741118) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 104576584825608357357961242) (lf 14093889002892771967038))) (node (node (node (lf 319495) (lf 3211559) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 100066832859176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691323553) (lf 7181475939)) (node (node (lf 5570224147) (lf 3490127) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (lf 128106595147973) (lf 109412288167125515646877738)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 13893198023) (lf 15906513073)) (node (node (lf 123705863954589) (lf 12886007872) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311917) (lf 53332555816989) (lf 70927023808577))) (node (node (node (lf 368669) (lf 3309873) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 14630469684) (lf 128104447385737) (lf 128104447385737)) (lf 5033730115) (lf 13134568224772871192612)) (node (node (lf 10537312403) (lf 3375457) (lf 10537312403) (lf 10537312403)) (node (lf 16040452267) (lf 128658296356966) (lf 16040452267) (lf 16040452267)) (lf 12175328513094859710530) (lf 68726792429645)) (node (node (lf 6241361941) (lf 1187845) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 15101206733) (lf 1666398938913718322)) (node (node (lf 6644080675) (lf 1106044) (lf 6644080675) (lf 6644080675)) (lf 69823350956091) (lf 53332690034767) (lf 3260675))) (node (node (node (lf 647185) (lf 3440955) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 12214796342) (lf 102815948431523) (lf 102815948431523)) (lf 11953832472922519257092) (lf 1071984270166769830)) (node (node (lf 12282159251) (lf 3539303) (lf 12282159251) (lf 12282159251)) (lf 11879686313) (lf 7315497035) (lf 13503584176538449985582)) (node (node (lf 2214846487) (lf 13422862408) (lf 2214846487) (lf 2214846487)) (lf 105565532897432) (lf 14899789974) (lf 70926889492573)) (node (node (lf 55528894308389) (lf 13422960712) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405495) (lf 140202833862863) (lf 3293453))))) (node (node (node (node (node (lf 548871) (lf 3260687) (lf 548871) (lf 548871)) (node (lf 774711505958748292) (lf 819217) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691372703) (lf 140202699612367)) (node (node (lf 647215) (lf 3211583) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 13758931139) (lf 66527500755045)) (node (node (lf 1677910037) (lf 3506539) (lf 1677910037) (lf 1677910037)) (lf 3959857203) (lf 100344827939109294114947140) (lf 17114718439)) (node (node (lf 6375596059) (lf 819205) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 189122443018264) (lf 14020102025499227422780))) (node (node (node (lf 73733) (lf 3178785) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 105563317338136) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260913) (lf 123710025113761)) (node (node (lf 663569) (lf 3342661) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 139650862661696) (lf 11879686315) (lf 11879686315)) (lf 15503843527) (lf 61030211084363)) (node (node (lf 50029859676187) (lf 3375481) (lf 50029859676187) (lf 50029859676187)) (lf 11363464594523139899412) (lf 5302214727) (lf 16040960177)) (node (node (lf 53328528793629) (lf 10200743943) (lf 53328528793629) (lf 53328528793629)) (lf 1548349) (lf 122610379350171) (lf 140203773386943))) (node (node (node (lf 1630343) (lf 3457321) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 123156577386536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728441) (lf 6913024035)) (node (node (lf 10403094675) (lf 3277139) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 15033204832) (lf 4228243499) (lf 4228243499)) (lf 936859236700815496) (lf 130857723322570)) (node (node (lf 837756402579759250) (lf 3359103) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 16040845519) (lf 1153052362330144976)) (node (node (lf 123705863938201) (lf 15033171975) (lf 123705863938201) (lf 123705863938201)) (lf 95509714830349899919622172) (lf 12839366271999406604316) (lf 70926620958785))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 983092) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570650179) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 3309923) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 15704490090) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 15906726061)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 1522266157645053970) (lf 8523849851)) (node (node (lf 87650737709102135901454371) (lf 11274616849) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956063) (lf 69825364451407) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 15704342545) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 9371954918371161129118)) (node (node (lf 1695889) (lf 3375425) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 128655343566906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 66527500754985)) (node (node (lf 2214797333) (lf 3162479) (lf 2214797333) (lf 2214797333)) (lf 3691405347) (lf 15906480331) (lf 17114718383)) (node (node (lf 10805829787) (lf 15704342533) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550600218) (lf 52233044189259) (lf 70927023726655))) (node (node (node (lf 1122437) (lf 3391779) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 10201366552) (lf 127005875314855) (lf 127005875314855)) (lf 96718788228421268288241712) (lf 1153045214564942032)) (node (node (lf 1712273) (lf 3457353) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 59930564976683)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680295) (lf 7449731143) (lf 17248936145)) (node (node (lf 35736342732825) (lf 425991) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504349) (lf 999920078253801626) (lf 1153061708313116862))) (node (node (node (lf 110512261243017) (lf 3244331) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 11275272232) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595545776) (lf 59930430972003)) (node (node (lf 29138736029715) (lf 3391835) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 15033401440) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 130857655943338)) (node (node (lf 1946378261) (lf 3473791) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 53331750395977) (lf 1153052362061512880)) (node (node (lf 8264866511433774596240) (lf 15435874311) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105565801365660) (lf 123709890977949) (lf 17248821441))) (node (node (node (lf 1679493) (lf 3424567) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 105565330604086) (lf 58827831894059) (lf 58827831894059)) (lf 13624713411) (lf 13208337187768711561254)) (node (node (lf 100615582834835) (lf 3424613) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215908654132681342992) (lf 17046683772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 981897982156300482) (lf 61030076833871)) (node (node (lf 14832378013) (lf 12214255621) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 1613973) (lf 8523833451)) (node (node (lf 93469629776035) (lf 12214255633) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 15101321435) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 1015825) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 6510338129)) (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 109964048269376) (lf 4094009387) (lf 4094009387)) (lf 12027736542807803314182) (lf 57731139051561)) (node (node (lf 88520954912905) (lf 3342703) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834789) (lf 14832738501) (lf 140203773485263)) (node (node (lf 10671579287) (lf 1015813) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 52232909905995) (lf 14093889002893577404510))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 10201563160) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421873) (lf 1153045214564843680)) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 139651399532616) (lf 15906349229) (lf 15906349229)) (lf 7047028745) (lf 109412288176133265261609002)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835849238) (lf 14027448519) (lf 15906709681)) (node (node (lf 87045020344130017658339344) (lf 12482723847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977645) (lf 1810525) (lf 70927023841377))) (node (node (node (lf 237585) (lf 3211569) (lf 237585) (lf 237585)) (node (lf 128104447402121) (lf 12482723892) (lf 128104447402121) (lf 128104447402121)) (lf 9445602263833815416992) (lf 13134568226422340206660)) (node (node (lf 10182836931263069331460) (lf 3277151) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16040468655) (lf 983140) (lf 16040468655) (lf 16040468655)) (lf 58829979639883) (lf 59930565189677)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 15101206735) (lf 811091)) (node (node (lf 2617548835) (lf 983047) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 15101304989) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3277113) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 12214632502) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530236715075) (lf 131407143297191)) (node (node (lf 12282175639) (lf 3408231) (lf 12282175639) (lf 12282175639)) (lf 11879702697) (lf 5436448843) (lf 69826438291535)) (node (node (lf 8117414157133615939732) (lf 12885426181) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 1818774) (lf 8255266875)) (node (node (lf 55528894275619) (lf 12885426193) (lf 55528894275619) (lf 55528894275619)) (lf 96111964126363120197550110) (lf 15101321423) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 92369177608216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751483038) (lf 106390194929471084095471648)) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 126456722931776) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 128108608430249)) (node (node (lf 828746454143238280) (lf 3424627) (lf 828746454143238280) (lf 828746454143238280)) (lf 33538661720085) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 14966579351) (lf 139271) (lf 14966579351) (lf 14966579351)) (lf 104466222637210) (lf 104576584825608357357895706) (lf 14093884496544365527102))) (node (node (node (lf 581639) (lf 3227943) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 6778806339)) (node (node (lf 3422773267) (lf 3178833) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (lf 110514274869385) (lf 109412288176132714901618730)) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168998) (lf 14966972619) (lf 17248886993)) (node (node (lf 106113677910169) (lf 13422362631) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 68725718605901) (lf 70927023611969))) (node (node (node (lf 630813) (lf 3309875) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 15033172020) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 13134568226422339960868)) (node (node (lf 10537345173) (lf 3408225) (lf 10537345173) (lf 10537345173)) (node (lf 12819226791) (lf 15436021862) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 68726792429613)) (node (node (lf 6241624093) (lf 1089553) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 15101206729) (lf 70926621024313)) (node (node (lf 2886000675) (lf 17046683655) (lf 2886000675) (lf 2886000675)) (lf 35738356211759) (lf 69825498701915) (lf 3293443))) (node (node (node (lf 253959) (lf 3522875) (lf 253959) (lf 253959)) (node (lf 129204227498147) (lf 12214829110) (lf 129204227498147) (lf 129204227498147)) (lf 11953940559313576148996) (lf 127558852591782)) (node (node (lf 12282224791) (lf 3359083) (lf 12282224791) (lf 12282224791)) (lf 12953460909) (lf 7315529805) (lf 16040943847)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 101717040758936) (lf 8120967241) (lf 70926889492541)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 140202833862815) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c368874d0c42183c2d389ed076231f2648c849049d323e5cc88de991b02bc05580a90242048c2b9856b098d322e22989f899130c141904c61891a3182643c6eb0f55319e05580a906920d5c1b68c6713e1321603280690bf2180c2ec4c8383fa2d625f4cbe910d532062bf89fc98ff07f432d4c7d873e27d263dc6d10cad31e610c866c98ef0cc463ac94d10df24b44374c73929a31c649688f898df1bfc3634c6d815602a4635c0f706ea0482634c0ab01520d241b38c6793ca319607b812098c707f41944c618dd619aa62fcb3f0cb1317611a868298b708d433f4c598d2627f262bc4f10b69315605680a90d0a1a5413489e898a7254c44bc4310fd71fac44b4c518dda19aa627c30d066531363c48afd95fa23ba625c6ed0cd931063b48c40989311ec32b4c478da61e22622c3d9066531063e18c4098871da4620c6d30f0930fe10c866e8faf24dc3eb4c3d83662c7658e808898770a8414d843498730c141994c378d7e1adc27e84da97df1dbc3768bee986b06b41f08432984702b4055836106a2308c4fc4c3381a60c8a618c3a9086130be1b08c2d860e0ea419047f58fea018a615c5db0f3d30a62018452984f1f2450e4b198f9e27e23eac7d5163130961eb83a708a5308e61189f0981b02b46064c2388121152610c3bb0f861e1a458c0890df6202446c8914879f24d445843cd879e01c41e64c1f8c7618f456f86ff15c930763b3878712721fb44a38b0698371c2c60cc2330cf5305e1b9833e982b1ea43d6840d168d2fde2538bf69827146c3744c11894a304433c857d0e161c2407f809c9823008425286790cfe1c2c11c4c0f8e161d3a606c06700d202bc3748750981706440ce84529813150429a874e91ff1e2449c87ed11fe246c35a85970eb9301e38685550e9d301620487ac9807127c33c4c018bee18ba5ffc69b0cf521a64978764901721a4405876497fb157c3174bfb8ee22f925fcc49d0af122be48c88ae97ef1c2433c4bf58d3a19ea5f9c20f06612fc64c786d3130d2fbe1f1879897db083c33d4beb96fa24e25f4c94911d52f9e1dd8b7497cb0f8c3cd488993162dc44c3452581120fdc40389131111148e291852497c71284265480b8fd624ca3f1c0890fc6202a5f0c3b107192f7e0a285b497bb11b42544bdb8dee1e5a5ecc30506492f5e246857c90931fac4244bd596fa23aa5e9cbd10f0d2dc6016802b16e12f4657e8864979f18ec3354bcd8c7619ba5e5c3fd06812f26117867a978f23b44224bc58c162f0e38d87a89783128433c4bbf85be0272292c5250f2d220644083c690c724f44314bbd8bde15da476c93d11d92eee5d98764977312842bd4bb78dda19ca5dac86b1292223a3f3c7e71255207649a881c976724ac49688929763160c4c94baf834210825d6c79b0a621e625d5c0890262200c40fc937103d2ea63cb82cf07ed2e9e5bf879a908f0eac3c347e98fd2211a5d2c75d10c2252448d4ba38c0213ac2da4ba18e0e1eaa5cfc30108a92e763c38b9b92522e6649e893a972f2df44304b958bf615da5c9c7bb0bbe1e6a5c8c5db0aed2e3e2af8636971b17e42bb4b8b8dd619ea5c4c4ed0b692e1e2e585b0970b1fac4344b83925224f44318324970323c44334b7f924e2df64a4894696f70c041314b7991ea249a5bbc6030af92dd62dd878696e712443354b718c76196a41fc925107d2dbe1c588798fda21e25b6c30716d700ac014832496d312842bc4b678bf618da5b2c4a10cfd22ae49288aa96c7190c3ae4b61891a19aa5afc7cd0bf218da59ecb3d10c52146489885096bb0c1c1d8832096b71ed43b248f5929223d25acc63b0cb12d5e4588935113d2d1e2a28b4696ab0a243674b538dfe1b3a5a8c7b50f312d3e31e86d30d692d3631e86d3168a1ad45a5c9391693252447f4b4785c602725a2c3bb0f721e125a1c63d0d7d2c7e58f8acb0ed22b3a5a0c70d0f512cfe4768b3d927a24a259dc3310cda2ce64388b37923223ea593c21b043a2c06580800e9643105c30687b0963f2b3c58f8b21050e0a241408a05139226143b3876b15a22ae427684eb09ca008c04e8077164e051420b8175073d2cd61cf81a10b612c9e58f8b21050e0a2450289c9130a1d9c3b58ad1157213b45938023166705142d84b2d88020e7a478c7e911e12c9610c8330963f2c945968b21050e0a0450289c9130a2b3c3b58ab9028604f45938b1f00ee16b4597c51b0d8d2cb659785b516592cbe5908287165a28144e48b25164f1824303809c964327245028b2115a22cbc58f86cf164e2b3c3b58ab909d60274598c41507492cbe5908ad1164e105c1d24b27940a27244c28b2702ce2cb40a18b29163e2c92594c6c90d9e0adc2878076964f28144e48b2d02860e7459386cf09d62b3c04e876716512cb655c876b159d2cae16f81ee965310545684b27833228144e482e3013a1c5c592cb2115a12c8e0f881ee96431d9c5674b1f8e321c5c04e4b1d90062c6e03187d98fb21fda58cc7d3001d2c5e00780630fa624d43fa4b1586622c4e4938b11929221aa586cb0d10012c3e4588b0d926a22fa585c4eb1613181c2d64b0787da1e62582c3bb0f092c0e2508574960302243eb893710052bfe401808895fb1f9c49f4afb88de1b1a57cc0f70af12bde250822f0cfd2bd61b08a6e95e72bc4537836114a92bc61a8835714b1) (q (ReplayFast.packedGroup 6 0x73e05581ce968f011c5a341018086040211cc04504710836019820c83a302ac0e8423d808a08f211dc0450475122e01a848a841700cc105420980660822103c033040d34360558d0c9993142c66447d38c761914323800f04061f4c49a88329ac306d41af84309abf01d41ea4d5d89d616b26adc4a70d052d8e0e58638923b24f448e8b629ab3151c29c874e9aaf1d2429d87509aab13ac38986c69a5713ac6954d53809e132a6a8c4eb0a91353e0c88576920b24644824d4d8b6e176c3184d3f809e048a480c32110cb24b44324803927a24023fbc7671a861bcc0448803126e1fdc69f86db0db2018a6a5c19b073d35262ae86349a8f1b943738076900320040444d458bf21eb26a1c5c51a830f0c3c34d3f8f0a1e0c1e183c10b86018a69ec2cf059a0cc269dc3f51a7317943cd4d3781a60f0c1914d3582ba0c8a3fec06311b21ff228ac7490a2a1d3a699c4650cd534c60e484529a5f1d9c3c24d2d8bde15d23ebc7d7001d229646c88a49a5716dc2d647d980c61f6442b48fb925e246447d8929127a247431d866b0eba119424a4d2980c611f43fc88a3924a228a693c2c1057e0cc2692c2870739228649b88a09a4707ac1054d2183da0e7268fc04f024134763b585bb0f05346e37587b09a33086c323866c9a2f1bb43cb4b0d8aa22c340444d1585120e72689c4750cb534462ed85749a1f180c3d84d0d831e058c0e74d0b8386050c0d14d09874e1e12683c4e908e534163e587ac9a071f3c2af874e9a030e941ce8167165133fe32c865f0c7e11f267ec22f067d23e649688f90cd933ee18683ed071933e61ee8a6e99ef08d41a34cf5833a06842bb4cf3967a0c82678c6870eca2de43374cef880e03cc1a04ced951e0eac5504ceb8a2a1582674c7c51955339e1a98ce5861a0f641984ce3923a1d7259dc643167533860ce8576977f01145df4cdf8e1e10543d54cdd85ee1c3c3a74cdb860e0c145364cd98836335e30687ac99ab07f46668c8299a7276404e4cd18c7618f456e4801926a2002666cb810641332623784f0921f24d44874cc3860e0c82656c413068d324e3b486d30f05322e3b38782990302bc055863698ff1bfc33c4c5995fa1962477c92d11dd21ae4358a14928f31644a7493b860a32ac1a58cac925718ec3458c7e90d721ac65787e50aee03dc4f285830b962812435c947143a28642db89f110d6324c6408a0d1256332c5ad492b8ece1ed405780ad015624a4495893d125a24ec4a687830f0e1b441d3874d0dd62d441eb83e31915324e64989f090d721ac640ccaf0fca172c6408a0490d727c46498947143a28643b387b50fca16dc506886b07c627e43e78a0519961d94494892f125624f448c892d127623ec47087830f0e282415283a713e20fb44fa83e313f20fcc1fa83d70f6a268404f895d0c761b7466186f70f2a02244018801126e24d43fb88bf00c6055c30f857f0aa1330e05680ab089a27c4336866b043212344f4857d06f2330a65ec6430dda31e2435c86b01c61f942bb486b941a27c44a38a1d14321ed46498ccb0eca249c4a4886b06660c144f64cad927e21bc1994873913221ca62ccb370cd5251e50c8c59140a1f044a34c598fca02bc0558cac928f1f945028c59199224bc48c88fb199a1bac3838947197a2832667c01f0192315a666c7e51432281462c8cc9124e25244358929127a24ec2db87b10f520f5c3e589f9108e319c4fa841313e215dc4f680e3187131663428ccb141a1c1c33c84a118b22822665c687141133263b28583192615dc4f280f713e1331e3b78798998b1d543cc4cc38116269408080c9073d32062ba84a11901330638387a8997f2dfc3cb4ca999521e6a65ec66b091a15d2642cc850aed32ee6398796995f1f9405780ab00ca01a42ec8637195e32e63e789f918ce2852657ca15195e1a140578a09015232de349868713fa2f8c5064caf8fca02bc055806500d2176431b8a0114321dac2db8a1513da1ecc6578764996b08a433d4cb397361d92657c929127a24ec6574cb18b0a2792634cc9318d227c2657ccab163132b63e4863699570eec3c34ca996fe1d92653c3dd0f31329631e8658900b20140444ca38dd61d32471c8e511c5326e00f814518ad2d2e5a586b6990b038c1994c7d8eda0ec43c348478eda211a636ca110e021d324a3c7070e0228343218a108fdb1a6c506863b14111f966428a1d14321f943da8a148fcb285463e8c6d13e2321450c8a1d0bb616dc6498767015e02b464d86850eca249c49487ed0fca251c49d87970f061bac368874c99371d9c05780ad193530fe31d8c3e99431e1c0fe8c8d928a2e141904c7d942a3214047808b0c42183c2d38a0518da27c450c8a1d0bb61f446498c8d0876111c63e8b5b0b0627941bc8ca113d131f63b389270fda251c3cd83ed18f9328634a8a08991b160c2bf89e5191a27f264fc3d7074e1132649c35113d931b66428a1d1432176c2db8a150f6a324c1a48c6713f231b43b380ad0156115422b83d7074e1e6c64ecbeb0f0d324e6498c851432285450e87b50ece176c2db80af015a2d6c3428c6d19371d443a786d10dd632663c18c9797d61e5a636ca15190a18843e88a0518da32562c189e49927321450c8a15143a1ed43b385db0b6e02bc056808f0116249c49487ed0fca251c49d87970f361e1c3c186eb07ae) (ReplayFast.packedGroup 6 0x37545288aeb15b2376c0fe8365060e1a543b2892910c60c841d683af064a03345b6892716fa22e4476879b0f2e0fc41f783870dd62b0c4ed8a1715ce372c3ab859d0b4616e42958b1c9b97196432d86d108ea1b1c2b884cf1b9537860fe863b160e2f6c6efc65b15fe140c58d4ddd8dc6018c4864ddb8bbe2b0a6eacdd514a1376613881e69baf03dc5b44dd595de36345618ad90bbe375434a8aea9bab265c50b89db15d636760fe863d06ca1d94494892711da218c5be86591b3a330a6e9ca0b139e2c726e8c2ef049d373e34c8aac9b9b15fc5564dcb8b6e167a6e4c0f70aed371e2bf8aa89b8b19246e1c5631175370610b8213160136fe2bf8ab6997f32fc3b24dbd8afe2ad26ddc57f14b536e61b087649b6f2c0c5b48bc10a8e067c3074db581ee0d026d9c3ad1b6307e41904daf8aca158c0958b009b5b13746d5c3cf0fe936a63f589529b4f21bc6be4da585d22c726d1c323071a3584218814d016a05ec09880d5102620826d0c3ed0665367e29b85609b3b1e6c3cb86f30daa1b5c1d78d9b87e20fbc58e4d9981aa1f7440a4d978da22c1a6cac12d162d364e40987f89b23245437d4a019402006c00b8019118d363e18388ba9b0b36140974d8d8ee61de45624d8b903220126c4c1b70fc220aa6c3c829036d2e5e1ee8937172e1e6a6c2c81f15fd360e6c1836b06c228ea6c1ca4106ca29626c0cd8106b20d9452a4d8194760d4451e4937875224da6bfc7730ee22a1a6bec30d066135ee56685bb158135e6305860d003535de29c8543099535d61ec83ab085d35ce1448d009ae329ec3698a769adf291c2bf8a429adb0dbc025824e9ad72b442dd8ac49ad32b6c34a8a529acf0b7417081ee9acb08cc3414d638512351c3644d239a8e1b1a67cc69b0cf133c63b68769151d33ae02380430af1338e51289bd144533560da861e98971dac3b48abe987f190c62549dd959616ec55f49c593ba27124f0c3dd07da29ba4eec79b137a33e24e8c9d113b32ba43698ada93ab066c0a349d195d2270456d49cd99a227263698656938b2a0c5f28a6c938318f432b49bd87da1e6a4dccadb14a62b8c61f8a80936b1db43b38a94935b26b44d8c9b10afe161451649b19556160c51449ad959a28d42c08ab29353122426349a5890a131a4d1c0a9008126465638583145d263656385bb157516963f285d10b49260607e834092b71dac3b68a8692af0a9c3644949806200d42b84207808e011434141eb83d6081a49ec1fd16b916962d285d3126a01da49bc30706ba07f419049358d8e0ab43674369836a0da421a42078552081a496c1fb16b124963458cd4804725e4011492192e2248248fc999123d246e4c2891a9233265448c4913933a244a484c991121123a64be88e891cf25b447348e592ca239246cc98d11b1233e4c488ce919b25a446648c992ea2322463c981118d02764b0809c918b258446248c392be230a01bc959006d2236012888c924700cc6754041805e0102028c02f00a1014e0178052804f028401c8026813b256c04e401b8036027200cc0190139005e00b809c804726f40114921936a008a48fc9dd0045246e4e4802292332764011491393c2008a484c9d5004523a64e0802291cf26c401148e59352008a46cc9d10045233e4e68022919b26b401148c99372008a463c9c5004523164d280229187268c01140938126008a048c0910045011e0238022808b01140114037806e008a446c9570045025604a80228087010c0114063911a018a007c88d001d210e44688428113236404447df91b21f7a45ac8d911691fce46c87f28ff7244c3fd47e192261f823eec9130fb9216e489885a904b249441247db924a1f6a41bc925106d206649288189027249440947f1924a1fc245ec937121122ce49b88b2909b24dc4264835926e20d2408c937102120be49a882e909724d4425483b926a20ea44ec92d1139201e4968806917724f467141e7927a079a45cc93d119d21ee49e887a9137252444d47ff92921ffa44cc9491199058644c816081872264061487f913221fa299c8e50a652036472880c9013239440445079232141a3aec9230eb9227648f875c9137246c3ae485f92421d72326c8e90c9920c6473864c8acf231c2b3482f9186159a416c8c90acd209646285668a6722f429945079172141a406c8bb0a0d11ae44e846a9013226c235431590be0c520f3c82f03cd201e41881e68fff20b40f34161904a0582061c80d0185022640480888ff7201c04440638ffe018a3fcc7f900c51f863fd8062801f1f8400747df8fbe003a3eec7dd001d1f6e3ed800e91ff1da447f4c1180363042593c03d164d30560238c14969b1da45a647d380561f4a641c63b19e12fbe3de8bee976f190c5db4c2386ea33ba583c68b190515461a48c2281d700ec07542ef814a0bba176c0a505d906de05181b68373028c0dc40d58052035224bc773160d08060158200840700ac1014221807a088210fc03d043d088e01e8222892b00fc24a447f807e125a23ec02d08f90136016847e804f009c02640d78052035a053c0a70aa112060168480968b1d9c5a24b518ece2d425a7c769169d33ae1548d2297bb02bc67544a9808e2f7202ac0470951010602080548ac302bc2b040e180620382181c0ad0605073605581cc83a702ac0e9405180820142029c04100a5))) (q (ReplayFast.packedGroup 6 0x279c18383b10bca178c5d8893f1272219443c8b7d06460e341c58799016a2eaa4b7c3071252249c431887b16fa330c1c5879905463672358c383136a1ac41a4834d06ca0d741b18a7d154628d4428ca151b9236d43028601080a334a412c0191231078e53e81e314691ac600381e5860e0ec45d240078b160c1c1d881e5127e24e4432887916fa2dac6618db306460e341c587990f3607cc05a82c90bca04c441088231026214406a82750d6222744128007161a160c50941e5860e0ec463e87850b8625bc0f28bb10f3625344a5886510f62dac191893d071a1f8405a881501aa160c56b4bb18c2631f25d2cd43127e24e443288791bed2dbe5cc8e04961b178c2f28307076226c449f893910ca21e45be8323071a0e2c3cc80cf175526c62f185e5060e0ec463e87850b8625bc58d87fd15fe242c4d88799129a252c432887b1c320e324d8c30707621bd4164838b0dc221f4432893c92df0c1c5b748439b260352418c307076224a44938b9910c621ec5be8c7d1a860e343cd85c30bca38622a6c54d149e1fce1f68a3d07ba0f5c359c5831482379450f454d85d20e0c4da804d06c60d941a4854c8c9b002406a461b85fe1d4230bc6ed15bd15361f6853394fa28d425bc3d71b69078e2ed8dc8809b0fb40f1893f0fce013450989ef16b6160c2bf868f13c627ec6eb8a0a809b0ec418381e3127e2194191893d1286238c49c8b7d0fce0fbc1f683f10b162b5c5ad85830afe0134347805f0b8a055425b857f0a66187c2918b0c8a67160c2ed8a771b9226c45818a308a0f03dc08f404d927e1f9c1f68b5b0b0615fc347804d096f269c4d989bf1bae273a026c3b1127e219466181f3127a0c1c1918db316d6250c471893916fa21e44a083ef07e201342e186131c322c6c3fa879707222bfc42586f304e901362c183dd07de0fc40268b1b10522bfc0db85e308ff148c30f404d8b060f741f783f1060e0ec4026879708fe1534379861f1be2361a23fc7fb15fe20546f880d5017202d444e86b1072101362bf858307de0fc418383b10bc6185c3fd87e315fe20544538df101aa1b6400580b9016a013444e83910d66141a0f1c3ef07e20c1c1d88c7d1a861e142e181e503c621943f38b6b198636cc191893d03e62c6c3fe87e111522054309861b15ae160c06a800b017222740018aff16b615fc347847f10621fdc35587970a6625420f2c3b11426202c50341e383c62ec40f181e50b06275a0f2c1e3129a0ec463e8d4307de0fc408185c30f0a160c30989ad0f2e1bac56b86df16362bfc5ed8e0f15bd078e1d881e3146a202c51741e387ba0fb41eb81e503c626ec6f289b283cb25dc6f2896e83c7253443e8c7d0b860ec43c28d4307de0fc42c583071c2a184c3cb87f703c60e4414c87fd10a6242c13a86e103ca2e9449e41e38f2e0f741f783ed07e20c1c1d88e1910ce21843f4889b1c3607e436f829f03c604c4004800b1c3a2f6c418864d0fe6210c11184b69c3b022440288310fe2199c25b41e39042208c3f8883f0ff62f6c25b81e30445386e58d87fd0fc220f442b8aff1216208c5ed813105de1b8400481fd0c9e088c1244e19860e36cc19187e1016a208c0984e15929a21f463e85c307621e146a183ef07e20c1c30987970fee38541c882990ffa1f8442982751c2f002400685669c2b0fbc1f683f1018204c441088230fe220fc41287fb0fc200345ed81f91b660a7c11188670fd212de1248247096e009a5b7cdb305322dbc4304e138d6209d2174c2e914d1384631e8a649c1f1a6c5e04e0d91662bfa705c6410c7e1f5a174c2e9159d38263f188db0bd5381e0f6828a9c0b21b44a583331bb61e6a701caa707b22a02700c235094e37ea6ffc0a1014a093a6fcc2c3059a09226cec2c91639118623088ba9b170ccc69e8d8b01d52db630c8430933309fc36448fb816a22be098882310b60bb2174c2e909731dcc57742e9860e2db42c589db142e265c5288aef15d60d941748ad903fa1a544058765075e0eb4494892f124e23b43f488af162226642ed85e50bc623ec3ca8ddf15c22c0c55a84b9146e37246428a7e89731bac34a8d6d00960b0c1258aff041e2c6c341847b0a9e123425c499995d60d9456c81fd0d2a1d94494892716fa24bc3f488ed10160eb41d783a715de0ba45528a19132e266450b89db1b3a1e6c3cb89bd07ae0fc41f786eb14fe378457088b10a3e37e45818dc9135937e66fc820f046a08dc12482e71bf637f60ca84529bf7006c00b80449bf30d1c2b986829bef0c8c0a7838c9beb012c1264df38b0628da47dc695124e2df449787e9142e276c3cc849707de29fc40087e310aa22b46e482ef146e35b455a88fb16062b826f8c81f109a09d41c880b50261368e107824885d30d9450b89db07ba368c3cc879b0a62176c2f282e90eca1a3c34c8ae116062ad2174c9291266218c43d87eb05d1377e0fe863b160e1be46ef42e9860e0f741d482e8901707f434a880b198537be0fe865e9b47254c3f5894b10f62534432830707ba0ea46d14bab85922eaa174c323071a10bc6b08431016a053417480d5102620126f6c53f199137ae45f80a69bd3128434d8c7e9bcf0d946d9c3071b65379607b83750681378e07b811c96db2db45674ddb8bb63756071857696db2db45344dcb8aca1f6a654c3dd06d632a25b6caef1b1a) (q (ReplayFast.packedGroup 6 0x344e49787e9125223b47338ad90d2a344c45d8e0b0c8220f442b822305de0922689c7571a2615c2734c57108ea2b6434a865a9ccf172c5614e659cc60e2a59ecb3d0645398e0ec829504e939862f78dc883bb07741014e5d8ee621f44a68e5c9cbf191444e4e5d87161aa43cc4de38396378a72dc81d1bed396649c88990b35395e43f89449cab04b409480d49bc70dd46f14e53839618ca728c4bd08da122a727c5fb0bee37ea726c8f110bd00e601c803d1396392e0fe824a9c9337fc0fe8a069903072c1ba84508fcb320405580af0fca18e2723c1cb18d538ee127824b057e0bba715cda90f3538861b2835d1545387e0ef82749c3718742184c118b8a25be1da878685d338844b78a6b14be0ba453387d11c36387c2ed8dbb14ce1dcc51d8e471c56249c5888b7d0f32304452a8d811afa086471d4c118dd6304453186ed14ca15d42bb8499093a03f407f88e70a9a08c417c8405050a0b92723ca3b0d1e38ee5818a629c3f386c3b9879b129a1f9c70f8e2b94ce28ec5ad83491b020dbc7154e1b94ce297c70d8d6a9c630a8c3c24e2585de0a7c1d98784982327b434d84a11822316c2be80fd11cd387e5338e1f147538864b78a689c3b101c7124e1b87ae0fb46f28a549b4f191c109866c975711bc285848a92df001c529896f17562bb2647cc8f0c3d361e0d288e30c3d2eae1b28d8692df001c5774947836a0352415c82b03712146432832290632f4463e47f397a20c8a358c6f70922251c5ed44b787ba1e6a026ce3b0b59001e0268a4f1c62001c1a68a7d06c628d41a48acd0ee61ac425b8ac08d6301341748e310fa2293c003834d14fa0d8c51a834910a1079640980d4800f2b3452780071af631f449f8865127a2b5a026ce31009a291c1b286b0809b01341b38365143e36041a48e310ee6079452284b7896e38620f2c3651755013671883b10ee601344a6894b10ca1f9c5cc8b5d16b61e1432a8a491c6201344a58b9918fa16ec4a687e7000e3882026ce31009a26ac4b389e70ee61fcc3cc879b175a176c2f281e50b062d6c6b78613143e37245818c7d147a292c49f86651b4d07963b981e5076224a45cc8c7d0f0a170c4b7404d9c621dcc70e85df000e386c710897f13fe20c2003c773009a07943b9804d000d38761d8880b0ee626f43cd804d1c3616ec63e893f0fce3872722c48d15f1390e572863d15ad39061d48d609c6338c44a687e714a22bac1b28e3f8eca1a5456c4e319c622b3a71ec59d09f6168a718caeb0ee638c44de82e90fa229fc2c18a3706ea28dc3b989bd14fe12dc3cd4de18d1e378271dc19b0b6538e60db882b8ff620aa71bc2370d0538d6118833e9c67059406380e09c632bac2c185db0afe294451b8ab506ca37245818a7f15c20fb4717c68f04321d945898d7c9c530c1c7144e2d94de37245134e29875e34d2619c505163514ce18383af18650e3e13586c885d30e0c17489b50a6629ac1c78a5f14ba16ec51d8a671c5225344a587e71732211c52c8e1f16b6160c1a48d811c5728846da8dc901ee15e420284070a861532714ca5f14ba177c3cd83dd07ae26f452a8a670b0629646f28a209c4f0ecc3c282990715388e1f883ef15fd368636f892c99530c346d0438f8a660ba41c189b514d6297c533838f129a1f9c6548d6b8b062882654ca5f14ce35ac51d8e1f19522d6c52c83491c463602712c4050a99388e6da8dc9080a101c300854c9ad728ec2ed8d6b0d1e388a6b5c5db16b6160c6c08dc914410e3e2998a6705d20e0c4da8a6b14be160c6b5431387160e3c18981309c47298c34c8b0314b535ae5338a211ad62e6471185db1b9229546c0830d07da38126b5ca2114be35ac3098e23937a1e6c52a83d707ba379452c4d6b9442299c52f884714b235ac4de879b14aa0f5c6f24e1f8d2a29826b5ca211476176c6e48a551b020c341f6857f14b62c0c531868f04322c545ad4bb18a121582359c3ab036a10c22a6c9ed002e006c00c88e68a670ba42a6853314a638545298d6b18fa24fc432893d15b514ce2a6838305d226d43598533148e291470c83d707da28f4527834906ce26c66da8a1e8a671acc2a682e906ca14cc5668383136a386456045338d660d241a6836506c614ca359c54d05d20e0c4da89b1148e291470c83d707da0f7451e8a4f0d66291a4d8c2e913622ec22c8c929124e21ec5be838d0b221e6a4d8c54d07060ba44da8e1f03ca38644bf89c313fe388c4308b8516fa25144d8879a9c47386449e8aba9c432d6c2bf86850d1e2aa46db8abc9c3f0fb470d85bb18fa24fc43287e7127a2b5c70ecb5b0b0615fc3478a2f14ee2ab46eb8ad29c372b041ee8a9907da29cc1eb85831bca28aa70cc5bb0bbe31f46f8cbeb0f35267e26e88b700c6267c007454d8a9a294c6f88e1586ca2bb26fbc183017604c26f8c54d05d2294c6c38aec9b6718ec345865a9b0f0ec44058ada8a9b0ba42a68d87148d3676432887c9b0f2ec41b28acc97631ac45664b0d8b8e1f8446a46b18762202c563454d8b160ba41c189b50a9a1ac45868a4f17570d244f48d831b020d9c50f8dc91b6a181430084050036005c5d2c01911992c364b389e7060e0ec40f28b0d0f3625344a58865173221ec661832318fa0e341c5829503b202d42e187f90ffa1f8441b88531046080c0988c43010609d2586c1e51356) (ReplayFast.packedGroup 6 0x41c4b88ea9133a005400980110066233406189889dd30e9c2db87869dcf1bcc40040c3802a004c00880c3123d11a629585a2818707f434a8351060a0e0c212895f004a1d9c3da8b5b125224bc493893311da2e6443187e916fa2c44743832506420f0c7718b1b0fea1fe442b881d11463b9423480cf025e030c3ab865b08be11f46b68d2705dd3b961fa833303161e6a771c6dd1bde14043c1446986a207f4182869516b624a4431832107860c941c1881d1da211a475dc0b5025d11a63b387b506a22d6c4948b991d0e0094182886306420f0c4af87830dba1fe4409892716fa24bc59b80150026004436989091d761b441d38325162200d401880d5017202cc2348333118e0f5c363839f0b5215c273bc8c70b9615c2019c03312fa39dc2bf898481870c144ac802511763a1431f87d501ca033c0614e77806625f400a8013002239dc2c288e49d670fd407383328067005400980110d4200cc1bc8eb311c93b8601a802f1d613ace01a802f0b063aca76fc5df0ee21e6c2ce83d71da704941cf4ecb878e1f844414107820e3b2a73bc3791ced3b2e0088013002a247a6edc0e30235041e4ba8ea912e23b2c083896c83071dcc1f6830d16fa2c444de8ddb0665041e4ce877307da0c344af8959002a004c012801107623b4c48c87b5020e0c8c430886516fa2c4443c893f16a226f45d683331a7a0e347138c7d0f0a062c400850502a61fd2083c3b10ee60fb4186895f12b23b4463e8c1d127e24e44378b7d10f20ccc5d6838d0166041c0c18d8a9dbb16dc2b84e77806200bc73b4ed3806200bc1a4834f1cee2592765cea9133a25d44b880150026004447389850f6e3b2c63e8ed18b6e2522765c77307da0c3400a801300222e647698e049d533b447548ecb1db71f2c3d54ed988ba136a76bc28701393b5617c84529da70d4448c4ed19d963b32767c4390c653b363e587a8878b1f8444183c49d973a84206860d1a093b260a185b50d8a0e92763c77307e234e2762c22d05ea0b92761c22b080a0d12760c1ff06413afe0ff83b706413af61f98d3d0f313aee4af80150026009400886eb0dfe1e643cb88d907e63a0c3438bce9d730a1c3644eb787c60cc2653c773194d3ad63b38caa9d4b072c22a4033805e00cc7524eb3930a3ac62af84cc98bf1a540fe8c5f0ec93abe0d0819b07413ab62c189189d431c3c7504eab8c7e19043ea4e6d83fa39b2754c60d0c16102c04e4ea7806200bc2834ea5860209a2751c123023e06440e84ea18e1a027274fc89b12713a7629f85b29d3706540e84ca583fe329274cc3d7073d3a5e09e85b29d2b0e7c15583a4858b0b140ef82729d270eec1ae81fd1d2323bc4328e8f8cb23a363ac83209d17104c1ce4e4d89f211f26d6ce4d0cad1aae5028019002e246a234c8b9117616742d084690d56179c27e8dac9d1316c42da81750a1a01da743c3c10dbe1e12742c641061222ea741c03f163639f2740c7cd1a8939fe0cb81009cfb14b40c68afe9cf70ccc16583349cf3033c18583229ce30eec1af886511de0ca419080d3019e1d6418486590cb61b7436f8477162d132602784c89c3f1a543b24c818b6e176c317431f8032006c021404185d20e0c18f8c81079a1f3c1d883ed07ae1f9470f880b008229f270fc2e907060c7c64083cd0f9e1f941d883ed07ae29dc020ce1f008239c270fc383063e32041e68e1f05d139de0e581229ceb179c5ed4e71946a28bc405c365101538f637f867a99030c7c1d883dd19023884551880b1539320618f83b107ba0fb41eb82e90f9e320470fc7cf0fca0f741f7810306c601447128e1f1ced389608187cf0fca0ec43b9855f1cea24fc4a68c7d0f0a16dc368862f0c7225242ed81c903861e5c375874d05f20bfc03b8489135215c42a1801701c1320671e8e711016320270fc36307621dcc183886710c22e143f48879128a24cc63e87850a0a39e44c98a1315662b5c02581fd18861a5c36f824b049e389442a885710962c6c0a98e1f072139e61d8880b1ce62ab273bc93d15ae16145564e7586c621943f3893d15ae2d6c342868f099612845694c8194fa320451a4e738d322d6a738c34906ca11440e58a349cdf155c3174c018aae3002736c325170236ca735c5e70f2d01060e5837508aa0abc1e9817502e218e4091855f008139a62ae86389ccf072c1ba81229c7b2a7453b8c81145d0c7e18f8aea9bc30314070431f85d20c7c1b28e3d0bb60d941ee83ed07ae0c1c1d383af075a276c4cb8ad903fa1a543b28929125e23b443187e9064a37fc5528de10f9e033c7348e670bce388c6cd8e0b0cb2140c32d4e698c5e157c6e0431f942e0c7a71fc9290ec90c7e174831f06ca38f64058ad89bc329fc5528a370f9e32026e0c5851569344e17f874c863f0d944ed8997063e1f9c71f431f86ca38fc18f892910c60d941ee83ed060e2b640fe8325019a29fc5528de3146d0e1e7238a36863f0d9471f8773129a1e5c48188d1070a0e1c1d683af07de0fc41838929124e23b44318d13063e388c6cd87e3122e38f43ab85650ac61f5c0f987ff1b821bec26886bd0a0a167a18fc773129a1e5c46883870a56168c2cf87570b6e39ac066831f1cd1344e49488ed0ee60eb41d7836507ba0fbc1f683f1060e39b406680cf063e2b646f08d129cdb24a44318e6b86ca0c1c19281fd15b1)))) (q (q (ReplayFast.packedGroup 6 0x10ba7a5c14507453d2636986589e8f23040534f459dfa10c27a1c1450b6531b605780ad0da21b4c6364f418e022842614c0ad015630a279fc45508060f4a79ec7c90fc93cee05580a9011a022c047812102360ddc066854d13e20c141dd8ea89e73196c3ac83249e6f11c43634f3586021d2277fc3431dfe0d02777c2890d992cae36082b516562592770c605028216c276bc51b02ea01da6e5c5631b953b4638485f70a911a0634082d30e953a9e5b48b03033e17dc6fd870b1c1d36162d1859b030a054c6c24e9d8d3a3a26116867a98931b746244e4f881a1eb2712c71d1c03102c3d54dfb93e2006400b801b124135ce180875096db2db4309878696db25143f58b6c9ac71e645d6818105862bfa6a3cd29154a1ef45774d298f6a1f0c5534d238d3a08e2680c55f0f9e18e2679c02d0056197a675c063121a1b82594c6531d19267674e85b0932b0c141a583308023004474449898022393a18fc011063d26160088e0092fb00446fd49798022358a4bac0111ae5024e008809292db004469145a580221692048c0110121010e0088042812b004404a4045802201124b4c01119d5011e0088046840f00441034965802234024a4c0111a8d01de008807691cb004459448c7973222ec3c18d4308be170c694478b8a32122a283c167028d02761a8830519e61d92037c3bb0f1501ae37f867c806b085c6fc866c80630dcc1fe8cfc805f00440228043060a0c1c4908cad119100960fb8309064900561b98344802703fc1a04011932a00440098015123e25d401780250f861ed4011899d08123a02017c96d006a26541a48025006200bc1b3850712c900d64ca80110026005448f894912ea172c463876b0b6e262401a8783127e1f9c70f896912ea0094777806b12f900d60088015002625d44c48025006a07f44b48eef12fa2464035c58512ca0ddc75340358022005400989491e6a242448f806b133a1b444ba85cb004a00d4017806f123225e40118e4711ca16144748ee11dde157c34d88cd098e389424e88c9013a13bc7688ed70d9925e600880150026252479a8909123e01ac4ce898912ea16dc75a8f37127e25a43f38eef16b61a4c4be4975804a00540098011130a24642c189651d4e03dc1ba897880d716dc0358975106320c45ae406b8e02009420987ab0f621f240354f378022005400989490b6e262448c86950eca24a45cc8eb5123d3cd64c4801500260044369891e9d731c5475c4f338e221eaa798c7850ea61962797c7250c692f2634e8bc89e5b0edc0ff83289e5701542be4f2985d607ec1244f279a3619aa792c55f098d3c8e1d4830712493c861df85c10f0d3b460128013012e03fc7684f1f8bd21e6a78ec0ff068d3c6e1e180d306513bee11d82e11df53c66228874108993c5e3768cc69e2b0b9c3a54f1388ee18fc32d4f1186121f52787c20f190502760128411081e0272786c5570e8d3a9e75380249e1716b42a386c6830305fc0c0879a9e130cf42be4f078f621ca43d64f0586ea3c0e07b8bca9e03073431b4eff85be08ea77ecb9911213bce3b687849da308ec1a34e9b8f963a6a750c1c30c613a6e20487aa857f0b2c15f4e7783c2075c19042bf857e10ba6d8c0b3162d01ae035806f0bb2169c304860716620272012c02512d924760a185b085371da448e406d876e36c2019c3b706420a6c2174025806639dc4b2802500da03d44bcc06b006200bc4b8c11b1d3615da036c025130a39dc4b2803312f225c40358035006200bc00a801300220744036899d0f7e0f8c2b8811b123e16dc0718767127501b6012806d0c0601ac01a803100de17642b84961850e0e924afc7f9106e080a4acc52d0cd501b6019802500d6074403680150026004448f83d512c200cc4bc83bb004a26143e28e7712ca25c4182834b006200bc00a80130022046c0718919066621b443788731732218c4498933064210c43b2861d0f1619544c440259cee2594012899d0bf2257c4ac87b31d421ea24acc06d00d600cc1ea8025133a17e473b896512be25644b0c03312f225c40368015002600441eb83d911920e7477987b092bf00c401781c101ea046a4acc011002a004c012899d0bf2247c73b896512c225643b588c7177a15d407a87c90f522d1c6a2495992e200cc4bc80110026005448f8025133a2e340718ed11275009601989790022004c00a891f077639dc4b28971060a0d2c4af8959006200bc1f187670f72009419980e3023606942188893111e21945be83230f322eb477280b31b1500963dc87670776257c4ac802510da21bc5cc8863112625345a28eb506423bd4218879b0f322eb4151850502b20b0c0c08b1c9df70b643644ef985c61082598c28716613bde2db86329deb0eec3dc842e98630d2c1ec8c309de70b7404e871705193bc642a82ec9ddf00d401786a11d6139de7688e769d5b1e6c5d68e089cef3ab44c280150026004401a80311cee3ab44c28eef006625e44b883e3133a004400a801307b223241eb810300da01ac5c68e7f07aa0e7a777c971002a004c0088919060a00cc4bc834b1dde26743de8771123e2dbc75a4eef9d5a26144b880150026004448c803312f2247c3e1876b12763bb60718b8c9d5b005400980111d593bae0d28632806700cc4ca4ea98fe61e12019c03312d9041e38582d90cf5030e11c86828067) (q (ReplayFast.packedGroup 6 0x27c4f840af815201a450e80650f9627e450887b3142a1f64502808d0116023c2bf89fd0a9a319c35080ab13d102b614486c8815302b40348a1d00ca1f2c4fc8a110f6628543ec8a05015e02a4046808b011e32dc49488ed173215fc4fe854d099a2c1423a87530cad02b60348a1d015e02b436886d31e821d2a032c0650d0a3032032ca150fb2281450c87c118da01a450e808d0116023c2a6855100ca27e41dd8869125223b45cc8863160a01bc3a987550b6e195c1918da588ea27d6066857090d31f6450287c1196d02ae1dd81fd1d2624fc798806791e221a2032c069143a023c046808b0a9a15443ec8a0514321f0461489e500ca0de44f489f51c7d019605680ab00ce019479f845693eb218c5cc88ed18da01a450e81fd127a27d47984ccb844e0cfa627c3d9189d327e47688631d1d31b60348c6d143932560da83bb191b10c421a82c105d931a638087cb08061eaa614c7d91e9e2812606c069143a02bc056874f0e0230324fac9f5074e30a262ac3050669075e32081d70cb12f8e34e826695ef1c1c5ff406980d2284650a869313fa1a1c5068685015e02a45f14069942a1f645028069192921ae37c8b5105963312034caf7124e2c44494886311da023c046808b0a9a285403489f90fb2281405580a90afe21ac4fe8c6b18d227c41828c5506f227a40fe8325019a15c423a8a190cbe36cc3698a0d1bd2284262ac0ad015602a4090812301c63d9c64f833295ef023c046808b0a9a28543ec8a050f76160c4f28af718d21d9257bca1500d227e403386850d2a27a41bc8af718a92c6600f80e08fdb32743cc40698fda01a43ec8a050f7e285458c8a0d0dda160c4f28c67013f03dc04f495d853e0a9421a409f8d0e32dc494886311da18ec05580a9013e0234045895d011e046c09080cd06ee153479689e903fa317c6d983290a060ee41dd8ddc9633285403487d9140a160c2bf89e51bae27f2462c29d05d91fb603487ed118a285257bcb190415231634286950d0e1a4c4f48a0d15ee27f23f6c7d9140a1efc50a8cb7124e2df446287ed0f2d23163ec8a050f7e01a464683dd13ea285465b83d7125e2cdc435808d0116023c2ed85df140216c42d68145118a03dc64a4cc58c7619b2462c57d068e1234238820f0ce2231467b8a0c997312346884c8d942a323450c4cb798ce1d92646cb51129a1f9c6338b5a93db16ec64948f986d6387a3f6c76714311f961a983e30c761a2c10c866d11fa2cdc439894f198a3ada034c9f10fca27a41f187d9140a1efc212878d015e02b450c876700d21fb43698a1111f226863e8874c8fdb27c450c87e513d232344f6406994321d9c4f887e513d20d4c1f187d9140a1efc4d0809f00ce257403486d10dd223e450a87ed1252249c4998b9916fa1fac64587851a762f945d6815f0b8618541de8da5086532361a981fd060a0eec6468b4491f31bac37f8799141a253431d868b043223e23f2c7e5142932c63df85bb17f62fac6454b19815a02a413481e904cd2696134826703d2082a3f2c7d9140a27c43df87e50dd60d5c3f6892716fa24a447683e3084a1e344d0809f12ba2c64506863b0d0e1bdc37c89a50d4227f450c8767189234ec5f2880116da0ef41df87f497f71efc2ef8bfa995f11c402a49a58fb202bc05689a4963310943c687d9015e02b434e89a58fa21d3a3f6c7650d0e1a4c5068e0f13f91f964f887d9140a1efc05780a9142a0d5c3f2894d0fce1d943428cb68fcb27c41f18b5114311f6650a87e50fb2319c58c47d98fb227f465780ab015e18c479e8a1d141228643b385db0fca3d7c3e789f90fda12342b984a1141a332c6418b5b041e249c5be8be50f3627c41eb83468fdb1f943ec89fd195e02bc79e808f143a3d445048a19015201a426389a5099611d427786850fda1ccc3948b5b125223b432b86d30d8e28423ecccb913ea1f6418389ec8fb328543ec8cb0984f056421847d994323d9465c89f50eda1f947af8caf015e02ac31885db0fb2253425b8c268fb31f644f88f65142a319c50c8cb913ea0eac7af80ab015221943f38f670eca048c34c837713d11f667b28a1518ce286465c89f507563d7c05580a907b20c343ec8d7511262194437833301c616144f2811b1ecf033419189ec8fb332e44fa830d1eca0f6450a8c6714321db47af8caf015e02ac04f808d011625740478f3d0c6228742ed85ef137a3814500894d173221ec43787e7108e389c6938e730b7e17043ec82ec99731f946138a1514321d9c65c8f651ebe32bc05780ab18ce18c42ed8797129a1f9c7b387649e770c141914cb9942a286465c8a110ed21bac7b28f5f195e02bc05680ab0c623cf46338a1d0dda28347b487651ce6161434289e913ca1d2c33c86d10ae63cea7b4ca19011a022c04789291732153450486d3168932e63f28cb90fca28547b38a190f9228747b28b5b12522e647b486d1168a27b27b4ca190fca28543758f670f9228745ad892716fa3d9421286c714321d9c7af8caf015e02ac045806700ca023c03486311ea2176c277879b003e0f541eb8149073d3d9e3498a08995f172c6574f6593f21f3c3f24f6386ae0cda7b0c0cd1bb53d7e3d987e49ebb0dcc67e4f5b8df22d427acc7670f2d3d5e3b683ab0f093d561de842e9ea713b42d64f51815e02ac2f786309e9f160c50a4f4d853e) (ReplayFast.packedGroup 6 0x3e260cc85b097ff04f41d1431f863e33d42a6431f84ba249c5be8929173223b45338e5b14d60f5c7bd89eb12d626bc15d82e305be0b6c5ff8a631e2e0c7c5328a5f0d921b44530868716b229a43b3878519162eb43cd815f0542170c2f28b1c863f0b6c171825d124e2df472d8a6b07ae3dec5338f1714ca1b24530868700ca1b447bd8e5b14d609744938b7d07ae3c5c5328929173223b45308a690c76195c3b38c8b08ea1e6c2db85710bb6157c4a4816b0c6109765338f7b04ba1d94342831f1442160c2c28fa714be296c7c482e314c22f043438a62863f299c7bd825d0eca3eb418f8a5b0afe1a3434c8a5f14c628ec65b8f88863f3eb45338f7b04ba1d94342831f14c63ebe3438a609f1315347c48ce0863f01945e08b0316d20b8c0d0831e9f5b299c7bd825d0eca3eb452d8f2314ce3dec12e87651f5a296c34285471aee3e0c0278a630d1e28ea7d6c6850d1a2fdc531425d9cb6299c12e809901363e9c5108fad1f5e10827d9c6a109953eb6533825d1f4e28847d98d811f5a296c027849d0aea1a846bb4fad94ce3e9c510857f14be072c2fb85750a6e3eb27d9ca6704ba3e9c5108faf9f5e296c2bf8a5f1f6317dc6e44faf94ce09747d38bf914413eb63e7863697f303dc5fc4fa78b06161452f8a5b1c3b17dc791425d94ce387467a83490a9a27e412e80f70685097616a82db05c60d245338e5b14d60f5c7bd8a551b022bc41ff8a570ee632dc5318e7f14b615fc52f87cf0396115c5348a61074e3e9c12e82631f5a18cc31c85db0e6a1e6c364894b14ca2e646214fad80ca0e9c7bd85b70bae30744728fab8dda299212ec06504ba0acc79a820b1dae0f4c01080df1f531e2c2b84fa784c2048c15980df07a539fe3508e7e863f03c418f4e1d94420db41ad8a591c3a29527d1c35b14a93e863e78f349cb7396c3058e5b0f4e06847bd8a671f423e8c2a68a5514b22bc416d841514ae3ea453286c90da229a47ab893f0fce3e9c3b24fa994d2396c0d0854d082a295c7d08a5514ce3e8c5788a591ef60eac7d4876512522e646218a609f53396c3d38fa79f4e298241dc83b10653e8620d84190a993e6e0e586369cb729a41eb8f7b14ce27ac4b58f9b05c61c04383870d0f462994531854d0ed2103420b81930836296452b8a5507560c345788fa114be3ea44948927173221ec14d8b11108e3d5c713838d066614140a987f50b2a396a7d4c7650d1a18dc2af8a5a9f3729a43d487c90f963e6c52f8fa194ce160c2bf8577144215d452d80f5093a15327cdca5914be0f5c5338419082a295452b8af1061a3e6c4368c849f370eac3b68f7b173221ec423838d0b6e16ec0928f9a9d7716842cd81871d7534ae7bd8d1d0f0634ac52e4f7b94ce1ecc7d08a6b14d21f0c3e08a5914be3dec206840b0a9a17f45a04fa794ce1a143438f8314c53e9635087509ef73e8453587b30f5a3dec3d54fa3881a102c2a64fa194ce1ed45344f9f81f602427cec19d01953e6e2d88a5c976314d45d84f999296125a19cc3ed061a0ce2076c0ed01213e5e0e1863299331d9c64c4f9585d2295a7c9c19f03420d027c8c2a706053e3e0328627039225243a64f8d8456305a05fc0bf025d3e2e6538beb1ead3e262fd85f70a993e1e11b867a9f0b22ec4a5879e992f1da464b8c929f07068433d86790a8627e2595c06509da139409e814500ee2cac0494f819eae2fac25b4f7f96fa22643cd87970b360b3c29588b09efb08cc0f74f7b8a8e17fc387854c939318f44e44f7994ae0c3452a4f778a1a13c2622c34b18893a7e74f87829eeb2a2c0fe8a3e9ee716d42d68169028d3dc606481469edf01943d68eb50f513db61aa83d90d653dae0328017063d3da607a85769ecf08ac19f41d383a2074c0b5804f023d3d96032828712c93d7e1408f5182e20f527a7c70d0c161ea27a0c4191e793cfe30587178e2e1ea279ec7190f553cc63058f23893a15d2761c0650032006c00b891e9d6b06745a34e9d80ca106c20c80190036005c4b44e8f809e09a273fc04f04cd39f6170897c9ceb03fc2bb497d80ca25f2726c0650c1a35e400c80171bf6011402183469c331edc70c49cd8d4a2732652c6d7194938e6032816500ed010611f80408b231dcc2c84b978ee62e5a713c76d1c4d38663b68e18800f1e340034c5f86ca317a359c7c50d65381e0518e389ba7262c6e944b78ee612da6e2c35d1e4501b61ae806c98231db4608492d8d1624b26d0c7751b8935b634c8d6c98a3190c628408b8eda022a67dc68b1b4132de3858e9c995f1dc473a4c89807e39f2636c7b91d6926f63b989bc98cf1dcc67d4c3d8e221a0a614c3731d85303622e8e4c98070b647034bbf8a7a32ba50ec0c91cfd28660328019002e006c46c4a1580ca006400b801b004528466018206941b127c67c420780ca005c00d8019040d28260cf8346940b293c1178ade93fb036c06549f980ca2efa4bec01912f901960328a0893e30c3419a49e987da35f24f2c3bb10d30d2c64447d9835a30f22a8c30b01a902be209833e81531edc645409f8eda0ec4754408f8c0616b2046c5e317b5022e1d8878480d30a8414e824880cb019450c80a900d2287405786d30f9627e4046808b011e15341dd8069143a01943e589f9142a0d843948a110f6630a44f287d9140a15fc4fe86a11c1e27a450681fd013a))) (q (ReplayFast.packedGroup 6 0xfa61f483eb15fd416e10b90598de219b2816c019205939a63e78e68a0af0bd482ac40508a92f8e1808be2a0a7267466485b2a0a31c0c3828f6a9a5334a455187b915d9413e38887b0a09b1c445e0501d8aea15dc253901981ea3daa1fdc88b07f536560948d949f13128480c4f1d85be08e2660c60d0c1625f2077c0ef07011e8e025847c8f431e8c3058cc10f4a1e847268d65846e0d1c78e85731ac933063d1860b0c1a1c1c3d58419040d1e8e7c487a319813e2600e902b1f12106420d901e9f1340ac3d886771f111e8e3d187b1202a33dc81d857c8f47106420d87a3203a407c10380951af20cf4341504b8762022c824ce570719411e07b857b1a8a1ea420d8b46a08b03dc1ba8344a08708ac1a3504184560d126bcc01b094635e27efc71b1fbd40fe079834497eb1c1c5fa503d89da1b1a81dc4a5008d405607f90149e3b3c741a38f89202a40cc0214f1d88363c7281cc3bb086140de1bb89a3023540d607f8407068d40a62538407080a40a2819c4a50d0540c61fe839ea05f0b543a6502d802e006c489502b81fa15f2814c019203d409e38a87131ed54096384870b1ed5408e3a7874705620c0a810c8370ff1405e3839016a03f12942538017008d407611a80190e36356a800c7c315c11ace1d586b32002224280dcb991a39406634f867ca02f1f2c3d750158e361c747b55013934604826bccd790af9404620987b09f6b17d47da500f8e0a0bdc3a5500d86f2072c08e4ee78dea3b9a805c7bb000d402666f87ab0e1a3daa803c22f068540163a08733057136c62d885ad027a139403b483b87760afc217832100660904110883b0405199e3dc876707c6199c3228db098670eec3dc8767112624fc4a68ef508622d14655829f1ac60564619435b86b6289c1ab8a2286b70db41ad8a6e9b630eec1a583050f3225344a5895310ca21bc5cc87eb06620ccc6558b0500660c8c73b815d0a0a36c265dc6ed197630fa801c5d7129140065cc8b7496c7155c5b14fff8b822c727fec28500313fee318873f0c653fe61e583c900ed3fde2688b1c969718f462186d316953fd61fe833e9fe71e645d688b09e9b0a947a64ff186a60c3c1088eb69fdf1c0c38280169fdb1b1c36682dd0e062e925bac58b12b62dd27f5cfeb14921a3c5694feb8d0e1a545254ed795b21a54528406580ca3b5a008c065002126260328988930b01944c2497980ca25e24bac06512e925b6032896c8033019400c401780ca005a00dc065003535e60328d7892cb01944b2494980ca252260ac06518290146032805080a701940294b4780ca2d1a03bc06500ed239603288e49fd30a941e24fe78d1e08647f2cb150ec93f8e032839d073e0a0409e80769fc31a1c0ff8b59054a0c827efc49f0cf93f7631d86870cad31961bb8c649fb701942e985d100ed3d2631e8f489fb30acc1054fcb971a17e407e80ff0f6215d42a28f6b1f960b741d2816702913f5e1bb8db49fab0d7c73c4fd38f923512412c06500362092669c0650c0e18246694fd180ca3f44306860b002d3f46032860d0c1600646bc89189f9f23d458886910eb20cd277ecefd1ead3cbe40888288e471c8c7974ba580ca006c5d24eb580ca0d0c33f8eb50cf53f360b48f709f9710541ce82dd0f61352e0d08d4a91030d3410c868b0c7607f432d88eb11e623d45888849170a33143378331066a00d41248321064a14bc0c4829d084e056c40088809f9301942ea85d700ed3f1e6398cc49f8b17442d94fc39f822bbc3b58ac49f831d9c3b88ac29f7f1b3436382dd05153ef60328019002e006c4644d479a8e2baa7ddca830f7a2a42348c2190d2219ba7dcc53d08e213ba7dbc02109d20a327dac06509ca01dc2e781370b612d9634f8b649f1303f41a34f7b8e3a1ec27b8c1971ee13b4631987390c6134ae0f882b899f3129c2ab8ed084bb0c7c12e892716fa396c53583d71ef634ac5328f1714c6129c5338e5b14d60f5c12e892716fa29a45a88d2b14ca3dec78b8a630dd61d9c3cd831f0a3e24a45cc88ed13d625ac4d78cf90cf2296c3428fa714c134ae7bd8a6904ba24a45cc8e5b14d63e24368892716fa0f5c3b3879b0bb60c7c6958a5f1ef629a412e89291732396c5358f890da2322c2db892716fa0f5c3b3879b0bb60c7c04c85770aea3c8c25185370f1618bc3188571088204540b581cc9f13299c72d8a6b04ba249c5be83d71ef629a43b3879b0bb62d44375831f1f1229943638fad8a7a15d27c4ce5b14d609744938b7d07ae3dec53487670f36176c18f8f1714c63df62538574972306847c4431f863e296c12e892716fa24a45cc88ed14ce396c53583d71ef627ac4b589af14c229a4349876716a22eb43cd86eb0bb63e9c5328b910a9a0b6c36486cf0a1e3df42c584ef08e215d27bece5b14d609744938b7d14ce0f5c7bd8767175a1e6c4d7896b13d624a44768b990d262d447d38a6505b61bac36486cf0da21e146458fad0b6e057c15d85db10f629742d884ed1656049452b83b3161a312423d87590c7e18ec320865f0726298c0f882751efa214c47380b10fbd3eb62db815f0576176c4f5896b135e177c2f285c314ba2bfc2d88b2b16360ecc52b4b91833a396c535825d124e2df41eb8f7b14d21d9c5c8879a9f4f18f462186d319261bd432c8c4902be0a843f08b1b11aa2bfc2f285e90b8d) (q (ReplayFast.packedGroup 6 0x2722895c4c10c5d44a65498ae115ce29fc3768496a24f2adc8848aec939327245455125a24a29da4e4c9c9151d449653d8d711381448e54583dd1539448684585179756122c28b85aca23f2a4c1ee8aa4a0f7351c5488aa307ba41ea88eca8f07ba2a8288dc1fd14d1446617c874ca22f005c0a34e2f95262bac5288a7f154a0d641ec8e2e811f023c88ac4bd21d1023e5d5848b0a2e023a889c3d9153933b68758787192633b2888c5f10a91443e2bf8a74a21b23bc3f3865b0eca442e53b835114c144262bf8ad0a20f0a0436651058d42122a20fc1a1083d440e36686c909d61bac5a8902ca203006486450ff8c0643a45a387a8a1fb43f45678aeb0f8e2a9287ed0fd15461f1456650fd8f821f0c54d50fb873616d287cc19d1ed543de5488c7d14cd3f9e1ac8fe6872f007c2768396a1eb0ba454a50f38b9e01da878cab521df15fc5674b918c02006221dc099172110e621c843b0c6d3e6e3e68f9aa1db0ec41d58a589c5f2a4c53f8ae115d638bc52850eb9516211c54e50e98c0615d2017c569005d40be171902ea1bf39442ba4b918136108a20fc099033233242da43978b6a05a40cc8146805f2e4420f90e921be00bc1cb90eb090a436c4b450eb975616cc1cd86cca1d3107c017839721cf3d4c872cb3321c7010c023857aa1bb0d5c3b24ecf802e43726aecd5d002d107e86f802f1722438c12e90e50846107c2d684eb13f23ef400b8f6b1d8640b441283430f6a0dcc7678006a1cb437c1cb8b912191438e86f8397005e2e44585801b002e43867b5804716ed437e850802ea1bb025448c857f0bde1aaa833cb3320ce16b286dc0170a7e3d0a41dce771075436657690c70ec9435e5738a7f15c232f452850d5860e412a869c5ef21752bd684485f1205a006c00b8af51d853b3e21d8ecea1a3344c03b50cf9b061d9285fca9114ce0c1c1c650bd98e6314219dc30707520e32091c11b0676048a832caa11e2e2a7a77cc09b083900be1cb83d708ea1a145c8802f20a6051483385ad1df20ffc20190810bb617bc300902d00363b0c48d8909119e1edc8324ef9805e0e5c829814520ce16b45c88685217a023c2108ef901360b5485f50c18dda1e7a85ec40f082611d46a385db07ae18044fc8f6b06860d248415067999211bc04a4f759eea295a017c02f1722419c86084230bde42f27d5cfab14c5431e540835114d5419631e86d320c9419e0178b912182108c04d82e305aa42f485d874d0f66176c1eb84750d0a419c83d90c72105433655690cb8afe2b1a863d09907ae09748298cdb06a2049453b8a6d14f629fc369904aa0cf1a7483350c1a1822e441cb8405218e432630090b0a18f2e4420290c58aee430e2ba8f6b01fa128c02350c1972200bc20f90bd05aa0b8c04d90bf8bde42ec4d050bd813633242d6506785d22a3c5458a93152228fc52b86d320cd2f86573828f8dda2b82017d099072e0f5c23a868520a604940cc828f0c0e1e9c3d285f3217640bc00d80171f7a3b0c48488cf0da618f432b88eb10f209740178be0a17713042888560851f414c1cb85ad1992142c2a0846f0136122c04a828f027601dc3d487410d421f2c10483cd057142e6300801aa16f082415c50b38b66425e0a2896895eb1ed448c4af195e229f41a58aa295e32bc457a509390de1f9c3b28c3914f9420e8409093212e1e6c4a687e70eca420a858c01b002e25a20b2c1650ee61dbc5474165952a1ddc57440c7818e059243fcbe110fe1d7284cccf115261ddc573509793a22bba83bca9314d22a9449b8a50a0e314443a64397a0ee2e4400c90a1072d34ae54e83bb14c10e5e84c9053072e41dc66485ad027a2e4400c841507fe0b5416d82e300420f5c85890970d0a11d46a384890d4201dc6959070a12f122c2889096a1631a6c84c9077172200648578021091601d48585099a0ee2e4400c90a1012e0b7c16d90b303de0074829814700e2426285ac1c900ed42ce04b8021003a122c039814720a542c634e820ca15f0b7c856c28303dd42ae1ad8764a0f32bbc56d9079214d42a65248ad315aa29dc78b8c73197942068349080a14f294c47c8aa6a14b0ba48428a90a14726d43b98a92a1430b8c84fc2db0d91427643d8be0a1034204577509b8f9e1d3284cc6a1041941ee83d8aeca12f1d3484ac5ef0fa1424e47588f116fa24bc3cd876515d942460038a93147e2a2c83e8a8e82cb05940a35089a0de2bb48448aeea11f0c1c5f0508d8c8619b2845c4bd0ae942263e08ad0a10f196c4e68a6503fa293283bc60120ed42166c08764a1072b9456b89c915d542063b3876f15cd41be840906f15d542063da87bb159d41de7d685aca0e3334483f907b1b0641c456c8ae720ee2b82838ccd116b624a449388ed16fa196c83a9070a0ff2bb45298ae915de2b6c535907d8da6317a6a3cd291a8d41ee5728ad715be2bac78b8bd5139941e659f89d0a0ef196c5ea8f168c2f185c572507595aa1bb456950738f9218ba838d0691a521e62835d06b15dd41be3db8acca0db0c0c4d0506b95a22bb45298adb13b229ac3e08c5e91032b644ed8a1715c2294453f8a69060a220265dc76f197533466688ad50c862b4a834c7670ed22ba2833c63d18bd41963cd8bd50cad418e03b84e512d941860ce81970749417e039807507a541763e78f9a96f31a1c6628b790ec9) (ReplayFast.packedGroup 6 0x2e4648481cf011e00bc3428b910e023fb43634b918bb62e442858fe2a21b07246804fed8b560e7a5c8cf43009a1b1c7f6891911ce244c48f86eb23612cfe2d983990d992c2630481451662436a484c5ad0a1644140e7808f1b620a042d881430b5a13ac637802f08ea1a141ce8b3307920acc46689751ace0062466c91911ce233c46c88cd219e07f459f427d8e021ec20e7c27d039e2c2428bc5ef211109f60e787b31612145c895908883d7089417241cf811e09f46f6804d121200bc0e7839d05062e420e7c1eb220a144403a8b092102023c13e8ded0b6604f402685db18de2424668802f08ea1a141d3839907aa0c048b490672306180400c822505ca1bac3948797197e25341a48455039e411488681f1233145a656d8ae9233a2bba0f5cb09011e09f46f6804d18de242401786850d4645a41ce8d2103d61804856516999a241fc84085db08ea0e9c8b4919b222a2b948ce8aeaa2d337b42d9813d079242a6244807684fb31bc584808f121233441c1802f08ea1a1428b85ad0b6246d426086a10a9a050c09e827d073a0e9c15783c920fe1d343e88631039a37248545115a19e24a44768cd12336421c88d865aa15342a4440919d23652c26484808f005e45a40a191150d422eac58480190e1e0a0c11282f705c9445663791150d4546de38787cb2231419e5728aeb233a2b5a484cc6f011e00bc34290670bb637b47a1804d1232239c04988d912120d148db89130dda1dbc57a8cbea36f023c3019066a36b16b42d8850b027a01da8d7ca7b07c62a82490cd83197d0d16021804506920d441a2892098df46bc34d869d18dd46c63b38365197d46be047869b0a2e2eac02686850d3a3d0c30191b1091601d41068601235d46ce5728ad514ca293453d81fd013946c623a891911ce024c4678909119a18f40fe83650cb623c44978af50ec946be8568233003146b613e81eea357094c17251a98f6a176c65f511ba23629428d3c7cf0c5d469654f83e314f1468e40186b6a3430a241d250a994ee2a741f190a8a33f2a743698aa0a33b273457e8c42a3232bac5288ae1154a1bb48c8519b95ae292454e90752321466600c90ad1ace0b4c3a6519795ca2a8447c8a4ca32b21ac58e50799a8e41e45765193828617d42d750ada15a00628c8c36b197d41ce2f99072a31f1c04831518d846e0cfa890ca3b18f22952829d12120a6332404c80c6a3172b4c5258a9f126e298a8c4c9b50f0d461e4da878721da2a5452b8c6d1505339e10c8ce6a30b1e1c8768a8914ae33a4541515da1da457452b51838bde16b28c0cca714b145fe2ed8632a2fb2a141ee8a96a2f7056421a517992fa3dac1a25177951a022c53151758192010a701ce03152945ce54683dd153d45c61f18a829e3317d42d887e5031e1ca4395863484bf3c6412f84529e1713ac785516f9ffa07ba00ac043008a00528b6ca6b06c22a9a8b5c4eb0be216b28b4c5b10b66181c6645167830a04c28b2c05306fa09828b1c391071a0b1c13a5161826e01da836c76d20d9457e00b813b2283450403b515d87762a0a5b5cb6b12d5456e1188346a2b31f0476151578d92455c03b9141222d455e038813b01260a2a8aac44f08a60de46865153a04208028a8c30d14f92cf659e8764a29f1b1c16e86cca29b0d441b38a22a2972a2c24b8a76a29329dc53083510645451e10281eea28b046c08f837903a1450e13f81eea2831c6489fc27b0d9144f60a0809082cb059483d4fbf8116297a2a6c541199112f654183e314d9023e2b4854d011e12f423a86851f7e01342728bab220a1a6c89b913b8386340289bd0b51c5d3efe25e8fbf0e0a3fbc38190510032011c2bc4fbf8a9a023c25e84750d0a1b1c2728bab220a130434d8e2f1f7e42d684482e89c5f2a445458a3f1eea2a4c52b8a8d152a0d94717506d87620e427dfc7cf1a02344c85a40c5818a25a277dcffd0d9115362b4854c9c5f2cfc5ad4ba584fe1b322a6c4bd0a9a4414350807300ea142c28b85b313aa00747df454d811e12f4017868518de130434d854d0ade2854375908b0bb617d489d4a15809a139404b87e50b62067c2fa80cb226e41b23f2c137028244dc03b454d9a8e153437587051fde1c0c73e9051205a00645d28a19142a233c1a387e51bf515366a386c70d9213ac2728ffd0ade3bec1e680ef1c5e153404982d104f61d3403b87d1027616c4314817681df0d1c19f80ef008544ee6a382e915222a4c54a8d83136a32fa59fcb3f1b6544e62a68ec2a24316b489085b298df2eac63786a28a9b005c5d28fbd104a153446790ed101544de4cc8090a26b0f6453f4f7999b63de2890c19b018d12f689085ef097944760e58d00851f360c0b2c16521061d9488e91231252249c4768b7d139a0a3c3cb51298e16429617c909a9f8b3f145eaca9115ae2b945758a7d0da626f45ea89c09f8b36044e4d0830eca449449488ed139112f689085db011e059401784750d0a42247e284bd0d361a84668913520d644a4852513599a2176c8359137211244d41748a90a26b33448449091226944de30086050af226047b58e3512d144d60b283490eca249c5be8fab0f2d3f165d5848b00e63f147b891330d3a180402a8578a25324a449388ed16fa44a44e4879aa26742241749131952244be542912d8afe2a22892ca9307da29fa4e4d12507da))))) (q (q (q (ReplayFast.packedGroup 6 0x9a83eccbf1eb332e4335489f99a241f47ac832b21023344255858b0dda476c8c888ed1732200c8438f4916e2324c6218b4f0a020a840af8c0d113e229c1e7806300fa3b628c8c6ed2321476e3768a0713962924530836516b632fc4978927166e2df4628905b23b33c5c296818d008214928ebc7cf0abe17bc68990b90c5d377e37b8ddea0fb292c531907d15a547562af905ca32323dc4a58c5119721e5a7acd081210a24a44768f591496298c56990f383fa3d227acd085125e2cdc4948d8119a21bb465f85db098e292463c8a769393420466886850b163d648678929125e23b44018b371392285c5708ad915ce447c5528a5123222f845348c3f18a2446c1c183e5194a317c2968c890cb61b5442688b308b60b1426d8b4293931a14867892910c62e644768d8319a243cc56a8aa114ca29344e49087077607f42db847523a727d419450f38d0a4204867892f166e24a45cc91d30dda314465c8920898f200c5cc8c9321e62d3a08bcb870abe172c5fe8ffb0e66063c0b1802f039a131c08b8570a3a7298c54f8ad323a30eec62051cf951a1bb45475181a302295a8e6c905129d472e3e988baa393003c41651c78bde470a8e2c1690b69470e2ba8dc90aee2efc4d685ad0b6a173c7b851c194be0d4453a51bf94b60d4453851bd8bde46ee2e58feca3730ec4183838aa36b0d941b78a20a3631614510519b8b0a28928ccc585146d236e4598e228bd71f8c46d857f0bd5463e7f691838b0a28e28b4ccb9197d44de7fc9030a26b3fe42d986c3074544ce1e482ad855a0e72895c8030d69142e2858aeca2333f6c2d84b418c0e2d0288ac70d0e99444e208840f0031441624c8472a1e716dc26785aca1b705145998e951fb5004674a8010a1a72134644401180220e7a412c017104942ee02a8574a17317348795095a142420e3828f649e57006c7b58f2aa0f713ac38186c69dab0ffc76a507987821e1a838c6f91001419e557857f15914196400885505dd07ce0f9830904261ffa831c4e700353d666c190cf124e1f9c5be8f589fdb072c7fd4fc58db62c727acd0650f323eac7ac8f171416273c4c58c3315c13d6650789d3131e30cc5734e93a30631be5df857497ab0e9c1ce4b9195be31445724b3f8036050c2da492b95be293c56b892b14cd2c2638787ae942b2a8c1dd8a6693c3278470149d58c5a114a4e4cae914ca31b45504909a26a2a4a2b4cab10afe2b2a28bc6d3153914467fc82811a2a0824283c2ff1ff20ae2260cff9074100be2b4802e890f299c5758a910762419a237ce93127d11b6300860500350e661cc89c114c90e664e08def14990d161ce82d1089d0bce1748a92811f1e5c37684c0805f023c237802f0b5905961808373089900be0b282f3011e11bc00f802f0b6601344ea85070732058c84485171a8d05963018164851f444c5454165805e023c179846f039e16cc00f89d502c6013428385db08ea1a1424381650d361a84484828f20f5059623a802f011e0bcc237804d039e16cc00f850713aa058c243807108da008434281650d3a41e44e487d1068a026c38590bb0a2127262ed85f100361c2c71b8fc482cb176c23a86850d46242483d816506922bcc19f822b2191242654a8aef22d20eac55344878bb61a1428b84870d361a8489b4487890e1a7489945178f9e17c422982f90035121e34286a30602114c22687cf06920dcc89389c917a90bce047846f009a0bcc28b83998c0e17cc00d90fd217646da179c603011e11bc0e7804d0b660bcc1cc848714290e661cc8729027a11b4010802f073a242403a828d05b21a0a285ca7d07c62a8a241ca9d17ca29da1ccc13d09060e643428475074e1d04394802f0a16121c7fc450ba2d2419c84085db0fa2445428585f100362bd611582e4942b3fe484a490995ea01da241c7410e5200bc24186010036285413c91ab0571120e01086a30412120c4844af584f242e2484c60100ee006c13c90048a231d341698682868b006c18185aa85e7242434e808f08de16cc026813d005e0bcc300801b0e160d1403a851122320f521a2c909011e11bc02685b3027a1a7401782f30c02006c3858077055e434c3a642f38042082450a8af505e60d1415c4af595ea006a484c08f090a242257ac5ab054e0e72484c5ef011e11bc2d9804d039e42042ed8021005e11d434286a3224e24241d38fd920ce180400d90bb05ee1d343758e7d197e0d241308053090e0e9c23a8ff91b6a142a484c6a3027a00bc4848a15890e01da484c2fd0b56006c466c279073916ae29c85470e99142e8b4906721022bcc3b29083197e249c8d286ed16fa13065508be514f50d1613c82dd20e201da0e7c04d1e16453c00d408f868a073c047802f0982142c6d883c904fa351a285c02f011e073c1a284c1167e142c7fc8d470be643f2260cd1509822ccc48c891f0f6a09f448944c19a2a3fb47a1804d1232247c04987c115ea17cc48d4345811e073c1a284c1220a142c59f44c1868a00bc04781cf121216ac63786850d46130446645ab9dde16ac8d048cd88ea2cfc2858a150e022c2436488cd05020f2c03b4a15967e16ac1d28281050e1b1403b83cb02e2233450a90da868b24242ed81cf011e00bc3428d151722441403980750a163d0c026891911ce024c48f8095068a1d944938b7d231e418c81686eb1eb1) (q (ReplayFast.packedGroup 6 0x58c0b5816d0b6615c4361847517fe433c717892911da218c7ee918a8f27156c351889f0d0a00bc39687f114962b843b382e914c62a340fe83650eca24a44938b9910c62df43cd8e2d07ae2a7c3c983bb23a53b262c18a308fe3227c396855b0d461474342863b117e10943f887550ee61d9c4cb8a1714a229a488d836518be1d9449488ed10c636cc7f083250642140c0ad8eca8fe31a14351889f0a3a156c39688bf0fe20ba451f8ff91c5a25343f3908507fa3f8a716c79b07ae38b26e8c583143d1fc634286a3113e14742ad872d117e0ba43f88765210a0d948da89219e0a295a3f8c2e90a3a22fc21284ab125e249c3f48b7d23da1e6c1eb8dd11c5a3dd452b82f306ca24bc59b91f90c7647bc49488ed16e21fa45cc91f119f624846a181030ffa1fc43fc4e2d8a3a28626e8ca8914333fe47f14921a41e487245fca19117e259c4d589e714a2291c52090cf1b06248451d89290fce1bdc37c8c33173247c41f3920117ab350c58e48bf943218ec25582e9219e360c4908929125e249c49889330dee1be44768b990fd22cdc5be88e30fd62dc48f691ef117e2a6c52c8aa503fa350c7718e87210d1fc642e87f1004e374245fc79b07ae218c476863b0d4a0f9c57f8801102222f445f8bd5159e2a4c534911b18be36cc909850306163f8c37183a700ba0bac796836901a92f564318b9911da47c467d8b1b23ca0efc52f878703fa2d860ae832894331a943aa8767132e285c5288aa514d2446c90947938b6e3f6c3c3828117a91cb635185ef008d156e351889f0a3a176c2ad86e71fb6446471c908b0ae1156e34286a3113e14743968a4b23c6249c5be85db008e2b842ad8793216a2a323c9c5db0a3a045c37587030e0a2d4450c83d71d91156e351889f0a3a1cb457087670bb6011c5648a4b153e0dac2ad8a8d22e60eac5b6455b8d46227c28e872d15c21a1452591e312522e6454f920106d6249c5be88ed0fce1d9c2ed80471592262c4e78a0b24220f948fe8ee314c5147637284e50ab612242e8851c8e5b1a8c44f85db008e1a1439686d10dce1ccc39b89491fb644640b18db102ce1e4c478892f0eca0d2422b90ce8f271a145ac82e91ee91cb644f85db0d0a1cb485187670f2629445b08aa5022e1c0c3828ec30802050c288911896c318ec47c892f1a222cdc5b0472d8d46227c2ed80470d0a1cb45238e2d0b06287c6e490849c5b29445238e2d0bca178c4f389ab125e249c59b8b7d10d60224402888b11563d6485a8a3e9eb32df4212863b09560e0c08b86eb198a1e6433583f723be0cbc44d4e2d93ce26ac4b38a41219e377e494892f124e2e648f88b3716fa480443591fc8e5b176c342872d129a1f9c3b290851b9246d2396c6a3113e176c02386851bbe23e43b2834906b20d941b78e2d1f2a3fe408b86eb0e521cb43cc83d7089d377e31d86a3113e176c0238685125e2cdc83e921b1eb218ec4978b3723de24a44768b710fd22e643cc82e905e647b452b8a8919f6350c2f28ddea43f160c4f1521d8b06289290dcff9022e1bac90b8798822f3fe42ed81171b620bfc1408999216d045e7fc8116a0fb1a144978b3723f218ec8f7892911da2dc45cc86a3113e176c023907d154a2a6c4fb8cfb23e2178c2f28aff1636350c52c52158b06289a83ec92f166e18ec351889f0bb6011c342836b242a41f41b5863b125e2cdc8f7892911da2dc449987eb0fce486417482f31866295a90cc0a3014a10ca6f9cdf3159d485649787e90d0a47b490a521787ae3f8a90ac36b0d0a24bc59b863b23de24a44768b710fce48447acc7951eb1484644f85db0f321bac9088f53166636c44cc88e71866247a908d2071fb5045e7ed828124221b2a023c5cb170e2ff47fd916b1ea61ccc39487cf02c6063c0178117039a3bec2b880db008d484e31d8c5f06d623e449488ed10c60c840368db30772140c6ee52118b520e8a907c7671252249c4768b9923e22df467d8c1117b6366c3cd520d9822366a905cff91a4943464a490d0a4131c1417c83ff1f1e114a903c2810d9148166fc8b5105820b2c1244ee99dd218d2901c6e5005e47d2900c6df077a34ba716c5db1c5947fe2ba8577093a126407e8efb21c547f63b385e30bca2bfc58d91fb8b8a0efc3c351f9842e1be466251f78a0a195a8fac6e509ca47ce2e6851c984f24cc3f5892917320efc6138786a3e32e6447686dd1fba140464551ef807e00f433751ed93d60d9472451eb89ca14727aac2eb1ea947a63ca83e5031a19ac2968e08a3cf1a1423a8c7b005d479658d80a70b8a06cc30f507d8f2a41f28f1c5db0eca0d641b78a791b9228c26d5c5291db1325e3b787971296200c5cc894d11de325c7a489cd18862d3c28082a102be149c6d58ed8a3c324a4497892711da2e6459b8b7d1e9227346498c4318a221ac78b82a10a02057c74151df8a5a47762328494971f072c5c751d9877210c28c8c18f02c607324e4c2c50d7d227e34290811392109444f89db142e2b8456c8ae714a22f8453483650eca32fc5bc892f124e085c10c8b3716fa4764628489f939210948408cd10d461a1444f8ad515ba29948c88a4ca3b7229c23e51d78b962ff28c8c1fd06ca2d6c4978b370fd200d44948b9918be1b7436f86d1131e283c21284ab20fa1bac8eb8acb1a86421e3fe87f910ba1fc4177824f0b06) (ReplayFast.packedGroup 6 0xecc6974255924e2df44978b3712522e643428a0f13a6263c56e8a8f14ca47c4435825512522e6463e85b7060e0ec48f8898f13a6283c43d88630d0a18442638b97161a1cfc5508e2902a60d241b3838d14660f5c75240e1924e2df44978b3712522e642ed858b04be283c4e9898f15ba47c443580e11fb644642d6813d00ee14245328e8704aa131e4c789d3141e24a45cc85db0c222e5c8d38aa081c324a4070825f973223b42ed86d3098e33cc37686f31416273c7d38aae81c30a444938b7d125e2cdc4948b99141e274c4c78add14ca47c443580e104ab09542f185e517a90386532898f13a6283c17e80710522176c2c586110b962e5c5998aa107921f3c46c80e10ae109565648acb1306280c8f04117812a13c201bc5db008e00dc85182550da21cdc39086e71292045c56c8a8b1fb644642d68f53024a04dc09d84eb0d86233c00c81eb14c20f5c86a411784aa252437387350e661b4401b85db008e1a843428fdb223216b47a98167026e04ec0b184eb0d8618d47178929125e249c4768b99166e2df408b8ae1123e3b0c5ac82251645045e85186851a5e1e0c08b808b21da0c7c12f41179512295c2f185e50b863a1c08b425584aa00bc2ed8f9d9fb644642d684e51c7215c27cace870fe936c683d80190e0a3bea12ac0370bb6011c3508255155a38b48654255806e176c02386a11c5a09548784c7389da11cc630896c84ab176c01b80471f2a16c412a81411b6109562d88f5305fa01c403a814718e61f940cc818f040a09fc4738729079a115412a81ee9f2b176c01b8e2d0522428c02386a10d0a16dc7178929125e249c5cc8b3716fa462464586dd1e32178c2f2811718fa0ed453189eb12d626bc8ca411792e6045a78cca8918fa297a08bca57136e27cc08b8a8c9c5f1d948e191bf0afe4702716c07100ea172c5c38f531e32051c6d8cfef227e3572639c09111d3051c2d848e7840a09fc15c48d986f2072c22b48c389da24d2446ca8d108e2a7a2adca85108e2a5a01bc5db006e15463738792806f176c02386a1006e2ab4865879300ea1fc42e58f19166645ac2a888ce8a0f1394777417389ca05cc03b4037808e1a8401b90670bb61e4c1408075111a08144cc91470a0e156a446c5db0f260bf414080750fe222340a290db1e9616d41e482b309d61f442b0874d205e3fbc44f841101b608f48b2488d923615fc47441179a86465201bc5db0fe21a142c586110b962e1c8b58b331b62050c148855111b200dc44688e71186247c08b802306c232cc5cb41178b9645ac2a8809311ce0bf4140802f022e1a143e783c90a0e096c22b844f03960f5c1fe914d0eca249c5be9102972f1d9c31d8b4506c232ac36e8765161a24bc6138b3723d124ae1eb83a4913f436c7ce80168fe313b483d9095167d156e375820f044e2bcc5bc4551a12a006208bc55d23e9011e08b8ad70d0a162c575855b022e1fc45488aeb0aa21b4435186e71292011c1748a911f022a8c85c910c808f2a442ed804721691fc608b8aeb15ae1a142c5855b022e2bac2a886d1149e2b5c56f86e712921b947ed8a670fe22c1c44f8aa2918305fc30f436991820da22a8c11715ae1a142c58aeb0aa2156e2ad88bf95be2b9437687671426264c64b879718e62e4244fcafd1689156e56b8aeb0bb61a1456f8ae50dda131c2ba88f7091a2e422a8c11715d61d9c0178a4f15ae1a8c53381fd0aa2156c44f8a91216a0ec418385cb117e15c44a680cd10ca0c9a44fc55b0d46045c5278ad714ce07f42a8851d15d61d9c56f863b1426264c25586851c5e3fe45668e2d129a252c4778b99125633ec6a18ee300c6229c23e845f113a0c147f183fd14f9156e3518117149e2b5c53381fd0aa22bac5518a151c422e5c44f855b152135466a890db1eb21c0c38288250023050c0084f5992ea40f448c4d518822103c41284eb0e0643ec365455b9aa21814300855a9c5f172c023916b0bea156e84a88248aa314745338aeb005e293c2ed804705d22a442a88d5114fa0d347178ff90c2a34542ad4e2f94ce285444f4d518aee03fc82891fe8ab7156c48c8bff828a436c5d183a50c0a0a1c00b48bf8f3622fc0208a90917f157c9018ff9242e1e6a44fcaa31426275c4c98a7d0a1621a44328c328e5b3dc42bb461587fe100441245518e06155424e8d508a231044207882486d32bfc05381ad0c3d05ae77781451231045e3518685113e14740b58a49022e1b44373894915b23f6c3b38a6106ca1d944948b99160a022c54e87f11515045e0b58a4915a6272c503889f0d4a1a8c3428ad90e5a1d9c5638a6105d20d9454587651252249c4998b9910c62df43f58d43022e32fc7168bdb0f361be454e83e715fe2c141dd8c6d102222f42e186e103f20bac036832906d2154208bc68502d6292453083650eca249c5be889f0e5a0ba45458ad90d4614742ed8615022e1bac5a883d70a221e4e7ed8db08c2b1a140b58a4914c20d943b289330fd6249c5be892917321f9c44f872d05d22a2c5638ad90ece272c5038987153a48445828c6d07ca18542e1895d23f9156e276910482d71a8c44f851d0d0a156c3c986d10dce1ccc39a89491fb605ac17488bf14962b845318a8d06ca02ac3f88a9e917f1a8c1748fdb0da21a1431d8bff0fe222fa5ffca5718be28fa3f8c13d226905ae36886390392))) (q (ReplayFast.packedGroup 6 0x1bb48e783ed0ad228cc7308a7a890f0564646425f92f627ec55886ed0f2e325c85e416b827600dc02386a1119e433446790670d0a420446790f10b1605ac4a688ef18e21f9c5b88bd50ad215fc3768c511406325a0b5c7970dda15a209dc13b02d62a4446d8acd0d0a011c3508ab3006e2bac3b38adf15ae18ec3588a1313ae264c352858b090e25344a588ef173221ec12f8c49076630443fe87e110a6299c4118307211e46e444e80c10262159c041800d04e9121e35087670f3612dc4de83d715462e4453e425f91da2e64624825e82d71a1409d8adf15ae18ec243894d18e223bc8f3891b02d62ffc48c8721164505ae023813b15d61d9c243894b17321a1456f8ad70c76253463888ef23ce246c0b586150e061c1441281a112391856023813b15d61d9c243894b17321a1456f8ad70c76253463888ef23ce246c0b588db0d422acc5cb8919028a2ccc7708f4317463b3c27285610c2a0bdc55189a114ce1b445a2416b8b6e3f6c3c386e705fa0e9c0b5448782762bac3b38037008e1a843cb879b0dd60f5c59181451d2a3f6c2438f4309ca239a591c9751eb22464373894909da3f6c74b413b808e1a8409d846d955a233c865413b808e1a84342858b027611b4591894d129623bc63887e7173215fc467912f135a2b3c564898314060ecc8f8863b23ce38bc78c8a5f0c0a16dc586808b0ae2052c36880db18e636c44b44b23983a11b485180370f360f5c09d80470d4215fc89789ad096e26f454d8a7506f22c8a60ec46d214600dc09d80470b961a842c291c70bde338c7f689c488db04ec02386a10d0a236c236894d0fce1d942bf89ad0692297c1b0835115363c0c53a446d91b604ec23690ee8e43468439081431b612e5e1448b5512f21b2427580710da21e4c5ac860503e227e4856491b89da31cc09e85d30b6511b646d813b006e1d9c3cb879b0dd60f5c4ba857f17fe246c27686cf126a0a1c236879291b7011c35088cf8b9617bc7494487805e2eac74b8948827700dc02386a10d0a2ad409d8a8514b6233c243894d12961f9c5cc87651c5e022c4d68361237e181436880f7152e36c461490c8890f296c5428767155e27ec4df897b0d4a2f6c3cd89bd090e0f5c8be8a711c5e0dcc4d686010c0a45e41159044919f1a843b38aaf0c76172c46d894d11de1f9c8f385ef119d236e3508a850f2e1e6c4de86eb07ae45f446d8a708277011c3508ab50ece2abc01b868514b604ec5558bd51252249c5cc91f116fa3a1c6a18b9697ab296c3b289ad06920d848df80f717962a5a5cbc97b13f61fd455a8767137e2f6c3cb879b0df20f5c40083f507ce29c454b8b9186e62c8e6da89ac82771a84557863b0d0a04ec5c887651252249c4768b7d23ce2c8a5c8ca5b06c246fc54b83fd14312c8e2e58ab50ece1e5c3cd86eb07ae239e2b88fe312ca3fe47af48db86e60c04350813b0f9e115422781c90386072c03b90d100a60acc2ab8261045625f2243c307076224a44938b9910c621ec8f88b7d18fa0ecc3cd8e231b3621340ae8153064e0a160fb916284bf0ecc906413b8aba480a01bc0470d421a142c5803713ae284c56f8ad715662bac31d876702762b9436986ed14ce097c5488487011611ec23b893f128224e4638890516fa2e4435a87990a5a236c26d425f8ece2b942f58adf0dda18ec5598a1313ae264c1c1825f11ee252c5c88c3f0f3214b4165818d0112200442982848bd7329457e8e86850b1b4c1628b4b0d6e0f0c48187f511de312209dc03715d61d9c2ed804714ce239c54883070bd63f6c88c8f530b5a049427284eb00ee04dc09d882512321c1417b828503d636c41eb86d1209517ae5488a6715be011c35085db05221b9c7168acd0bd6184c49c8879159a0ec43b38ab30b02078c1f68c1d23721bac1c745eb8bc6299c54883070ece284c4eb89930bb643dc2db85c30b6248342f58125213a252a473ca6715d6284c4eb89930bb61a143c986e705fa35443f8816b07922a8c2858af11866375484948b38b861b746454737998a0b2c3cc45eb8ece178c2f28c11241a1fd4838879882d70a047a588e7123103860b585b4806f176c02386a10d0a162c01b80e1140e272c5698aad15aa17ac3b2857f0b0a2b1c4598a2e8bd724bc4938b3716fa30fc6288f17059614b40c685ea81c300dc8408cd10bb6011c350823f0d0a162c07089db142e2b845738ab517c21cdc3b2857f0b0a2b3c51b88b38b963fb46e48af28e6f24a4497892711da200c59b8b7d187e314478b82cb0a5a3224247818d100a2134459883f186e077c10f83ed058a1b5c14a865881c300dc84080470d42038439b8fdb0bb61cd239bccd10bb6011c03a90df0d0a1d942ed86a10e6e233c2e58e2e919f1a142b88e2f0b623fec71981c1018d1cde14885db0d421a141c184c704be23dc4a58737192624fc4a088ef120a27344678aaf14c615fc2c28361159228c48dd8a9e919f1b4c3768c3f18a23c5c43586b7095a0b144fd90d28e6f176c2db873598de16b2263cab114ca15a42c283610b9628cc7f68aa081c3420466880e084ab29941d88a8e81c324a447691e717321a84342858b01c209543699177125223b43698cf31732310c4938b7d10061bb48f08f170d6e0e144f9425592522e643428a0f13a6263c56e8a8f14ca0ecc12a83011542377c5cb43b38dbe) (q (ReplayFast.packedGroup 6 0x180c01b802315ae2b941048acd154600dc38080231522343c1eb873f94ce22444368e41060e28d46e4857714fa038c62242098e661c045488aeb15460eac3b68b9910c621ec42385b7039e239c30487a519a636c41048a4f079b24dc53342098e7e1ccc01791eb079a0822473c5b1024a247c85f47778eee239a011c0370046345e3e58c2c99cf0d9449e4023806e008c6164c8588263c1a616c6031859008e01b86030045156e36b892c804700dc394855b00462c8468785770fb310547918f6a80471cd439480370f92156c0118fdb0b6e00dc5908d0f20220f5c20a8f2b0a3e0a443428af30eca24a4493893311da2e6458887eb0fb232146498769153a2b1c6748a60990b29fc534830519091f666688ad515ba2b9c5328a0f13a6263c5508acb156229ec81c8c49132a08743ec4c57a22e006c62b48af915e35122adc55b192f325c01b4ce388321eaa64bd0e90c063dbc2bb4c738e1e106c7614c2d9e0e22be87f860319c1156e01b86030ab522365248a9d19ce29da2adc0370f92008c4468929173221ec2ad90990b6204944578aa5152629a419d891f87ae3c1a457c5b1024a3c1c1eb8e5b211e2a2c54791d11505156e4318b99213216dc6768ad9154a2a4c5348acf126e2944350857f0ab5223634290cf0d4238ba3bdc1c90c691d061bc84548b4b10544ba8092871343b47794023806e1c0464b8023123e00da011c0370e02232401b8603004508260498d6b0e82354413d91aa8047338c39f802f006e1c040118f53161616c48f58d4880471a146718209006e1f24717892f166e24a44318b990d4608fc1e6802f0e02162c2db85d31fb60a444cc85a50ef622345708ad9154a2a4c5348acf0c760ea41b08307185e31cc0f88023200a02c41358f0702f224cc3f58927162224a443d83d7083610bc218838914fe349c0d988ae911b1a1401b87c919c608242db8e2f12522e642ad857f1e311dee7178929173241ec00b801b004516967ed85b70d0a338c10480370f9238bc4948863079a35440f8827d08322bcc2d28aa5152630b453445a5973223b444690eb230a2d643b6877b14ae02745364209806e338c1e6802f0e021a8468b86070c1236c410485a5039e44e428e80931aa235ae03b80dd0ae1354613d90049a2f147467180370e02345c7a98b0b0b6235263f28db122ad345e01b8f071fb600dc67183cd0d421c044cc8209200a09ec2db8685219e24a45cc8397004641ec670801699c700dc3018701240e1e4a0e7c4ed039d247e3e587011191008e011891e992f1ccc464c6030f51008e46488470045156e2ad8ab4991303c40214c5398a63c5a60ecd6b14bd2ffe52b836714492f7e16c81ed04792f563b98d8e972f31c461f42af85660abc1304b91926a1e4a463cb990f0a0c5c4634b819d922b2248ec92304c1246e1a88c3883df0a240f74507a2aa0e7a01bc03715da141c3508ab7123a4422467c0b901a9141e01b8507119e2a542f790b4919f1a8c01b8a530a0e2b6c571863b15da1a14467891d211229ac835836518be14743b286d11ff224bc0178b37123618043028b80923b17bc28348cf806e294c5778adb15c618ec5768aa71a8e2e44853836b127e24a4476886323ce29ac1dd81fd06420ca43aa80cd0aa33b746104507806e2bb42a88ad117aa00dc2a885070c2b42d454a4551806e154457687cf0b96475c8c78ab68a0f185401b855115b62b8c31d891d0a0e41fc35088cf224d141e5998b971ea63fe448986e50a0d247601b855115b62b8c31d8aed0b963f6c568891d20fe2f563508dbe923b0f2437382810fe224741d14ba595da19362c28ab68aa300dc56d8ae3172224fc2a8864d0799227e1078b788c9b2bbc6a383a718862ba457687930dce0acc15787f114d645b43268aed1a8e1a143b2892910c62bbc6218ae90f261b9c3f880750b6e172c3c387d10eaa2cf419080cd03fa294c350891d0b6a13ac2b0874d0dd61c145bc902d113e083c8d68090923b16a40a28ba5122519365998913123a36c22a8cb91127e224c43e803715de351c5538adb15da266c50d86850aa22f544da8a9507563d5c62186d113b21b7436f85b1024a2f7c5688c110fea1fe458d884b1026215c535916d10160c1c59e8c950c9a458a5efc02f1c5a3e725eac037172224fc2a88aef1a8e2a9c5cb906913b22c145354b9796663d4c48982891a2a0e8c0cc813d129236c22a8caef1a8e2a9c2db8b97108e154454a4b919a8e00dc576868517212e5e5778d4715da1a1483489d90f0624fc5c8c7e722da1d922a8c5510fe22e446d88b81122613ac5ef4b918286446414083a2970336c48168913050e3d2a5b8c2d10e992c8e32d8b8110d126860d08dfc92330b6c1cf48e7860e226a46dcb490d691aae1e48ff92172352201bc037211217bc35548bf85f21c147c746ab806e185684487b323ae233a263cb4911d511b600d86aa84bf3fe41ff845282d71dbc68b401586e6332c4c0801482770ea41b0842e808f196c28186e2806f1a142c580370276011c56b88bf15d5011e02386a108da011c350816b119e43c20b5c0470d4200dc09d816b04be2abc56e8a8d0da63e0454f857f0b0a2b248de8a3084bf162c34280470d4200dc09d908104be05ac2c28615129a23bc63887e70eca131c4e68721895a3142263c5690bde131a30ac7970f36) (ReplayFast.packedGroup 6 0x245c37e471b8f0e1e0c61090851a5511b6343868d15590e5e06186030e690ae66698209a2b211b2103c2fd04d20ad43a540e18832415a061c0c3178a0824301904f01c21c4415c85d31292428467082068573082482783970e2216b42d882b909ca06643998b91040d038638886031ef6038459082068187180c3838d0f0e36025c62e869d01851c6e8a487072296174446487cb22ae180c04d84a70e3640ac08b51579a1e27e43018683094a455689c8576a29745243838d0f0c0616b42d88bab0332247a8a4c7070c063dec5908f7d040d451e56c8a6918be29420a0c1411eed1ae63a986b898bb026462e42b98b5a43548a3425185f6113412882b8a28f16c40cc8b46818702640cc841b1eee16d40108471018541de4318b9919da41dc56c4fbf9f7e2a228a2cae515ae1b4c575513f95b234ac8a44a438d261a545214a239446289289ccd5109e23ddc0398f709e0f08b433e4c5d8f6206647bb85b508e219e238dc71b1e0d045e7b9906318ba045a89ac4190f611fce1dd90a680df0eec037830506961fca893cbab0d9d44361998bb5207144268c58a8ca20b1c5474451039d6a33f2880d0d508e219fa87fc7150d9d3dee20a8f7aa1f7025c14650ef98360062313c62704bd32763b38c9d0f2d43b655283e314fd43ae2a185470cf10a3614683a49abf0b5c169867a96670a0437386c88e5305143948b32993701cc6af4c5d8a8214f462e47298e52326a5a3c67f13f22d1c33d50e98ede1ad48e68cc6a1bf006c00c90e2a1b729841828a768cff19fc73e8678a1ab150429e8678a1a714f426250d18aae18da866c6430d6d432e2ab85f10e9e0bfc21e90b90c6943263b3879b17d634ba28bcd71235e0f8c28b47ed8ece1fb285ec2b504150bc6178825ea15b060421850a7860a0d2c7a150a388061eb284ec98f13a6283c58e5093930e272c5038b1ca11f0ffc841508b85ee08ac133491992320e8a843c40f210542163698a64a0fb03fc7b54b6f87c60c141a58b6e811f023c8d2879aa0db15d42bb906d093a41f283fc333195245c283eca1d1eef16d47bb85b0a0f7180430291009ecf103c7b3507186960d4c51d4c39869630e2836c5750aee11c450e85b4a0d70adc1ea4c7798ee1e627a1c7f30f0d37ee27585b286230c443ed49139e86244a656c97d1ed632b46fd428d9d2a0a32333c3050696199c77c4719882e1eb22d2c5a5028a2cc22d2c719050e169427686cea0cb105438c8f64a0b71e6c3cb83d70dd625d277cc767060a0f8c1a58ef889731db425c50518f96416c5a08cd3104a414282dc7cb0f5a2d04412505786ee4102333c6671d6d414e5478f3d1f792f763a78bdd0e913cf62058f3ca0a31c3c3d5504b869621a419181f71b31354e2af8d52918f00ac4634c958f8a32523fbc6f50fed412602791448d670e0c35940ab86ba02aa823c7b523e1359620c8d64a0171844805503d8f7248025e2c71111923ccc5e287a90c1a081c16d86cf2142143c4fc8fb90d053dfe3b88f7e9ac71efc8fe4c9586be32523fbc7b70fed199e01e86668d671f1435940ab8d2a02aa5b6c7c116d933fe0528d6299e333cc67f4ced99e233b2020c78d00811aae3e786aaa06f02948325005894a15d21a2c3ff0689359638e8d6496571b0c5954e4d8c1639327e7c2191f9d21ae343886a917f18a445f45eb8ed217aa104c60704113fbe34591f89fdb15ac8294fe38c86416a5a5c76916952e4e3b88b929f9b40dc08e4fcb88263f2a04fc307013d169638c85a4988b17fc62241f38c8e07ca7dbc30720d90e5e1cb8f529f4f1db48474f9d86e6415a7c7c5f9208d261611b898493c30e0c4f048af8f9622ba6d5c4f91b553e2e04d8fb69db313e476c4f818f1a428a032c2b700c93a3e1bc8e8e9ebf028c05284349eb30f9437c879c9e9702d48b145618ea2355c2b04f1986461ddc4304c7598ea32a2783cccf0f61288e51383d914453b3e3878fbc9a2f117c76748e9802e006c7b98d1700e614344744ef9913a30ca428c85118653bce1a58e049dc31a2c7a44ecf83ee4722761c2df0479025604880950126315a74bd14b15b538be71785769d2724fc6974e5b8f723e2a717c575177e3542716cfab14d5388e83a8ada9bfb1f1c54f4ddf94fe1f0453a4dd595261f045444d8f95921f045704c9780461ecc64b4d6b869a299a6a8c5ad1f9a16d2412c40b081a20926a4c30d0eda0eac7ab83d92091349e4278e629a2f15042784ccf81323be2642c50123ed31ce530863b14c531163e68e4e985b032466785b50a1a16c25c8cefb22be024a1e8cc730f590aae47282ab07a12cbe0c9819d024124ee2728b2e923f031c2b848e78eda4352457c70f08161eba3f8c45508a20bfc1e9473f831e058c88b47298a1a16d201bc76d2371008e01b8603006e345c01b8f07006e008c616420989d61ca48e28b0a81c313ac5c840238e6600dc0118209082a105c41283d7190a2bac56b80e115ca1da428f8a7d15be1a147918ab30e6a16dc649893f128a23bc432886f0fd6273423b8a67060a2a8c53e8a131326299c50a8af1127626542188323016605f459340e189d61fc40704209806e345c1044729929241ea104c03704121f244574209806e30b401b87291a1e08240118aeb15ae2a4455183ab18862e6456680370f4a0f5c551873f1521082601b8c2d006e)))) (q (q (ReplayFast.packedGroup 6 0xc0473f437b86f20dea4abc1c51a7d247e24f84cb0a762f02474c22d05ea099a464c3670616033c192482b91da3d240fb8ca5173218f46498c43190a0c5c1e188bb0fb31fe46e58b0c8e8314ec2a386368e7f03c481d8682802f15dc07a80168e5b21bc6194729950e022c52e471b9522027c533417f87ae072c3a0417d82fe05f419946099db2181e13986bc86ab0d5451a46038dce255c3a445f38262458a0a6c17b029a20aa2d4c6d90db61fe22d2c4130f5915b65f683308ad7351417187a88ad306fc3a045498e1e338a28ec4031741130e1148bf4802f005c86f441f826207641c8441d83da08e21e9c21904990dee73f8e8f03d208f2147c28f14ed0ae634390dc84132a2453a83d91535051e1a490411b05045e22784551ff20adc0b683d281f711b455780c98d262b4a061c3a91015025634f8f068127030c04985f30f92475a049c0950e02024c3d980c9022e1ea2064c09501261ecc79e90fc812703247ed80950e02174c4a489991186180c0498091812203ec2bb4093812a030c0118603012603243808fdb0ba625240a389991186005c87141478aaa13ac2b440c9812a2c2c04986030e021e4c6ae8f5300324382049c0c3012a147404985d3028d024e04a85a5012e180c2d881251ea61c0489a80c300460ae4457809b1ef2082423a837b15e615d4687857709760f5c16f82d504ba038c064874b01261b448b788c903e210744738a6d15160ccc5f48fdc883b2b645498aa514fe18ec34383a916450dee30185b1024a02547a98701226a22bc2d280970136030c28e8a6715222bac5518a7d07b2239c3688b908573025c04d8b47209d082604a85a5012e180c48f85b0828f25248a041418e760b4436441178c12181c15c40958c0602543d990fd022e17442e9871b115e050438688e8828b2b1c3e08ad88283025476690fc822f025487e87b3022e0504457872d0f51050604a90fd0c0e182482881410e1e08220a0c6090c0e43f43d990510f56102c1044117812a1c6c04a90fd0f66181c304905119be0822080cfeb0ec9025630180c3004604042448095115e1f2c08b81410b5a16d42e98fdb05fe301c88b841f0f5905063e5854d19921554603874705fe1ba208bc7cb21450256061810109121214301841d1fda045c383854d0e1e1c342d685b51aa21cfc2db85d3222e41dc0a0841f012a048c1bd8227068d048e027811a822f107406181010912180c0a285d3022e0dec89a87b1083e15b208bc101028a174c2db841d1fda030c24484850c06008c3d8841f03a2051c20c812318ae12fc261804f0a9241dc2d48fdf022e0cf44fe4147999e44e40a3441d8202180c20e854d0e1e1c342da87290286437a20ec0c30202180c80881450ba615ac7b98b7701861f6468741458c06030c08085ad1e463322080c6030202051420e87cb1d9a1c3439685d30ba223a67278c568e5b1c342d88d05033223a20a0c14118ad107620e872d0ba2174c0a281010c060dec62e87b10e1a39d462b4c5d828a1cb420e837b0ba2174c08086030186106c2b6cf2318ad0dee301837a883b180c6e480c30e5a17442e985b7028a04043018023083a1c1c386907718ae132402784cd0e5e1eb47b781930ada046a20ec0c30e5a16dc0a281010c06008c20e8c5d20ee132468781991a3e16d220ec41d0f611cb60a286030b621cb4616ce330ae11cb62b880df0e59051630180c3004605147bb8143082e3dcc2da87ad1a3e1cbc26241458e52051461685b49eef180c06181011e46437a7b9c4170f6130b62aa90d28203180c061809b012e1c3c45791570ba6456489a8101003e30b47bb80c716ef051c1bdd06d0185051e0e8837a8203030c011870f22ae025c30191591ee6174c0a38d1f0cf244d42db88af20ee13240808b76a0ef41dc88c51598e1e105468751578c061c3c04b85b10f62105448f5119a28a44628a5c22d2293013c13240238d36008a88cca6715222b5c5518adf1b8a293a853c41922b541de7f590cf20ee24a2839c377009e422a1bdd04906f60472833d0db227d418e4f58e4913cd2bd617b8af4911b22345454e5193f22d1c7288682a0572b646d98a50a003458488c4fa395b22f3c570437d86fa098a795caf115e6299a717c419208535268a68fa31441347e29e84711eed1aee1bc8d1e8d731ae435d4b57981a2d5c76c4d178692360c6c0840b06811f96573863d15b10e5e49b8a4e81870e5c30180c31c5d1e4e7a985ad0b62139409b89490fc90e5e1cb86030e022ccc3c94cad8da21b2a5a0d1670721232654f8ae1151a352453c45698d960a9c3a543978186180c1cb87b311921eb41718b410ad243f25a0c5cb0e692c268008a9e8e371ecc85190fc872f2c2430183970b962e1c3e4871b0aae1ea4387873f0c652c263018397170e050c2e585ad0f921c6c2ae855709e2418c20a8b088e37172c8394397872e414430180c31c5e0e5c0618adf15ca2acc301858b0e3616dc7ed8cad15ae45143448a7d15462bac3b48adf0c86275c4c98a67142a32ac49f8af111de219418290a706423a7c4e680b91a2d1c6e0618734872f180c0618397115e1f2c3d685699682103479543978c06030c71783971fb616dc30180c3195a43c457985690e3624fc3f3876508da419a38dc76919261c6c54e4cad88260cac8088e950e1e1c340a18cac99a7) (q (ReplayFast.packedGroup 6 0x46140e690d0a30b05bc868518392b646128bcc775158545de2ef816aa2e308a45b24ff789ae3fda804c19f201137661098dd8a2cf026404b871ea2cb2a641ee8a868197032c4b44e119c222982860c40d08a503e654a830714d5010e07c80429b570fb4860488d9ef221944469108916b14a41398853116a02242f48daaa2bf072c3e78456a027146c15a89490dd13e062fc88ae9e0715248af49b185f2102c22a40f381e6291c4d887c114a126c60798a3b06ce287c6c18d81069226c451f82e916c710246da49b194760d9c50f8d831b020d247814761949a1b4c52440f394760d9c6c18d8106921d843e78a1f039641545b180190aae03cc2db8a3b14a226c422883d708120ff45298a3f1f0231f449c8b7d0f36176c82e49b194a2287c0e5905516c600642ab80f30b6e0e9c03289b107ae102421b8a53213633be37587ec96c733bc50f40f3839641545b1801901e6072c6809012a0ab0be482a515f980a31148af516182520e328afc5fd0031336679f8f4119b200628adc3030e9545663868018a2af17f42ff8018a293150c0cf8018a20708bc34e9102a07f0ddc81f514190aa3232382c7030e0a00627dacfb50099064e0c98191068d44663eb84791635445e350837c99eb1c143818cf50031356e3898d5a8a1f1b24367850f09dd43ae3d487ab19be437e0d08018a1ab0dcc5e54961881e25827ffc417082a006264cc7b70bbe326206ec0dd12d13a867fc839e9cb324a449789271732411c59b8b7d0f0a1e1c43586df1ffd370e14483a29a9f16ec72c8d1c8ef71f3c3bd4b7b9f721b2a4f0c6451b852626206840b00311e4e24d8715890a1312119c01904663ff438a82e48e8b17ec750473d894a1ce62ba85f70af235742ba467fa1d619fa145c50f1f720a2a360cadb158e177c55d462b8e261c5400c462988020062284c69d16f50a2e3608678808b011437f8ad115da15fc31541bd8dfe1b943a585090d8d011634e86ff008a0a2c0de86e50aba1d2a0decaed222e011414590e115021f3c5538aef0d3a1bfc65b86290da21b9c56d81bd21be24fc3f390dd0d2618ae7078ab6837b1a7471e828b196e08a431489490e721bfc33c901f037a08a439e4137826e16ca314c6ff0e9618ac312855700321e4c4f0428b8e8a1cec145862905ee1a7437f86c721aa353c00c428b8dfe1a7433d82fd0dfe0a2c03b82f704521b1c286873d931218c2145c2fd0d3a1bfc039873d05161b1a39ec2f70d3a438a022c69d008a0bdc39e90e397ee006239ec6ff0d3a1cf433d50df8b6e42e47e187829a131b942ae87468e7b011417b82fd0d3a08a437f873d0d8e1d1c284828a8e7b252439e81bd131218da022c69d0dfe445c57687490a2a1d3c2ab8cb70032011437386ff0d9e0a2e8718c7e808b1a7437f874f0aae1d2436889490abe2b6c65b8019156e1b9c28a90e115021b0c145867b037a1a4c5778229180644640228135154e43744948b991f9203748c981771f863422145c6ff0d3a1d2436189490e9e155c368855f15b62bbc65b8019037a2adc34986e70a2a4384540802122320a2c553813521ba0d5c494892711da2e6458890df041e450432b8475094a11ca8a0c7530eb21e1419883a71d31445e37f869d222e19ea89cc92304c9446604b90f50515445e6a390890dfe393c55b8aed0f66445c37f869d1e6a2524032830103921d3c2ab822d0032393c55b9119173e460a88cc1a10c65445e18088d9230543d67fc840108a5438e7da8fb8a1c308bc86fc69d1c79434e3858709003142c652a8a3b1b020864641491795fe1f8c58d8917208e1bea848d09121e932765758c9d15d938963e68e249e03182c30684a1012a00621bed14906f92cbe5978b8d0bf2175c07f8f00a0ef1c1c707506d8f9217e43d74e93809e3a4a632c57f152d2ce665e8b391eed210e0fb8009004a0c840ad884283a7013c6e480f718ca06540e9505181ea2da2827c60d0c160062820c03b007a31544d9503b8f2e0b3c3cd4b9f86f22e7a79ecf3d0e2f00642fe8716a04b2a64522893715752236437889d0c7622327f6c7ab0a8e1eb22b5c5f90ad53f7e34a90f29f671b6c1e08d2e9d970c94190815b054a3b2a7bbc359043227a2338cbdb0dee14b43384f7387fa0d1a7a9c75b0eae1a3c63c87951fcd3d460fb8dcb11753c1e2d084fd0f053bf61b08c329d9b06bc64649ed8f8227b2749c55f1f65393e18086a11a0501ae34e806a9c070f8c1a58305055135c606f81c7023515662ac89a89abf1b447ee4019803242c2265c55f0d36132a078c0f501e243bc0214d5d8ae6067c33f4d518aea43ac33f819f0af1347e77e8d749a1f2da470780f52049341626b86ef0d692e765ce87649227073c4894ccf93fe024c50d4cc98ed62a040498a7298bb3a447494c578bb62c0a603c26f07152fb611a867a93c331fc37f8fb90d8d12f670189e109792fa65458a9515262a3c7dd8c4297c735c453f49d993b22bba5e0cabb15861b4c55f4b9194e60f8c54c4b779abe303a597c5f90c5d074674a8f51073d063e0b6818f03a12c8e5408ae304323152585c22f16c927f62478491160125f622d849491d337241a183410bf617dc4fc48519b962012154c3bb10a10946027837911d20c045f18e8f12fa06fc4fe82b505520acc597825093fb013c180837917c63a3c114820a9333) (ReplayFast.packedGroup 6 0xd945ff8351147e29b467e8c23080a3ef2474ca93152216ec54488e90f861ed45418bc3152923a654985bb152208c45428a8b0d26295c8d5897313e626dc213892910562a3c474836506a228fc8708a6c91d31bfc4f98a930b8225cc2df91ab1516295c213892917323a1c3fa87f9124e2c4443188ed152208c45428693136e234c34e90e11c7a29b47bc820f04520cd447481f71b9622ec755918b016123a604e83250f0202cc755865891a7109c494886311da16dc5488231150a2a2c3498a57152625cc4db8a3f1eea3c4c469878106520c8405b8f1091a72a4462f8def0eb211d44fa8324884f2a441188a8515161a4c52b876506922ffc1a891c8846308c4213869b1519109e52b8231084e1a8451f44278462198464b8a8719ae1a1454883650eca249c5be84270656008c30891ab0a922a5465788e911a635462f483e70f3523a65418a93152208c43428cd706ca1d9449488ed151618ec11f8f750cb611d458386d10cc2325c543892716fa109c19580230a922a54657892f166e157c431897313e626dc67d90f3151e23a451280511e363c9458e849d02f23ef438290a4884f08c466b8a9106ca1a143b28927162229b47bc8b25043231540c4892f166e1fa4494886311da08fc4db8a8b1eea18ec7f08b7919060c8401a82490a5e109c81b4cd78f662a445498dd50f861ed45418a95138b31144e285fd9db61ea42fe8988938b1c3476745498f921522118cd51151a335c54a8231004638945458a9115121eec3438765124e2df44978b3712522e64011897313e626dc54991ab208e21ac69d808d15fe271458d8d4314ad27168d58a9315221eec7438a56846335445468cd7152a2a448d58231065638946cb8a831f762a2c34390dd124e2df458889c50bb615dc0718f7920fd3bee0e587cf173d365e5498d51151a335c1188a5715222a2c3438e252356184454a897313e626dc3da8b5b0f9e157c49488ed1056365c547870516cf070c5b34231952208c4296c34923922ffa118ca931aa22a345488a6d15161a1c31d8231084a46ac3088cd7152a25cc4f989b70f6a2d6c494892f124e23b459b8b7d10d6295c4158a8f1b2e1bac38287970f3219ac0bc852d0a49365e2af87cf1c9e1d1c6cb8a3e91d30dd447442319aa22a3466b8a9515223eec11890530ec939661bb88e8846335445468cd7152a3eec54191ab152225cc4f989b7124e2df411885db0bde2f6c3cd8a8707ce2a2c549915d1cb108c66a88a8d19ae2a545488f230aea15dc246849901fe03f47de82311df6414e3438a8a9df724bc59b892911da3144547916f0e0a07c477d86d116b22a2a66bccd71edf17e42ba85770f923dba66bcf3101262a1c5488a890046474454991ab0b76389454586870eca2e74494915d17321f2c4c489ed19ae414a8e8cdd51521473e36f87f89aa312846a8473989421ce2712ca9106a2295a5e1c7cd1c4a2f0a648cc9111e547360e48f70a39329b447480228cd31d64334833488df11bc58251c783960dd422a4bc3a2ae2f0c6228fbca3572a4c25c809312b5450629882c310013fbe4d0845305c60062469c92f166e24a4476868f047e295c4f989b715163dd431d8fef160e196c400850311a624a44318b9912e627cc4db8a93077631b472c832902ba171a886c1592281424637c8f0e963b411c4358b1c9e1f0f943cc4d1786c22e722a4c02314da15248ab87ad0f52106c3868fbc80472a44544858315262a2401185bb150e024c5458a571baa29b4512912f01ee375c6e48af9151a325c83d848d0c7641cc51f909106ca317c64186d1041e42841a34023952629b48868a251a2e26d45458dd5225e375c6e48af9151a123434380231f26308c1a48bf9a2ba2e72011d12f1bae2a34545863b0d0e2fe44da8a571baa183c00c802320e628fc848836518be320c5ce86d1041e457485090449a2f2a2c6ea912f01ee375c5fc8dc915f22a34306848d003210647178d171e1e0d1a886c583151143ee1bb81d2a04f455c3d64e5790820882705ce0b0cb2195c0fb9118980f061c0c690be8c47022c310ce57006d0fa618687db0fae20141f48c068267067c8134043808604cc06542f18baa3f24310862305e136ae01491aa8e5b0d2c3964d05860a4432489c09312252ce63b78daa8f430cac3d04af38d1e2ce216bc6431a09051e0a38af282830b5c0a04fcb827e43ea685c5f51a1525a637f896c8e23024c7e541498e221b1a09cc13912d104ce0998968827f04fc4b440fd81fa25a206cc0d912d1036e06d8968816302c44b4401f803e052200ec01d029137066e08a36a38b1f2431a416382da058c6e150eda1da2bba8e1d18f14a9470614382e4a37b413c38cc719003146ee0d284348e2f3d0420d87169303260466589689f6b42e47da44b9897226d454951b980321c4c50851af8a361144227816f056201da474c0f711d132662dd8c98a35b1a2c10c884510da23dc4a582491dca3fbc33890369c9708641a6868b1c9532860958b1c932b2164646435386a63282396c72d132946561a98305232946ae2ce859b029e117458b51a78106021437d519583fa2402650c3bb060a32825e9cbd30641240661983bb120132e60b58cb918a1464e869867ca31f29641f18a6aa317129433c5179989645e457351898e0246162fc87a8a1a30fb470c4e6f9cde))) (q (q (ReplayFast.packedGroup 6 0xed472e8cf6868b1a6c767869d0cea1b4489485db225e2f0483f809b068a40148aa512fa25244bc4ec87b520d20aec34e8e250d0a19d467686d10bce177c2f48f751e2217041a28b9d076a008a894c69d1c4a1a1489789d916b6249c5be87b50d363b3c33a8be30da226f4011907f068b0be43e791290aba097c7fc81cb06fe0d12897c70b0d363b3c836907ea0532a3c3698a8a99ef274c7f94ced8dba1b6456a4be98a8614f42d646758cea44bc6768be913b241b47888c238afe45125f4d1e101fe479c8f184a519da478407f8347045e1d8467b9029225e03fc1a083490f1a451473989291732161469a8c231b2e467c1dd80411f962fa28f0cced23c64784897502999da478c897902923c326148f08346a05303fc81491e78f6e2e54788502999da03fc1a3822f0ec20d041a48767225e4514739892716fa1e6c2ed8e7499db478c2538ced0032068473a4ceda3c640a41eb8675057608dc20c840f13b241a433d869d228a38943b0919f0f7244bc7398929124e24cc6138b9916fa1fac6768bad0f0214148568f74a3cb17dc2fd80188cfb1a74117867ca3c744bc2bc91e181ee475e69a86778b0a451233ac67521a6475c78885fb01fe15ea33ac70713b245143da90d301fe1bac89786750cee0d0c1a3834907ae2d444a687e70eca39cc2c28693214a29228ebd1450afe44be767869b0942316c5b480ff225d032623680c8a3a715fc76751158f9644528e8c7491aae1c7a8e4cad30da62b728b7ce251e4e3fac5ce4d738d0a35cc7f55111953a2f8c50389871396145c3964f0d8f9e434c7869110a27b451436887cf227a129c888912d09423b3c2bb80f522d7161469a5143881a405a89ec6d1225a15d2897d0d3231603f2896c7cf0bee17ec888d0d30032430617c87489f770ddc7dd50a5a28a34d482984a11d9e129c2bb857f158e17ec842ccb7003141fe2bf8f10a0a715e42ba80f50cfd03c625284a701e13ef6869874a9f7703dc8034f119e222b1a7bac77b15aa1b7c84e477b8db61b4c84944df8f9e155c88885f11a26137c3bd4f5d8f9e47cc689877b80ee42e43bd4f27828a1f04788c6d315953ad636986df141e2c7456e4e259d6a1d847128d969d9f2ac43698aac9d6b29445348e2586ca45126eac405080e00626cbd08514c134d651986d3145d345e8ab87ae8a3b1f2c28e4bc39786065c00e4bc3a2ea065c00f4973838643024acd1b722ad14b617e8fa488e302e44a3442797b61bdc4ac427f9d6a0cfa118ca57152229b47bc83511679008e1188a85152225cc4f989b7152646ac52b8a8b0d26008c13f861108e22a543da842712522e644158a8f0a5a052c1e189490f0e16dc2e08a87039e3c2c02a8d2c8a5b2a441188a8515161a4c0118a8d0c7611c454a8a930f6a109c4978b3711a646ac52b892917323a1c4938b1116fa25cc4f989b7163a2714536852d091a2be48cd4a2583ee196a296ca912356295c2388a9515261ed4213892716fa2c444db89f312e624bc59b892900462a345458b991d0e08c454286930c76234c58e89c5208e1fe441f886b11da2f342968a2506120c2c10f87db03fa11dc6d9452d952246ac52b8471152a2a4c3da8427124e2df458889b713e625cc4978b371252008c5468a8b17323a1c1188a850d2618ec4698b1d138a14b2512ca8b00462a3431d8a91152611c454a87b5084e24a48d588bb04622a14349892f166e2f3452b892716fa2c444db89f312e62e6474388d3163a271482387f9107e204c4358863144a02e42c280d4944b0c9401281fd043d27161a883051dc9234e37b8b728a930c141a883c31a6a2e72238c27f15262a4423884270f661f0c4e28a8288e309fc2a48927162224bc59b827f1516008c546863b152208c4542869314ae2e342fc80e30aea246c24683d71e4d09fe5488231225d008e5488231150a2a2c34991ab1526234c0118a9504fe2f0c896427f94ae2a44541915d0f86345a011c8d3151646ac5498231150a2a443c687b5084e24a45cc87830f0e324c8c386d1074e2a3c37f86c90d8e2d8413f8a6d00462894341853d08e2365c1a390351ffa03f2512ca911806161417f8a2506ea457a66bc6ff1c7a180c6014b618d3a0c0479a874b0f9e2ec213fca9115261ed4213892716fa46ac5888a57060a0d4477289f3151624a45cc8e8712e6234c3c186dd0f0e0f0c3fa89b71d7a200428f87fd10ba3084177881d0ff2204c6498a8f0dfe1b4436384cf0d9224bc3f488b910c608c45428693147e3dd46b683250492035410780b90d063aec2388a87016213947fe827f225e17d480048d3952208c4542857f11a523a61f18efc91a72a4454988e9150e024c54a87b5084e24a43f38231150a2a2c3498a57235625cc4f989b710562a3c5b0842506c23bf446990e109792d862db88e9150e2a245498a8b1522024c54a87b514ae08c45428693235627cc4b98427125226dc4158a8f22d62e64743886311da2a0c66b88d316c229b47bc8dd503e2389458683c31a6938965488a9301262a543da85b722d62a0c66b88d309ea32dc7de804d0bea400427685b1227a08a48a14dd5813a057c3c08b0d0a02197a5b0cd971eb9234e8d58a931516295c213892917323a1c43188ed152208c4542869312e627cc51f8f7511a63b8c3fa83c316c1365e20284071f79335e52b8a910692) (ReplayFast.packedGroup 6 0x25343f38b5b0cef0d446cb453b8d0a3fac6b98b9f1e6a14ec17187a70e3d19d63d991450f6a3c9c4ec867505fe0be48ab86771a6a1b067e48e528cef1b0433b8ece8d8345143da89d91e4e19d417c915705fe1ecc357c55f1f9218ba33ac7b3228a3c9c36880110f6a276433a86ab09e6311400c46aba36e1c3c2af86a30e9119d68a287b513b23c9c7c086d1228a3c9c3da89d9060213cc3d98019081a15a469a86750d4f157c340c5851d9d19d618091451e4e1b443da89d909e600640e187b322ae18da2b6c01909e7155c88a40e988063a02017c68b060a07f4190886710c22cdc5888c790f1e2c92008d1450cea2f8c008919f01d23c4401789d90e0e183481483d90022467c0748f11005e2764383860d205219d45f1830d0f860d5c279889310de1f9c86e86850ad913ce8cf8f110c1a40a43e1835709e61a143b2892716223bb4627460d8f9217fe66f91570f5113ce3e486d10e921d1c17385571aea43ac814418b877e1f0c5a887ed12a6056444b402f8022467c33a851717c60d5c3e18767005e309c2798ecf21ba1a140748f110da2062a017c0110cea03a4788919f0f862f8c368802f129a1f9c86e868509e63b3c0c5c18b0bee2c0a279c011233e1f0c33a8be321ba1a141ab86930b0a39cc69a876120a603c4852418b8abe128458185fb21a61a0400c402f802219d428b919f17c61d9c3e18be5175a0d5c676802f1eea06040c58d051b2d00be00886750a2e2d44375919f17c61d9c3e18be50bb60aec01780e91e2213cc1a2cf7d003103a62c1857f01d234d4767905121a500461a280111e22160c2bf8d3520a23b3a279c5851a6a17ec7b44011802244f226fc1c30f9e1cc42ae90f488a317fc8a14345a1a61b440088f0d1e2203a62bf802f9c1e3b3a008c67517c633b4342869d0d361d847128ecf068a1dec494892710c62df458880e90126276483487b50d5e137c3068451141e137c2ed867517c61a1434d869d0ec2389476783450ef6249c5be8b1101d2024c83489d90d5e1ed4017866102f233dc1f680112051114626f85db0cea2f8c342869b0d3a1d847128ecf068a1dec4938b7d162203a4049906913b21abc3da802f1252218c67686d30d4e05e42798f750bc61bcc7888e970f9e070c68586ab08a203d41bf44f3812627643da906909e51a9e26f867517c61a1434d869d0ec2389476783450ef6249c5be8b1101d2024c83489d90d5e1ed4494886319da183686980190a3e267c2798f7489bf19d45f186850d361a743b08e251d9e0d143bd892716fa2c44074809320d2276435787b51252218c6768cbf0f360fd426f86db0da61bcc84984f38a92365a26fc67517c603a404989d90f6a41a4342869d0ec2389434d8ecf068a1dec4938b7d0f360fd465f8b110d5e19844e98a0f09be006428f88b089bf03a404989d90cea2f8c3da86850d3a1d84712869b1d9e0d143bd892716fa26f4814802f028646cc1d3839e81d300bc1a280e90032137c4ec860d202d137e26f834501d200640bc8bc122f21a1434e87611c4a1a6c767877b124e2df449488b910c619d45f1866119da1ed481d8cbf09e63dd403e80810b0a1bcc4c78ad50dbe1fe46cb91b3060a210c3c08dcb1efd13ce02b85c1173a05442cf859d08ce14ac35384dd13a6383226fc34501d200640bc8bc122f200bc342869d0ec2389434d8ecf0ef6249c5888b7d0cea2f8c67685db202e27643da85df0bce3c443e781c30d5e3dd42e08b9d074e114c3a1863681d303a4788869b23a503a6384851f178245e401786850d3a1d84712869b1d9e0d143bd892716fa24a445c867517c633b43e78d1713b21ed4074903b0f360fd47ba85c1173a05442cf84cf19f103a62ab85db200a33e4279850d0c5d00be342869d0ec2389434d8ecf068a1dec4938b7d0da20f5c074851d0802276483490d300321ed43cd85db21321b4c01786c10f9e155c8028cf90e9a13cc21e850d0c6900be342869d0ec2389434d8ecf068a1dec074851d20d227643da84010032249c5be90d307ae1e6c2ed86d1005e41fc2ab84df0a7a3d7284cc6850d3a1d84712869b1d9e0d143bd892716fa03a428e89d920d2100486980190f6a0f5c3cd899f162219d45f18661141e1abc67b499f8cea2f8c36885e91a762f0478884a709bd1abe3da8ebd060a365a074c3d70d0a1a743b08e250d363b3c1a2877b124e2c445be892910f619d45f18661213240a418686af13a6283c0748d7d042a267c4ec87b51fe5267e56a86df07ae33b4049840d1782006428f909d076a45823bdc7651ce63c9c4ec858522ae407469a40e995aa1b7c4c7902921320f5c5f18ced02f200642118093178203a43b2912f1e4d03a60958085061a24a4493887b11722c441c683931afa0ccc3c083b503be03a40c5859f0b3a119c4cf46af97c640a4186909907ae33b4369912913b2024c2068bc10032147c8aa8929124e1dec43d88b9162204ac199838d0726062c3c086af0b3d45563b28145225f16148ab855720ba34d23bdc6d3140e261c4e586db061a24a4493887b1b422c446be821504221dec6ca83b5071944a618683d70f1a1ed45ad8423124e1f9c0bc8b7d162239745d68ebd076a1dea1a2c69d1c4a1a1433a8be30cc233b415d834507ae0ffc205909913b21ed45ad89270fce2df45888bad20520c347728f7500ae)) (q (ReplayFast.packedGroup 6 0x3fac27984270f4e0f9c0c08b5108661bac78a44f38022081c7f58e25011e3b3c26a8f110abe062c49987eb125e2cdc4948b990ece07ac8cf87c30cee334436883bf0f0e16dc2e08159178210d4173874b0dd632fc33585db091a16b42a684c4840f13cc10344d58cee07ac8cf87c30ece062c4938b7d212224a45cc8ced011a11ac8fd8f7488d70f9c69c42078cee07ac8cf87c30ece062c4938b7d212224bc59b8929100600446688bf119da11ac3438ad5140e41d436d8f1702d6329c1f382070fea3dd4741884b0a5227245db4207811e3b3c0f5919f19da2fc433b846b0d0e2b5436d89cb140e1f0c3b3818b124e2df48488929173205ac6b18f110abe176c1df87870b6e17043188bc1170e081c8c8446b847e11ac6cb4493877e17145ce446b8316249c5be81eb233e1f0c4978b370ece00446688677084e47bc84889330fd624a45cc87e717e233b41dd8cab1ebe3bf41f38f751002017488641cd9c4a04020c5c53b0ec6004433b868720ea281c56a868f1fd61a143c6808f1d9e07ac0e687d1132243ec36d878d03d6467c33b801117e233b43688be30a2e2fbc0c5895316361fac42b849323a20b9c235449383d6467c15d82ed08d73bd46cb41cd8ec619dc343868f00223fac342808f1d9e157c1038d350902184456a86db002241d450389cb03d6467c33b8bf119da1b446cb8d2b0fb2225c70e801905760bdc115874b05c622c41f383dd068e11ac0e681f11ace03f2240c4990e29073669a808f1d9e157c30886db0ece07ac8cf87c30cee2fc4676832117a607344308b0d1eea2df4657446b9a6a023c767855f15aa1b6c0089075140e272c3b381eb233e1f0c33b8cd117e233b43ad8309061611ac10181cd1eea1fd4031884b0faa229c13984d50926120435f8809120d07363b3814b1e360734430886516fa24fc0b58d4d0f0d11ae4198839106e20043ea88a50ffa216426a8493090206bc64687eb08d522c63e18efd18a6062c432810f0ff20c8c19488370612080a44bc5fb1ce9081e0478ecf0abe184456a81eb233e1f0c02784cd090a122469587d906ee081c06f80db00ee089c17e8e7e8fb307ac6958d9715aa1b6c0089075140e272c8cf87c30cee33445f88ced17c6145c8888ef90fda062c10d87d8840f023c7678d53009e157c3c681eb233e19dc0088d3f034a071c62980770a2e081c83986758a8a1c7a047c01109564514064867513b2023c29dc53b16b5023e8a2867513b207ac8cf8bf10fce023c03c807f07ce3bf46cb408f8cee07ac8cf91450f8619d483489d9124e2df484884ab00220324668892f166e234c8f78929173233b47ba8057077e1e1c2e085c517823c4470485ef011e37248eb4675984619d23bdc66f059a19aa340c3e7215919d67b78f108a774514279c1eb233e0cbe1b08d9684cf3d143c341eba28a13cc78891d30a76004433b832f0d0e388c7f583010d0a41a44ec84f30cea1a045f1899122160dec747804f06f2026c04b892321b6099c4fc8e7d03d6083c7ec8c7707da40a41d084c922ea036c08f44c98932121426446818cee0cbc34380111fd61a142798991032b013c0ca432f8a7627642798f11065e2d6c71285830d4234d40278d9706a22f8c0cacdc918d641cc6bb819500310cbe29d906913b212ac2798f110cea109433b801119a22fc46768929125e249c5cc8b3716fa47bc046868115aa281c36d816b187e3c5c62885e505963a0c3f18c11115a14948ef832f11751a062798f110a76276433a867720d202345cc801117e2160c69a8d971a863ad47638d3b20523c145f1453b8a763c8c3e585ab93121eb229dc4f31e22024c5e085bb22f21f2c33a80110da2176c29d854b0a72262482782f90e1e1d2434286a11c4a45bc3b283a71262361c229453b8da246dc82744f38da213cc3bd855f12b21b4400887cf0ef6157c6b986750d4e38943b2892716fa14ec02884f30bb6276483487970dd6426c68982f91f9218e489d81c9003201dc2a189a889e714ec69a86810b56024c8bc87cf0cea0044368855f1ae61a9c712876512522e6427982ff0d5d13ce45787cf09e600640e18ee912e51a9e3e783010e6116ae3e78675084a19dc0088cd10da2276483485ab0ec238947f58765125224bc4938b99166e2df48f784270d4e3b3c2af88b105fe344c3a886eb192e32fc3cc866d18f22f0444b82170f4e015c2e0896f0a4922c63538ecf0f9e1aba44bc6d1031a17a43cc8bc10dd6325c3a347a78022334433b91ef17e233b47ba8eb51fc62b523bdc6a71d9d1cc62af8fa48d4f14ec8b545ab8a7634d435385aa8d5717046a04677802247222d5c3010a7634d43e786d10ea21a84340453b8f9e19d400881cb0a762e3c3608e5320ba3b3c17f85b70b96155c06491790b561aac5cf88d91baa0e9c5f1867717391aae0088ecf019219d43688e250d462e743a491d1074e0b8c22945ab8f9e14ec72985cb22f22e3c0088ecf019241742ab85b70d820bfc0e58675115e00642068973173e0e9c7128b9c8a77072c3e780110da214ec8ab82f908162e7c355453b8da200443e781cb0a76176c33a89d920d216ac7128cbf0dd61cc431c87439a263f22398c7cf0aba157c2ab86a313461d2417f82f900ee00640cf8d708b5741a44ec86d100221f3c0e5853b0bb619d41808b9f0b560f5c6ea879b17c6) (ReplayFast.packedGroup 6 0x21ec6d086ad17751d7e2ca8dcb03b23eda1c7c093009a21ec4318b990eda0ec4183875f158225fc55c8ce70f82350c04587871d0e310c2828b1b0ffa1fe442b885310260e3c3e584bb06c230bc191865509961d945d98c94871f024c5cc875f15822ae43e0808b011e1c04368887b071d1d7e5cc876d07622cd43d990fd0ebe1f042dd8789011e277638087ab1e9e20923afcb3521fa1ecc0498863173223b43b683b1159a2ef43c48a0f03fe330c1a8875f1bbe32945ac840913ba3ccc6c74a0f97320ec43b68bbd0f1216fc2e08983138e024c0268803060e1fe450789dd0c7a22ec2c98dcb04e21af2507c98317320ec43b68bbd0f1216fc2e0804d0ff2204c3fe88530fea2b344e38b3521fa21ec43183070d4a1c0474d8ddf06a22d7419181f70996372c73c8a0e977b2cd487e8863159a339c52383011306271c3d9804d10f61db41d883070da2023c36f86dd0e023a6c79a874d1bbe1a8434e8bb106a22b243658b5d13c209ac0fb8bbb9b2a0e4259ac093009a218c5cc876d07620c1c1c1808b0f0e3a1c5ba808f0a0a35ec2e089c713061c0467387f9148e2cd454d87cb17752cd6431876d07620c1c1b08b35185d2eee4c189c70da2218c74d8f3514ea1a141a8809d166b2ca47a84a0f9d5622ea2e3c2a3204207721c7c7ab07ae0e3c01b40c7869e31d44de4071973231b443d83dd1f4e054c5a285050f721db41838007117618442ca85c6809b284c02d805700f601f402c807921260294051886317320ec42b5808b009a27dc1b08c2f086a19545dd404d80b6015c03d807d00b201e48498b99060e1db42b5808b07621e1c2db80110da2218c67389e710f6031c50185bb13fe333c785804d00321c1485086c904d60b641c58c1707da27ba026c3b1009a139404b838320f640042d88071024a3dc4633876113dd031e03e807b00f2016c02b805910f60e0c3e78a0f14362cd438286ff0386374c31d88bb177a031c4ff4bbd8b2a319c44b89ee966b01f403d807900b6015c02c887b1e6a1b24458869d04d627fc6e983910c76165445d456b8f661ed43e187c1143627dc5018c450ad62cb67a78f6b1719283e6228f3c93931a7479a49a98f822dd20eec65303b9118622f84608a03140c2808788933f17045ce498f85f21f3c0e5915f08aa0194817496f99661e0a4acc3ab1739244e70a8a52920f050c59648b18d3a325a452c3af22c520e61ff914f1067139450c47d99a96068a3d3c7e10ff2208c3ed845d1d7504de0ba8171026e13b4065476381ee0d1c11b889700311506010854085670acc0b880768ec30dcc614834120f637545f4857c8e6b244c8838fda8d9b070c87a4199833200722a0c6c90d9a15042774731873a104420780188e331eac7c187a88e2b3c0458144bb953216ec55240c78bde172c31880c70bde2e1c2e58d2d177a1cd450e8f7109761afe06f8570818f17bc5c385cb112e15d439a80c7097615c233bcd690d0e011457146718ce224642d885b30a7e0062338c143166918861e08e311d19153607b88971b9230a42fb80188a7735444008ee71cd5145e71981d0899703540048f4a820f041c7c8874a84fb16ec83c40e794d228ec53384cb14c61a3c52a82191442296483889eb12d626bc3e190ab125224bc4938933166e2df458887eb04fa29740498a6b2386145c3b38cbd0ce242446138f55066e039c48b8a6084fb1dac4938b7d14b2299c3e1827d0bb614ec5f28a6a84fb299c4978b37124e2c442a680e30d1e086413e83310eb22f5c337427d87ae463c3d886eb211a09f4532454d8d1e086419b833507ae463c3ac853b1a3631e229dc5f90b06297a296d1570e31132e53380511442160c52f858514b6128426545178f1a470c52c87bd0a5a1e644a687e70a2d14b63b38a688a2f296447c8a6089e717043fc42078e1e455a0f5c2e321f107560e18018839b188463e418b8f6e24fc4a68d3b0fed023e8a28011802207ac8cf87c303aa073449987eb12522e64712818b13b2024c8bc808f1d9e1b441038f110abe1f246cb83bb195616dc317863922ae069438784d5886a0b9c3a64207802207ac8cf87c303aa07344948b99031627640498bc122f216ec6748d9683ab07540c589d901262f048bc808f1d9e07ac8cf8677002233445f88ced0d42081c78885bb0b0634d41978d9709aa41cc5f144d58f8632ac49f83bb06ae0c143f98b9d113a2f4c05c8687054603545038d92865f413c7918016840f023c76786a103162764368855f0f92337429691570d5d07560c589d901262f048bc81eb233e1f0c0478ecf00221b441df85c10f0e24fc4a287e70fd60734350832f03aa157c3e48cdd0e62455c17391bb0c6d07560f5919f0f86062c4ec809322f20efc5e085c10f0e24fc3f3832f0cee081c343808f1d9e00440e686a1047e25143f588650296017478889910366013c64684c910ae20d46cb84d506ee2f8c4f287f3040603340ea8c8912e113560278ea303a60334833432f8ec6081e0f5919f0f86062c4ec809322f20efc5e085c10f0e24fc3f3832f0ec9062e0f5919f0f86023c7678677002233443b3818b125224bc4938b99166e2df41038685192e1a842138bc10ec2354479087a6840f023c76784d51e22157c0c589330fd6249c5be892f166e24a43b381eb233e1f0c33b801119a21b4410387611c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e641d8876d060e01340358113010221444318a351a6e39e443d8a7d18ce0fb401b81d9052a1e443c481250b7e2b042f78b868f23293c18089d70f9e07c43688f350d4e014c1328e7d02f21e444eec02b0fc21fe42e388230fb622ec2b1813090a30204089861110c62e643b683b107061ed43c3859110a221d671486da90a31f3c1a4914d18ea03ca36dc76d060e0134035802b17320ec43c3808b0a0a171c45d82a30ffa214c308887b161a13cc2ca80050db6458a2c8c06b17321ed404582a30eda0ec43c385050056013443d886319ce01041b28fa71c5233ac63b8c2281031844035802b009a218c5cc876d07620c1c34288510f6a022c3c3850505460204673804106ca38a45ad8ceb0fce3972040c7b50102269c50f84f3116228aa279c06b1732022c151876d07621e1c282802b009a192c279408180d62e643da808b05461db41d887870a0a00ac0268863060e0d9c69b8591161a1fe4040864a90a31a14035802b009a21ec5cc88ed0eda0ec418389d70a022b041f48a4f0d421a7456b8ab315be07fc0fb89e10c7622ec6248dcb1b2a213c3fc91630b82311a1f4c26d00d5044e308806b17321db41d8851f022621d41f4878910a22b04280c8b10a0121464eb806b0056013443d876d07620c1c2e085bf07de0e347db82951b350fbe4eb806b0eda0c1c2ca812d04da293c34e8ad715be07fc8e543e98f9e155c089861110ea2fa44eb851f01321df41f48ac107de04a44ee87918dba2b5a1f7c06b0056013445c887b0eda0ec4183838d1f6e1e441f883ef03b221442ce49dd80d60a8c36889d7005601344ee4be993ae147c04c806b005601345cc876d0762022c3c386d10a0a0a8c1f48ac10b8227766cd89dd15ca33ac38281fd0e9a0c0452748758a3e01ac015804d17321db41d887b501161e1c28282a307d216444d38a2b0b52170467587f903fa192a2c8c06b17321ed404582a30eda0ec43c385050d0a00ac0268863060e0d9c69b8b5b161a24bc2c88b3707e201046cd83ef0b8e47bc4d5869d1ba50fa63688c971aaa023a089c5570f9e2e643b683b102261ed404587870da216dc3a385470c5d044e51a855701321f3c035804d10f6218c5cc876d07620c1c0898a7d18ce0fb41a78125006e076414a85f715ae24f4527830118121d443a786d10e06434c3c48ae50b6e16bc1f4411383e2044c280ca4f04db07f456b411386020dcc1348e1d00a501ae59a83070762218c6618327019a044c6228aed211234a43d98349009a21ec476838304da29f4633834d069e053c05a8a4f146a0c040e58455087601ac0ce900c80d728d40e5830108aa457c066801913f20b8c280806b2019140651a8e7f15662b5c066802901aa204c28086850cb231248e7450184c61d2485e806500423ea2035cad70c7a18ec5728adf00d61a74078426d860e2cd41d8886319860c9c0668113188a2b5c8448d2904da293c1b18de3146909ee0e5872322bd09b659a83070eda0ec44318cc3064e03340898c452112184469487b300520d24026887b173223b41c1830110ea28d4069827b18ea155c6ab874f0da22fa43818c1f0f1219741eb8ae51176140401b8fa704da31de2ca8b0c98eb0c046ea845517d2070c353801900a6422a13dc30111da1a1434e8f4915be2b945ac863b0da2196c23a88970ae21c147e4909b0d92155c13d801890eb2cd40898d29047e0cac18383b110c6330c19380cd188a1094844887b02062fbc1b883d710ea3e9c408814f016a0352622d0891a520d9c3da90c71bc628e2391c5571aae1d3c6ac80650e45308e5cc808b10f61db418388bb00821ab401b4bf186ca03cc1a88a7514de3bec8a64bef86021f3c8e3429981fa032a089c863060e0ec41938b990eda1e1c0ae802919862fbc05c8299022603524cec7e1104616dc092859502622b040bc81cf133a36c400c80fd18510a665cc876d07621e1c0458505166a013443d8307101e205440e87e11d0e0a647138adb07220fc42ca813097df218c18383b1064e2e643b6878702ba022c28280291986013445d8bef06ce033c4eb8ad71d563e525f7c76d060e22ec5cc808b011e1a9443183b1064e1e1c0ae85050052330c026887b17de2b5c4e58ceb06ca442c14c80f321c20e4456980b50c8e19146cc4bef97321db41d8878702ba022c2828029009a21ec1838e870fc21ff440a885309951d7e3088b0c8c972e643b683b10f0e17040458505009a21ec183875f0c95283e73180368c97171c45d45a9809a2e643b683b101161e1c2e0864b0b511b6e5cc808b0d4a023a325c505009a21ec3b683b1060e192c3af88ba8c971db432586db141d1b6636c89d697d3113c82f811683ab22bc38681d50e452cd659a870d071e2fa40f58b8c97d32cd41c787c90e1e409a5f1caa917af16145154b0193ae264c5804bbd95821f0c54c46d98f8626ea1f4c80310f61db44eb8993158229f456f8da1025604b46ca83e90db20b5a59ac38f0f924612412c3d71db50e3e412838f158d27764c989d7009a21ec01b8fa704de04a4650482597320ec43b68093166a2eec2dd87890f82264c4eb90fd0f66013443d89dd15ca1b64412851f1fda0f5c01b8fa704de04a40958fc4904b20943d687ab0e1e3f424eecb350f8243f43d989dc97772b043e08ab8966b0e3c0498b990eda0ec44c68786941f) (q (ReplayFast.packedGroup 6 0x16dc03f8a95192e42d4576867715a202045768a6b07622e7486383670afe28e40ca8ab682ff070c31687052135044e08985d31291044e56d86d100fe2a5457689490cee29ac1d880070116202c494893f14a61d94477804506ce2b8c51c8fdd08ea1afa03fd08f00fe044c3728a188227100481684eb19ea24d4367839507363f6c33840819f8641a44da807f1292174c09e83cb0ce101fe41c807f09ca13ac7fc8907003101fe777873480e301c42e085bf0ff901c63c38783077e1b743fe400790c62cd40018aed000e294c6738ada800f2cd411f800700fe01c469486da80ff001c11f8b3500062bb4035802b009a21ec5cc876d07620c1c1c18ad1211226a40458787054614143f085c7104622ec040807f001207645a04071966a000c180800715da01ac026887b0eda0c1c3e7807106920d9c8638a3917de37541eb827b006e3e9c45881d9052a2b14096811280e32cd40018adb166a000c1d8876d00d607c44318307064601c405a80cd0f9e0c04003804d03fe07dc089817f1472072c1bc8efb04f6098c4fc819d023905fe183876d166a000c43183b1064623b45cc8aed0c9a03343538e4f0da21e242db8adb0ae244ec23a90d31fba2b8a038c86307620c1c19180cd166a000c576887b173223b43b6838d07ae01c40e1817f0d4e393c36890d315b61e2457185b71fba095e23a857082ff0f5c77d81538c9a28e2089c23f13be00ac476868511621a8434e8ac515b6044c55b40719df61f3c180807108a5044e57187d313c2312458b407180e2031e35380651a0101c65d28a38800f2cd4001887b10c61db41d88307000e1ecc6949089060201c41918533029e28e40bf838c80e32cd400180071a520c0484487b315da21ec1a48367218e28e45f783d71baa3e9c13d812911622b12003cb3500062bb443d886317321db41d883070f0e30440a98e2915a20e341b3916d218e0f5c5f78a388007031c0388b990eda0ec459a80031a521e1c431900b1b06001c2c88874818f01c45cc876d07622cd40018d290f0e21ec4318307047e031c0a98e29071a0d241b38af106c20f5c6da8a26818f2e6459a80031a52022c3b683b10f0e141403582a30056013443d83070fc2171c41188bb01020fc41ee89bb09e601fc004841e81032e643b683b10f0e01ac43d80371f4e07642ca807e80e32e6459a80031a52022c3b683b10f0e141403582a30056013443d830715460f7401b8fa703b2054c3fe87e11216235404088bb0b2a01fc11f807081030a8c32986ad0dc1000e59a80810006031c3d9908902262b5c43d81cb149e2e7c1eb8fa7024a0de4180915f00d607c4136825702522b04280827b04c627e40d08b8684db21ec1eb803704d63e9c03581f106021db418380c1025a22ec560863d183e140457290cb0d92098c4fc82b71f69095e035887b0396293c5cf83d7006e0a540ec8fa7166a275c0268b990eda0ec4183838304da095c0bc81a1067a3bdc3c4433d8dba277212bc1cb149e2e7c16f8379060227e4211827b067a095c090426d949e0de403581f10602275c0268b9911da1db41d883071cfe098c2848ab30d0a140456f8ac10fa604ac1f78c4913ba1e22089c06b000609b2063c00313ae0204035802b009a21ec5cc876d0762022c3c382a30a0a031c089803703b20dc411f81fd19d601ac0158b9901161db41d887870a0a0a8c0268b350b521d7c85a43719732022c3b683b10f0e141403582a3005601343fc89d7060e171c325807f1175044e035802b1732022c3b683b10f0e1414151804d0102000c06387e110ee2054081842510c60c1c1f680410b8e0dc419188cf1175031e43d88630eda0ec41838383029617140a98e29159a0e341a487cf03960f5c3f840038102109443d886317321db41d883070f6a1e1c00185c502a638a41c6834907ae36d45f8400397321ed4045876d07621e1c282806b054600ac026887b060e1f843fc87fd104620dc42980c7000e08fc2e388bb000613cc03f800903b20e2c1c883f1026101fe0358b9901160a8c3b683b10f0e1414026802b0ffa214c3fc88370fc2208c43d83070406310c8b180c10262020c0c28a0e80071db41c1800300fe00144e382031352310c2f940c78f6a18442c886da81032e641d88383010241bc0638007047e044c1f48b75138e13ca1f4ca2b0b062ae2089cb99010241bc045808f0d4a162c063876d07621e1c282806b054600ac026887b10c60c1c1f4914d064638a43f087fd102a214c08984ca87d32e64040906f01161b443b683b10f0e16dc04781cf000e22c4180806b03e20dcc131822701fa1d82089cb9901161db41d887870a0a01ac151802b009a218c18383671a6e160c58640c797320204837808b0eda0ec43c385050b6e01ac15186d1005607c459a804d10f60c1c51a8d7b159a162c2808d430ffa214c0898a4f0b8e0c0445d80c714fa0dcc131822715ae45140fb8c43039e458c058899c818f01ac0158b9901161db41d887870a0a0a8c02687e1104621ec1c18c67018204c46fb8c07018d044e11f90b4810321441f48851146a02040898383149e287c53e834f0f21287e3e7837318e91e464288a3510c60ec41838e791a6e275c04081130c2201ac015804d10f62e643b68a7d18ce0fb401b81d9052a1e443c48a1f0ff22c3441b87db0b2a080c31f88ba943f) (ReplayFast.packedGroup 6 0x64410785a907362f7c3b289330fd6249c58889ef19ca3d7c21689f3074e0f5c1ce45a981421d9449987eb124e2c4437f85a913ee16540518a1a8b530644107839b13de02842d489f313d235f450d83d70f962e822d4c04d13ce1a7418081bd18fe1bfc0c88229045a2ccc7fc80772316407c09c840103763e7c3ec40a3832201344f3822d041e0e6c4f780a1014a028c2d483d7086635f44fb840313e516a60c88cc10f611646494892717322df46978c2516a115ae39286388323285c2b581908a3730542ba43718aae35643174191809a279c28d869d140e16a428d867b142e06444fd8693125223b402689e70b220dc44f183790a3601f403d807900b6015c02c86ff213a3d240f885088b5306444fd80a100fa01ec03c805b00ae016484986930ec90dc60c883708b2306444fd89f707de146c2c88a03073627bc2d483e307b2286c4f985f91ef640722d4c39b13de028405280a30866224c447886f16fa16a4071891b13d516a65c685770b52286a28dc19113f601f403d807900b6015c02c8dd30d1a17cc28d85f3032227ec2c289e30b22280c32585f9171a3e6c45780f50ca7155c00c464b809a279c1bc81cb073627bc0508a1b0602457c3168ff9142e12e44f989eb1ef2001c702462d8baa39a22f9c19113f616144f1859114060e6c4f785c787ae01344f38efb13ee0f8c1ec8a1b0a5a27ca2d4c5db0bde1e6c3b889fe8b2b0e6c4f780a1014a028c1f184328b2306442bf89fa832301344f3819116ca282a279c39b13de02841f192191b52331a0c8c19108a2280c2808a1b0f6601344f384f30997132c4fb44f38d42157c66e91571c9e1a9c180870d0032070c4b980650c6911463e08a16832316540c889f708a2280c2798a1b009a279c35080a1014a028c49987eb08660f5c2c189e3009e0cbc17b870f22720b92279c39b13de01f403d807900b6015c02c83e309e511464fb8a170142114444987e70b2114b63e4860d19be1c342964451873627bc05080a5014610cc6ba83d707c627cc50d87c919be409a0c8ca170142164402689e7083e278c494892717322df42288a030f9e393c353855f03221bac3688a1b0ece322c64087968b2b02842c8c7650d0e281a28dc42d13ed14063da8a1689e710b43439092885b0e6c4f780a10859114602689e7060215fc2c189fb13c60de473f442da1ba2ecc90c441f86f226621e9c13900ed0e6e21683d313ee028403e807b00f2016c02b805908a2278c2c289fb083e27cc3888a1b0f7a0e6c44987e70eca1a1484987390d0e374a1cdc9eb0736285a20fc3d313ee27ac05083a9083e3d7c265c7c3142d107e20f889088a310b41e989f7014201344f380f71cc227fc44b8dc90bb617e42fb8a1b00321ef43b8905707ae38ac90c442d87a601344f38a030b0615fc4f190fb13f50fbe2c289e287a70f4c50183ef009a279c1b98bef13c616144fd86a10abe12044c043ef80b2016c03c807b00fa015c84989eb01420ff420489f314360fbc6e98687083e24a45ad8a16883f001c50b43ef809a279c1f4c37322050f4e02689e7243e074e07b8fd70af23724090c5431ba9028602689e706920284501812113ee0db41ab89e313de15fc0e989fa87231dbc3cd41218142280c4f5836713c60d444f7804d13ce15fc09086a113f5048602689e70afe06544fd40e98b6e146c65187ec814302844fb836113d5028602689e7014227ec2c289e30a9a03a2050c0a101d327bc1a889ea814301344f380a113c6013c72340a186ce27aa026ca1307a6028403c807b00b201f402b805b009a374c509868f142e2d6c49787e9047e418a050ca171436284c05087c30f8227dc501819113c6284c4f580a10f82280c3e189f7143601e403d805900fa015c02d804d1ba61a3c090837513de0e444228b3501d227ca090ca1301421f0450187c313ee072c3d98a1b047e26c48ab8b8f20ba268c2ab901902410646509858513f6157c5c685f91e462d7c457819100310286509807900f6016403e805700b601346e9868f01421d941e9c36513d502864f589330fd624bc3f48a1b00f201ec02c807d00ae016c0268dd314261a3c05280a106ca09b41c8824d13e627bc1078413068e0e6c4fb87cb2012428a1cdc3bb1ebd0e4603c807b00b201f402b805b009a374c05280a1069a0f4a1b8c58513f5013602c807d00b601ec02b8079009a42744f58a13142e281c1b281fd0d2a3f7c5e38dfe868b1c1c38c433d88a217e44578344848f1c1c2fe406b8baa12242b8404d940e27ac37f8a1700d638f41078247009a27dc1dd8370809b285c0358e3d041e091c422804d13e61fa4497851d067a286a1b8c7e9112a0294051835d1ebe10b43d987b907ae1eac50d433d94260a561b287b51c3d091e0fe80a50142091c1b28a128267083c71e406b942e27ac02c805b00f201ec03e80572126284c34281fd06ca392442287e900d624bc4f98e1f16b61f0c50d8c6913ed044e25286830aea04cc2bc408195de2f847d1407f80fe2a54535800712522bb40408a3906ce1d9433b8ada810302040898f0b00fe2a54535800712520a545768adb0cee43646ea8fd6852b294c089807f152a2bb414a86ff0d9229ac85a826d0f9e1a1466b429595da01fc54a8a5315c61a3c535826d800e0d9471f408180fe172c0408a95008a42d2040c5cb15b6))) (q (ReplayFast.packedGroup 6 0x1fa401c441b93ae276c00289bb007e273c20c876487df275c1b283ef135510664948927000e2c444db803120810fbe00289bb13ae0d441b389b30a9a269a123c9db000a26ec4eb803f139e1ecc3da87c113be091c4e3439b8bee3df2188c005137600fc19e89ce8023004468e42d3873600f64eb803f07de273a01dc9cb13ae1a5401c400593ae0b4c4d98357026a275c01e89c70f8e00ec002403d800a10944eb89db0db2106401dc873126623e44e5400593b626ac18889a713ae0b4c4d98425007e273c01e803b0db200144e1809313be0f8c3b38f6310de25345f285db0b0a2c0c4df4005809a275c16989b306ae26ac18889a7084a1b6400289550ed626bc8208305077621b44398b9910c624cc3c38b0513ca34dc85585bf054619544af441993ae0b4c4d98357007a00ec7b18c4f07c626dc29689de86230c444d743ef8afe02944df431193ae0b4c4d98357007e273c820887312660c444ef87bd21ba02944df83378d26272a188c03f139e0c441168056862300fc5fa89ce85a70b4c4ef89d70622271c19b839b8b06269a19bc03f139e37246b2805686230b4c4ef803f139e17e45c68f7d202a03fc89a801885a7275c3de82d313560dac4d589d71396387c34a892f0fd200e44d742d3807e273c18882d3134e0ddc80342d393ae0b4c271431193ae0b4c4df80f708a10b4e01f8b0b139d0aae2fd90d2828f015c38e8e88814b1a7c2509052807f275c188803d007e02944ef8419134e0cdc0a389d30c860b4c1cd813510e22cdc155866e87370dd45b142d385a626ac1b289ae85a70c441cd82d313650e6e07b839b18090cde20c89a713ae02944ef831113760cdc1ab836b136626ac7c7841a866f26ec4eb833707de271a20dc9c721f6132a1f7c03f007a1f1c1f74337937610644d389d7014a277c18885f91f1e14b44d989b707b20cda20cc9d70b06271c4eb80a513be3f4c4eb859513760c4405289df09e6040c04989c307ae14044d9841b082610644db904f0032276c3598e6f138d14064eb850113ae0c4405289df09e616542fc852d136e0cde4ed803b007a0cdc437889310da2e644dd86d9108e0eac2db8eeb0861165618880a513be13cc28085951e9e26222cac52d136e0c440a389d30c8600f401d803f20da1bac33988fd10e63c0c4f889b28a03160c4e341478e02051a279c367135d0e6e614904e828f3cfc4c487aa814b02944d982ab028e24bc279876505a70d444d74147807a00fc59b839a814b140407b803d007e272c3438bcd11fa212405289bf0afe271c6e488970bee00640a38c83135e1ef401c89bb185226aa052c5010b2a0d2457c849d014a36d20a3c0f7062200640528147208a0b4c8e340a59baa02944dd4595807e00f43438bcd166e24bc5ad89da8a03269c01e803f135e0d9c1f784f38f6a276a271c585137d132e2bf89be86230c444d744518b0a269a1f7cc8313950c464eb87b307de2cdc49783110eca0d241b0836706a226ec4d389b3024336d46e4812115f10fbe01e803f06220e6e5e689ca8623275c155c687139506464728289055504d682089ae814b0d844d740a3861e0c42050c69b16ed01f64ad8779158501ee1448281027e04d4271807680f3302c2bb405b8d423cd202ccbdd0a6e1d3a02bd04f20390136509805900b601e403d807d00ae424c051869313f61a1c505804d140612843429053243d013602c805b00f201ec03e80572126028c3438a0b0d2627ec02689e70abe02844fb87cf1c9e2d9c86940a1942e016402d807900f601f402b909301461a4c4fd855f0d0a0e6c4f780a1014a1f0c1f7819114361f24296874713e61b4468f4191942e1f0c02c805b00f201ec03e80572126028c3438a0b0d2627ec0c8820f073627bc050859507c61d9c449888f10de2df419b8be501c6176c5dc43ef80b2016c03c807b00fa015c84980a30d0e282c37587070dfe286c84e87bd09e5028e05184cb01460fbc2288a0287df0fbc50d80a30f66064428082df081a2cb2280c0a30f660fbc6a28a1a87df1404051c191041e02843b2892716220e6c4f786ad0322083c0508765124e2c441cd89ef0cf6285c0c8804d13ce083c050805900b601e403d807d00ae424c3b2892f166e16a484e80a3187e282c114822d12661fac2ca89f70ede24a44938b110be62df44018b9919260fbc375870921a61e5c5a78fcb0bb6133c2c78b3f13fd0fbe02c805b00f201ec03e80572126324c2db804d13ce1a740c88229045a0fbc4ff918b20f64392216c7cf08a61d3c0e1865287df016402d807900f601f402b9093009a279c1cd89ef13da280c72785c707de27ea051c0a10eca24a44938b110b5217cc49987eb1436192c4fb842d07ae1b6c38380a28db706440508f5f074e0e6c5ef839c8c97286c02c805b00f201ec03e80572126064410780a10f9614742018dd3190e2de22f9c05900b601e403d807d00ae424c84e8b990322083c1cd89ef014227cc18689e9066a286c66780e3171a280c4f68a168b53028402c805b00f201ec03e805721261d944938b110322083c1cd89ef0b52374c5bc86eb0be627dc32589f313d235f44128a1a8c9702840c8820f07361d944938b1113de192c356c3d70cf70cc418289ea8c97016402d807900f601f402b90930142064410785a91ba62de4375839b12ea3d9411e45f38142) (q (ReplayFast.packedGroup 6 0x18ec5e6877b038123462df88d0965b11dc32b4b279e9e337c8de48d18ed6234449f8f06963b08741ef833082fb24cc3f5892716220f840be84308bff3f0c62587c90e0217fa58dc81901d52c5e1df917a86df0dbc6fa4b0d89421a6c62d873d01fa15e20f2c357060a24a4431832312661fac4938b110066246c6b084f301660792584c35707c62c043098be49603254c3f58e1a95ff2b242c1857f146243ec557431195be08fc2128feb0622218c4948b09219d0c4611f8feb15a61094884831115c20d7470f892910c623b40fe85b707763a341948da50cb50c4621287bd062214b45714a7b8b0a2aba21bc40b081a006421b80652229290e1828e7a943f2e145ae456d8abe46dc8ab86af0c6e0bfc0e1856c9437160c5644a198602236250bc92716222df449489e9042200fa509ca4b02d629324efc9df0d9506a60d483e718a5283e1f1872c9417354465785a88e6b0eec49f88651faa0d7c4778b070c7625143f586890cae1cd4624847703fe07dc32588551d9a132a503c0b3066524ae143892a94071b247c8874c93ff0c141f18ef293fb205c2ee85e10be603ac73d49fb9aca413a4fbc5df16fa22643cd903b011a16740c2852493e702d40a7812e826304c440f85f293e3148430f49ef96fa226476f49eb827e0e7a4f3cd51207617ca4f1c22703dd277e27580188a43148c29049dd834227e24edcfc90ae1275e6188bb5189d107616c841c93a7104c4ba49cf909a17ca4e5c1671785271e36d8e5680b30c0434e80590cf1270e6c68d7f152926fe2518d06823f036c644811e92af037c4ab467f96061284302867e93771d64184830b0cb6003c8ed49b786ca07f45c18e1e92af0de44ab49b58a0221722a8c3bb06523a3419080cd0cb61d5423a855093672ef456149b18d361c1c05090228bff17fc7e148518c7607f4182834d0642249401788630dbe2142366d09b0aae157436680188a8301d417f82810a8242da459c7b7116526be7e3879893571be43cc49a78b2a334a0e0c5c7107e087a076c1c101da046a4d0ce0f16062da434d87091ab9229e4538c0c847b026404b8055004208f24cec0fd1dfd26661e784ca8b03026c386915a8a4316a46f544f7894e464a138c2710f810da666a84f70a4216042718368931f204c279495f9912046a24bcb7f092d255652d808b1509198e1a883050dee1be449f893910de1f9c5be87650b06271433286630b8e315444e8819017a03aa49ac2a1122f057c38b490b95ca29941a88a7a920f3fac4b74901811e1e0a09bc143012e3a541cf828d026e0f5247ccaed15b62de457148e995d6310c56b40e181ee03847e842d385a6226a2dec5a30b3e1d7c2de84f2918f36045278d6b14f9199e33985c686970d2c3dc886f0ccd028e32584ca80e316a42654005800a028a026c04d00e122d60268b009163013467548af809a36223d3c005009a1e9a44ac005009a23a2447c005009a3ab229dc005009a14ea0c5c005009a062a43bc04d000a3fda43ac04d000a382a438c04d000a4502428c00523591496002804d0a49210e0268005163920e6002804d1b5520de026800523291cb6002804d0e5920ae026800512012096002804d1169201602680052231200602688428ffb001402689fc8ff7001402689168ff301340028efc8fef00140268e028553001402682a88feb0134002882a8fe30134765414d800a01340a647e3809a454a3f0c00520951f7e0268ddc8fbb01340028ef88ccf00140268666878b01341e247db809a231a3ecc005206d0da6002804d06d11f5e02680051c111f5602680051ac51f4e02680051fe51f06002804d1b291ee6026800518651eae0028eaa8f2300140268ee68ef301347f4476d800a01347bf4761800a01346c2475f800a372a39cc00519fd1cd6002804d1ce11c6602680051b351c5e0268b0c8e23001470346e1800a01346c546db800a1f7a007c005001d1b6600287dc8d5b00143eb467b800a01346d74673800a1f6a325c0050fa917ce002804d15fd171e002804d100916a6026800510011656002804d0fc514fe002804d0ff50226002804d0111143602687e08a0301343fe4063809a018a279c04d0ff1138e0268b1a899701343fa44c5809a00143fb4451809a2c9a20dca431b9e292220cceef0a1a15021f7ca4f15ae2bac572914515be313477043378e023d0438b8d1686232b246fe8ade85a7454454842478d42131209ac6cf0a7e143a03ec07d2355031e0df80f5023900fe026800510f60c3424b89bd07da32a475e8ee50a62362c04480bd0176214c45d8c6707260a5c709403d87160e4c0a88df680771d9c6644039839634042af905d131e4792002c0050072271c1f789ae8073001401c89d7007e273c2c189a7007a375c6c040058072275c01f89cf018e249c5888005138e160c4d38dd70269001600289ab018e24bc3f4803b135d031e12389ab05a6271c002c039000a26ec01f89cf06021f3c2af8e4f21a6070c06389a10c6d0b4e12389ab05a6275a123c24713ae1a544e5424793ae091c3b24039935e276c00289bb007e273c01c89ab083610644eb89bf08360cdc188441b800a26ec01c89ab007e273c4eb835107d226ca188c0391356275c4ed841b16b61f041884039937e275c4ed8365007239cc2bf831193be0c444e3403993ae0d944df8699125e) (ReplayFast.packedGroup 6 0x2a645608ac50f7a0f5c15e8a7306ae0b565608ac31f822e9c5ad42bd80f62a6456087bd081e2a1c155c0b314b9081e56086950d0e291433e8abc83ab151c0ea82070556291403d8a9915820dac3de86eb0bb63f0465f868f05790aae16a8a730bb61bac03d8a9915821ef45c8879d129a1f9c15585408ad70eec396830510751506560807b15321ef455e90dd09232d9c56042d580f62a6456087bd0dd6176c7e081d3197e2ddc1178a0921a50af61558abc83ab0b8c86f407b80f61f3c15e8725158607542db862f00f6176c16a8207840e2b1216ac07b057a2b0c0ea85b70bfe074c3e786eb15821ed42b582d5197d10fe17181a10a8e00620eac07b057a1c9c3e78ac1087e1ed4562870f0e1a455c00c81d500ca25ca21fc5ff03a601ec15e87250e4e1b443e78ac112de0b5431c87410c6e01947f742d580f62b040e190d316ed0af616a8aa90d4e29145b282bd0b6e2b0c16a8aa90d4e1f3c5608a5d087e24a45cc8007150e15b47e48ac507921ed46458541011d10fe5618ac114ba0b5455486a7148a0d943e78490857b2b0c5608a5d05aa2aa43538a4506ca1f3c21f82bd09232d6c2b68ac4857b2b0c52e8929000e2a1c21f8ac30bfe2b0452e82d515521a9c52283650abe1f3c03d86eb057a46a4317443f85aa2aa43538b6514890b565618ac115761a4c03d86eb0c22074c2ff82d5158a1ed45ad8cbf125e249c59b8b7d087e2af437f8b7f157d10fe5a8818d0f6a1a4c31d886b084e1f5a16ac07b0e0e1c0455e82d5157d10366548eb301ca11421e9c3051d790b560e987cf00f62b0416a8b5b158a17e438685aa85ab190c2ff81d300f61bac5608a5d0c2224a44978927000e2cdc5be8a87211a19ac24882bd0f6a32fc663818d05961f5a14ac799058e103203dcac30bfe1f3c3088ac1157610fc14a8aa900f62afc31e89350f6a17f4562407b94ba2b0c16a8abb087e18a44948007150e0f4c4cc839d1a2a1b1c03d839e9333297416a8ac3087e18a44948b990bfe2b041e98007150e192456287b51d0e23b43e7861112fe1b444a487850f0607242298301148a1ca67718916852b10fc1e98ac30bfe074c3e782d515822974308897f0abe393c52281fd052a24a449788ed1732001c3f490f3150e2afc3248ac50f6a3b8c74387291332114c173824917061b4464f89170f052e0e68a8747073a1a6c55e821914e640c44e1c07b0d8d26662af87cf0392070c4a480191a2601dc270896c8e531f3c17c8ed51386426a324c7cf0f5e482468b429595860b5452e8ac1052a2e0a21fcac10d261a545548e4f14890f4e56182d514ba0f4c2ae8ff9150e001c494843f0c53074c5608b5b170510fe1e9855f15520b545608699148a3bec5eb43d3874e0f4c3688abb05aa2b0421f8a451df6393c5f1443f958617fc0e982d51582297434a81fd1d2224fc5c3878487a70e9c56185ff03a61f3c16a8ac10e8e1d34342844905f2345c56287b5173a16dc31c407b850e0a0403d801909c23e2c1e9440d8d6e1ae432484fb0a52266426d42d583a60f5c52e8611158210345628ac31f861ed416a85571baa10f45398a8719b6001c436894b138a3af444742d58f9e2b042068ac515861ed47e182d507ae2974308909b0e9e1b443428b5b1252249c5cc8b7d16221ca45a883fd14e60c147728d3d111d10f61ff8628881b1f342fe42d585aa10f421f840d0ca510fe21e8ac505aa297456083010aae157c52280191552100434c8ac3150e1ed4136443d887a0b548f2443d887a10fc31b4b878f6a2e0e8368ac496ff18f449acac103a61d9449488ed157631245cc897f157e240462189351e912d9656086951575275e36e84e2938707244a448fb874e2e7242dc5851551206e2c18a2a8d1b34340b246198c76109c42141d3958229741b0836506a20d9c5228a2b14e6074c54c431d8cb20c743c243d9a3ca372219dc30122bd0af62968ac48483075c187833082fb11d476e417b95722b042bf8aa915722b042c190fb145502ce56080b3158a0e0c4e1842522ca051c65383a906c212dc5d6813102f610c2098c3a9060e224c448886510f60c8c1c5833b0592061c05a814f026105ee56080b3158a0e0c21291651386051c5d68ca707520d840c0861902f6224421782c3111d05ee1d4830710c621ec191838b0676043c164814c828f0ea41838361129a252c4a988650fce21ec3f58c2f06461d941c5833b086200cc217824502aa0af40bd88fa81670e0c05985db10b617e455c41058d1e2af2059c3a9060e0e0c560836113ae2d9453983d9028e24a4493893302fa218c58887eb185e0c8c6728c4f006610bc15f82410166041440d4147834a2b041b087650c321a1455c87c90c6e157c554868d0d32161455e8a45028e28aa5b2c9d7034a0e0c56083611586001c49487650c322ae43e486370aae157c74e8aa90f5e1a343838abc8c33186442d49d787062b041b08f6f1572216c2ed8583145615dc6e480e313ae29ca42dcac10f8e2a1c1b0842510b6160c3b2857f14562aa45b2886116fa12dc562832f0e1e383c5bbcabd16cf1a1c55d4b6595822aec8128687014a2af242dca871252001c561481b81d60bb442d881a96c72b0434a8687148a438455e45ff8bfe256a5afcabb01262b6a5a0c6ff0e952cfe0278265229608a400c80db01d90fee04483fa966b)))) (q (q (ReplayFast.packedGroup 6 0x383c55a4259812612e48d090af175e16c2121c2430196038c61c886f112610c40878c89146d090e575809309721d5459e832310c2218c58888910662246c2178431041e038c12181a50212294451b811d023609640f780ca8a8f05c40e8906b072a1b2221fc0930972151c27586c5074a07ac21f85768e5b024c5768a6b15b619dc59e45478b6a024c25c843f074a0a1c83d401b812612e42768b890b663f6c46185470502441c15b83a11d5e0b8c00d472782861c1238ecdfb0b6610f441946b9850e103c57a468f959a2a8c51a8a6715d60d7c359433f8f5a1a3c19f82e1209d1ac62b287e08d1f1ea4671904e8cfb024c00545bd8b7a16e42cf46638bc61ac231bc9cf04e5187618287e08c270a1c75c828b21fd16ae20e8f1d07411066144806508310f560ba83d4855734743c28a5f07762a6a0bdc02900560ca2051c4d909a2028a059c57f0b062adc0528a3881570d8475f407b90960f3c1398ed90d71002e0058ac28063138c7a3400b80623f0c625895b00162ae4560857f0b062aa45159065065d00c62d58ac100622a6452e8361158602ac55f8abb05562a1c1dd80b30f1a002c3e88ab90f8e25fc2e285c3161229cc03d8b631252249c3f38b9916fa1ee4582903d08d60f9436884cb0faa16a465f86f70dd62af48708eb916661b1c1818a030e921a6c5d840ab94ba2b0c0188a9907762b04059800b15721f1c35285ab161229cc55d8bc102f602ac52245ab80162ae45608583145615fc5548a5d158600c454c83bb06c202cc3e38c21173a2d94522817b014a29cc2d58663157916ae52e803115322b0c1dd8ac10166002c55c87c714e62e4458487ec8937140c3ef4491817a1b82215c21f03be003461b4313816e281a155c03115322b040058ab90f8e0aaa160c3dd0e7210ac40f84e305260c4a0eac3dd0f8e2c0430984b6807b09d401e40b38166297209fc00f105902ce5618ac100162ae456282c10afe2afc0188a991582002c55c87c701662a1c55485ab12522e6458286d10e02075455e869b141a052475c91b90cf2105c24d8fb9193604fa0eac00b15722b040188a990f8e2afc55485ab12522e646a1897f1956170c55d8e870a0221741b089330fd6218c47683bb0922075430e8c8c8bff0c2c33941d595762b040188a9906c207522d5cac100162ae40188a990f8e16ac342904d16ed0b060188a9907762b141608abd15762b040058ab900622a643e3868718822e6c2d542c18d4a00c454c8ac100162ae43e3870715762f040558a450afe0b047808aa8806317fc55e803105810dae0e985e30be50b562f291a70f2d04160fe9204806300c40cf85ff020a2af20e9c929124e2e645be84c50f2d00c62ed800b0bfe2af455c8ac106d62b147e1860f0a3e2aec01886950d26291455480a5103500c62ff8abd00162b0c5dd81d31582297455c897f0b560b5465f8929124e0b3c4768b99000e2df474388b31a862a1c28084e3122a17cc69d8a730062291487986fa86d717fc55e904f0e3a002c5618bbb14ba2b0455d8637000e0ec4494880b0b562914116836a8c6f17fc55e851d150d04160058ab9020a2b0209fcd15073e0e7409f8287140118a61eb843d0e26129c6ad8679041e1a147f246258a7e235a2ffcac314ba17fc5438007125218922ffc00b17762b0452e8ab912fe146c5628fc30c4a24a4497892717322cdc5be8d43011a2aec74388431a7617fa312c00b17762b045b385aa8bff29cc0058ab91582160c7828a2a8bfb0fcc7ad451b8f96146c827870f1c01146e3e5851a8b572b040e987648adb3a2c8088287209d0c563098c8a85bf059c00e42c180162ae4560857f16062aa215ecebd0fa504165b48dc680f7002c5608e1f02f62912005c07b1532002c5628a5d15862ef4059852d150d002e15e8a73020a002c6e48a2a80172b04005885a857b2b0c03d8a9907c62b041ab800b155225fc18a8ac116b61a4c55d400b80f62a64560897f05be2af40058a7306ae2b0c15e8ac517220b0418ac7e70ff22972160c2bd158a2b0c5608b6716b50af60828ac30bfe01ec5de855f15821f245fe85b7057a1c040478abb0d0e25ba15ec1050f9218dc0d285b70bfe01ec5de8a990f5e0f5c15e826680172aec0828ac30bfe074c560807b13660cac16f8abd09562a64308897f0d0e18ec3b28929125e249c4998b99166e2df43f5856d0f0a2e7436f86dd0b6e1c5c5fe8c2702b22c5c3e482c1158a109c1f383dd0b8e0224451885d191a002c0fe8a5c8017218c5cc88ed0aa2196c23e800b001a0c54230456d80f62b0c15e8a9885bf041458142078abe1f244d841d583fa1542082cac303a62b042fc8ac51f8201ec54c87bd03aa176c16f8685020a29cc5c88be51296254c5cc87eb040e0af61dd8a5c840f1e1421786d105ce1d24312874a820b0b7c8f282bd040e2b048218347148a08dc082420785be07542b9820715750b7e56181d3158217e45628fc100f62a643de85f723ca0af42ed876505aa24a45c891651732297458282df0a820a1c04745418e62272c1d242df8bf22b147e08ac11586074c03d8a990f7a1d944948b9914ba2c1436882bd23ca176c16a8b9122ca17dc0ea8347041e08dc16c8abd0e6215e465d8c9b16f62afa15ec5f923ca0b7c0ea85db057a2aec1b5cac10d2a1a1c3498a45157a3e2455442bd80f6) (q (ReplayFast.packedGroup 6 0xf0c1e086dd125224bc49384cb09e622ec59b8b11121e1d7c10d8d19179a14bc69e86fc833f05a428d89a118c905d628d8a5882d302bc28d8a9a82cf146c0578167153e02bc54d857f1bd22a5a0b3c093153612ec87e8aa5153a006c343816702d22fe20b6c04b1c7505a63308a9b18ca0d245378a9b242a03dc57c8dc921f6126482790a71339059e049801b21fa2a743438a9b09762a945fc832b1e5504e63e18958826f1d940038928826b0d6c53e8355154502be3e4918880ff1c0474d8aa300fe03dc2bc8dc9209e27ec0708adf177e293c8a78a670da2371456b407f8e02024c07b8579093a126474e87b1068e413c16c81348077299c183801b0f661c0474d8aeb142a024c03f8d7b0f0e24e444c893f10ca01f446f889115462b344c9800b146a00ec347835f036a3f5429985db07b62f4c21a8c3b06d2166c2b18ad7127a07dc176867310b101fe3e4833680fb024c00d8b99000e2a4429681371af61e1a01dce9b0126002c3d890110f520f5c54887c90d1d004600887b30b4a337c82740118022006c03e803b00fe004400d807d027200ee047803b19a214b420980930016026c66f870f0a821f2c808826b05b20a0c00f80af127e250407e80f70ae60d243f38905070205d44c98ae515ae2b7c5338aa3146a1af439a84cf15661214239407d802214b457580f71be500ee38389fb2021007e04782aa8023104c1a38011046e05a2008c41306820d241a3820f0126002c00d801f03da348411383a500760e9c04c819b2022169429686eb00fa1ecc0088ad71af6293c53381fd07dd007e00f8413068e05b411d401f88260d041a380930136025c66f90a71c5e0b8416c9011073a0e9422381670702326c00f80db01262be42fc805512e2176425f8570833b2bac5728ad7142a46720ccccd1020224a440186b7149a2b5462f8a6483232bac5728b4b15ad05b682790d50a5a43f4209834106ee0d1c117834907060cac049800b00364044375870d003205e403e808f055624fc3f38175142a05b20bac765132205ce3438afe80fb2b6403e8ae082db43f4049800b0f1a006c5758ae515ae451456f8aa3159a35ec51a8785169606d44a08267120a0b1c16b83fa82d31c1c09cd04f2021004666881011fd624a44978b99166e19b45708011159101fe07f915880770e7416f83a48037006c8bc80932101006e00d8fc30e0200ea03ec6eb15d60f441a083470f660d2444f403b807604e400d807d1f862cc4827403b803601fc01d807d02c7270c364413980363f0c3d8801b00fe1b1c03e86c9050e3f0c20b8fad003101fe00d807d1f8601fc3d98b26826f183463490fc80ff006c005876b0da201f47e1875300fe0cac209901101ba1ae472640dda28e2baa03fc01b00161dac575807d1f8601fc2968b1f0afe10ba03fc01b00161dac53f8ad915d63f04352875515c201fc06e823f06b208640808c8316f2249c29782cf0dfa2c4448a83350312022206ec01b00161dac575894900fa3f0c7e086a514a204dc552835707be0f8406e8c8316f214bc4d340dd803601f47e183d7041e058a03fc01b00161dac5758ae10d0e29fc4a4803b00fa3f0c3aa8fe714a201fc09b8aa506ae43744938b110666038c0b48415082e35e409c80dd019505a600d807d1f86058e59387b10e76470482741378f96100c1e583010c92141a03fc01b00161dac53f8aeb00fa3f0c3aa820f18d22a941ab8b1521b900ee00d800b0ed62bac03e8fc30eaa1d4c010828913a62d540568975026a143c53f85350da20f5c2018aa506ae01fc6e183a7083223940b68a6900762b648a384c315c21a1c86e809d124e07c45888bf303dd01fe00d800b0ed601f47e189d314fe25d45aa80210512143c09a80ad0a6a006c7e1807d080606640b481630076002c3b58aeb154a0d5c1eb86d10eaa1d4c56c807f0e660a2c570868721ba24a449388ed1622196419881f1041e07ba03fc01b1e9e3f0a01dc7b30c6a43f200dc0930972006c0a1803b212e0a2403f86cf12ca02b459584eb087a444c210407f812612e4393801a8077024c25c801b028600ec38288c2807713b404984b90036050c09e8077007616b4382893a8077024c25c801b027a169c4a481ce8037006c04984b9007624641cf83a31b860a04338807f1746006203fc1a1033a16d40b980ca8077024c25c843f04861d9c03f8d4715da0e9c53581370322151c0ba803b04b22b6c0f88677013904de04984b9087e090c3b3807f1936351c1ca90e71bf61b144b080190342067c09b46c59bf6439c049876714d62a9c576858b00761b1403b81710196038c0cf8019050e0e941eb8c3910e624cc86c867716bd1b1614082b70d910e5604982430ece29ac25c843f00fe351c1ca8aed074e1d541ea80650e5a0a0474a8adb019a1b2c1eb8677019613ac3b280e320c2249c00c8b1112c2246c01d407f81263fe403f84e521122d542e690b2872b024c121876715da12e48b683c900fe1c7485c908884872bac1ca8aa504860d84534424381260e546a38242872b10fc04984b907923fe42728b551fb642ca121c43f012612e412189610a8e1b14065817103a241ac1ca841113bd1b1604984b9087e03f42a3cb55234213ac8894243954a29a457583a7087e024c25c90ed14fe151c121819102ea2b6412c81f1013a1a1c3498ae1085f) (ReplayFast.packedGroup 6 0x289a0e7c5b50015067e52c836d1442360c7958e5902e7297c52c836d1442360c79590fb1b7505a65348aeb06c22a920b3c0f706ee0d0a0a4c7730f3504e607e8346800726f4001894a826b11d47ee412384ca0de402940bf98520ba2049c46b207616a203ec59b0b42061c05f407594d216ec52f403b8e0204d403e8149164e0e0c01d8139047e01d40578167084a43f400d809300161a94795812302d224a43b2819f0d0e11b40b98990833f02bc03a803b00fa04d45648b810afe2abc0b9d095065d05a62128f2b0126002c5cc817302d22b245f38a6282e729545f38a7482d31094049800b17320aac431878d0d4a05a43c385bb0b8216fc4c6898314be1b7c5948305009a13cc48a817282d32e6447684250126002c3c686a5074e0eec69583bf077a25ac63986dd0d0e0134279891502e60c3c00281690fc61ec47898fff1e62296a0b9c6870eca249c588892f166e22ec58e875f04363464641852f0df9048e2128f2b21fa006c4cb8acf15b22b8453f8a690d0e18ec18287651252249c49988ed10c622e445d89e116221fac7f08565163a01fc1dc82430fbe160c27e85030cb607dc3af86ad104221644fe82ed0b7a30d4097407f8aca0c1404e81f70ebe216464681b3036a1f8203ec03b027201d40578167084a43f400d809300161a9403e8f791e5601fc4cb8a9315b22b8453f890914d20ea4343863b0eca0274494892703ee21ec45d8b110ebe0e2c58e8d2680ff1094795807f21fa006c049800b22ba0a042dd8b7510da224449f88650afe05bc5468a7914c62e045578c4f0fe6048c618416f884a3cac87e801b22ba2e747bc868708da2a2c1478a77132244fc62782670247033407181a5024501fe87e8acf158e2b2414086871c7d01f6352823f084a43f400d8093001601f44cb8a93159e2b645708a69060e0ea4343863b06c22cf43b28929126623b4431887b117627843f58fe1185e15940fb875f0c96213c42c880f22c632340da8e5480fb1094049800b22ba0a04494807d0b7626345648a5f0d0e36e203ec07f158e01f452f407f884a160c03f8ad314c228bc1b090fb08da2e7203fc4250afe01f451090fb14b501f6212836102e62e7201dc139047e01d40578167084a43f400d87010126002c5668aeb15ae35ec50a8a6700fa22440b78cd902922a4403f803a82df109450a8787127e21945338adf0c76264c53e8f2b060a21a444e81f703fe067c3af81b31329052609c870120221ae482741398e0205240b78f6500ea059c0578093039e109400d825914ce29a452b8feb1b0604e212cc42521fa030c8c1893f10ca1f9c0f68ad7072e2a420f6cfeb219d030e5758a9315b2030c52841cf8126002c057816700ea109487e81cf0b762bac5498ad914a2030c53441cf959a2b3c5448a4714be3fac136416f829204d485041498e02413c3d8814902de338400c416f80ea04d40b384250e02127429e85370d461b2c3a582a70b010526827857480eb04d4380809300ea02b475c8b21209e407c0e790111a4630f203ac13502921c04364809302de300c16c81ed00ea3ee463f869d04b208e2144c863084a0a045498ad914a224dc53442819732024c005915d13522a241c78a5e84b3413c78487b082df02bc0b3842521fa024c57b8bf51c7a1a140b78aeb15ae2a446bd8a4f108e24fc43283cc82df109487e8093001643c40b789291732218c8ae9183135226345448a4719ce297a0b7d0fd219d04d604986e704b204d45e28733051638f46018b52826b09644a4814b0dce1b9436880af02ce109487e801b0e02024c005813502de2b345758ad715be35ec140863b127e24e44a288650fd60a240cf82d28513096403f8a9082df024c14480f70af23ee43678c030572372406f860b1f9a12a40b785708573127474e83468513052c21290fd0036024c0058289050224fc49c87e705be29b454582b915190b7e3f38865084a0eac19b8f791e56223444d876505be31cc56986511d190cde049800b0ac615943ad83ab020610947958b6b0eca040416f8ad314f21f8453142df8d0a024c23686871f5e3cc4264828f0c4609ac28742898206109487e801b132e2a4c56c8ae114fe1a1c31d830d21ba24a4534886313c222ec1d486b0826b02bc1048093001602bc0b386d104b20a2409a8cd9084a43f400d85bb05be00ec54842df8b0628c4517868712de0d8460e4289884a43f45668acf158e2b2451682810d0e0db465942099be62baa09ac42521fa024c00581350412288c484901b0b0622445488f6d14f904d6212813521fa0a244c88df3050224fc3f382cf8eca1a1c5c04289959a2bac54886b314690a067ab8d1d15110966057870101262c845938733039e09643058f230aea15dc4d68bbf09462d5464442598e022c847ff8f650031090e1ab86870eca24a44768fdd0c76196449987eb124e2c4445c830518be07dc0ff88bb13c22c742b2875f0d5a208442c84f305da16e42c184f9186a27f4113c12f0b3d073e30990e2833f29f42b185650eb6264c2128a1514ce3cac1a989e50fc207dc0ff81b502eb1d7c4ca4169a09e1e94692416782ce146c5514167815e024c352801b02ce05a428d8a9d154a43f425d8175033e2a7c34381cf0e0240442b6904f074e1ae46c18b9c839f1a1c31d89770126002c3c68a6f15e20c145ce896f0eca))) (q (q (ReplayFast.packedGroup 6 0xa9c5668aeb14ce006c1a4830104d21b4407483150dca25240e280df07461acc864879b074e0ec44a58a91203614cc06c46b38bb6177c29985410d332eac2b843159e56231c1a782db21120a9c566865115d60d2418082691566299c4c9801b05721b44074890b1c861a3c47588f111de2df44a0818b062a1e5a347c9c10cba1a1434481f115be098c8298229045a129480f842381b6031a16dcf2b118e0d3c1a4830104d21f3c77d82b7a2be02be15b806503961f3c31686c10c7201dc3748ff903421c9406f80af084615c416d91268ca30d24463834f1e560c0423a86510f9e072c8af82b70c5a019435f807681e3414c07885768cff1a745fb8b468ca33cac32886718a364222328c34f08ea0d244638f2b060209a4575801b159a1b44074865100761b944a482a7038a037c1d185710b6e14cc3c185df1be109a602786a1134a0ad413446519e562acc25984ad0a360d3c5758e431216299c15c86d1118e3cac1a482a70ede05dc47b894b18a22b7c34e905317ee32dc25280f1003215dc06385db01b61e5c1148b8a869f03a46a4834f14cd139600c8ffd21fd0c760fb882482ef23b45cc831c81b304f46e1817701b212e4005443781e2414a17dc0f50d750ade17d82b711b10e8e1eb83ed089a3fe454842f5897e1b1a0c3c4e5097e141c2a040e981d219c41698a7d1a92231c79583490602457c88740e994fa0ae452a8d49118e3cac1d3868f06021a7453c863b0d3229d41d187cf07ae0bd4153801b14fe1ed421b85b701d21e1c3f68ff912721be47bc8a6d16fa21e444d8149071a061c2cc888e886f1f3c0e58a55086e176c7fd443794fa1ed41eb879b0cfe252c1ff865085eb352479581cb05ea455c4c48557086e4712358c57f05a51a3e4638f2b060229f452a8d49003629fc34c8a750746072c3e7872307ae262421e82a714da1ed43478007129645fc3cd46998ce20b4c2bf8a7c8d1f0e9c53e85b700ca29fc3a487b519dd19fe8f286328cef060438846719e56231c53e8d4906921a8420f804f060209a40f4867085c3107c350830105c20dec38482508ce3013c264811e8ca3001c53646498d420c0404d85551f7a0dea31bc1bf21a518d609e800a86cb0d94079462394fe00445494013a31a004a310c5370a75184e0c9863089d700648698e3689cb139427580768027004c00c460f8386434a306c2f905c21d32305cff91fea1114734460585f20b743a646018f9e355c3a8843d13a917d62ab85070c6917c60a1839e8bdf072c27686328afb0fcc2d4434f869e28d2094c87d129a0e341c5812b02521aa413784cb0f3e179c2d4450989da15da146c1c90bae114c31983d7185503860708dc883373f2c14684a5032e066c2be41238602048c28442c7858e18da2ecc3fd02c9174e1828a91002229f22e8c76f198e1bd42e7c395175a17ca2e6caa314ce1dbc4c98799175a173437586f5035a132c2d891d88b9b1dbc1ca87910f31172e29784bb003116e61b18a3484e31dbc3cf8f851296158c43d838d04e20e2a2daca6714fa3cac79d45b38ebe13ca0d6c1b3035a01c22d8ca6715e238845e48a4e8b4b16bc52f87c90b4a1c1c8c245af8b4a1c1c533857f1c1e296a2d2c03b14ce298c53086870a36296433e8a650eea16c453485af0f86023c2d245b18a36067c53345af94ca299c531868714b229a40cf87c322ba32cc62145ad8c860afc82c45a78c861bbc5b945a592de14b403a459195f626fa205cd491df6231a17ac8c70f9a102c17a83491d4a352224fc0ff218505c61b3830f000e28da08ec37908ae05c408e427f860e3c62102c23504fd03b6749849f009e157c3c982fd167e0ad4102874b01b603b486944f78d3a08bc27b458b94b205cc7958d8306ce396451341c7838e13ac318434d8ece2142026c76b009900be1a6802e80030c24000407d8eb601f22c0cf8f165d15b68338ad685e742241794163815a058a2a3c58b0c1d00762c5801c89df162c277400b8b66002a2a0c5ad001514ee2d8800a8a6f425c00544e789ce002a29ac5d1001514ce2e9800a827b04f400541438286002a297c6050015143e2fa800a8a0f17c400544ed8bde002a275c5cf001513962e6800a8987172c00544bf89d6002a25dc601001512e6276800a88d7139400544478f8a10ba21fc01b1a8510be1dd842180361e1a20cc01b1841105e01487a683cb1f1c0f240e98a2603a220ac7690fe90d2e1f1834a88271ed42c840018002200203ec75500f90aae3b582aa87a70d441e944038ee2279a1fdc7bf16110fbe3a9862087c31dbc29d418b8ece062a1efccf310e90f6e3b58d4e87a31dc450543cd8cfe36da13dc7cf04f509f63b5827c877b42c453343ab851626e21b7c69906dd0e8e1b08bf0872f1dc46a843958f7e11aa1c7c7bd21210656350819486db00b440242518d3e09421b4c02b0fc50d6e8f290c486b310147c643578d36247a1aac065235d0d4e3848a0c85af1dd416b43438d4241ca19bcb0d1d4d077615181dc819312ac0644045807601120a2c14515ad0c3e5ff8a9085bf363c56f42d9983a299a169d1bf15650ae68858ad6854f431c576428f9dae2baa145cd6915d90a064c88ad684cf35bc52740f381e6293a12cd0d3179105ce0b983611536096463241679fae27740b342658b5e002a12ccf2b1b0605cc1b0836721f6) (ReplayFast.packedGroup 6 0xd9c51c81cb1f3a0f6233cc6ad102e17cc0758a4283cf086c13b81e68ca307dc19045dd83fe0edc43441eb8bba07aa312cc910cb1029e58780a683f70f8c3b88929124e22ec31d86248057178c2f2802a805b18f436b81fb0cb100ae04481ad10ba10ca014c02d005200ac79c896a8c87142c6634637860e0ea47328c2e8c5b1ef48b98a8d14c61f4c3cc82c3027518963de8b7d16220e5c15e45ff8d3a280a2f6c1430a1e14ea2f0c04f12bd13c67eb840f07b1099627882648b172a8c1af8e21146a3964527457b89da15d2219c433118a10c2250c1e1043d0256250809523ca2c0a2b4c2c71e2d15860fe8da28aa7143c00c4539860e0ebc0aa83228a270c242ff447385ee2f72238c3070ebe1f0442788a509e5115e0fb875f0db2216440a8c8d036611c215fc2bf138d113631285ec889702246c844419f7628d21d1cac70d262aaa1b0c0c91659002e235800b01b303640a18704869f46c452d433b86c2162a033c0670cbd0ce60058ded0a750b863aa875b0b410ae60e5862c80d73fe4719806a856f0ff40e591c71cce18b417f8e39226d0ace4ec8b0515dd0a9e5768b3d0652318c07c830503e2294c4f18a8084df1dc42ef8cbe847b0c4c06a41eb8bc217ca0cdcfb10a221d8a096c50d11a901ce25f8540804300844bc8b5500e613ba092c6bd0d6e1bcc26d40e984c2098c350805281b304f416d89790a6d032e795851b05c2231c795830101d20adc06c834f06920a9c092801b15d6066c56f80cb06763bec1d382b901a2426c2ae85571ff2020c16d84ed2175020e55986890c76299c548800711ee234c43683d7060a264c08180f5025a21f444e81eb01061be432841eb8ac6040c0f58179213e00620f5c4510b8e2c6c19c412d94ce2a4400388f711a621b44c990bf006e04ac13586510d961be427785c708b2206422880eb067103d62b2812d10fd034677d833b06021c1438181eb0bf61004063857b20ba417c159823d0e56098a065c2b706923cac463834f01b20b84092819b15be2bac00d86a5054e2acc1808a67132603a4566908901ea09bc34282b90c76198c13d807101a206fc0658d3b0be6138c74386df03fe3162065c0d905b60adc5758a67069e252c0038a91015a322429b80db01950b6e25c86c6839b2f3c68c848d091e192c05884b915f611ca0dfc3f30df208744d740d1887e24e45be80d107e626aa068c43f12722df469d83050c7624fc44e886511de17141e1814b0cc617cc29f81bf1e260c9c0688566837f21343528e6305a62a441f681cc80e3006c31d866315d60c144c985bb0bbe4344038805d07861aac64e893f12721be444e8b7d0aca158c69d88b50be611440fb87ff109a09da038c5df0c7609ec33181bf127e253413e8d3b207601c20dfc63b04f623bc0df86df03fe19620dfc3050c762274868850109e606fc429875f0df209dc0fb821b100d09ee4598afd189106fe2ef8c990f2e06fc4a6426f860209bc3a541bf98e218ec34486dd113a34642d940f5a1122b3457586eb0e0a1c0c34781bf01ea2a4421e844d074e09ec0d181430b76177c64e427ba1122b3457585db0a5e16ec64e426f95d60c045338bb104de01cc2a9827b15221a3c375896c84f70c0421e896d0e0a1cbc2b4426f9762158439786c683370c0434e826f02ef31fc0de8d9f1681049615382b701b20d3c4638f2b069245140bb826f159a0494575827b03361bac869870b193203d420085cb0745066e79588c702ee049434e82db087a421404b8cb503350b6e253867884f709bc34e8301037e434c4e4874b2316112c220827b0a7243bc2a38537073d09ee34e80f0824b0d2479588c7069e03640bb826f056e451415382e101d22a4409289c90c6e09ea092c3ed159a1a741808a670f662bac34783b111ce434486486eb024a176c3a58b610cf209942898d9e84f70d2479588c7069e03640bb826f0d3a0b84180856120be115a137c69d06023bec7d0827b21a607ac5ca4177854e242c3b782b71e5645140748a67060a0d3c56f86170c8605dc54882db0d1e001c1d887b320de1edc4a581cb1672176c31985b70f1223fc4a08939120a21e435a86b7180e14a413787d685b70adc5754177856e2bac15388c71e560c0406c834f02ee1ecc83781cb1df610f41ff87410d9905de15382b70c2e2b7c8a2890b05c22acc53380e915ae190c3b7868902ee23dc4a582db21190b864638f2b06020adc53380d9069e03a404c86a105c2107c02d837b1d1e2f7c1128ec30f661f2c1538aeb1fb21b2430b868f073a2a42347c0071f310bee0df82fa8ce32f7c48e466d9a32194432286728ca33464336866b043a1ff2324c75f1cbe19ca205ceb9002d0e8e0a181a286a33ae405686c7097e12e4235843d00320cb67fc89ea862b10fc2e28c8e85eb1c4c17a42518d3a355a04cc2510132192216dc32d0f310b4e3638b3308d601da00bd1e5002d0ade07483511e560adc12e840a856f231c795830101d20d441a78a5f0afe0b4c350841f12ae343c2648e8f06f607a404b81c59912036c82440d9869e03a44638f2b06920c0413480d906a2071452f840b0f9e0ada0e2c0d9118e3cac1a78349060209a435840d99e56231c1a78349060209a415c86d115662bac32882db159a036433e803b1216390c3388d1d127e23bc34740d99e56231c1a782db2112)) (q (ReplayFast.packedGroup 6 0x1bfc2a58fa114be01d42ef807b0d261a7c52d407b80361d945ce892712622df447189bd0c3e055c3bc402d8036298451d8e1f124e2c445be8929173223b434a81d914aa29ac4b58a6901ae00b452c91c3207a2f947f88799175a309c2ed86eb030e25bc3c283890b6e457429d813d03ea32143d884e30b9e01ec15d86d883eb38444a48162830f006c3758b1116fa1984368808f0da61b74265890f0df60aec75e8f7905a614cc039402d8036035c5308a3b1c3e249c5be892f0fd224a45cc88ed0d2a076452a8a6b12d629a4330842503b625bc3c285b7074e057c0c390b514be295c2e18d3b078a0a84016920514ca1f4c37f83d706a2252409e86350d860e820c3c01b14d2298470f892917321e141d3869512de249c5888b7d11da25ac33086110f9e1ec43ac8e110c7a3b9475e86ff0fa60f5c1f68a5706a22ccc2f88949030e00640e48ed483b7006c5888b7d14aa298453486610da2023c36986ff06a2295c7bc83ed1dca0af206bc01b14c228ec70f892716fa24a45cc88ed0d2a0764535896b14d2198406b8a592386039c81e840f072e0e6c5d68c271a1e005c52d82bb0fa616a431e8c490995035e00d8a611476387c49787e912522e64476869503b22954535896b14d2109406b896f0f0a16dc03a85bf0b820d5c52d81db05220a841d9802d00d20a74106865f14ae29941078d6d03de11d437f90331442036c2b841db8036076c1e240d7803610945308a3b1c3e24c4471892716fa1a540ec8a5514d625ac534808f0dbe1b7406b8b9d03ea42d452f87790bbe34ec0ab8231a07615fc4f841f58dfe1b44212896b14d21f3c3d38a5b073607d41da8a570b0a102c51041f580361de40edc585142d035e00d86d1147629544b58a690b6e1e0403a85c106ae13cc52d88130736161451080d7142e102c11841d994c207643498a5b161a297c2c18dd71441076600d873514b229ac530896b14d21d94494892711da2e64401903d03ea08fc8708a651c22023c4808f49188232140af84cb06d20f3c00681db03b2226c09285930d7907d639a8a5914d62984330825d216a297c174840f063e36ec00d8a690eca24a45cc88b312d640f44b785c509e6228c3c283a70b6e28ec47684ab0d3633c40fa807b0dfe3e1c5088d4b00e501ee00d8a690eca24a45cc903d116625ac4b785c50996138c4938b7d072a200c4768a6507321c4c2e8879107ca01ea18fca690da2023c75c82f501b21bfc18f80192342074416982db0085103e00d8765124e2df452f83951262238c4948b9914d201d42ef826f172627b45ce903b089610a423f425d80361d944948b9911da249c39a8a6b14c225ac53486110f5a25bc3c283a722ba103c3d88e110dfe09747b28b330be2061c00c440f82be29a48ae8a59207a2df44b585bf09960e6c44b90d300320aec11b840f07c240cc077802114c91eb600d861114d229ac530873514b21d944948b99207a249c4b586d1011e1b4c36e86ff0f6e0bd418f87ad0e2e2e748c383a701b20e7a3d6c01b14d2052c61382d30f59041e2af869b020d1ede00d8b7d14b229ac33083970736225c00c82bb1d721f4c3d6c3dd14ad1cd653083e914761a5400d876512522e64476842514d629844b58a6914761eb485a8a5f05d222cc1fe87b712de1e1468e85c5074e0f141cf802d027a1cd453247b7803629a4368808f0dfe0d440b1807511f640c23d6c01b14d21eb44b785b706ae1ea23d8c15f0cb23214150871686af1a6c88e913b00a2434c1ab8d030f5f0be400c47ad8f9e29a4368808f0dfe1e9c3d4c9a31c8e0d3a3d3c55f0d361d1a340c01b0d011e961e081ff1d211e767828a2e8c33006c30c478d83ee22d23bacf0514691a36346903081332c2c13480988ee728b47828a8880b31c1c3e580588ee31bfc1a843d98f9e072c82a83d88edf006c1918bd10f111dae1808e4f0f9e0dcc20380e9045639f48f28f228ed309a435347678f9e0ff43538e4f06020dcc60b8355080e0dc473e45d3860e174a3b1c3fd152109a6180837904d11d561e081ff18b91d4e6e487328e6f006c37c87368d8b006c0a586ab078625242768b9d01b21b123a6c01b07862e740ae8b3c8e83169486d830700222a2a39dc53b0e7304f439ac94901b11cce276855f17fa18c429d87cf23211cbe2af8bfd0c7222fc8f246538f9e0c041b9840701d21c1411586532135104e00d8a550196157c5348a6b0f6a184427691d5038e470c4a48799111e1bac77282d31ef106ee3e786a70602393c36889490dd61c140dd8412856329f45768aeb1326142c41b8aa281431f24383803b0d36157c050874f0e8e455c1588c130c5d041600d83d3020a28f2396c4ed16051c461e587108e57006c54e8ad9011e2c12393c7cf06020dcc20382588e4b05fc229472383fa18f44768863005a196c661832508f60ebc4c788ce86eb22ec44d886d10c232a47b0832480730dd401c471d8d161a5c56f89a115651c4e3dd85e30de632fa174c2e914d507ae2b185650d5a19ec05181eb0b791c06280804b10ba38ea174ca570f760ba222ac70114c9101e0e1840708a91c4621e84528e1b04f4260470983e22f62380c36714651b662e580728d8b16dc29d407380e614ec0a180188d7f2efc2a0469f8d3e0f3235dd1b501e51ace51780a5155900fe4f489c71952039401f46b19226) (ReplayFast.packedGroup 6 0x7ee1cb83e10f220f945a841f5948e07be64c86eb1c1d07863e781d986ae04b47e4806505fe340c8698c0b16d1031600d86610eca25bc49485b70b7623b45cc800719e62c143c28415074e04145238a3f1482293437f87cf06ae0e6c01081970aea15dc31784a5018a15742458570832f1f3c90491e4820b006c4b785c10eca24a44768cf30b7e2e6474384f31146140442e88410996138c582892716222df449787e91172218c0fe8c5f001a48143ab87ab138a2f642f980b50bce11a465f4103816e00144cb828f14a2446c06e876500ce1d5c3ac87e50c7a190431f892908ea26dc37f8863193e03341d3815b032e040c55280c303f602ac5998a7f0996192c0678a3713b6372457c84a71a96151a081c0cd051e1d944938b7d125221ec5288425020a040a0cbc47b1bd22ad2082c01b074e0a3c3b2892716222df449787e9125222e4528866105220eb4034820d1526083c0f789db159e177c1378b9320760f5c0828a7f138a112c2958ed30b45041637f90310d060d1c8418197203d040e00d815b132e14042658853110a192c1e380b500820e4c3cc82c904e902de0028105016e023c08181c79bd2106a081c01b0dba1b7c33087651252249c49987e711da2e6443188b9000e2df43f586ab0052140427184cb10ba20a440e81c707761ee42178397112a0f5c1f285bb0be6147c2f38cbf0a56076451e8c8d0372040c1c0801283b3006c0fe8c63064227cc3ad85a2838f006c36f86dd0eca24a45cc86ab09e6228c280885d1082249c5888b7d125e1fa443188ed148200341e981da816f006c0828005132e0a3c528911b154a1d940618929125e249c4988933070623b443188b90fd22df447187eb072e03bc05b813d005a06cc03d85df046102de5528f4d016e43b2077c01b00be140c28284fd0cb63ce43ab86410c7e3aec2d08821016a19ca05bcaa514a20a3c36882910dae3d34794820d15ce0f5c10781ef0dfe1a0c79b80ee805b006c3b2892716fa0e5c49987eb125222e443188ed132e00b409e83b91652318c190865b016e053c0aa875b06120b84218859d08ba0f942f38666827b006c1cb89970fbe132c3c88f0f07c100b64cb807b0059041600d86d1000a198421281c70eca04f4494892f124e24c44768b9910c61fa45be8b1111c600a40ec808f0da61b7c36e80070d56041427181db147a28fc37f89c51d7202b40b187d30be608e41eb851f0a46179c00c81e1148e16ec30f8583115d078681991e503863e7c0d141db80361b7c3b2892917321aac36e850110ba0bbc27988a31082138c369892716222df449787e910c623b40fe800d049202744e282110f0217cc3af85e70ed9076600d8765125223b44318029124e2c445be84250cc2446c53f8305138a076485a8acf0fe2177c36a85030a0a1db43ab865a83b3006c53f87651252218c5ec809d02b60a944938b7d162227141e98a51125e1fa421286d10cc204b40248ab50daa2b9c3e98585224a28dc1cd840a838f0a3c12e841a827b006c19584250da200143308765125224bc49388ed1732218c3f48b7d005204f4355808f0da61b7c36e80070a0213cc420885d11162454451800d038e291c2ef8b9305aa2ea2006c1fd240a0bbc1248223001a00043208d6d08fa196a0e3c7cf0dfe28fc1fe81631d721b1c81891370d9a13842218012827b04f485a8a93030f3c14104413d8da2035c096c7cf0d360d5c2af861b1f91035e55a89a30b0a0e1a024c01b10c623b43ef850109e618f442e865b1c7611d402480a5156a3c4c02585130fe21c8c44d40a58d363ac203dc15d02be0ca2016c12d0b910016016823f03b229ac530800500f6470c06b869314b61cb452f8583014a2882076c55f0d3a013c0768e93099a122403b81c71ae232dc8a440d78036296452a8a6112d629a43b28929124e309c4768b9916fa2c4481e8be50f322eb42ed86eb030e25bc12083890b6e295c29d813d03ea32141b4865880f71a7411f8a61060201ec3498a5b01321cb416c407b8036109452a8a6112d629a433087651252249c4768b9916fa2c440ed87830f0a16dc0af807b14be170c69d80d705220a841d98f490cb2295c53287590dfe06f475e835100ee1f4c09e863507ae1b0c260407b803629a43b2892917321e141d38783124e2c445be88ed14c225ac33086110f9e1ec43ac8e110c7a3b9475e86ff037a1f4c301807707ae34c2002c01b005a08fc0ec8a5514d629844b58a6900f629640f0869314b60b34186894d129621bc5cc8803207a01341c488531bd21e0c53485c112d616fc2798cb114be299470880050dd60252002c01b0d6e1ad416284d9000a3ada186c01b14b229545358c5717c90b36530869314b629a412ecde9011d078600d91c314b22954535896b14d219843b28929124e2e645be8b11207a2f943cc804d0bb621042bb80e31ec60ccc16681e1044101ee016869d047e076452a8a6b14c20c0403d825d0d26296c04c82d91c9e45c439e82e996d23e7c869429d9a02183c727425d803610944b58a690cc21d944b7892900ea16fc2e088ed17321f3c3c280d705220a841d98f4914ae299437f81bd0e9e01dc2ab81c90e21035e00d8765124e2c445be892911da138c1e2883d061a0fb44f48ebd0482088203dc02d0602109434e81d914aa29ac530896b14d21b4404786dd1682))))) (q (q (q (ReplayFast.packedGroup 6 0x61c06e87e50ee2252429981a1a11e1b620c3c7651252218c5498997084a1b443b88ae70daa1fc4182817b830e29fa0bbc997084a0c142898a7f10b23c1451b804b1ada0a7c71d4099803622cc7718a4680f300fc26187cf06ae13b42ba857700e718bc7298633094a15740e4848b1bc215c2033c3511d7218ac2878072807f0014033803f15b601e404c8ac70b0615fc359409980362a7404a8091155a1cac5cc858513fe28bc7dd8a7680f3019c01f869d00f22b1c1e68dcc80f31a7404a8aad0b0a28bc77d80f1034219fa01fc067007e01e40598ad080f300140228ae913362bbc3088095156e1a4c3b28415125100fe0338005007e01e43b286850d2602640bb83cd00362aac54b89ad0b763eec2238b6f14e105de00d8611013201e43b28693007e019c11f8005012a024454b808f15620eec58280b7816e24fc4778865044502de00d8b0512722df41cb83bb127e21940bd89450fd62504482863d03f6209c42a81af191a017c26881b9169e1af408786f50de6027c01282ed058e3bd204cc0790eca1a4c342803f00ce001404c8301079a2aac09c89ad19320de407890530dd6150c2528cb50846151a04cc7650d261a1400d83010f9e026404a839b012202dc49c878512aa0e9c21e84530386434c78680190a2a3b1413c86e8816f006c04a8091156218f41f48a71060a25ec04c8b7d16922c4444d83d3138a02dc49f8b9910ca38141eb83ed1df62a145148d370226164c43b83c103fe2f4a089c01b0c7a1f3c1808b4f0d7a1bac13585151d8a3fe421640b780362c445be8e87022501e600d803f00ce00144948b9900f21a7405b87d10556007c36886ff0e8e268409ecbb10d8d02de3088b99012a02440478b4512ee2a5c55086930829024634e873d0dfe31fc8828cb5203e47940484079807e001403380b712522e6434e830100f226841d181391a3901e600d830107d21a7405b892917323a1c355892716222df443188ed0052268409c87830f0a34747df85bf074e29d420a84e3060a0f4c4e28acb0be618a437f910512ea147c8c5807882731b440bb808e816f006c4948b991d0e249c5888b7d016e1a14349811380361aac1f483010f9e02643c187850b6e16fc1d3829d12f6255453884e309960f4c4e285f30a3e179c21e879708a61bac3c881c91f42252455840b7803624a45cc8e870d56249c43188ed0052006c5be83010f9e02643c187850b6e16fc1d3829d09c60e6c05b85db0bce17a42bb85f318160aec00c40b780360c0434e8cbf0f361bac1eb8fa1196a10b485e822d0245026634e86d1011e1bfc7d0403f80ce00fc04c80b70ec90266552892716fa026405bc693156a343c05b40998d3a07bc5678bfb172609bc53f83d70dd608bc8c58cb5027100fe033803f01321d9201fc067007e02663498ab5013202de04a8208807f019c1f48a7f000a04f401f811280f327ac00c403f8036249c5888b7d07a62714494880311da0c144cb823f0cc202dc03c8fc905221b9c3f28ae70cb222ec6d081f70ebe00fc42785c704e6135c35e40798f9e24a443183010d3a0a741cd873d0f1615c40668323196e0e9c00c91e500f104f60338005038e07d43e88acf027a1a4c55a81599a1e082209ec5df154a1b4434e876504de24a449389310dd6218c5be88e30e8e05645c9854b027a0f5c8768cd519fa0ddc51b41f583ea1a4c04a8ab483eb2a940f7c69d012a2ad40f785db01e246620f7c01b0eca249c5be8cbf17ca1bac5e48a7e827b141409e40958d3a157c3c9917105d202520acc6d70bba2b9c8708a7e827b24cc3f5892716fa2a9411f813d077205642188c8d21da0f9442a90e107c22b9a0e3c6d107d229fc05b8113959e36f404c8208816f0c0434e87cf0d4e3e843a88ab50dd6434c34984df0eca125c5494067800a019c56c8adb016e044c54e8b45127e1f9c3b2841b038e07866878280838f2b6454e8b451732071a036c05d03f20bac0368329086a0c2c0dc8f2f01a9071e00d89ff066d044e56c81130d0a106c0f081ef158d044e00d8a4915b21d94136896f12522a2c2db85bb17322b1c3c28357074e2ab41cd80c50b0a28ba062c7cf03963b5400b40b795b2023c0e38ad9011e1bfc3688a49130e1d9413689290fce2a2c5cc81630d921b1c05b8a9d085e1ee42db85bb07ae2b1c08381d10d3102de00d8ad9011e1b4437f8a4904da2a2c36384cf0d921d944948b990d562ccc0b18eb9124e2df445c86a5130e198405b8ac70b76177c137827d17262e742cf903b11620e9c0c2844b09ea40c428f84ef083a044a05bcfc90f9e0e6c8f28f970031019e00d8005016e2bbc529828b03fa031462f896f00ce1d642db847513ea26da062caef14a6387c4948b9911da218c0fe80c50207154455340c580362bbc5298e1f125223b48798ae90dfe1b4436384cf17323b8c743899b0d56140442e892f0fd207f42128e3b018a37a455b40c58036387c49488ed17323b8c74386ab0a1a208c27988b910c609b40fe8f130096144c00089b706421d7c3c08eba816f001405b8103018a1a1434a86930836259c0fa861103c229041dd8b45127e24e44a288ef10ca1f9c5be87eb072e08344138855044632340d7805f0372043c3fb833684470a440ff8f2d1f923a3406682570cb9083652081fb1bd2465a0d7c8551196132c64681af0b0d) (q (ReplayFast.packedGroup 6 0x2ad44d18585146e0e6c72381cb0572005c53f82f904be2f6454980cd1bb632a2024c69b03b1007e00d8a51132e1b4436a86d7025a2ad44d18585146e072c15c839b1c8e005c53f82f904be0c14549912506ea1c8c43689e919520844071850902361d7c06684f3064a0ebc4328128800b007c03c801f000a169456c852d1516001c49487650d0a02845568585145e17e40784029803601fc573401f803e00a400287070e2a26b465b80568053001402480290d0a1f241a240298c2200a200fc005003e41dc20d401f80b20124002876512522e6400d867d0076023c00f8d1d0a3a3efa02cc00500b2106c19e820680b318440248005005316943b2892911da218c0038029082a00ec2968a8e809300142d2870700761f940248f6f0166016203fc929124e22ec3bb83050c45016600d8099159e08fc01d8ae70e0e265c33e87651252249c49988ed10c61fac32b8659194a07dc02c8a930a3a00445528a7f060a368445d875f00fe0ee438a84f308f62ad202cc23f00762b9c38389970cfa1ddc3af88590e2a016455a8aa508f60ea42798539191902665678707013202ce34987151569026600d86d101322a9401d8ae70dae1b5411f89970cfa1d94494893310c61fac0598a93002229fc1828da1117601fc1dc84f301871d7c2c1800081671d9449987eb1252218c49386d101322a9401d8ae70dae08fc4cb867d060e1ddc1d48da100fe1e8453f40998e0e1f2c4e44049800a00ec3f285a514a2446c14780dd0092026404f8a930a3a00445528a7f0772027204fc3af1015026600d828f0b4a00ec3f2911b14a2387c49488ed0cb6218c4938ae701ba1b5c36a89970cfa14342798815114602640088a7f060a2f646d0889b119e161423e4099932e00ec57387e501ba1b5436b84f31146143440a850110ba0a3c2d2911b14a2387c49488ed0cb624bc3f489270cfa0a245498e3b060e1ddc4db8da10f46233a024ca511c3e24bc3f48927125200ec57386d70daa0a3c4cb852d1526030c40583af0091019e00d8aa51526447c31b4045a3ca15d2021c75f11750016021804515a200146df403f841e02f462a40058086011456884ab0166006c021804515a2266c56d8aef007e0014529828b0c2a07f470f892911da2e64743843f1dc613cc4518cf1030e074a022c01b0086266c56d8aef007e001430884c300ce2adc3498765125223b45cc8007082a3a1c54a8ae9023201143688a530f0a1ca44b74067807e1cb2021c03f00ce010c04f807915b234ac04c8aad0d3a161451784370a11026604c8130813f010c033803f020e027c3e880ec822b04f43a340ed93421a744d6905301e2129c2e5870b08e5029634e822f022a434c27b84730031027e34e809f014a026626185ed21a61a74076855f026e141c00c822d05ee1d2c04c837d183242f204fc611000a457409880910036023c3c2893f127225143f38b7d0fd61d943498a85152e45f4558809f11ce329c81c8bad0dea043c0a641318d3a03b42af8131097a04dc2ed850f0a0e432400c86d1201e023a09bc4c30c62464429d41318abe130c11782590a1e184a083c10702b104560a180ff0a5e10440c981a2820f001401f8067008608fc019869d13420296276839b0a121cf408a4099898617b412c403380362a944cb8a93223e0c1c1d48147194e12dc5d6813102761a0421882c310e22154176805d00c200cc6ce82c08087006c033803f000a198404c898715b2292454e8107160a24fc4a288650fce1fac3b28685083607840f78a770086375c14040438986157c3c980a502821bfc71e813706a63e1c11a89490ade010c00c41ef87c615aa0a0c4c3028202920f0ca9d1516448c09d8245185d041e56c810703a71f440f0410795b2023c3688a49098604dc08c841b04da2a2a04cc067007e001408387d103a602640f0c6d1011e1bfc36486c703c21a6c5d88b711405078636486030e920b4418141d3807e019c0838159959e05646de4107800a184439684ed0736106c2ba8577094a04540f0810703a507860618aa4822b130c310853b0a82050c5d590ef0ae230b408a8ffa83a7006c3b2896f125223b45cc8cf3168a3a1c3c287291481050619c81430a6e434c5f6410789861b4404786ff0232041c36441378dfe1b2434d855f0f4e1d2c0a08f90820f041c20d81370045046637f82f505b63ae405685530c41029634d855f0f2602942b880510232081406d4079958e26846e6406780ce00fc03c869d134226b40788cb70b9506e67ec8918835f07dc163407989861a741f487cf09da0e6c048873d0a1203c43178a1d0aba0992033c03f000a01e403390b5151606bc0f0841a835f006c56c8187158e1d944b789270b6e2df458889a1155a06e456a81af038f006c56c876512522e643c283c1124e2df4401896f0b8a170c4c3871303a6131414a9092835f006c4e285850f3a29da0c3c6d10ee2023a033c01b14922b6426187cf06ae2ab420d8e7304da24a45458b9900ce1e141d38585145e072c72985f51daa154a033c6d100ce023a03cc079216a00fc0028187035e026604c86950836291c6878dd08133006c3b2896f125223b45cc8cf31d0e1e144d080990786099c38b84f303fa15fc4518cf083731dc436c86e512920ffc143870c835f1b440478de90ee244c20c3d0b5007e0014147911b1526) (ReplayFast.packedGroup 6 0x31b2021c01b020224a45cc8e871fd623b4444892716fa24bc59b86110f9e015c31d8427208e02cc382801f0d46027c368894912de2d64697814b0e2e07dc18b804309e502ce00d8b991d0e05e40e185fb108618cc35584c2813f1f3c38287470e92155c3d74057884a3fac080892911da22244938b7d125e1fa40038a4b151a07f490280570986068202bc1db020900e600e8017000a3fac4b58a6b18e6298c51d87b516b624a4497892711da411c59b8b7d19f621ac02b8a570072296404f80a3015f130c2768c6f0a81028e00d8b5b124e2df43da83d109960efc4cf409f8036296453587b516b624bc59b892716fa109c4358a3b125223b467d8b1112d61a940368a552386039c8908be5184e104c2f487fa80db225c70e9087003100e64978b37000a298c6398feb0f9e014401c86a3077a448424686eb1a123fe40cb857480d31f3c26185ed17fa340428388bf0031015e00d801714d61ed40028c731fd6298c5ad892f166e249c5be842710d628ec49488ed19f624cc3f58b1112d6007435283831eee295401c8a5922ba46041ee8681184e1fea01cc8970e0a1ea400fc7cf00ad007600b80051fd61844668808f003a007c3d98d470f6a1f0c5748a531fbe07f447588f311ea2c444248b8519ce2a540348f050072054a034cae3006a2a04591830504322c9463c81890642092403486ef0fb100e600d8a9515c623d401a8b49133600e451c8f1b119201b41908325113604441258213013e0f0471d80a18ebe216204fc4c30e6501b644b8e1d00320be41fe830900da13d47fc825f039201fe466807680db01b42618fc905220162036cbfd1a0213b40e4805905220f0419480cd215215c202cc01b0996028c4258606803f023c6688feb0202317c4948967082a293200ec01b011e00147f58a6b14c6299451d8fab0f6a2d6c5bc8cbf033224a44938217042623b45cc880316fa3f744968d2f169e331c1c28824802f00145348ae114a2446c577863b002e1ecc6a387bd003a007c549805911ee014455a80d714fe2204256869080a31cbc7e485d50dce0bfc028817f21ea1c1202cca9314a22b844cb88ed10c62c1c6d986d10a061fc41828a7f112e1c14056805106b61a8c860401f8d4a294400f886d1eee29fc44b870501ae015e397900300a3157c3a1872e803f265c4768863160e36cc6f38cc30a060ebc3ef401d80362bbc00b87bd1a8e1ecc88d800515c229a47f58be1003e2a4c00e88f71296020486b8cc5091a3c14107857500a228dc8f285f705e2161417c860b156a0a342ac807704f21cc200ec01b003e2a4c5738aef17c2294457089971fd623b44318803160e36cc2ad86d10daa11d43f88305061229fc1fe8f05112e014451b8585156a26ec2af8e1d1e4a116422e801916860aec306860504e60d1c429857301fa14045fe86af0296130c1e4801d074100b65738ae1160e1b546d989970fd22cdc040845b02ee26ea00fcae715de2f84570863b14a2265c7f5830715e629fc00f884511ee00d40408da7091a2be42bd8051146e161455a8f2508ea40ac73688eb11e604443bb8b85049e1d7c6f3885905dd007e183863b11da218c5ea8b071b66156c661832508be1b541d780b909e637643394017800a2b8431d8aef223629445348feb0c22040406e8929125e249c49988ed10c61fa459b8b7d0fd6005c00d86a515c2294488d8db30a0618ec21387370da229a4308801f152600b45528057072e130c27680d90a75015e2ca890d0dc60edc175895d1e5a01b4086824e805b29a45288ae1223636cc28186a5003e2a4c3688997084a1fc41828a7f07fa225c38280ad21060d6a00fc997013e379c3ef401780362b844768db30a0618ec57784270e6e2f845738cbf0f3231e42ad818d0082149401687d6800b001400b8ad9028a1ed43e18adb067a2a7200bc005003e005c01d9088802f007c048801f000a00ec6a387b30092106c4d180570f6a29ac5298ab700b200ec3da899b1a8e109435287b30b0a28e40e58c6b07362a0400b82bb00fe1d5c32080a1098617ba050c01b00760e6c6a382b903fa24f443388f11e26219449f8861113221e400388450762266c37f8611014237bc3c48475096a16dc1258571041e037c81984ef12d9028600d877d0dbe1b743e08fa70b3a16841f58529089901fe00d81fd127a219c4788f1310c221e4003884507620c1c32c865b11361b7c25a824b1c76084442a884b0c9603048b14057800a007c01d8a6922361ecc6a38aef00922ad44d1839b00fe2a4c2c28a370572015a04bca93084a265c0bb80ef0fe101fe1cd86ff060e161451b81cb057231ac00b8a7f012e0be403f886d10c6330c19283a7019a114c08d8e5113f215c4819873f098613bc272407f8736005c04b86ff13d232a410780e32066142408d8d7109de036c4a48ffd0d95007e00f800500fe026628d90fc80ff3dbc00f4079841e048a00fc0050f6642246a3801f0f6a29ac03c869d012a2adc2c28a3903962e7c07885fb0cfd01e65748a53051643cc4798049170a2adc67380598b0a2a5451c82b90736015e7fc80c4803f1f94573801f000a351c1f490890f66015c04a8ab50b0a28dc50c81cb015e2e7a02bc3010d3a3e8435382510e162ad42c28017146d007e5778a69000a351c84487b322360a3c00f865911d623cc5888b850092))) (q (ReplayFast.packedGroup 6 0xe9c1eb8a9501f2246c19880e30436403408e80cd00ee09fc3b782910ebe16fc2e084f280672ba4535899b011e393c353876901ae1bac51c8475091219ac4e886e911d623cc14882b516922e143b582d7169e2a0401984d1060a22a469b84e281b31a1c4cd88ed1006001c5ac8ca5152a07c40fb80591472161455b8e4f0ed61bac5408b4f060a134406c40598f9e016206cc863053634dc2d9404586b2011206bc55f1c9e3184123405994320ae47fc404380360074047800519a21f3c00b861100861a1c4b787650b6e24a4497892711da2e6459b8b7d11123f745ac8c850f0a11d41508917074e057c2b88a191c66035c00d83a70d0e18642f4816b0f363a6412a4043802e0c043e7801d000a262c5318ae315ba010c26184ed00b22ff449480fb0ec9010e00d800515ba2b8c531898b002e0c043e7801d008621b4494894b0eca1a1407d8d030d4e1da43758a310f2e1e642ed85e907ae2ff435785b706aa0a446498373127e250453c8865120a0c1475e8b4f1a6e21da021c01b19a21f3c3088b9910061054480868501f616dc68183710dd61c7c5a782bb0b26010a06bca6b082a2ba202cc01b011e18445cc8803082a3a1c4808d2f0d0a03ec48b8d0309f61bac5a740438036023c5cc8803000e3a1445d8e8712021aac18585bf00b1007600b8a6915de00743d98d470086015c55a80d711ee23f443188730b0a28dc2a68a191df629fc1d383d7060a246c19180e3019a403206bc0050f66015c0578ae10c761a1c06b86f90ef63314246821d00ce29fa06bc057156a001457086870c76234c3d98a6901b2006c31d899710da161451b854d14320ae477d8a7f074e3fe41eb830512362a4c19880e304364034066832310c221e406b889a81b3006c02b8ab5000a2b84343863b11a61ecc534899710c621ec2c28a370a9a286415c8a7f074e3fe41828321152622ec0fb80d78cf6319a034c05706020dcc2a6806701d22efc0f88923195a2d62033c57523ca22fc7ce40478036218c476863b0d0e265c2ca85c7121a144c45d8fe10ebe07dc0238b58808700746a387b3000a2b843438aef14d2005c5f08ae7008623dc59b88ed129e01a403382bb01ae2ad42c28a370a9a3bec53f83d7060a087459d40d79c9e19d406d4069898613b45fe8e531b81019e00d880310f623b45778be115c218ec0338ab50b0a28dc2a68a1905723bec53f83a71ff20f5c1828a930f3e0e342cc88ba80cf006c5738aef17c22b8431d84ab1c9e1a9c06d91670a8a39f436880671fba0b5c35a8595114d010e573800515de2f8400e8d470f662b8431d868714d2265c00b8081198a12342bd80d901ae01a44a6894b11de010c65285e901b62ad42c284ad146e195c2a68a1905723bec36a8a7f074e3fe41eb830504e22a4a06dc55f0d4e091c368813481af0aec02240698d0e33141078067091a0364034886d01ad036634385a7156a157c35382470da211d47ee84c705ad035e3438cc50c76265c2ca85c7115a00cc55a8585091e28dc2a68a1905723bec53f83a71ff20f5c68c845115261d7c189827e8067006c25586a70066125436888eb09b2236a034c803198a083c033804305ae169c36886a71569019e00d85e90f3e0f5c1fa8c1714fd010e00d88ed194a218c31d89970b2a171c2f988ad00662ad4247851311761d7c01281d71cee1b540ad84e2806712ac353897d18f500760028ae10d0e2bbc5348017047e00740218aa50d4a1a1c3b2892716fa24bc59b892910c623b4534806900ce130c276873b0065019e00d8aa50d4a18ec34384270e6e21ec4318a69132e0e5c2e380890ebe214c45d8067060a0c2c53f8b350ffa01b455a40698c761a1c4cb830903ee0094055832116b2196c0ad849a80872b843438aef003a015c55a80af00361a94570863b0d0e1d944938b7d125e2cdc2138737162224a443188ed00d22d6432d8f130da2140c0218179138a17a406b809f14fe1e6c12d825307e23fd45494043932e16542e3890d0a26010a034c01b0d4a22e44768ae10c761a1c4cb81f103ee035c29f85c700d2208c3af805f08f6321445d8bd500fa13f432b40d780360c043e789c50bd229fc3cd8e5906e6194c1eb86e5022d01a600d81ff03ee23b4570863b132e16542e3890d0ebe1b8c45d83610a25015e3e7872f20061a9a021cfe10dc500e6727913b0e09007600d8aef0eca24bc59b8be122d2020200bc0051fd6005c00e80390086351c3da8ae314a618ec02b884511ee01a400f89a3156e161451c8e4715020eac2588e4a80d31bac3828c79112e2a0202bc01b0f6a294c0fe8ae31a8e1ecc47688631172001c5838cfb1b662a54368877d0efe1b7402b832118c61d6c182830906162a0420b88391e36176c51c91d513460ada021c039003a005c0028feb020224a44768b9910c6010c52981fd0206006c080892911da2b8c52981fd160e1b446d98feb17323b8c0038a951d0e22244978b370fd210943e780570d56138c42b80511c761a8c55b809f095e225c1d54057898601a42f686a3013d010e00b8039003a006c002810112522e647438feb11da222449987eb124e2c445be892f166e001c021805701ae28fc52086c507761a0430c40d780362e64743800710c623b40fe8b070aa21b4454186c50c3205e44e2870514de02ce056909506b5015e54f8a4b0622) (q (ReplayFast.packedGroup 6 0x385c41e84f31026009c1108b5b124e2c445be8047910e205c3ad836b0fa60fdc19a80bd0b0603aa01ec01b16b6249c5be85df04de27b42b285bb20761bec29591a7044d009e3ad8081136d0036002801714c62b2400686851fd603ec180802712520b3c019c19506f2107c264804f06f6089408f4027803600347f5898b1732001c459843f1d0e2a3427980331176334432787831a3a16dc0d0400d8036262c2128b5b1252249c5cc800716fa2c44459843f1d0e2a3427184cb09e624440068a4b004e00cc45d8cd10c7a1eac39c82d50072176c2f181cf1ba611ac1e9913714f100e600d8cbf20b61bac05884b90d9e073c14385ca8067262c182851314f211641b983fd1301009e00d8b7d0bbe27b42dd82d50ed9003600d8b5b12522e644598e87087e13cc45184e310ae20f43f784cb124e2df449787e910c623b40fe800d1c762f6418288bb0f56033c2bf8026803b006c2128017211200145348ae1159e2bbc343863b0eca24a4497892711da218c4018b3716fa2c442138737003a00cc3ad8fe100720e0c01e804714fe3b9429f85950112385c45b885304e601343528739012e3f7422f8567017202f459e891b074e0f5c6e183a101620a1c25c85cb039d025e00d86870eca249c5be863b125e2cdc213873716221d6c7728595121a14fc4418815125223b44318fe10dc6017c1e383230103160c467404d80362bbc5738be10102119461b404786e60ff47b38bcb1996172c24f403d80361a1c3b28929125e2cdc4938b7d0e6e18ec2138acf22ee011c69d817a8073006c57086870eca24a4476886300661d6c7f0892f166e249c5be87370c76109c588887b159e2a4c763853f0112208c429803914fe44944f48ca91e2e2e4c10d803c8073006c57086870eca249c5be863b125e2cdc2138737159e3b1c29f8929006608fc401832b00721a940238e17166a123457c8208808f158c023403980362b8421385c7107e165445b8ae717c245dc2158c3e8067006c57086870eca24a4476863b17aa22ec549830514fe0dcc1fe89811ece3fd45e5820f01fe2de400c86eb17c200b64df84751abe2bea00ec01b15de00145708687002e42243b2892f166e249c5be87370c76109c3f489291172218c4768acf14d2265c2128a512236037485a82f320561b4428187f1060a29fc016801d0e7244dc29a800a803b006c4cb84250a061fc4185875b0bbe2e4c3b0845d012e26ea00bcf6f0036007400b8611000a00cc6a380390d0e18ec3b2892911da2e64431888901be01345358aa7000e0acc582842f152a1b742db80b70e721c5c2f6853b0a921c142838a810d72006205bc01b0d0e1d944948b99160a1b740038a95077618ec47680df10c61aac279855103ee1d7c45d830506362a04153889706b602be38286b8809b006c3438765124e2df4494823f0c22013426180a314b2001c20a8a83154217b439c853b0bb6141c3cd892b0031028e00d86870eca249c5be892f166e1cdc49490470c7623b45cc80df12661fac051818107ce309c4da84328147006c343863b084e1cdc30c8089077e21742438b9c809b006c3438765124e2df44978b370c76109c39b8929208e23b45cc80df1622184406d80a314b22a0c20a86ab1542210c0bc85e9138a1c1482d8a6f0d720d6a01cc0331a8e00740028a6315c62a7c01c889112521d9407d855f009a130c2768631034a40e43a991a4809b006c00280331a8e0074571803912521d9407d8693153e224453183bb12961a044368017047e0134352862d00da29e48d28305057901361dd8611011e2b7405b8b448073006c0028a63153e0eec4c586111732001c6218e87168a31b45468add0da21b742db80390e2e17b40a5870505a500e60028a63153e0eec5cc8c4315ba001c5468b4510c600e407d865500da279453c403980362e64743898b168a1b74355850d1046013448a84f309c6218c1dd8b291886001c45c88ed0eca154449389330fce07dc5be87eb0ff21d7c34083e51176374c18585130bce006c3b28cbf124e469c5be812f0806134c2d14033802e001401980d9098600e405740d98036039c535899b01b218ec34380330d4a005c18087cf003a03c44368057156e161451c854d1432072c15c8efb00b22a047bc83a707ae2a5448d833101c6086c806811d019a01dc191829110ce21844788879113631242b1847081e3001c54a80591472015c32640e781b21a1c0198017003a00145ad8929037623b444480e7015d03b61b98dd5055e113a073c01b0d0e18ec3da8b5b125223b45cc80df124e2df44978b37084e06ec18087cf01b6039c355884302f217a4382879b07ae03b402180efa1361b342ae920a81db3bec8cd8a8481cf036c3438b5b0376295c02c834e81bf006c36f87850542196206dc01b0d0e2d6c4938b7d125e2cdc49487b501b60ed44cf40db80362e643da83b30d0e18ec213904710861c6478f40d98066005c00e800515c61ed406d80d91251036e002876500ae03ea06cc01d000a2b8c53180330f9e005c0038a8d01b2014407d40d9800e2a3402c8a310f6a1d940dd8a7a808725242eb81c90796065c76840338f9e001401984c309da15ec5fe86be8067001400e80430f6a2b8c3438ae914d6266c0478cd1002e0c043e780d910da23dc0198ab70b0a28e42a68a1903960ae477d80591502) (ReplayFast.packedGroup 6 0x2a9c003843f009e111c1598a950b6e16ec39c853b0b9624a45778007152a0eec4b0828715020e941eb81e48013006c84486870eca249c5be892f166e24a45cc88ed0c7600245348a5f14b2037c1ca84930c310026844801d159e2a94004801b0d0e1d944938b7d125e2cdc39b863b084e0e542d488550be622f42e389330fd624a443188ed00ba017c1dc81b3191a07f45838db306421b8c289845b18a1002600d86870eca249c5be892f166e1cdc31d8427072a17cc40889330fd624a443188ed00120edc0ff8fe11e5a327c185894712b9002600d86870eca249c5be892f166e1cdc31d8427072a17cc408892910c6160c011800901aa0092011c01b146e1a1c3b2892716fa24bc59b87370c76109c2f988110b8e2c44498892900461d6c46789b7005a0f8c3cc8491123500b653f8e451669008e00d84e311da22ec182830b0a2629fc1ef836d15f213f42468808803b007400d86870eca24a44318b99087e0f0c54d8b9d014607f403d401d8d0e1d944948b990c7623b406f892716fa24bc59b87e70c32007454d83e70ff1007600d86870eca24a45cc863b11da037c8238063116e140442984f31026249c5888b7d125e2cdc30c89c50996001c39b84271172218c2f28395197e1e6c0b58aa1150629bc37583d7030a09dc82d801d00ea025c52087390d720e7c74a83d50db1007600d8007150629bc45d80b70a261ce422c81d10531003600b9089000a0074006803d00462b4434387651252001c54a88ed1112249c588892f166e1fa406180bd006a294c06d8a8107fa00b460b8ae9041e1bc45bc40db9a7a087447c40358c7607f401a40bd803618ec3438765125222ec4768b9901be10fc0278063116e140448a888b10a613cc45184cb000e24bc59b8803017a276457489d10cb2347422f847d03ee169c30440bd803618ec3438765125222ec4098a95124e2c444978b3710c623b4352827700ea294c0168a8101b60f5c21e83311236147c10d80bd0dfa34cc33940db8d0e109406d83f90662086c3af80d881b71a94455863b02f2021438286fd12ea19ac68c8465092a1d7c32581cd0162252425c85330c6900b61fe90d501fe1c1401640c3860a2a042c18f051471013e00d86dd0b8625ba011c01b0d0e1d9449480070c7623b45cc80df000a22244938b7d125e2cdc45c8863002e411c213886b009e10fc30c84f30a02018c28684cb0bca34ec409883f1156214c45b879b02d609dc0c2802300ea025c70b821f190611942bf8494812f006c2b185bb09ba167a03ac75b136e01d446740238036005c3438765000a24a447688890c762e6406f8007208e249c5be892f166e109c435804f087e18642f28d3b0f360f5c27988ab107e109445d8513016e025c11f84a11906123c4be8fdd011e0364011409780361e6c1eb80970186036639c8ea1001714d4372800a8187023c62f8a12816f006c2dd89f6812f3de46f2921c809f006c3438765125e2cdc4938b7d10d624a482380070c7623b45cc80df1622218c20a8a891596013c3a688bb0c3214042658179138a214c3828a7504ee1dcc1fe8075148e00b61b986b9130200b400c407583fa07cc6d988c908be192a027c01b0d0e1d944948007151218ec4768b9901be249c5be892f166e1fa41828a75009e0f0c3558b9d0e7216dc4b086d8809f0c1453a800715120ff443590470d0e109430c84f30a0205e4289885d0e0a1164177897501fa43541a38561148d00f600d801d001a1a1c31d801721121d9449488ed1732037c00288891262238c4938b1116fa24bc59b88b9084a29ac52f9047084e21ac027875b007a30442e28a57192624043c383a702a2055c03a87392062295477285f30a7e025c41a88a11c2e08fc100865b08be15fc23e40a78972176c0e7409794aa1d6c51d83bd04320cd423280bd0acd01d600d85c50bbe158c2cf861f09ba15fc053404f8036005c52f8a6b001a1a1c00290890eca24a44768889124e2e6400e8425007a30442e28a5712021e1c1d389ef0e720e7c48c843d0b96013625f81ce807b006c52f8a6b0d0e18ec8448765125223b45cc80df124e2df44978b370c3217947638cbf14ae38b400d904714be1a1c30c83c51a762e7452a85b700ea009e36c873912c1003600e801721120014571800d12520b3c5ad810106f21a1407d83011cfe132417d89571d1e07a40e2400d80360034002801714c6262c5648b9910c622cc21f8e8709e6204c01386851fd603ec180803d129a1f9c1678583032a3a3c467870914f100f600d8005002e298c564800d004e03ec7f583010d0a001c546875b007a0aec81d804714f20dec75e8b13059d011e1b983fd1a2212644c0403d8036001400b8a6317323a1c4c58ac9116610fc286800d10c613cc01386851fd60c040618e17000e2a3407d869509960f3c42584e31222221c41e8803084a0884139804715ba0b5439c87d3007a0f5c1fb82cf23420cac74781b906f5011e00d87570da61af42338124807b006c4938b111316138c02340278036001c546842516b6249c5be8b11004e0f4c53c8f051d91009e00d8b991d0e262c459843f0a1a22e400384e31222132c40e803d1c2e2d6c4938b7d079e212c40188ed0eae09cc01382d50da627347a4812506c21f6a013c01b17323a1c4c588b3087e143445c800709c62444265881d007a)))) (q (q (ReplayFast.packedGroup 6 0x264c21f8787001a0e9c016807114fa0ff478290311a2a0e74686828702ca08ec1a3903501fa1c142c88018805b006c286882309e6177c31d802d11be23dc4a584270e6e1e6c01888c10be500b600d88a30c7623b401689e1117611f4512875e805b22e443188ed00fa0c6418b8c0d1e7100a606c8739087a12ec0264023803618ec5338aeb13262a441838007076223dc4a584270e6e3b1c2e380890be6204c429802300521e1438d8c5d127e24e4731889d10f23edc0a788ce8053006c1d883070dbe003421f85c512723d0c5e98879029e0a12011c01b15d6299c54883b11326002400687850e36317449f80cf03fe23bc1ef400d8dbe275a004c01b07620c1c2e280d31e85001600d800500122b4c5308ad9001a00ec3a0808f00462a7469587c3160a3aa449f80cd10ca21bc3f383210eca07c4342846d00521f245c6855f0a5a16040718a8b189e29da014c01b0cfa00ec5308ad9011e2a743e18b05127e3cc43f381ed10de21945698ac7050216ec19784c921f60bdc0b791171ffe2f7c11283a5073a063c2f040238a36003600d800915b2008c6958a9d001a184456d87b5000a2b4c53089870052388c6688ad5011e1cac4a08939128a24145be87eb0d6a0e3c0b586810a52171c3eb84d90b2e144c44d40298036002456c80231a562a74006861115b61ed40028ad314c2261c01488911252252c5ad838f0d0211b4064802d07a2232c2c3803500da29dc1f18a0f0cca1e6201aca9d15b2261c5459123060e0aa40879038805b006c30884c309da223c29d8739224500a6352800900462a740068adb000a2b4c5308ad9130e2e64431800708322d145458505005211b40368a770ada27940ae82a3116100a60048ad914c2001c5458023153a2e6420c8adb168a141436885b710c61a940068d2b0f6a261c5ad86c50fce22c444a82a314ee0ca444b806d019a1c142b88bab0d8d008e011800d0f9e002456c8adb0f6a00145698a61130e00a47118cd115aa023c01686851fd611b4353855f090200cc4a58f1702d60f5c2ed801517fa1abc74b8065055900ce00d808f1732200c35589011f661ad42df84f309b2164c28988ba805b006c3da8b5b197e25bc494858f225500a6006800500122b4c0148feb00ae11b2014c01b004600343e7800915b22b6c3da800515a629844c38b5b125224bc49387e71732218c0038b3716fa2c443558a8b195e014455680290bd2009453b90db0bfa27842f985c7106a00b42b288bb07de424c2df88d1191602d405d83250cd23f3c0ee402d88a219b43ca8330804b010c44b8705015a0092014c01b0f9e0144556804315b22d6c4938b7d125e1fa43da8ad3197e416c3cd86eb07ae009453b802705ce0be418082ff23ca29247e48e5304320dbc51740278f9e03ba012c7cf00a2010c44b835b013e1ae43514023801a001400ec4c30f9e15ec27686330c5e394c5fe81c90aae12a402a8b190ae1003600d800915b22b6c3da800515a62984563800d153a34ac00e85bb18da2e745cc8feb004a11b200ec00915b20034695800514c22a745638ad915b61ed4569801d1fd611b40128b9900461caa012c01b153a2b1c56c87b512960a0487d8a7709060f8c5b6402380362b645cc800708322a2c2db83fb0045007600d8ad915b61ed45ce801d0b6e07541fd8a8b0047009c53b400d80122b1c0028ad3001a1a147f5846d0502005e1808032801b006c212800915b22b6c3da800515a629844c38b5b1252249c4988b9916fa238c21f808d001a09bc2ef85bb1a3a09f48bb86f9116213fc30f85830ced003600d800915b62b643da800515a62d6c4938b7d011a2984494800715162c442128987003a002c39c80171ff2370c53b90db001a17f477286450c8e17cc35680b1014e00e200ec01b15b22b6c3da8e2315aa023c65f85e5038d005e0058739226d00360048ad916b624a45cc87b5000a2b4c5308a7721b600341e08d2f05460272006c01b15b22d6c49488bb0f6a249c5be808d0bfa2c44772853f1c2e16a441385f3106a20445cc843f1262238c4978b370fd2218c84987d90b8602a427f800d040602045ec400d9ea60864126861f066a042c0db40098036001400b80090cfa169400682df15c22b244c585bb00763344480808f127e25144b78a1b18be241c43287eb01f628c4197870f068629e41828e9f0aca158c00e8a9f077602ac03789e50c3a05540fb8174803b1f2c134805a80230c1431d84f30a021d7c42981f703cd0036006801701320022006c009007618ec34385a50cfa005c0028765125224bc49988ed10c62cdc3f58889001a2b3c5738029194a1d6c00e8aa500220ee40d985ad064210d40fe81f701420bb2008c01b0cfa1a1c3b2863b007600a43ad892911da2b9c65289330fd624bc59b88031172218c49380231526004453f82430daa13cc3af81f70436346435487fe8047006c34383a9185e16b40fb81eb0ebe0b5c36a84f2803b146c004400d9732023c68e84151595002600d801721120014006800915c22b245318ae3153e0eec00e8feb01f6008c494894b059e43ec53c91a516da2f92011c01b15c20eec5cc8007088e2d1454685b70b760fec047802714f1007600d8ae1153e0eec5648b9d06220fec5258aff14f1002600d800d002e422400286870eca24a44768b99111200245778a6b15a2) (q (ReplayFast.packedGroup 6 0x1bc1e08ec080f32bac1e185c51a6e1dbc06f8a35019a07c41bc8123018e414c1168229203d01be03784cb0bc601e201fc5c308f6153c32e880d03e207dc233803e80f31e442d483f300e101be1c8807507ae1bac3c8918b196a132c29b84f51d4101b61828aeb132602c44598c93087e16dc265806f00da25344a588ef10ca027432e8325017203c4417406d8102131403a80710bc615f2031c6850dfe31fc0148bf70e3a462c21e8021149e0c0488281bd065a407a023c00514ce2b5c575800710da022c49f886516ba24f40f88a4f07d229f44f489a100f1005e56b8aeb228a37a438e810d149d0026342908915da2b345338aeb0cc218ec344868b1566293c00b8009228a2b9430b806d19320e0c023893f128224e4477890516fa03645a7808d02d63c5c5ab85e50cba07fc0d7404787062acc5758993016222cc21f850100c6138c42988ad008e25344a58c71100603645a782c5176e149c2318494808f02340b58f170bca011c2f983f314f9002651a868b149e1a24559863b0d0a299c57589930d4a002403683830052177c68e8c99203624fc37b86f90cca21b44a5886500ba0f5c0438a7d060a02dc19a85c70be60394082884d03ee201c190829704ed021e01a80150aaa1202036ca350d16293c1808689156618ec5338aeb13262a4438d8307000e022c067894b127e02347638865013a2d740f881f7010a29f41b980e9045601b42ef856301b622d2036c13f0b9611640364085800e21b4347866513d101b600a8f231ba900c657580071296052400183d7005b005453e40098d4a1a2c5278689084a2bac4c9865500122a440148031127e24e44328b7d1e3600b2018c5df15d616ec4c9800915221b7436f863b084a10fc210800d074e01b4437802d1296254447180310a3e021c01a8a7d060a004404e4035a1aa0d6483e403193262bac2dd85df006a00c42f9861f034a042452185d914f900d604281ab0062187a016c00d0bbe16ec36e86df011a036c01880350be62374016406d91c2253404680db006217cc016c0b50c3d002636e86df000e00244a5800d011a3b1c38c85f30df201c2007d089000a2bb45668ad7005a2b7c036914515ca390c007800514ce2b5c5758993021e24fc49c88ef10de2df48798f491382293c0f881f707d229f418280b7011e117c01f85df1932159406d86f3116900fe34e89a1027e00fc091410f800a2b5c5338aeb0bd6264c4598c93087e347428080630b6e217445b806f1e9223ac47988ef16fa2d2442489a11566043c53e83050316023c03a8b4f0bc6119c26d410f884a00141f48f05149e05b451a406f83e207f4527869d1342048c11682290b9614ec2a0862102864402007d089000a2bb45668a6715ae2bac4c98a910e360c1c1d8808b18ba24fc0fb88ef013a42d44e080b908be0fa4007882d21a229f2036c00515ae00b456f908915da2b345338aeb1bd2043c01485bb0bbe01b468e901b127e24e44a587a511de2acc56f86ff0d4a2bac4c9805d00de1d5c32c80ad03fa052c527896912922d82037c8990eda061403740ad91de312432c865709e607dc23b875f0a260272036cacd15d616ec37f8de915ae1b4408680ad1d72058c3638a4f099e07f408883a701be10843ad8939113201b2088d0310b561a0c6ad9033203e10f44f5410f800a2b5c0168adf15da299c5758a91000e21b485a869d07d238f453e820f13d10436180869d0271006e00d81be8217006c3314107803611c2082c01b0c9103d600d80f48107006c041410380361aaa049c01b0125040600d852081f7006c4ff40f980362402078c01b08c103be00d8426811b006c04640e780360e5206fc01b17a5037600d846e81b7006c81d40d98036433206ac01b217d032600d91628187006c74f40bd80363aa205bc01b1dc902d600d81808163006c74340ab80362c12054c01b1b59029e00d8bac8147006c70240a18036217a04ec01b1139025e00d875c811f006c44d4089803622ea040c01b1a7501f600d8bda80f7006c5f2407580361e5a038c01b0f3101be00d859c80db006c2cd405f80361e7a02ec01b0f35016e00d838a80ab006c3c1404f80361ad2026c01b0f0900f600d8788805b006c8448aed159a299c57589930cc218ec016914515ca185c2f58039007a24fc4a0893911de31c44828b7d139a19645a790cd0e6e0c743cb403d993217ac31d88b3192610fc2db850109c6214c01e85db0bc617942a085f3099e43a45a782cb172e240a01ec01b02d632ec4a582c5234500e600d863b060e001c1d8868f124a23dc4a58c5d084e30fc39b8ec703ee0702016c01b15da18ec2129089159a299c57586a500460e0c01485df005a406c68e8c9911be252c49f8939128a1bdc37c879b11de1e9432c865703ee013401c803c809b006c5758d1d127222644c984f908f20f6c2de8565030a22d201ec01b15d6264c27984e30ebe17cc69d80b6805b006c5668aed0bbe0e0c352863b084a422457589930dba00b449f8939128625146388b7d11c6109c39b879b006a00e601c85a90a4a232c038801b0bbe2bac2dd85210c3e06c42c4403980362bac1e185bb034e049c69d816114fa034c3ba40358036177c5be879b11321b7436f85bb00c6003445b85f31a76061404b89f6805b006c57586dd0dbe1b4456685bb07061a9457686612112) (ReplayFast.packedGroup 6 0x860028aeb14ce001c47b800906022b5c56f863b0a9a019c1b98897091a1c14337820f01d201a40f88a1f11e5005e004800f801e0072008c7cf1f920bfc1e48724800300145768001000a299c4c980090c222b5c5758ae5082a21148a287551c8610943e7800b0736003c0088a91002e293c02481fd21e62acc62e88f1074e0f0c4a080c5192628d42df8700802f00241cd800500222a4421e800f14ce264c3088ad715d610544a5886d0eaa016404a83e9146a2acc53e8305014602dc1f980170786034c05e40178d3a21dc0568903022500460028a6715ae2bac1d8808b18ba24e40fe81830046293a007c7cf098613b4396857b00e61422005ca67132618445758ae5082a252c47b8cb915bd00060028aed000200240028a6715ae1f3c005800f1522010c008839b01221bfc010401195ae003c5488aeb0eaa2b7c012863b14fa0c1400d801100aa030c49f89390aca158c477886f18e22df432c80b701de1e32008ca910d4a2bac4c985b70b7e170400b80111469003e3528aeb13260ec40078c5d15be07f40488a4e802f1f3c15c8e531ff2065a007c63b060e001c1d8808b11ee252c62e893f127203bc39b81ff03ee23bc04e8879001e321401d4001801200145338ad715d6264c36887cf001600041cd80910dfe293c00b8a9100433ae401081631666479436681111f921124319401783fa001c4188041108a252c2e0814900e2029c00685e91bf217ca000c009000a2bac56b800b0dba1b7c36886a514ce264c56f863b002e00fc0128a7d060a006c014893f127221944378c71013a2df407785650ac602dc2d488b5099607dc78d80008053009453e87cf00a20e0c56f86a515ae2bac4c9810308420e9c0cb8011146a016472986c10d460bfc30040118996006c182863b0056004443688f7005100fe5338aeb13262a4487b8307106224fc49c81f7013a21e401dc563020d005e56b8adf0c762bac36e86df0d4a10944c987810b82003426580171522009453e830500360d345278059146a00ac008858d10da252c03e8eb30be500ae04b80a1011221cc59b802992963acc07785a8802f18ec00388f7129603bc39b87190be617a40a4400b8f9e130c27680290c6614ec8e685768013002404c800a801f0c1c061875f0cf6213c064400b800a2b3457580090cfa16ec5338ad7132600ec8a28e430ba603e406189450aca158c3f5851b1546285405e80df03fa07fc22b4009801e00243e8800515d628548448aed14ce2b5c005801712962e64003804d007e2a4200bc00515ae2bb484480090fa2003c0058aa315da2b3407387d115d628548448a6700562a4401f80ab127e2514432886f0fd6011c57280170bb6177c2f18b0315661a5c52780a514fa142c2da8643060a0c4c6b086e0802f01b400b40478cc21a1457589931c7a1c741078a05141e29f201fc6d1228a37a4023400b95d628545518acd14ce264c56f868b001625344a5895310ca2e643f580b1116610fc02680390a1a195442b881506420ca4646830b128d002e5518acd01ce2b7c046868b0d1218ec3428aeb142a299c015803f015624fc477800b15ca185c8bb8f17169a2d2c1f28b570be6197442681ff03ee09ca005ca67159a2a8c0158a91149e01742ed85df00161ce429d8533129201dc74a82fd07ae1d24375807080bb299c5758aa3015625143f5894311c624fc4778acd00562a4455980e7149e285403d805d01b6024c53e83d710aa43ec51a8517036a323403081ff020219740be861e807f00ac5488aeb1326451432a803f0bb6177c00587390a76073c2db8533097e037c03b83051d2a144453e400f80121f440028aeb142a42245768acd14ce003c031894b00dd018e56b8aeb1732001c4748a9100c62b92037c005159a422400487d1001e2a8c5768a6715ae2bac0158a9100c645145728e4301ba02ac2f58a4f128a1fac03685db0bbe2c0c55980a504f6142c2e6406d80f601d453e86eb1791018e5518aeb132637a402386d101ba293c34e90e11c7a29f41078a0e808f1bfc75c86c7022a2ec42ff402b81ce2bac4c98307000e329c1ee84b710da22442988e410552078c18986e0801f00145758a1515462bb45338ad715be003c1c1802b228a2b9430b819d015631742f58b4d169624fc49c81f718e22df439b882502d500ae5758a1515462bb45338993005625344a5895310ca21bc5cc87eb016222cc21f842f0a1a16dc2dd88150db21ce44b08a7d0a1616d46b0823c80572a8c5768aeb011a039c01580dd01563174527893f128a07fc63887eb0e6e16a442a82ed191a3bd40da83d70a163f5c51a402b95462bb457589930dbe1b7401f85db0bbe002c39c853b039e16dc29984bf18da01dc49f89451d2a31c43f583d70a221cdc158802a807f1b7436f86d101ce02347ac8075012606b42f986eb099600e418a89450a961fac26a4039816222cc21f84e2800742245768a6715d6000c85a802387d229f2007ca6715d62a4401186d30dda00e2004c00515ae003c00480178e3a293a004c00515ae003c0048adf159a2bb48448685002e011c54880631c862b945338aeb07d229f418289a1156600fc2dd8d1d1932030c80d893f0dea1bcc2b2856310da252c47780b7116a07dc259865c807f2acc1828aeb132601b449f8939128623bc432886f013a2df405b803f00f2))) (q (q (ReplayFast.packedGroup 6 0x171c2f9853f115600e449f809d1c2e477459a4011800205cc006c0cb06920482004c0ff08220d02002c3fd1e0a1a32000c0011ede0022000c001000a2bb40048ad7002200343d980171a8d003600880010d0a0014576800914ce2b5c575899300362a8c50a800d1522004c5758aed154629f400c914501562e6407d401b8012001456b87cf002f005c00f802d1521005e3e78a4f00921a5c559401180021a140028aed00122b5c56f863b0d121a2c5598a4f00221ecc6a386a7002e29f400d8a91004a3f248998e1d0879006e53383050d4e1b4472786eb15d6001c1d883ed1296017c2ed8bfd003a015c2db88ff15c9005e00486a70da2393c3758301000a2b5c31d8a6715d60dcc3b3840715221c14183800707622b944a580170b6e130c1aa88ff07ae017a00bc00515d6299c00487671522001c4a58e4f06e60c04203870500422b92008c00515be00045768a6715ae2bac4c9801114fa0c1400b8aa30a16283c41586650caa01c45f580aa802f00145758a6715da000456f801114fa0214548800915ae1a24559868b149e18ec4c987cf1c9e1a9c375805715ca003c019894b00ea3c5c2ed83d722661aba008c009000a000456b8adf0d122acc3458a4f0d0a2bb45338aeb00222a443b38aa3142a005c8a28ae50c2e06440558b4d127e24e44a288ef10ca2df43f582230d0201d478b8529058e0c24328401794ce2bb4527801100362a42008c55f15d6264c00383b11296003455187cf1c9e1a9c1b986eb00ea01c42ed83d706aa18ba000c0011a8e00145758a1515462bb4004861114ce2b5c4c980110cc2005c53e850b05620c1450787f70f72293c41588ef10de1a740fb8313003245145728e430cae10543ee889108be0afa00cc99315d604cc5074017800a0024000899315d62b5c5338aed154628546a3800d15220044009c39b0336225c2888013003232dc1c04011800a2b7c4c98aeb15ae299c5768001154628546a3800d152200240088897002e293c06e86d1228a1c14059401793262bac56b800d1522005c56f861109e228d400d914515ca185c3aa8c5d082a06a45a6819103ee252c26b85688037225c38280af23ca431400c85750a7a2d5200bc4c309da15ec6e485410e662efa008cd4715462bb4575899314fa142c15883050036283c3fb834b0f7220ac10d80b910de07fc61c80e30a12158c3af864b10b20bb477a88911732013408186dd09950036183800707ba22444a581491dea01c4415868110e20b0c0fe81ff1de100060028aed00021ecc00b800d001200145338ad715d60e6c0158a91087a00b4527804903fa2acc0178a7d060a00448a28ae51c8643cc4798b8506420e9c0628a3506fe012c22782e70c4900461cd843d0086004475c91e5005100be21e889721a6006417c8e37046e0b942528f73050603f2016c39b087a0fa402c802d005215dc7e48a1d1d2900b634e830123ca00b4607402b80120e6c0028a6715ae2bac4c98307000e0ec4422886d003e293c02481fd127a2acc433886111e221e47a48f1315ca00ac53e83ed195227a4633805b0176084410a812b0d5a1b6c40b885301d609d40258293049d00ae44b8dd509d60064252898505f20d1c11980fc803f00145758a67000e21b4004869d07d2025453e8ca913d2038c1078577024647948968c1b217900360028aed0012299c56b8aeb15be007c8a28ae50c2e003452781fd21e623ac47988f516922e1461f8c51197a03645ae820f091a29f41358a9107fa15d48f282f10c160e72006c00515da007c30b8ae5228a2b5c56f863b0002005c3d9800914ce2bac4c9800d1522016451a802714fa0c1401585b71f92175c148802f156600ec481893f05ae0364027803d09a20f0c265884b058a2cec1fa857c8077219469b80ac805f0c042af86a70d42404c89983d7087a2cec2fb820f0872098a015c009180210f40048059004a014c0028a67004e29f4182830115ca2b5c575802923ca00b431c802b005e44cc3748519185a2462017cff9088a14643388c2d074900b62ae86268057016401491e50c721814306839d06020e9c22280e903e233347a44029980218cc31781c90386157400c8ff900fd009e02283fd006a128c00a402580b20c0472786a117fa0dc48f2843d05ba0e7403583a4801b00240028ad70c76299c5758007076223dc4a5800d01ae008423a85b713822bf401e400d800a2bac533800711ee31442468c3f041e252c436830715ae18ec00489931566169c247802314fa0fb40068d19167203d42f4867880470c042a6837300a615d407491e50bee101471a80ed041500865fe855f1c9e1a842ed91e509022ce4171802c803f001457680010012299c01087b3003e2a4402180510d46027c0e185fb08020044319401f949e2b5c56f863b15d60c1c1d8802f124a29f436888970e0a027c00f86a28043000418087b3001200840218023087a009c38284df00221d12011c09b0e061b32010c0050012000402b8ab306022b7c57680170f66299c56b8aeb13262a441d8802114fa003451a82b906f2236477d802301a210ec0328082801b001c43689e9043a18ec47b88d3060e3acc20685f30ac611dc04780a910c234dc0064023800a2a445758a67000e21b453e8ca901c60ec4004805706022b7c56b81cb05720de47298efb023a03442fb89490105) (ReplayFast.packedGroup 5 0x1c8da85b914cd001e00680008007001400080cb000605cc5518a6706ba0d7c2208a4e80070004065800500061c1c74d4003800e000400280cb07d203cc5338363146a0cac0f180031e0a2a42003c0050002032c1f4836514be16bc000800501960fa41b286bb216a2482002c001019600142d2800b0f92001c19d8aa306be3e3c51a400b800a169400080cb000e05cc7108aa3149e0d7c0708a34800f000406580050f960d24204833e800b000406580050026299c576858b14ce00041a480cb07b228d41b18a4f0f9e2b7c5758ad7004e00441878ab3000e1a2447b800b15ca314461f848d041e008a005c00b0002032c1a483d914ce28d41b18a4f00222acc56f8ad70d1218ec5758027061e001c47b88d307620c1c00787cf0602101c4c9870500ce12343bd8bcf179a1e3c107806911d621e404780d5006e077c33d400b95be2b5c00080cb06920f645338a3506c6293c0088ab30d122bac00580010692032c1ec8027061e001c47b801100a60052009c0050002002400980010692032c1ec86bb069e00462af80570d4e00443b582470a320ad437440138002001400480cb0f9e1ac41a483d906ce28dc3da8a310d7628bc013863b0d0e0c3c0b883b111ee004c514801708aa1c848ce401780020d24065800907b2014c35d802702e223dc1878367146228bc3438a37002b1f3c18084070e0a019c2468bbf179a083c034826111e2248c4a086cb0da2022a009c3010f9e015c72786a71c3a035c38f82e30a32045a004c33b033d00160048acd15be2bb453390890002032c56b8013146a0d8c1af8a4f154600142ef8015135a1a8400884810af215d42aa8016802b00540188762800b299c0008a3506be2a8c1b18a4f159a264c57580cb06560064559801b15220ff401a8005002a12ec2738ff90a6a150200dc63b0d12042c1838007076223dc4a587371d8e17cc29f884d007224fc49c8865013a21e470b8b3503821ff461f80cf01820c9c0ff80c8803300442ba83590b95004e1a48dc915f2150c0098f930a8d004e6e48af90a86172c0098e2102ce293a009c0f721123c1405f8a908023126424e8dd50029002600882d90026000400886bb02e64224065834906ce28bc51c8a2d1462177c343801900120ff401a8ff5002a083c65d8a330e0a13a44b683cb000900661b38a37145a28e435d81732112032c18781711c32252c1eb9177002a26b45198499090a26fc2bc8575002f03fc2a3401380223074008800102e642241b38a2f147228b451889ad00021aec06584ab0d42004c1fe808680271a1c31d836712c628dc8da80cb06560c3c0b8830711ee252c435808d1d8e)) (q (ReplayFast.packedGroup 1 0x19840018169000e299c55185b11c420d7c37586ff0e0e434c5278a05146a4514576903f0822396c548400780020024001c003000a0004065872701e6) (ReplayFast.packedGroup 0 0x80cb000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h106 h107 h120 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z866,Z3998,Z866,Z866⟩,Z1563,(R u107 Z2419 107)⟩,⟨⟨(R u7 Z294 7),Z3598,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1039,Z4076,Z1039,Z1039⟩,(R Z1719 u42 42),(R Z2645 u123 123)⟩,⟨⟨Z521,Z3803,Z521,Z521⟩,(R u120 Z1207 120),(R u6 Z1923 6),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z695 7),Z3922,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1427 u90 90) u124 124),(R u44 Z2241 44),Z3178⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,(R Z4016 u90 90),Z921,Z921⟩,Z1585,Z2464⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3633,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4097,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u107 Z1780 107),(R u120 Z2692 120)⟩,⟨⟨(R Z578 u108 108),Z3839,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1291 u58 58),(R u7 Z1962 7),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z732 71),Z3940,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2301,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3505,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4035,Z952,Z952⟩,Z1623,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z386 1),Z3690,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),(R Z4137 u124 124),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2729⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2000 71),(R u120 Z2903 120)⟩,⟨⟨Z772,Z3956,Z772,Z772⟩,Z1499,Z2339,Z3276⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3563,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,(R (R Z4056 u90 90) u114 114),Z998,Z998⟩,(R u1 Z1650 1),Z2594⟩,⟨⟨(R Z468 u90 90),Z3760,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1155 71),(R Z4156 u126 126),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R Z2776 u56 56)⟩,⟨⟨Z656,Z3902,Z656,Z656⟩,Z1388,Z2059,(R u44 Z3071 44)⟩,⟨⟨(R u1 Z806 1),Z3978,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1540,Z2386,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z895 u90 90) u114 114),(R Z4002 u114 114),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1567,Z2424⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3610,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z4082,Z1048,Z1048⟩,(R u106 Z1730 106),Z2650⟩,⟨⟨(R u44 Z534 44),Z3811,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u57 Z1225 57),(R u70 Z1935 70),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z703 7),(R Z3926 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1449,(R u44 (R (R Z2247 u42 42) u43 43) 44),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3470,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4020,Z928,Z928⟩,Z1590,Z2471⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3644,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1795,Z2704⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,(R Z1295 u58 58),(R u7 Z1973 7),(R u120 Z2890 120)⟩,⟨⟨Z745,Z3944,Z745,Z745⟩,Z1482,Z2311,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3515,Z141,Z141⟩,⟨Z973,(R Z4041 u114 114),Z973,Z973⟩,Z1627,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z405 65),Z3706,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z4141,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1849 u108 108),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,Z2005,(R u120 Z2907 120)⟩,⟨⟨Z781,Z3964,Z781,Z781⟩,Z1509,(R Z2355 u42 42),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3570,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,(R (R Z4061 u90 90) u126 126),Z1003,Z1003⟩,(R u1 Z1659 1),Z2610⟩,⟨⟨Z486,Z3774,Z486,Z486⟩,⟨Z1168,Z4161,Z1168,Z1168⟩,Z1890,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u70 Z668 70),Z3906,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1392,(R u122 (R u106 Z2160 106) 122),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z821 65),Z3982,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1545,Z2398,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z4006,Z900,Z900⟩,Z1572,Z2435⟩,⟨⟨(R u71 Z308 71),Z3615,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,(R Z4087 u124 124),Z1057,Z1057⟩,Z1752,Z2657⟩,⟨⟨(R u44 Z542 44),Z3820,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u57 Z1232 57),(R u70 Z1944 70),Z2843⟩,⟨⟨(R u71 Z717 71),Z3930,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1453,Z2280,Z3221⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3481,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,Z4026,Z935,Z935⟩,Z1610,(R Z2483 u108 108)⟩,⟨⟨Z368,Z3661,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4108,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1808 44),Z2713⟩,⟨⟨(R Z602 u5 5),Z3863,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1344 u59 59),(R u7 Z1978 7),(R u120 Z2895 120)⟩,⟨⟨Z752,(R Z3948 u90 90),Z752,Z752⟩,Z1488,(R (R Z2325 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z188,Z3522,Z188,Z188⟩,⟨Z979,(R Z4046 u126 126),Z979,Z979⟩,Z1636,Z2545⟩,⟨⟨Z427,Z3737,Z427,Z427⟩,⟨(R u71 Z1139 71),Z4146,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1860,Z2753⟩,⟨⟨(R u6 Z641 6),Z3885,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,(R Z2034 u56 56),(R u120 Z2911 120)⟩,⟨⟨Z789,Z3968,Z789,Z789⟩,(R Z1531 u126 126),(R u106 Z2360 106),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3577,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4065,Z1022,Z1022⟩,(R u65 Z1679 65),(R Z2619 u59 59)⟩,⟨⟨(R u107 Z504 107),Z3780,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1191,(R Z1901 u69 69),Z2819⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1400,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u57 Z3117 57)⟩,⟨⟨Z845,Z3986,Z845,Z845⟩,Z1550,Z2410,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z4012 u126 126),Z907,Z907⟩,Z1578,(R u44 Z2442 44)⟩,⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4093,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 Z1774 107),Z2667⟩,⟨⟨Z567,Z3830,Z567,Z567⟩,Z1275,(R u70 Z1950 70),Z2847⟩,⟨⟨(R u71 Z726 71),(R Z3936 u126 126),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2289,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3495,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z4031,Z945,Z945⟩,Z1619,(R Z2487 u108 108)⟩,⟨⟨(R u1 Z377 1),Z3675,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z4132,Z1105,Z1105⟩,Z1822,Z2723⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,(R Z1348 u59 59),(R u71 Z1993 71),(R u120 Z2899 120)⟩,⟨⟨Z761,Z3952,Z761,Z761⟩,Z1493,Z2331,Z3268⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3547,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z991,(R Z4050 u90 90),Z991,Z991⟩,Z1640,(R Z2563 u58 58)⟩,⟨⟨Z448,Z3756,Z448,Z448⟩,⟨(R u71 Z1148 71),(R (R Z4151 u114 114) u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1869,Z2761⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,Z2048,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z798 1),(R Z3974 u124 124),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1535,(R Z2379 u126 126),Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3589,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4071,Z1032,Z1032⟩,Z1699,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z512,Z3787,Z512,Z512⟩,(R u120 Z1198 120),(R u6 Z1912 6),Z2824⟩,⟨⟨Z686,Z3914,Z686,Z686⟩,Z1418,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u57 Z3124 57)⟩,⟨⟨Z856,Z3990,Z856,Z856⟩,Z1558,(R u107 Z2414 107),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3999,Z868,Z868⟩,Z1564,(R u107 Z2420 107)⟩,⟨⟨(R u7 Z295 7),Z3602,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4077,Z1041,Z1041⟩,Z1720,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z527,Z3805,Z527,Z527⟩,Z1210,(R u6 Z1924 6),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z697 7),Z3923,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u44 Z2242 44),(R Z3179 u58 58)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4017,Z924,Z924⟩,Z1586,Z2465⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3635,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4099 u124 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1783 107),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R Z579 u108 108),Z3841,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1292 u58 58),(R u7 Z1967 7),(R u120 Z2887 120)⟩,⟨⟨Z735,Z3941,Z735,Z735⟩,(R (R Z1479 u89 89) u125 125),Z2302,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3506,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z4036,Z958,Z958⟩,Z1624,(R u57 Z2499 57)⟩,⟨⟨Z391,Z3697,Z391,Z391⟩,⟨(R u7 Z1120 7),(R Z4138 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1838,Z2736⟩,⟨⟨Z622,Z3878,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2002 71),(R u120 Z2904 120)⟩,⟨⟨Z775,Z3961,Z775,Z775⟩,Z1500,Z2343,Z3277⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,(R Z4057 u90 90),Z999,Z999⟩,(R u1 Z1653 1),Z2595⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4157,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1884,(R Z2777 u56 56)⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R u57 Z2081 57),(R u44 Z3072 44)⟩,⟨⟨(R u1 Z808 1),Z3979,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1541,Z2390,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z896 u90 90) u114 114),Z4003,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1569,(R u107 Z2425 107)⟩,⟨⟨(R u71 Z301 71),Z3611,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),(R Z4083 u114 114),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1742 u114 114),Z2651⟩,⟨⟨(R u44 Z536 44),Z3816,(R u44 Z536 44),(R u44 Z536 44)⟩,(R u57 Z1226 57),(R u70 Z1938 70),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z704 7),Z3927,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1450,Z2276,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3472,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z4023,Z929,Z929⟩,Z1601,Z2475⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3645,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4105,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,Z2706⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,Z1322,(R u7 Z1974 7),(R u120 Z2891 120)⟩,⟨⟨Z746,Z3945,Z746,Z746⟩,Z1485,Z2317,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3517,Z161,Z161⟩,⟨Z975,Z4042,Z975,Z975⟩,Z1629,(R u57 Z2506 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3725,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),Z4142,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1850 u108 108),(R Z2750 u125 125)⟩,⟨⟨Z633,Z3882,Z633,Z633⟩,Z1376,Z2011,(R u120 Z2908 120)⟩,⟨⟨Z784,(R Z3965 u114 114),Z784,Z784⟩,Z1510,(R u106 Z2356 106),(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3572,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,(R Z4062 u90 90),Z1004,Z1004⟩,Z1661,(R Z2615 u59 59)⟩,⟨⟨(R Z496 u43 43),Z3775,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1174,(R (R Z4165 u124 124) u126 126),Z1174,Z1174⟩,Z1892,Z2806⟩,⟨⟨(R u70 Z670 70),(R Z3907 u90 90),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,(R u106 Z2161 106),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z824 65),(R Z3983 u90 90),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1546,(R Z2404 u43 43),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,(R Z4009 u124 124),Z902,Z902⟩,Z1573,(R u44 Z2436 44)⟩,⟨⟨(R u71 Z309 71),Z3616,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),(R Z4088 u126 126),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1758,Z2661⟩,⟨⟨(R u44 Z543 44),Z3823,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2844⟩,⟨⟨(R u71 Z720 71),(R Z3933 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1454,Z2281,Z3225⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3488,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4027,Z937,Z937⟩,Z1612,(R Z2484 u108 108)⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),(R Z4110 u124 124),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u44 Z1813 44),Z2719⟩,⟨⟨Z607,Z3864,Z607,Z607⟩,(R Z1345 u59 59),Z1979,(R u120 Z2896 120)⟩,⟨⟨Z755,Z3949,Z755,Z755⟩,Z1490,(R (R Z2327 u105 105) u125 125),Z3264⟩⟩,⟨⟨⟨Z189,Z3524,Z189,Z189⟩,⟨Z981,Z4047,Z981,Z981⟩,Z1637,Z2548⟩,⟨⟨Z433,Z3742,Z433,Z433⟩,⟨(R u71 Z1142 71),(R Z4147 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1863,Z2758⟩,⟨⟨(R u6 Z642 6),Z3886,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,(R u120 Z2040 120),(R u57 Z2923 57)⟩,⟨⟨Z790,Z3969,Z790,Z790⟩,(R (R Z1532 u90 90) u126 126),(R u106 Z2362 106),Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3579,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4068,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1687 u105 105) u113 113),(R Z2620 u59 59)⟩,⟨⟨Z506,Z3783,Z506,Z506⟩,(R u120 Z1193 120),(R Z1903 u69 69),Z2820⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1406,(R u107 Z2214 107),(R u57 Z3118 57)⟩,⟨⟨Z847,Z3987,Z847,Z847⟩,Z1552,Z2411,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4013,Z913,Z913⟩,Z1579,(R u44 Z2446 44)⟩,⟨⟨(R u71 Z313 71),Z3629,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4094,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1775,(R u120 Z2679 120)⟩,⟨⟨(R Z575 u108 108),Z3833,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1277,(R u70 Z1951 70),Z2849⟩,⟨⟨(R u71 Z727 71),Z3937,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2297,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3498,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,(R Z4032 u90 90),Z947,Z947⟩,Z1620,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z379 1),Z3677,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,(R Z4133 u114 114),Z1110,Z1110⟩,Z1826,Z2724⟩,⟨⟨Z613,Z3874,Z613,Z613⟩,Z1354,(R u71 Z1994 71),(R u120 Z2900 120)⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,Z1494,Z2332,Z3270⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3548,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,(R Z4051 u90 90),Z992,Z992⟩,(R u1 Z1644 1),(R Z2565 u58 58)⟩,⟨⟨(R u106 Z451 106),Z3757,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1150 71),(R Z4152 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1874 u5 5),Z2762⟩,⟨⟨(R u6 Z650 6),Z3898,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u120 Z2049 120),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z800 1),(R Z3975 u126 126),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1536,Z2382,Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3591,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z4072,Z1034,Z1034⟩,Z1705,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u107 Z513 107),Z3789,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1200,(R u6 Z1914 6),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z688 7),Z3915,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1423 u90 90) u124 124),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3167⟩,⟨⟨Z858,Z3991,Z858,Z858⟩,Z1560,(R u107 Z2415 107),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3385,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z4000,Z872,Z872⟩,Z1565,(R u107 Z2421 107)⟩,⟨⟨(R u7 Z296 7),Z3603,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4078,Z1043,Z1043⟩,(R u106 Z1721 106),Z2647⟩,⟨⟨Z528,Z3806,Z528,Z528⟩,(R u57 Z1220 57),(R u6 Z1925 6),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z700 7),Z3924,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1430,(R u44 Z2243 44),(R Z3180 u58 58)⟩⟩,⟨⟨⟨Z35,Z3458,Z35,Z35⟩,⟨Z925,Z4018,Z925,Z925⟩,Z1587,Z2469⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3639,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),(R Z4100 u126 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1786 107),Z2700⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,(R Z1293 u58 58),(R u7 Z1968 7),(R u120 Z2888 120)⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,(R (R Z1480 u89 89) u125 125),Z2304,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3509,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,Z4039,Z964,Z964⟩,Z1625,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3701,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z4139,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1846 u108 108),Z2742⟩,⟨⟨Z625,Z3879,Z625,Z625⟩,(R Z1373 u123 123),(R u71 Z2003 71),(R u120 Z2905 120)⟩,⟨⟨Z777,Z3962,Z777,Z777⟩,Z1502,Z2345,Z3280⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,(R Z4058 u90 90),Z1000,Z1000⟩,(R u1 Z1655 1),Z2601⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,⟨Z1158,(R Z4159 u124 124),Z1158,Z1158⟩,Z1886,(R u120 Z2782 120)⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u57 Z2083 57),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R u1 Z811 1),Z3980,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1543,Z2392,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3410,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z897 u90 90) u114 114),Z4004,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1570,(R u107 Z2427 107)⟩,⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z4084,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,Z2655⟩,⟨⟨Z538,Z3817,Z538,Z538⟩,(R u57 Z1229 57),(R u70 Z1940 70),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z706 7),Z3928,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1451,Z2277,Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3477,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4024,Z931,Z931⟩,Z1608,Z2476⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3651,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),(R Z4106 u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1801 44),Z2707⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,Z1327,(R u7 Z1976 7),(R u120 Z2892 120)⟩,⟨⟨Z749,Z3946,Z749,Z749⟩,Z1486,(R (R Z2323 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3519,Z163,Z163⟩,⟨Z976,Z4043,Z976,Z976⟩,Z1634,Z2511⟩,⟨⟨Z421,Z3733,Z421,Z421⟩,⟨(R u7 Z1129 7),(R Z4144 u124 124),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1851 u108 108),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3883,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,Z2013,(R u120 Z2909 120)⟩,⟨⟨Z786,(R Z3966 u114 114),Z786,Z786⟩,(R (R Z1529 u90 90) u126 126),Z2357,Z3300⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3574,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z4063,Z1013,Z1013⟩,(R u65 Z1670 65),(R Z2616 u59 59)⟩,⟨⟨Z501,Z3776,Z501,Z501⟩,⟨(R Z1186 u56 56),(R Z4166 u124 124),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1895,Z2817⟩,⟨⟨(R u70 Z673 70),(R Z3908 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,(R u122 (R u106 Z2162 106) 122),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z830 65),(R Z3984 u90 90),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,(R Z2407 u43 43),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,(R Z4010 u124 124),Z903,Z903⟩,Z1575,Z2439⟩,⟨⟨(R u71 Z310 71),Z3617,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4089,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1768 u43 43),Z2662⟩,⟨⟨Z554,Z3824,Z554,Z554⟩,Z1237,(R u70 Z1947 70),Z2845⟩,⟨⟨(R u71 Z721 71),(R Z3934 u124 124),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2283,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3489,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,(R Z4029 u124 124),Z939,Z939⟩,Z1613,Z2485⟩,⟨⟨(R u1 Z373 1),Z3668,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),(R Z4111 u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1814 44),Z2721⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,(R Z1346 u59 59),(R u71 Z1988 71),(R u120 Z2897 120)⟩,⟨⟨Z758,Z3950,Z758,Z758⟩,Z1491,(R (R Z2328 u105 105) u125 125),Z3265⟩⟩,⟨⟨⟨Z190,Z3545,Z190,Z190⟩,⟨Z986,(R Z4048 u90 90),Z986,Z986⟩,Z1638,Z2554⟩,⟨⟨(R Z443 u42 42),Z3746,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1144 71),(R Z4148 u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1864,Z2759⟩,⟨⟨(R u6 Z644 6),Z3895,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,(R u120 Z2043 120),(R u57 Z2925 57)⟩,⟨⟨Z792,Z3970,Z792,Z792⟩,(R (R Z1533 u90 90) u126 126),(R u106 Z2366 106),Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3582,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4069,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,Z2626⟩,⟨⟨(R u107 Z507 107),Z3784,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1194,Z1905,Z2821⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1407,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u57 Z3122 57)⟩,⟨⟨Z849,Z3988,Z849,Z849⟩,Z1553,Z2412,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4014,Z916,Z916⟩,Z1581,(R u44 Z2448 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3631,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),(R Z4095 u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 Z1777 107),(R u120 Z2680 120)⟩,⟨⟨(R Z576 u108 108),Z3835,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1280,Z1952,Z2850⟩,⟨⟨(R u71 Z729 71),Z3938,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1476 u89 89) u125 125),Z2299,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3500,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z4033,Z950,Z950⟩,Z1621,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z383 1),Z3686,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),Z4134,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1828,Z2725⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,Z1365,(R u71 Z1997 71),(R u120 Z2901 120)⟩,⟨⟨Z769,Z3954,Z769,Z769⟩,Z1496,Z2333,Z3271⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3550,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,(R Z4054 u90 90),Z993,Z993⟩,(R u1 Z1647 1),(R Z2566 u58 58)⟩,⟨⟨(R u106 Z454 106),Z3758,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1152 71),Z4153,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1875 u5 5),Z2770⟩,⟨⟨(R u6 Z651 6),Z3900,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u120 Z2051 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z802 1),(R Z3976 u126 126),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1538,Z2384,Z3323⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3593,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,(R Z4074 u124 124),Z1035,Z1035⟩,(R Z1715 u42 42),(R Z2643 u113 113)⟩,⟨⟨(R u107 Z516 107),Z3792,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u120 Z1202 120),(R u6 Z1915 6),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z691 7),Z3916,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1424 u90 90) u124 124),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3172⟩,⟨⟨Z860,Z3992,Z860,Z860⟩,Z1561,Z2416,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3386,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z892 u90 90),(R Z4001 u114 114),(R Z892 u90 90),(R Z892 u90 90)⟩,Z1566,Z2422⟩,⟨⟨(R u7 Z297 7),Z3608,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,(R u106 Z1724 106),Z2649⟩,⟨⟨(R u44 Z531 44),Z3808,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u57 Z1223 57),Z1926,(R u120 Z2837 120)⟩,⟨⟨(R u7 Z701 7),(R Z3925 u114 114),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R u44 (R (R Z2245 u42 42) u43 43) 44),(R Z3181 u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3469,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4019,Z926,Z926⟩,Z1589,Z2470⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3641,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4101,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 Z1789 107),Z2703⟩,⟨⟨Z584,Z3858,Z584,Z584⟩,(R Z1294 u58 58),(R u7 Z1971 7),(R u120 Z2889 120)⟩,⟨⟨Z743,Z3943,Z743,Z743⟩,Z1481,Z2306,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3512,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z4040,Z972,Z972⟩,Z1626,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3703,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),(R Z4140 u114 114),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1847 u108 108),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3880,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2004 71),(R u120 Z2906 120)⟩,⟨⟨Z778,Z3963,Z778,Z778⟩,Z1505,(R Z2351 u42 42),Z3283⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,(R (R Z4060 u90 90) u124 124),Z1002,Z1002⟩,(R u1 Z1658 1),Z2607⟩,⟨⟨Z480,Z3773,Z480,Z480⟩,⟨Z1163,(R Z4160 u126 126),Z1163,Z1163⟩,Z1889,(R u120 Z2783 120)⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R (R Z2086 u42 42) u43 43),(R u57 Z3106 57)⟩,⟨⟨Z814,Z3981,Z814,Z814⟩,Z1544,Z2396,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4005,Z898,Z898⟩,Z1571,Z2432⟩,⟨⟨(R u71 Z303 71),Z3614,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4085,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,Z2656⟩,⟨⟨(R u44 Z540 44),Z3818,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u57 Z1231 57),(R u70 Z1941 70),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z714 71),Z3929,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1452,Z2278,Z3220⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3479,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,(R Z4025 u114 114),Z933,Z933⟩,Z1609,(R Z2482 u108 108)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3656,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,Z2710⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1333,(R u7 Z1977 7),(R u120 Z2893 120)⟩,⟨⟨Z751,(R Z3947 u90 90),Z751,Z751⟩,Z1487,(R Z2324 u105 105),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z187,Z3521,Z187,Z187⟩,⟨Z977,(R Z4045 u124 124),Z977,Z977⟩,Z1635,Z2542⟩,⟨⟨Z424,Z3735,Z424,Z424⟩,⟨(R u7 Z1130 7),(R Z4145 u126 126),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3884,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,Z2022,(R u120 Z2910 120)⟩,⟨⟨Z787,Z3967,Z787,Z787⟩,(R (R Z1530 u90 90) u126 126),Z2359,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3575,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z4064,Z1019,Z1019⟩,(R u65 Z1673 65),(R Z2618 u59 59)⟩,⟨⟨Z503,Z3778,Z503,Z503⟩,⟨(R Z1187 u56 56),(R Z4167 u126 126),(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R Z1900 u69 69),Z2818⟩,⟨⟨(R u70 Z674 70),Z3909,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,(R u122 (R u106 Z2163 106) 122),(R u57 Z3116 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3985,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,(R u107 Z2409 107),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R Z4011 u126 126),Z905,Z905⟩,Z1576,(R u44 Z2440 44)⟩,⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z4090,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1770 u43 43),Z2663⟩,⟨⟨Z564,Z3825,Z564,Z564⟩,Z1274,(R u70 Z1949 70),Z2846⟩,⟨⟨(R u71 Z723 71),(R Z3935 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2287,(R Z3232 u59 59)⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨Z942,(R Z4030 u126 126),Z942,Z942⟩,Z1615,(R Z2486 u108 108)⟩,⟨⟨(R u1 Z376 1),Z3670,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z4112,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u44 Z1819 44),Z2722⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,(R Z1347 u59 59),(R u71 Z1991 71),(R u120 Z2898 120)⟩,⟨⟨Z760,Z3951,Z760,Z760⟩,Z1492,Z2329,Z3267⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3546,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z987,(R Z4049 u90 90),Z987,Z987⟩,Z1639,(R Z2562 u58 58)⟩,⟨⟨(R Z447 u42 42),Z3754,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u71 Z1146 71),(R (R Z4150 u114 114) u124 124),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1866,Z2760⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R u120 Z2045 120),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z795 1),(R Z3973 u124 124),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,(R u106 Z2368 106),Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3585,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),(R Z4070 u114 114),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1696,Z2639⟩,⟨⟨(R u107 Z510 107),Z3786,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u120 Z1196 120),(R u6 Z1909 6),Z2823⟩,⟨⟨Z682,Z3913,Z682,Z682⟩,Z1409,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u57 Z3123 57)⟩,⟨⟨Z854,Z3989,Z854,Z854⟩,Z1555,(R u107 Z2413 107),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z4015,Z919,Z919⟩,Z1584,Z2459⟩,⟨⟨Z315,Z3632,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4096,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,Z2683⟩,⟨⟨(R Z577 u108 108),Z3837,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1286,Z1958,Z2858⟩,⟨⟨(R u71 Z730 71),Z3939,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1477 u89 89) u125 125),Z2300,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3501,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4034,Z951,Z951⟩,Z1622,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z385 1),Z3689,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z4135,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1829,Z2726⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1999 71),(R u120 Z2902 120)⟩,⟨⟨Z771,Z3955,Z771,Z771⟩,Z1497,Z2337,Z3274⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3560,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,(R Z4055 u90 90),Z995,Z995⟩,(R u1 Z1649 1),(R Z2567 u58 58)⟩,⟨⟨(R u106 Z460 106),Z3759,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1153 71),(R Z4155 u124 124),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2771⟩,⟨⟨(R u6 Z653 6),Z3901,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R u120 Z2054 120),Z3070⟩,⟨⟨(R u1 Z804 1),Z3977,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1539,Z2385,Z3325⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3596,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1037,(R Z4075 u126 126),Z1037,Z1037⟩,(R Z1717 u42 42),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u107 Z519 107),Z3801,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u120 Z1204 120),(R u6 Z1921 6),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1425 u90 90) u124 124),(R u44 Z2240 44),Z3173⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,Z1562,Z2418,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
