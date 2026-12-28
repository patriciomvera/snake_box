import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1093269 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12416639145) (lf 1843297) (lf 3473785)) (node (lf 84672462880915) (lf 869299194036617376) (lf 136904835915977) (lf 15301927012)) (node (lf 10671579287) (lf 5436448837) (lf 1711438235534327868) (lf 102266795671606)) (node (lf 11879686309) (lf 66526426865689) (lf 3506473) (lf 125358956118106))) (node (node (lf 1122437) (lf 1531963) (lf 1013431976714764448) (lf 10200743941)) (node (lf 47832446984211) (lf 918844288368394372) (lf 139104396091597) (lf 13422960712)) (node (lf 123708011454617) (lf 1071978771065200838) (lf 70927023743073) (lf 117660227125306)) (node (lf 1450033) (lf 1794139) (lf 3506497) (lf 139653278580836))) (node (node (lf 9887797121271134814212) (lf 16980091037) (lf 196819561537574) (lf 14630469637)) (node (lf 119307817394325) (lf 118211393151171) (lf 13577380161131920359472) (lf 16912449553)) (node (lf 30239321546787) (lf 5704818709) (lf 3219847) (lf 131954281152576)) (node (lf 12416491669) (lf 123709890977997) (lf 3408215) (lf 12416491669))) (node (node (lf 1695903) (lf 9371810785588751483038) (lf 62129454243881) (lf 1187847)) (node (lf 10537361557) (lf 128106595147973) (lf 1675407239156629588) (lf 138548666662936)) (node (lf 89464347790445215167578120) (lf 1777753) (lf 3326223) (lf 15033172052)) (node (lf 104465954168998) (lf 69825364451407) (lf 3424615) (lf 104465954168998)))) (node (node (node (lf 1204359) (lf 136902151184567) (lf 106390194929471084095537232) (lf 3391869)) (node (lf 10268876947) (lf 581699) (lf 132506789388457) (lf 16643981319)) (node (lf 14966841503) (lf 14832738501) (lf 210015311880254) (lf 117659958689846)) (node (lf 15906218149) (lf 66526426767385) (lf 3359031) (lf 138553095848026))) (node (node (lf 188423) (lf 35738222026781) (lf 1876069) (lf 12214255621)) (node (lf 118209782145171) (lf 43435608825923) (lf 1135039063399170220) (lf 14362484822)) (node (lf 319523) (lf 62128917192783) (lf 70926889590881) (lf 126456320278586)) (node (lf 62125695672361) (lf 122060556427418) (lf 3342663) (lf 139653412798566))) (node (node (lf 1417373) (lf 69823350956091) (lf 131407143297191) (lf 15301640197)) (node (lf 1269787) (lf 7896134315035445444742) (lf 1085498367919587536) (lf 100065759117336)) (node (lf 56628540153895) (lf 1540282755513507862) (lf 3482023) (lf 13422461000)) (node (lf 12349374612) (lf 139103322218653) (lf 3539287) (lf 12349374612))) (node (node (lf 139273) (lf 70922862469153) (lf 62129454227529) (lf 11275395112)) (node (lf 14832378013) (lf 128107132035269) (lf 16712007896) (lf 105564391079976)) (node (lf 128104447402149) (lf 48934106603545) (lf 3424537) (lf 16643981396)) (node (lf 104465886920854) (lf 123710025195735) (lf 3285391) (lf 104465886920854)))) (node (node (node (lf 1597587) (lf 12953526425) (lf 123710025212121) (lf 3408255)) (node (lf 1237015) (lf 46734143692867) (lf 136905372803273) (lf 17046757502)) (node (lf 35736342732825) (lf 6376005711) (lf 140203706269886) (lf 126456051843126)) (node (lf 385063) (lf 136903762043081) (lf 3522871) (lf 131956428636256))) (node (node (lf 1237127) (lf 139101174472891) (lf 130307497435301) (lf 12885426181)) (node (lf 7896026205551422750854) (lf 56630151028807) (lf 1144046262788341966) (lf 15301640209)) (node (lf 10773348923200854310916) (lf 101553310987325458780586000) (lf 70926889394241) (lf 139650460008506)) (node (lf 91882494649641645491191824) (lf 68725987057755) (lf 3457353) (lf 138555109113976))) (node (node (lf 9961593105864873607174) (lf 69823216705567) (lf 1071984270166769830) (lf 16107044869)) (node (lf 87421711769747) (lf 48933703852041) (lf 1085498367650955440) (lf 10201235480)) (node (lf 127005875314855) (lf 122610110881943) (lf 3178765) (lf 125357748158536)) (node (lf 31339772698647) (lf 1826911) (lf 3318163) (lf 31339772698647))) (node (node (lf 1187977) (lf 96718788228421268019740704) (lf 62129453998121) (lf 13422878792)) (node (lf 8117414157133615939732) (lf 8560262138234951729288) (lf 136904768684216) (lf 119858042454056)) (node (lf 8560118005452542083208) (lf 66526426882121) (lf 3277089) (lf 123159664394326)) (node (lf 66524816023607) (lf 123710025162959) (lf 3457393) (lf 66524816023607)))) (node (node (node (lf 73733) (lf 16711622809) (lf 123709890961569) (lf 3539327)) (node (lf 30238650343447) (lf 97926681115943859833552900) (lf 9150666052579047833768) (lf 12215001142)) (node (lf 87045020344130017658339344) (lf 16040730831) (lf 70927023841345) (lf 139650191573046)) (node (lf 12819226791) (lf 136904298930329) (lf 3350935) (lf 126459138850916))) (node (node (lf 110512261243017) (lf 12953559213) (lf 129757741613220) (lf 688133)) (node (lf 84628054252196339615170568) (lf 98531217821735768159698950) (lf 62129454063665) (lf 16107044881)) (node (lf 15369314469) (lf 8265082710607389065360) (lf 70926084087873) (lf 119859653066816)) (node (lf 8855234388183685070992) (lf 68725987057749) (lf 3391829) (lf 8855234388183685070992))) (node (node (lf 1302663) (lf 140200686117047) (lf 57731273498697) (lf 16912449541)) (node (lf 1286173) (lf 99135754527527676485877768) (lf 991317) (lf 125354526933016)) (node (lf 8486285992611741450374) (lf 122060287959190) (lf 3326221) (lf 138551887888456)) (node (lf 11437260579666835849238) (lf 69825498701911) (lf 3490145) (lf 11437260579666835849238))) (node (node (lf 1234000593027235859) (lf 106115691389089) (lf 128108608659657) (lf 14362402902)) (node (lf 6375858207) (lf 745551) (lf 2089179) (lf 131952670539816)) (node (lf 483363) (lf 66526963769429) (lf 3375401) (lf 136353804124246)) (node (lf 66524816023593) (lf 140202699612375) (lf 3252619) (lf 66524816023593))))) (node (node (node (node (lf 1204357) (lf 12416639129) (lf 53332689952801) (lf 3506553)) (node (lf 1220629) (lf 869298094524989600) (lf 136904835915945) (lf 15436144742)) (node (lf 12819095707) (lf 14027432133) (lf 139104060407996) (lf 105565330604086)) (node (lf 12685025453) (lf 66526963769417) (lf 3522857) (lf 126458467762266))) (node (node (lf 1220741) (lf 1414164371881811994) (lf 1013431976714698912) (lf 10201636888)) (node (lf 47832447049751) (lf 1026930679425286276) (lf 139104396091565) (lf 688145)) (node (lf 7084274890716363292816) (lf 1712209) (lf 70927023743041) (lf 119859250413626)) (node (lf 62125695688745) (lf 1558297154291458074) (lf 3522881) (lf 131956831289446))) (node (node (lf 1286289) (lf 9298023808194401632412) (lf 1612345848116068390) (lf 14630821978)) (node (lf 119309428007061) (lf 127007486173379) (lf 13577380161131920359472) (lf 16912621692)) (node (lf 56627600613411) (lf 12544200349672429617172) (lf 3350935) (lf 136352327729216)) (node (lf 12684927125) (lf 139103322218715) (lf 3424599) (lf 12684927125))) (node (node (lf 1695919) (lf 9371806279240076607646) (lf 66527500755017) (lf 1105937)) (node (lf 12684861595) (lf 119311039013063) (lf 2039929) (lf 139648178307096)) (node (lf 89464347826474012186542088) (lf 53332287348821) (lf 3391763) (lf 15301640276)) (node (lf 104465954168982) (lf 69825364451359) (lf 3457383) (lf 104465954168982)))) (node (node (node (lf 1335431) (lf 136901614297257) (lf 106390194929471084095537184) (lf 3416479)) (node (lf 10537312403) (lf 13356277955) (lf 136904835899593) (lf 16644104312)) (node (lf 1318945) (lf 15906480325) (lf 1720445434923302974) (lf 119858981978166)) (node (lf 15906349229) (lf 123709622509769) (lf 3424567) (lf 139652607492186))) (node (node (lf 319495) (lf 68723839311931) (lf 130307766132933) (lf 12214902838)) (node (lf 118209782210711) (lf 47833655337027) (lf 140203907735783) (lf 14630920282)) (node (lf 11208532131) (lf 53331750395977) (lf 70926889590849) (lf 131953878499386)) (node (lf 62126769446957) (lf 1810525) (lf 3375433) (lf 136355548954736))) (node (node (lf 1679517) (lf 69823350956087) (lf 130857454854342) (lf 15301910628)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 1085498367919587504) (lf 102264782405656)) (node (lf 56628003266595) (lf 1540279456911376406) (lf 3514795) (lf 117661166649416)) (node (lf 12617810068) (lf 1008927827197264028) (lf 3391835) (lf 12617810068))) (node (node (lf 270353) (lf 96718788228421268288241712) (lf 62129454227497) (lf 12214919222)) (node (lf 12684861589) (lf 128107668906181) (lf 16712007864) (lf 109962437656616)) (node (lf 128104984289445) (lf 53332287348809) (lf 3490073) (lf 16912449620)) (node (lf 1515577) (lf 123710025195727) (lf 3375473) (lf 1515577)))) (node (node (node (lf 1597603) (lf 16711688377) (lf 123710025179345) (lf 3441023)) (node (lf 17044108140563) (lf 55530236715075) (lf 136905372803241) (lf 10201735192)) (node (lf 53328528777241) (lf 647239) (lf 70927023841401) (lf 131953610063926)) (node (lf 11879702695) (lf 119311441666201) (lf 3391803) (lf 136354475212896))) (node (node (lf 1368199) (lf 12685107373) (lf 129757943210180) (lf 12885991488)) (node (lf 1253401) (lf 56630687899719) (lf 1144046262788341934) (lf 15302008932)) (node (lf 125905424130211) (lf 101553901350691461298487312) (lf 70926621089889) (lf 109964048269376)) (node (lf 132504104607917) (lf 53332555816989) (lf 3490121) (lf 139654620758136))) (node (node (lf 1302673) (lf 69823216672799) (lf 130857387475110) (lf 16107217008)) (node (lf 102815008792731) (lf 99135754527527676485877828) (lf 1085497268139327664) (lf 117657945423896)) (node (lf 100617059360931) (lf 119311441649815) (lf 3195149) (lf 126457259802696)) (node (lf 1396149973103861798) (lf 53332690034775) (lf 3375457) (lf 1396149973103861798))) (node (node (lf 1319057) (lf 106115691421881) (lf 66527500509225) (lf 688135)) (node (lf 1302559) (lf 8560262142083443769480) (lf 2089213) (lf 123156577386536)) (node (lf 8560118009301034107016) (lf 48934106505241) (lf 3178789) (lf 125358687682646)) (node (lf 31339772715033) (lf 140202833862871) (lf 3482023) (lf 31339772715033)))) (node (node (node (lf 172037) (lf 136902151184553) (lf 123709622460577) (lf 1105925)) (node (lf 47830836387863) (lf 125907571876035) (lf 139104396091621) (lf 12483436602)) (node (lf 87046201075363972919820304) (lf 14966972615) (lf 70927023808625) (lf 105565599039546)) (node (lf 16040452263) (lf 136903761928345) (lf 3375425) (lf 131956697071716))) (node (node (lf 6198790635083801870468) (lf 12953559197) (lf 1062977070777794724) (lf 1089620)) (node (lf 84628054252200188107210760) (lf 127007083520195) (lf 1657395039200673872) (lf 16107315312)) (node (lf 15369347237) (lf 8855378520966094717072) (lf 3162371) (lf 123158187999296)) (node (lf 8855301943827497320592) (lf 53332555767837) (lf 3424597) (lf 8855301943827497320592))) (node (node (lf 1433735) (lf 140200551866551) (lf 57731273498665) (lf 16912523388)) (node (lf 4093911069) (lf 99135754527527676485861384) (lf 1024101) (lf 126454038577176)) (node (lf 8486322021408760414342) (lf 118761685827734) (lf 3162383) (lf 139651399532616)) (node (lf 105015777091735) (lf 69825498701903) (lf 3514795) (lf 105015777091735))) (node (node (lf 10134659219) (lf 869299194305118384) (lf 128108608659625) (lf 14630838362)) (node (lf 10805829787) (lf 745539) (lf 2089147) (lf 136350717116456)) (node (lf 401453) (lf 53332287332377) (lf 3408169) (lf 138552827412566)) (node (lf 66524816023577) (lf 122610245099679) (lf 3375481) (lf 66524816023577))))) (node (node (node (node (lf 1335429) (lf 16711622839) (lf 53332287299617) (lf 3187075)) (node (lf 46730922074131) (lf 1597507) (lf 136905372803301) (lf 16107044871)) (node (lf 12819095703) (lf 14832771277) (lf 2089087) (lf 109963377180726)) (node (lf 15906250925) (lf 53332287234073) (lf 3178801) (lf 131956025983066))) (node (node (lf 1351813) (lf 104466222637210) (lf 1013431976446263456) (lf 11274616837)) (node (lf 118209782161559) (lf 1026932878649892996) (lf 139104127590605) (lf 1187924)) (node (lf 8264866511433774596240) (lf 53331750412361) (lf 70927023611969) (lf 123157785346106)) (node (lf 62126769446959) (lf 14967087323) (lf 3547567) (lf 136354877866086))) (node (node (lf 1417361) (lf 1564735) (lf 1612345848116068390) (lf 15033171973)) (node (lf 7969822190145161576584) (lf 127008023044291) (lf 132507192107217) (lf 17046839422)) (node (lf 30239724216359) (lf 1761367) (lf 3416479) (lf 138551351017536)) (node (lf 12617973924) (lf 123709890977949) (lf 3473751) (lf 12617973924))) (node (node (lf 927837191354318982) (lf 1581121) (lf 66527500754985) (lf 10201653272)) (node (lf 10805813397) (lf 128106595147913) (lf 13872528070709319761976) (lf 100066832859176)) (node (lf 89464347826477860678582280) (lf 48934106603593) (lf 3375385) (lf 15435874388)) (node (lf 101167352037526) (lf 69825364418639) (lf 3506535) (lf 101167352037526)))) (node (node (node (lf 1597575) (lf 136901614297241) (lf 106390194929471083827036192) (lf 3359103)) (node (lf 10537345173) (lf 13289160899) (lf 136904835899561) (lf 16912449543)) (node (lf 35736342749209) (lf 663631) (lf 1720445434923302974) (lf 123157516910646)) (node (lf 1062952877965025444) (lf 136904298930391) (lf 3473719) (lf 125359358771296))) (node (node (lf 581639) (lf 11658900736126696652828) (lf 130307766132901) (lf 12482723845)) (node (lf 6715326495144419672198) (lf 56629748359235) (lf 132507192058063) (lf 15033171985)) (node (lf 11141415075) (lf 62128917192781) (lf 70926889525345) (lf 136351925076026)) (node (lf 62126769446953) (lf 53332555817045) (lf 3408201) (lf 138554572243056))) (node (node (lf 1679533) (lf 69823216705591) (lf 130857454854310) (lf 15435874309)) (node (lf 50031738740763) (lf 8486466157489704943750) (lf 8892402629997261095088) (lf 105563317338136)) (node (lf 56628540137507) (lf 12617996333166656798742) (lf 3547567) (lf 119860189937736)) (node (lf 103366442385556) (lf 1135028616763637916) (lf 3440987) (lf 103366442385556))) (node (node (lf 401425) (lf 96718788228421268288241696) (lf 57731139051561) (lf 12483354682)) (node (lf 14832345237) (lf 119310502109321) (lf 16711876792) (lf 11274977320)) (node (lf 6789194545579406164104) (lf 66526963769431) (lf 3522841) (lf 17046683732)) (node (lf 35737953558569) (lf 140202833862875) (lf 3408241) (lf 35737953558569)))) (node (node (node (lf 873787397950718084) (lf 12416524441) (lf 123710025179297) (lf 3473791)) (node (lf 30238247673875) (lf 46734412161093) (lf 136904835670185) (lf 11274616849)) (node (lf 53330676293661) (lf 14027448519) (lf 70927023841393) (lf 136351656640566)) (node (lf 12819243183) (lf 136903762043033) (lf 3440955) (lf 138553498501216))) (node (node (lf 1630343) (lf 12685107357) (lf 129757943210148) (lf 13422362629)) (node (lf 48932092846103) (lf 56630687883331) (lf 1144046262788145326) (lf 15435874321)) (node (lf 15369281699) (lf 132506252353741) (lf 70926621089857) (lf 12885590080)) (node (lf 132504104607913) (lf 68725718605909) (lf 3342673) (lf 139654889193596))) (node (node (lf 1433745) (lf 106115691372719) (lf 1908841) (lf 16643981317)) (node (lf 120407194837147) (lf 99135164195684672269221896) (lf 1024121) (lf 119856968712216)) (node (lf 127005875298467) (lf 122609976533143) (lf 3244301) (lf 131954818023496)) (node (lf 1396149973103861782) (lf 69825498701915) (lf 3440993) (lf 1396149973103861782))) (node (node (lf 1450129) (lf 106115691421857) (lf 132506789404901) (lf 1106004)) (node (lf 2214846487) (lf 8560262142083443753096) (lf 2072795) (lf 125355600674856)) (node (lf 483373) (lf 66526426882073) (lf 3195173) (lf 126458199326806)) (node (lf 66524279136297) (lf 123710025162911) (lf 3506545) (lf 66524279136297)))) (node (node (node (lf 303109) (lf 136902151184537) (lf 1013431976714764496) (lf 1187845)) (node (lf 47832447000599) (lf 125907840311491) (lf 132507057823949) (lf 12886089792)) (node (lf 123705863954589) (lf 16040714439) (lf 70927023808609) (lf 109963645616186)) (node (lf 16040583343) (lf 1008925627905540248) (lf 3440961) (lf 136354743648356))) (node (node (lf 7379382255801213173892) (lf 16980123837) (lf 1892455) (lf 14362001413)) (node (lf 84628054252200188107194376) (lf 127007486189767) (lf 1657395039200673840) (lf 16643981329)) (node (lf 8412490009117514285188) (lf 8855446076609906966672) (lf 3187075) (lf 125357211287616)) (node (lf 12685090981) (lf 68725987057741) (lf 3473749) (lf 12685090981))) (node (node (lf 1695879) (lf 9371810785588751548590) (lf 66528037642343) (lf 17046683653)) (node (lf 6241394717) (lf 114912455614661) (lf 1024085) (lf 131951596797976)) (node (lf 8486322024707295297670) (lf 999917878962077846) (lf 3211535) (lf 14362001492)) (node (lf 101717107859607) (lf 69825498701855) (lf 3539297) (lf 101717107859607))) (node (node (lf 10403094675) (lf 869299194305118368) (lf 136905372803303) (lf 15033491552)) (node (lf 12819112095) (lf 663629) (lf 1794235) (lf 138549740404776)) (node (lf 3288703013) (lf 66526426865737) (lf 3424553) (lf 139652339056726)) (node (lf 66524279021593) (lf 9371954918370892693662) (lf 3424633) (lf 66524279021593))))) (node (node (node (node (lf 1597573) (lf 106115288719513) (lf 70925010214945) (lf 3219847)) (node (lf 46731190542357) (lf 4765294659) (lf 132506789388489) (lf 16107233392)) (node (lf 14966579351) (lf 15906513101) (lf 210015311880286) (lf 12214501430)) (node (lf 12684992677) (lf 66526963769369) (lf 3211569) (lf 136354072559706))) (node (node (lf 1613957) (lf 1548349) (lf 1013430876934635680) (lf 11275378728)) (node (lf 118208171532435) (lf 1630279) (lf 139104127590573) (lf 14362001425)) (node (lf 2617548835) (lf 62127843434569) (lf 70926889590897) (lf 125356808634426)) (node (lf 35737416605737) (lf 14967070875) (lf 3260741) (lf 138553901154406))) (node (node (lf 1679505) (lf 35738356244535) (lf 196819494158374) (lf 15033475168)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 132507057856689) (lf 92369177608216)) (node (lf 56628003282983) (lf 1540282755513507910) (lf 3449251) (lf 139650862661696)) (node (lf 12617973908) (lf 139103322218701) (lf 3490135) (lf 12617973908))) (node (node (lf 1187857) (lf 35738356162593) (lf 57731273269289) (lf 11274616839)) (node (lf 12684894365) (lf 119311039013061) (lf 136904835801273) (lf 102265856147496)) (node (lf 89464347826477860678565896) (lf 66526426882133) (lf 3408153) (lf 16107044948)) (node (lf 855785096552431766) (lf 69825364418591) (lf 3539303) (lf 855785096552431766)))) (node (node (node (lf 1335443) (lf 12953526441) (lf 106390194929469984315408416) (lf 3383707)) (node (lf 702645114753925252) (lf 1613893) (lf 128108474212521) (lf 16912539772)) (node (lf 53330676293663) (lf 5436465223) (lf 210015244501054) (lf 125356540198966)) (node (lf 4228259887) (lf 123709622509721) (lf 3506487) (lf 126458870415456))) (node (node (lf 1122439) (lf 12953559227) (lf 128108474179749) (lf 12483338298)) (node (lf 7895918115861830975622) (lf 47834058006599) (lf 132507192058031) (lf 15033573472)) (node (lf 1351717) (lf 62128917192777) (lf 70926889525313) (lf 138550948364346)) (node (lf 91880723694654925561987088) (lf 53332555817037) (lf 3424585) (lf 139654083887216))) (node (node (lf 918828892453732484) (lf 69823216705583) (lf 127558852591782) (lf 15436128358)) (node (lf 50031738707987) (lf 1646665) (lf 1085498367919390896) (lf 109961363914776)) (node (lf 56628540203047) (lf 122610110881991) (lf 3383707) (lf 123158724870216)) (node (lf 1499191) (lf 1135030266232406172) (lf 3490139) (lf 1499191))) (node (node (lf 663569) (lf 96718788228421268288176160) (lf 66528037642281) (lf 12886007872)) (node (lf 14832607389) (lf 8560226109437932765320) (lf 136904768684216) (lf 117659019165736)) (node (lf 8560118009301034123428) (lf 53332287348761) (lf 3178785) (lf 119861129461846)) (node (lf 35737953558553) (lf 123710025195679) (lf 3441009) (lf 35737953558553)))) (node (node (node (lf 1089541) (lf 16711622825) (lf 123709890961617) (lf 3506559)) (node (lf 47830433718291) (lf 55531042054213) (lf 8855486620552901755048) (lf 11275477032)) (node (lf 53330676293657) (lf 14966989007) (lf 70927023841377) (lf 138550679928886)) (node (lf 16040468655) (lf 136904298930377) (lf 3309885) (lf 139653010145376))) (node (node (lf 40134926082057) (lf 16980091067) (lf 127558718357668) (lf 13422862408)) (node (lf 84628054252200188107210772) (lf 56630687948871) (lf 1974385) (lf 15436226662)) (node (lf 11611218085) (lf 132506252353737) (lf 70926620958785) (lf 117660629778496)) (node (lf 7084346957107568115856) (lf 53332555767885) (lf 3375445) (lf 7084346957107568115856))) (node (node (lf 1695889) (lf 106115691372703) (lf 62129454243941) (lf 16644087928)) (node (lf 837756402579759250) (lf 99135754527523827993837576) (lf 991333) (lf 123155503644696)) (node (lf 6715398561535624495238) (lf 122060287959238) (lf 3293453) (lf 136352864600136)) (node (lf 1396146674501730326) (lf 53332690001999) (lf 3473761) (lf 1396146674501730326))) (node (node (lf 1712273) (lf 106115691389105) (lf 136904835916005) (lf 14362001415)) (node (lf 4228112407) (lf 745549) (lf 2072763) (lf 126455112319016)) (node (lf 483375) (lf 53332287332425) (lf 3227941) (lf 131955757547606)) (node (lf 35737953443865) (lf 122610245099727) (lf 3277173) (lf 35737953443865)))) (node (node (node (lf 565253) (lf 136901614182553) (lf 8302034753247350751392) (lf 1089553)) (node (lf 30238650327059) (lf 125907840344261) (lf 132507057823917) (lf 13422362641)) (node (lf 123708011454621) (lf 16040845519) (lf 70927023808577) (lf 12482936890)) (node (lf 1071961176731410598) (lf 1117015867454455960) (lf 3473729) (lf 138553766936676))) (node (node (lf 7379454313395251101828) (lf 16980091053) (lf 196819561537606) (lf 14362386518)) (node (lf 119307280507029) (lf 127008023060679) (lf 1657395039200477232) (lf 16644186232)) (node (lf 1368103) (lf 6241820693) (lf 3195139) (lf 126456722931776)) (node (lf 12685090965) (lf 68725987057693) (lf 3359063) (lf 12685090965))) (node (node (lf 1433759) (lf 9371810785588751548574) (lf 62129454243913) (lf 17046741118)) (node (lf 10805813403) (lf 119310502125765) (lf 827477) (lf 136349643374616)) (node (lf 1384489) (lf 122060220711062) (lf 3260687) (lf 14630469716)) (node (lf 105015642742935) (lf 69825364451415) (lf 3359079) (lf 105015642742935))) (node (node (lf 10403111059) (lf 869299194305052832) (lf 132506789404873) (lf 15301640199)) (node (lf 14966595743) (lf 761933) (lf 139654889947322) (lf 139649252048936)) (node (lf 4094009381) (lf 48933972287513) (lf 3457321) (lf 123159932829786)) (node (lf 12953526455) (lf 9371950412022486253726) (lf 3449251) (lf 12953526455))))))
set_option maxRecDepth 524288 in
private def p1093269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aec29086c48bbf1d5423686f888b311643a9846d0ded116622c845b0dd516e627984f50f660f543c345b1847a071a2d6c47f0899100e2f985b083a312b4225401f849a219200dc21909d5006632a840303d6006c3108091003e006427584ed08aa0d841cd8399072a18e431a86450c7a137c324848508ee1944326832f05660b6c2d5854f0bbe110c09f81d10b59100e20186548af7092c2854403803618842bd85b9080616fa318c3d910ca18a63fc83468b8717fc2e145bf843213b22dec7dd02c516e610c836109d915fe10c84ee8807006c310821909d602441cd83990c7218d432284031039151630785be880716e42de85450a92100c2bf86288b5b1fbc314457b8036188410c863d0ac30e542764543835a059a203c139091210d2117c22f0389006e00d87f285ab01442a1856082c3177c30785aa8037006c04e8629012202cc31c8837104502d61ec8506803718f405a809102c207ac2758455080e18c416a83910c6a18e41c686450166007c00d80190c820d0c2dc85450b5a0b6c1978651092611f4312882903e618a2203c63903d607dc31284eb091a205a16ac1eb09d9058631e80b50122007c00d801902c20e341c886450c7218d416a8245080e18c408b87f5017a213c32e4407903a16e42a284070af5207600f801b10851fd6122824b0af720c431442d5872218d431c838d0c8a0b5432e884d0c62007c00d87f50c820d0c2dc8545080e207c31444078fee100e2d6857b003e007400c8455108e058c16d8625065e20f216ac38d0c8a18e41c88635109a18c400f801b00320b543fa8641080e0d0c2dc85450b5a0b6c22a87f685ab0e343228639072218d400f801b00321fd432083430b6e16e42a785450c1a16b428583d1080620ec16a47f5803e006c00c884882c3058431e80b50122007c00d80190c721fd432e881d0c8a045c05e884f8ace15142dc8343077213cc32c47f5816a18f43fa824b104e18a240bc4df0c911fd631c84ed09d2137c3248205042e11dc31486250c9a05243fa8816909b007c00d8019022e212605e85670a8a16e4421c3430c830ee41d686410cb120ee153835e9047137432c462d840a13ba2b2c83b0ac902d642d80b48b07127402740b5816a210a2bec54d0b0502d61b080b502c3215431840b5816a058431444a38bfe15f20b0c361104d02d631e80b5048e092c31640b586c2024405a865d1092213c326863906f60dfc322863509d20fcc248849506ba194431282a702c102d61b084e9016a148c3288491109902d605a884910a1058600e8019104606b40b087dd0885128625084a290cf0acc21f480b9016142241ac457088120ce15983468aff15fc2d8801f003a00643f78205027e13ac22a883502c620cc31a4837906e20c2432c3d90a15216e04e862906c20dd442d4863857e112a430c50710bf200c2e9485d8332019242dc8270ca920d600e801908aa125441a4847803e006422a884705b60cbc3284859847a140a42bc3e906b1215610984ec909f0d8442744a38946013a3e2c7c50af1180e301856b8bb615aa40bc01b003202f440b85648c5b197427d862c909f18e41bd837f0c8a18d41f9884e9087210c32a4853892213a2428c59b0a11213e15f835c8b37184c2a3858b03a516262c4860f0b3521261b084e91092213631a837f0c71212609f87eb109117f62a385fc909717f42ff859c908f11f424988470c9921263268495108f05243124845892a2022421c3810c71190627a86409083092c0e9483f8496142241ec4930ca120ee2a7860d0a1520e611e81ff04f920de30d80170fde08140cc84eb0c72137c3248477091a0564007812b038a0724120808e906b058c312483385ae189415981510c9920c610281e2905f15242bf482d894e013a406c483101918263058608905711dc22547f5803a00640e985890a9e15e43fa86251046058a3fac1d30b1a15242f187f5088120a6104861b002e1fbc40c819902b2003c09581c5039208ec0474827840a13b23edc7db0c19207e40f8645022e18c4104825903c5209623b84ee90471154233863510430e44274481f871a20761f9835890370f54285481983fe078a40bc54f0b12074a40ac3fb06bd204e10584ea8feb11543fa48118936134a407c20103c91fd63fa8631101b086c275480b900616aa404c21709dd1fd608b87f4900f0e342744805841e05be09c816e9007183c30647c38a9e1f0a400c20909d51ffe10484ec8b6711dc274454b8a9616ca3fec3470ff7143c3fcc5c30bfe184a3fbc21309d51fd6274838d0c891fce32a84d90c711fc611e82828fdf08140f247ed88fa13a23f5c2bf0902113a3f4c2b7087d1f9e30785de8fcb0e6427647e3886e10d4185849f009d1f8621b843506160a823efc31d033a01923eec5df0fb7183c2bc47d9814602843e747d783a61f5622087d38b1a1f462f985e28f9f05340a787cd8a7e00023e5c09d03a91f260a481d287270e4c1ad455d8aba154e02085418a82154a29dc53b00011f1e00080410a7618142a847c58c1e16223e1c5df087d1f0612685088a7f014429f86070ab91efe2ae80508f7b054422747bb89b21d923dcc7b90f7604e438181f90dc911763b2845d0ecd1eee3dc81f503e204e437447b983d607123dbc7b70f721d741b687608f730de41b387708f6f1da43bc83630f25) (ReplayFast.packedGroup 6 0x19f400a460b8d160052303c691002917e633880148bef199400a45e98d0600522edc6810029173e33480148b9719b400a45c78cf600522d3c6630029016e02d801480b3016400a4035806a0052019c033002900be01780148b33186c00a405d80ba0052018c031002901062cc804080a317a402845a58bd2169a2bbc5f90aed15d6303857480f3182c03c45938c16172a2b6c60b0b25158e2d2856c8abf176c2e745598bb6171a270c5f709c101e62b1807880a3157c02840418ab201022aac555008121ae0f6886a8c9b003432647d980521f623e7c02b0f9d222e29688ba907f147c41f41b1843e233a098c06d036104660358118823701ac08d401d803a04c215cc02d05710cc60378330866701bc199465d8916222a117c213045d0c1e03b830688230e54208433d804e1972166c03505990b2601a82c8859700d416542a3804e0a8a01fc02f007d0ce603b8338867701dc19e41b980ee0cea047c023011d01d603a81b8836f01d40db412380e6048a01dc02f007500f6017803c824b01cc09247df806a1f7a056c031015902be01880ae82af00cc0ab40b1806202c2150c027054106ee03a81ba82b700cc0ad415d806605720acc03302b10a9601382a4827b009409e48db891a13ba46cc76309ae1da218cc4cb0632134a46bc28b089d235609f82a7089d183610d88c88ab7156c02845d189aa1daa14cc2d905b60a1c14c4557808217442ab45f387621d7a2a0c5150a8117c60d081728b0f17c42f985d68a830cbc30680b4835f06bc02085410b0d234e24a84ea91a3152425e48cf80720e6c06248cd813a1b42465c07f044905360a684409193123427548a191421102304c495111517b630485ec8b070a7c219449f893e160a463c4db0ed511ae2358846918b1f0428488c384921c0a447c15503d1097e04e888f0bfd097612f805f04b9230630687c08bff02741b9834a8bc7178c28445e18bc217fc3098508917f0f1c1e4804e87af0f5c206830f068d22f6084826091770cbc22f84ba917307240e280eb011d1f863f08027086d0c1e1838338916f07b412381d2916b124c42148b382921f5a42ec03310b922c61c888528877121421d460582ee15722adc6050ab522be3cf84df0ed522b627988a8915706b426145bb8bfe16ea2b4c5ff0ad1178e2f18614915321b435245af8bfe16ba2c8c5a50b2105b609c816c914f00dc34b48a58fa21712451c8790a1521ee1b5887a914321e4283489f8b22169430c8508913b0f54307489b8be617c241ec45f10cd18d624d83cd80ee01d424284d280870f34118807700e6010c023842507950f36118883d08020f3431a889990ea1afa44ac13908f610da427c2490a110f36352884f10ea1afc0238043107a0f341cb86a107321a4c1b086ab0fe21a7444a889789e61b1244ac3df11221a6410284eb090a11dc35d86b70a46224e15986298c52141a448c09d03de2134125888f90e207523f8c07500e6084c3f8453f83aa1f640e940018002051429f488d90c21022444c2b3110b0d1c2e285e38be6178c21f487388e61392437c3d50a0d217e2e385db0c2e141a42dc85f081517662ed85d89023045c426840b0ba715142e9460f8a0e183625d85498c1a183c2f5441180e601c4052820d01890fe62f185490b1a074a118c047008621bc11883f307f20f2a118c8730d4a08c420886ba8a8f0e542df441180ee01d426c86bf09be1acc24288108463104443786af0d8a21cc35283d1075608c434c88850d42212436286a507a20e4444486b70a42141c30985470bc2216c03b807105e613bc153820b087e118434b48858a42153e430888084631b1435283d11092221435b852100ea01cc44486a11102174c2a7860d0af6142c34e8245049a08c2444c07700e20afc240839105e5221629085070c1a184c2a785470ba6178444086a11112136435f888511170e4427748898a42141c306854f0ba6212410c82130d261a741bd8887822e102a442c455092a1a5c441c149088122061bb887b865e1022208c6c50d4a0f4420888750d7e13b443d84e890ff148c125859b0af521f6309858b8bfe162a43dc1eb104e16fc42a82170d321a4c34e86970496137c359848b0d4200dc43587db0a1d21e630988778bfe178243ac4d90d49081e0528207018921ce437804700860f3c1f483cc90e3171c2ed858e90df015c029804700860e941e684f307fd21b626e86c290d7115423b84850d6e1aec0a48869835a059242dc48b109f137c359484d813a0d22424c4d90d7d211e0d684bc9087085c275483d808e010c1e5481b8492206a2d1c61904da15362a685a290770cbc25d469b8a7209fe19784c2846309fc118869a906f07fc14142ab83fa1392149c29305560b5a414c09d1047091c0ea466189be1a9230ec47d09d5019e330861d00ce021404387c68abb1574028481f813a075a40ec08501711f0e25d87c30bd5205e2f1809d0a9216340eb4551827e110229ec551008114ee29e853a8feb05d40bc83a30196033c17d82f70f8d0e4e05283928a1b092428647f3860e0c0c21941d1858e074232ec3090541193600982c50896113c25781568c8b1e341c687728bbf177c3a7838d0e95177e1c883970ee111a62ef84690dd611ac3a8446988e211a437a4641895e134231ac07300ee1aa4357838d0849177e2ef879a8c43)) (q (ReplayFast.packedGroup 6 0xc02d405980060162018c00300610176001805c8067000c0194671800619c201ac0030069127e001849e9173000c45f47e3800622e2250c003094106d600187e2809f000c02741b3800606cc11e805b036a24fc107821100ea01240c0808f039524fe0da81b3047a000c02d81c5030201d40b5861f09d625320dac003006600c449f81e5000606d402c805b062124fe00181b500b2016c0ff831189e60c4249dc23d04f224ea0dac23d036a09ea2fbc4df0b8d0c4627b8262836706cc0dac2130bed06ce001823d00b200cc018805b127e06d40d989510a0613dc188861f038e09f4076808f018221544a64951893604f40e2493f847a13dc188827a927703940e3431189e60794131416d841e05b207cc31101f11f5e1ec8408828f051c22040b7813a02da3e2c4910cbf0e5c2744657872e1a2a325c3df0a0d18ee1e983468c6f064c140463384ae02ba2ccc3df069105861e98348804f22941a5402583320562001c9510006195a011c161087d000e0018023004a08140e44007848a1422002c8710695000e00380050006254c0118025039216642738027086e192c26f863a8c57184c04e858b03b116664ab86330c56008c00380050006009431b82470b32072c11b893e8c6f256c49d865f12a2195c4ab8633000e0014001801509d2115401180250392085c2d381ad0432173c31587d70c6e00dc26f864b0b66172c0a481d30f8a05923ebc4e908aa001c00280030d161f5c2e5493b92a2195c4ad89611275258e1b4884c92c31214274495f828a15721f2c1ad04fd09ae0be826a855f0f94157834692bb055c229425384a602640ea495b800e0014001861e84e7072413981ca92b316440eb47e5843a1f924abc007000600144ab89590c0d1f5e0a4865f0fad25660118025047a072a32fc1eb0cbd255e011802509aa195c10981c881b709c406d826a8c530f9431445f78bee255626c861e92a717dc4a8c4d90c75253e309850a929b13642fb494b871a21524a4c38d09d916862a585a0928f112c4a2c44f095e055a2cec037052e16742d782da928705c40b981930375250610f84ec927f24fc303463f835a18fa49fc4dd0c7524f61b488908ba720cc2e988809277137c32549398a4a0f6433544438696229422149378566119c01b844302c3058416c4267829202741598467006e17fc2e285c9105e158c2c881650176099c0ec4241847e09040274935866e0bca166c28b0599161e1158586926704e421a4931835a11bc260492f81fe048a2fcc6af001600242fc492d840a0782056c101015903e607c87be9257002c00680308c530abc314492990ee219a480c3971201093e1278508905b12944164231925201cc03b8231084d081e090838f040d24a6039807708490cc627a876e80830cc402085b4924f07dc48e4287870a0a1a492c1f7022e09c2491c14308812466124891892430acc16945dd8a9a17722a2c54505a5247e1cd862e90f710d421c848b054115c60d484bc8a8b15142d542ff87660bfa06ec36b065e21ec06e840c85ff032c1d1411985fe0e8a028c11900a215c2143c03705b20a1c16d486388f2218a128c251049e1efa48ec249123708ac48cc11704d917ce1dc85f2922f002c2d343bd801617da195c3bd06552456242880092271c1c368875d12230e54477490f87ca18a2486c5610e1111162338444810f021c05e490b87b20d22484c39b1201241e3a382470e31241634c869308221aa2481c3910d15240624584e88ac308742b048ff87361a2a47ec00d001200ca47dc03705b523e623a843491ef027437048f5829221fa479c3b7065523c639e84770e7d0ae6197838508110a1e14382b891df02941ac48ed828e050c3e6432b86561022475c7f3067123a60d6826a91cf02940f148e588ee1214467832f0f45238e2ec84088b9b17343fa48e191c21d841b2874e91c30d8c1b5874891bf153430c48dd849a1f22467c47709161d4a461c21d09e122ee12681d48f8f126c21941a383461302355c20d09d91a4606787c68d1f042c140468b890213a2343c06f00d61032341c78d0ee60f4c3c040658d560034004800b00c9161e0d685868cfb19f4340877f07be1dc2340c3d507b21dba33ec7970efa0f4c3c545b98b721e4a18bc31706360bca33dc09d069919e60cd812c8ceb11fc2254671806a00c41ad466f8dba1b6c44586ce8cd719a4335466d8492093438146698a1619a4461466b8e3615ec3804669849a142a332c32f006e0b62331c05f07f9197e01280230391196e43881d68ca7194c32d838307121b5a32dc74f070e1b3a329c7930dbe0e143ab403f80e200fa327c64f0dca07bc363464f83ee07b436446478daa027438546438152078a0c3c1c9038e061c09e463f848e07b4135462f891613ba2c3c24703da05240e9858904d5130e2c384c28c4f145c05a40158ca60052311c63f0cd9187e31d866a8c3718cc334460b8c561992303c65b0cc517e6323861a8bef195c30545e98cbe181a2edc6370bf1173e31185f68b97193c2f445c78c96176a2d3c6270b9d166631785ca80cb190c2e3402f8c3e169a010c021005d005e00b8598807f008401f403b804200ea01ec0210079003600680648017002c03240098012019200ac687002919b633c80148cd719d400a46698cde0052332c66b0029198e34780148c37) (ReplayFast.packedGroup 6 0x5fc0d38166810f0444043489984ae01cc0ff82550cf6079244bc4d1099206140db44cd893e1332163c2c5058e002401a488d81ce048a311c00d0012002c3114849870e11bc42487de883f107c43ac0ed011d107e047804b01ca107a436c2430096039c077841f8372107a42ec7e3011e012409e460383fa00dc2728603017106060c08074862b0c54164484b826a0722424c84b09c920d63d486ff112a1e8211dc08d038d08e611d8239009d20b610080ea8ff3109c497841c8fe3120427547df8a7206b4492426b8b56237c3de417f82fe09aa3bfc1ed02822102362c793075a1e1a021c04312a503ae02180ea8d87010c4ab40038086000a35fc0431059002e021800a8013010c004400d8086003224fc043093d1aee02188b88943010c25041b5808606d201dc043007500f6021803c8d6f010c3ef404f8086013a359c3d3106507ee0fd837509c90ef6021800d07790c2e0218139126610dc18580ea8d5f1c340a4878e8843117c2f143058842109418281b88467010c11946a98086003448b46a58086000c24d8582845f092c1268745045e1cba192c2b1064a0b62350c19b02ad15162a2834a8d3b228c41a41ab835612f234cc93f0f6111162f2855906d60f644194373829211121a6c2b306e620f4452834c8cf302a40f44133826619e21c5c42108460e2c0dc4697871a0d5a349c36307a6102233dc043001223f22f9c5f30ec20ed43bf46618086002c00680090c0d18d60cd80678086019a133c37304cd18861328938846307bc11844b38a4202d2258c4b100c612ca133c1ed04cd00ae01588ec88c7118c4b2461b86e624da2e5c525124d16ae2928918895314c448e406b8a62246a028c06b00a10f3629a893087630ddc47940ad80fe02b217ac0430016002400685ca85b7010c0058009001a186a039c04310b9019e00588be80af1dac3da890b0ef50116106891e8087226403986a51092015c33086b3008a1a8403386a905b6247c02142db8d520864021c69311521a9434c80430d5e225c038c09d07b219ec48540678cc21acc02286a10916208202bc8990cc21acc02286a10916015610284ea80a7003c09a87e2808f0f5420540459152198435980450c6a2262022c8ad0d8a010c35780450d3a1aec29c832f0d4a0ddc45480430d5e0154029805709ea01941ea83ad1119011603382cf008e0a8416d8067051622b444c86610d66010c3578055008a015c02380710d7612a425a832f10561adc22f82f485b7010c357889907621aec19786610d66019c3528377051622b4147805500ae12d441586b7079a117c16982db05661aa42b0860d114e1a4a1e6c8ad00861abc31086bb0b5616bc40185ef12de222c36143b18cc20f34359429587aa0ec420440679132010c35786610d66019c21980710d760cbc022804709520a5435b845f09e60bd635d80430d5e015402980570d8a188425d85eb10060bd214ac045008e19843598067086601c425486bb086e04bc14a86a900861abc44a87f10d2e1a7423881ad0d3617bc25186bf0d261f0e1ca857e8d7f00dc0fb8166852b019c1678043068a22644b084e884b704ac22740678cc21acc02186af08aa019c354836b10ea1afc24284770d761adc159825b0d8a0a541a384118b8a1f44433429580861abc02a805300ae0f4c27c806484b70acc02186af065e14843e141a984b607820a1c7f910c9019e03386bb0cc21acc2428898814b029410181e480e31984359849b1151019e22a86610d6621d435f848d00ce17bc34b80430d5e0cbc03980430d5e14e4455406790ea1afc35286610d66123434b8067028607b403841438d4a1a5c1a2890503ee01c634e87f110d9019e22a88750d7e1984359848d08ee0d142d7858b094615a402186af0d4a0ddc35b8697065e01c434c8905040a104401b88fb052a0a44435812f026a059c0b182350352050c0488067017121ae3f18969001e08d2038c6610d66123434b80710d2600dc43580738d3a1fc445440718cc21acc246869708ee1adc0a4807300e208641ca80c50122075a4b7c4f30d8a010c357805500a6015c17ac50707aa0bd24b6c4850fed25ae238883a81f3154c07c49598272083c0e2494f92b2179a494c89b11550efe0fc84e4835f0efc0d745ad895616b2485c3631215116e0f6845b029211042f3859110811ef629283d50af519ee12585250b86253a2a1c3d906de1f2c438867a8087010c35242419252184a0d2c1a504810f9e04888308137026c1f38348878700dc0fb85428087010c436423184961f2a03bc47b0f79010e44c84f304620e3403b80730086108c029805709ea0ffa021c3c3008525a60e4807b0fc5259e1d6806492cb0dc4444496180360e724a8c11710b5031e22f89508163031c062807b01610bd627a8064859b0bcc16682f49027124c409495b91061c0211ac1e5004a078a0c5c0ed067a004404740eb83920714075818a846708cc11a804e92af07240e28435086e03ac185818b8316013a4a9c217043200ea2afc55f0c2d25461b9888881bf0ea427e80fb01be035a4a6c69900160024006860a927f1f5c3a2851f0f691f5e289852b0e8d173e349800b001a00242e7432d865a0edc3eb4115822a0eec205492b8f921dd22aec2eb067909060d5855c8007000c12048fd800624aa416c003105922fe00188fc80b7))) (q (q (ReplayFast.packedGroup 6 0x1cbc12687168d331cbc3e087168c4f1c9c124873c8a571cbc124874480ff13f403f45298a521e543d885370e8914a629487430a621e4a294c5290a561cea30dc6270e41149e2c487de86730ce428987910a461cea289c5210a4a1d0219cc7970f5e14e43a34273878a013a03fc8b9085e01fc1848339002213e427a897508ee12341394499923a25fa139c367079e09cc12e820510d6118e1cc86aa8843133c26e87590ef61e9c3d684210f69114e284876c84e709cc11c808f042207121b3c0ed01de072a1a7c7590ef61e9c41e87ac867322e4217807f061221ec4ba429f89b21c7a131c38106ce1b4a119c7d11105077e3b387610a721cd20cec203039105b60b687950a4a1d120b6c5190a2e1cea081c233039501fe27e84f509f201fc45c842f03be115434c816d090a11dc246848b033a0f440818263048a084c0e28239053a016c139808904f20fa44cc4279924a090428586130c2a21dc44d8277117e13743b288830dd909de38b87a711061bf2120c98f0f690676081898a82db077c45c807f09f21a644cd810304c6018c0cc819d085e0d3c120816d05d60ba414f827704720ff413c81c482db06540cc842f0932083c0b681c5007a08e414e805b011209ca13bc42f05d60b8414d867106b601ec139424187a213e4081869904c6018c0ce807f117210bc1228455090e12244c081c5042209dc191833907d2090428984530ef61e9c23187588a271d5c3d286fb0e2a1de430d86de88a7144c4b2434f87a2091423a847908f6114c293828b069e0b241aa885711da25bc2858615113613543ab86fb0f5625ac3c9499b820610bc4c5c3a9064209ca4adc72912b61b9a34cc07f04aa22e421781df123611dc246815904121fbc435869903910dc61b883670e9116862d0876c8a4f149c3da87b10a361eb2160c35905820d5a495c70912561bba4b8c78f0e1a220c37948e98472072a03fc4f5020613e4130819904ba22e421788e900fd247648e89710a5e1d1a474c7ef040a07243298699817e209a2e8c4dd099d16863ad83650ef9133e3b687490ece1d743b28421856610820edc75b0efa22243d4407f89f21a6403f81df020609840ca8199033a018c12e88b9085e091422a84cf1316114c0ed82030392022402d829b04810e9e26c85d083b7040c130819d0332018c4c5845307fa09741d38699085e091422a865303b6266c120c2410b4223a24cdc2eb05d20a6c02d87f91093022c04045a189aa0902267c69904ba09141f480a50672133c32981eb040216843a287950f621bf437088490f59194e4b481e48b430974122828f08aa076c10085a105d60b841ad45a1873e194c1ad82a709aa168203fc10309ea01fa120c7b30eae1de43d282410a1116863a187570f261bec3d586df006e1f7c2d082d6933325f426e8994932f1c6c39087010e3a1ca437382670d9526563ae87070e921d94368834d0ecd264e39b87330e7e20f43a0407f89f2097445c826103320ea44c9807f0fde246a4c9c3a901af0c8421780d69323137438f498f89ba1db2071c32101af038c06b461b8292186a4c6c87d0a1d0b0605482c10069262e170898a92f325e4286498b85160b2248bc9170e8214c43c8433985d20c0c19c495d890625724c4c0090029261e1bb877091b3236426f84d90f39149e29387b30a2a1eaa190c07d064126163d687450a721e5213cc279084d249649287b50f5a14843ca498385d20c0c1524981832a067411c8303099d090e025804d048525fe3da87ad0a461d124bec7590f4e1dec3d686e1069a1c5a293c5130a4d0d3604e834c869f0d3c164497b835a1cf24bcc8df0b9525c628a891c8faf1bd43cc870f0a12174e43c888283bf077c45c842f0ba6040e08481030751174e039812c8643038406b42a38d5e1bca0efc2a3085e13f4031806109f2098c130897112ea1214104832107a20fdc1f5812d027e077c27a848b091a00fc2428455038a254c49287d706c224dc2e984dd12ef22843b245d38ba61df24bac4f5123525ce11c81ff03890c860308013001e0ea425880d700960c841504971885e0554096496f89aa1eca3ebc275018a014a071c0e303950a8e27e806300c2004c15182eb09f2098c13087ff0fad22e627a88ae8faf13d445c427784ee133a34cc7d70d31259626c876c92a71d644a987ac92c31ed43bd83d90f292416482877292af1ebc3bb83d90f21254e3da877b0f2a1e9c222883c927f1ddc49cc7a3125e22122e9c7970eb61db43d483b90ba524de3d788a10f4524c63ac87ad0ef61e9c06386e0925f1e8c1598754924b24943d785170f21249628a8924924f1e5c3b683630ef924962968796923b1ebc28c8740923723b448cc4d509ba1da2482c3d90f1922e648288b8915f241445749178a5e14b439d490589b613743b148fd91fa2414368836f0ec124161b183690dad23f63b8875d06f61b4a479c4dd0eb923b63d888e989b21daa45fc7050e261c44445870c86430b84174832091731ec426b879e915b0c0c15048ab89b6171a454c3f507e205fe005817e8faf1f5c3a185190f6508ee027823904750db61e9836d068d229e053835e8d2311ec22640cb81961a42452c53503f223a2332c6e10f5a19943ca48a3858a00d22f4c38106fa1b3a12bc0ab04ae07a2293c5270f5d069e26f876c82ff002400685e88223) (ReplayFast.packedGroup 6 0x1cd4048813f10aa0d8422146ad80a608d22a0c2410d5a150435ac4dd0e91150626e87610a821d722f0c7ef106204fc12285e108811ab6470877712ae24e2267c4dd0ba2133a354c87710ce1d722f6c2050bd90a5e14b875a8d3f0e5c413466f89ba1d9a213c009084d161e3b386ed0e0e161c39a463187b225e216cc5ff013a07cc16c85c88bf30acc31841539132054a2f6c91110d517a639a871f0e921c1c4cf86ec8ba325fc38f44a98e5e1d6437e874509521c5a2e3c7350e921c1c25486ec8a0308ac42385ed0a0116d63e988828b471cac37388470e3516863d1859b8e821c4c45b86f88b0b0c74146805c81fb03f408280c4885710ac3d244a98566267a07ac27903a61c1a028c0f500a110ae45b871480d31ad4034869e884f002c00685c687f30fe43a843bd8e8a1e5438b877b077a1b821fcc79910661dca1e7c7290e4220cc38e43c18eca1d744338748877b045c05b43a58c26162c11843878b461422187c30f00810e061c383810ec1039e07280e7038d0b662c881d880df00342fc406980de01a435382b305b10e0e0fb85aa86fb002435443338dea220c38743018bd21b441c48748848720b4121820084e71cac3e0871284770b542da82d705b20c04199404b8856012a11cc8830292073612683f8839316843d9418d842208ea098c009077903be1e0827281bf156c2c281308003050400040d587060de41be407f80fe0c2402581c912e9012e27a88af09ea13e44ba807f0612037c27e804b05360a2c008842f01aa03bc1b3818d047226a20c6c4990842090429584dd0e6a092438f4159831a0562077c69706ae0f3c27380ed01de07321aec66d0c350ba6377877511061c22152c761065e1d2213cc6ed02921c1a136c03500620d720e4c47709020a92071c0e30f5106e637687650e0e05244bb41018df21e8c3898149126d038e3a386ff0e621f5438c40df890a124415240d78e3a1bac3a98705116e1cca06ac3a500ff01fc337801112ea13d40e483a909fa13e44d680d7115e24941458011051e1154217829b08ee123414e824101c626ac06a810113522054418822712a623842cd899081af13f41d480df08460ba418181b91306018406b41c989f213f44d983d10cde25d403f84a900c6017c0e483fd115e1154217829b08ee123414e88cf04da08144d3426d84822494283861310ee256c3368278839322bc1f484a900c60f44009801108aa10bc14d8477091a0a740ed81b904da126421387e30391109e10487ff046a0e64356426d80c606e424683e907a2115423b81db0a0e184c30c88770a9a0d3c467899304da24b409f890704921742136c7e308aa256c336822b084e16fc085864f04d9233e11c8213038912a61e888cf12ba263c25488ae931f0fdc1fd800c8953004c246847702b2249449684a892bb0c7c25a48cf87d60fbc00644a98516004c4ae82410a0e184c30b85d9115e115443b8971051e0a6c47084a90f46233c3b2898f110126ce27a89ae936305b43da87970a621d1a4d7c975135b121445749ab8472038c0e581c501aa084404743838e920e0c3b0481f8e0e207c368499993321ecc3a185250f2526664cc851f0a3a1cea4ccc7970a6e1d1a498c2b306ca22120c6c1930319168638a824b0e850df61be874e83b716840ed4445888a219a468c8d10a0d24be479877a9243248438447d78e1e1cf412587d68cdf13f433747e389ce0e643f140c38396030c0e2487b89ba1d922a2c2b30a891fe638384dd0e2d19be27a866e834f069c3d046ad820202ba331c0630cc519be02588ae8c7f1c3c12687d6809713d4025459b918a184c30c854d09521e8c37b873f0c7e1c42254c877087e1104254892f0eed12a643b85af0d5a261c0a482b30ddd0c860f9824d0b361f02140c6990f69012e4ba842f09f201fc025887a839313b420e821d07a224c2025c303009a012c245833d091a11dc242842f085211542548213039219bc42a8281011e01f41d483d10642252c492824104f2141c3fc869886430c841ce4281811203041408075032604b402d43218fca03ec19083a907a226623fcc6130c2a21dc44d895b049a22fa337c213135621aa254c04b08aa126412189a903960714044807d03d6081427387f9075209041e886990cd6184c30a861910ee226c2a6897112b622fc33784a911e2220c37449319262265428a87550eee0d9449f49ab8426072441880bf10a90d3638e8729069a1caa4c3c8830dd50d3639086cb069a1c024c2c73f048e1c4248bc91713092386470874b130e1d724c7c98f0f4d26a60e581c50432023a3eac1490faa22da4cfc8b7133e163245bc149116d237e12488a511be213a34cc27710f21a624d3c8e710d5269638e82490e65268e033867b03cd26861ac831b0595241e22087288c37241c39843758e52092439f4101820e04041d440fb87de03ec1d440b5816a213c397861b0e4903ee07d8422840308040e2426384c61de43b483690dbd098e131875d06ea1b42356c7050e1a1c2419786ac933f1f441b949218e0a20cc38846ad8e0a248438846878d0e1ab24cdc99b0e0d25ee4bd86f4933b01ec018499b848e1cd24c7c3b90f1d262e39387c10e1d260638d824b0e01078e1ad807b0ce102d63a38737016a1cea0a9c1e303c200c40a9867a92ff0934383496f8f261b7c1bd8768923b)) (q (ReplayFast.packedGroup 6 0x168c02b401f803e00e427a87b080af05cc0b8819302b900e648c801f828618c427a81b109ea13e4334892500460f4400f80390f2a1ed43d685070c26170c02b809110621fbc122813f0d3a198c3cf403989ba13d42e585410fed007e27a84f90cd2249401183d1003e1dec3b587950cb21b043da87ad0e2e24741b1850706d6054c30987590b8621dc02b884d068e028c05086e1056a1f3c01c844108c21bf200fc8f309f219a427a88af09ba13d449287610eda1d9c38387f7003e122c30985890e9106c60d8871e8cd313d433446a589ba1dea334c96d115d198e02a854188aa122c2a089528287050c318c76509ba13d43d341438286180e38f84f5036117a630985c3121508ae374865f0e05050e0a1822a89a3085c46944cb8db21c3c254c84d10e220a20a1c02309f213d433188bd136212a4418809109ba1dec3ca87b50a56050c02b44a993620f4425484cb007213743da87450e2e1bf4334887d116d132e1ae89b109ba1dec3ca87b506d61d62254c8fd09ba1dec3da87450e2e2244370443b8cf6019c3f7424389521dea115c4f909ea1cd43b6802307a21ad428686130ed608ac3b385cb0b121d24245805512ee01aa115c023118e1d8c242876b0d6a1d84265820509de17a448f8631045604e417682430875132e3b587350eda0f4435a850d0c26162c0358707116e1bb401c85e888e720f43a443fd89a20c1c26541b189ba1cba07fc009001a11ca01cc39b0072125418b83fd020e03fc0d845db8012003400585da8bf3087c46444738016187a0b6c491119d02d60b680b48153003c0544389871211ca28bc4870d490cb6290832c8a0314bc28040b58a0a02d21b5c36b0bf10ade28b897882a70adc48740df83fe054a036c06d01bd11ce23986028d2714844b5432d86c60cb214ac517052918861d6869284430884310483386ca20ca359c36b0d650d76110835c915307fc2d843f387e622a20a5c5530a7a1efc29d814b0881053e0a7844092ef08642c4891f0e9125763d480e308c21bfa4adc75d0e6a1b44414870692af02fc11a493d89be1c9a49cc4df0f1924de26f86d89257137c3b9491392a2213a466c39509dd21ee26f87a084e71ebc13987a2804713d40114025919a1d72011c023004a201c4958213004a008c27483911256085c10284f9136221ec3d382818eb20a0423386fc90f724ac10284f9042e08640f5887b01c3244c26e80e09257008c275491389ba1d82488c91108ce117c37c49118eaa1184375486d8e2e22dc37e438789ba08aa137c70d116e1bca115c71f0ec21cd4368876d045609244278117070e18640fb854d0dda09bc2f8c1390be11b0e3b2875d0eda1b4438385d10e921bb413c82b305b11aa609c82008d1b1bb432fc4611105168e09a86c28b13117c354402580461fdc01242678eea1ddc37784610b4500964578023004a162413345c7905222dc37085c70df9099e3a2877b0f4e197c02a830b0eb21c5c370853f04ce1bf22e3c39910d9162645780250046197c02a830b0a7e265c2bfc0550a7e13743b285c70eb914fe09c82170d850c2e1cc857e804b22bc2c4872f0f4e1dac3ca877b0e8a0d8c27c89b10f6a2584295850d0bf2184c3ac858b0b860d1c15a82b7004a14fc38b40258b121e5427c87a70ef61ed43a289b10e5e258428686130b86015c048876b06c614ac2fc8759115e008c102804510621fbc029830b004914fe360868d0cb224f429f86e103d6247a2c4c58910f517a64d888e10ec21d7439a876d0e9209242fc458989ba162401180550bd1241e09a87e08bd3008c38f806b0eba1d2415985e9043e13aa2c4c023115e13e426e8589119f0e6c2bf458993621d8438f806b0c620814185406b93361c1c39a86d103de1d843ae87350e0e1b4403585891051230e1cc88c2905307bc41444438292110a2e5c8c70ec503862e5871e80fb01f4070808e90db087c27745cb8ed61db44cd86ed0da21cd407a85890b9518c63b5876d0dda1d7436886310e69205626f870e8fc7119c37a40a9815208d23eac39b0d551ad63b687610a4a1cd234bc4df0781008e27a80228cdf1cf426f873488b71c9c373870108b61c6a2f6c78d0f2e1bcc386845b0e75008e01185d390f61e9a2d1c2e90fa624aa2c3c25500e9133e2dd8342883f262c3d0402389f2008a160c5870e3d00c60058988804725d4457848d135e115426780310f6a008c34c892512961262011c031135e1eb44ba88af091a1bf424587590ed6133c0258455040a24442f686e100a604ec01b837f046a02a430382c10f2a0cbc0114031899e25d4457848d091626bc22a80310482107c4a5869709320a9c21f87d110ee18542f788c50b45107e49282731322137438382a5118109ce37c87130ba609ca018c975099e22bc246848b135e081448885ed00a604ec11a80a900620b06488820512960e34160886d083e071a018c975115e122c35a8455135e25d4457848b091a0814267866f1222014c11a80a90062073c1a2804b09ba1d843768913054a00dc1c2802380460a9c14644cf92ea22bc246848b135e133c3b5877b0eb20d3c4a98365056617942ac834b01221f5438b84a90bfe1f9437047d5840a08d42318052899f25d4457848b135e11543ea82410cde145426747d584821ad4337851509ba108438f875d048a09242f082b3125a) (ReplayFast.packedGroup 6 0x26042844161813a0dbc0b043b3855a0ac43e641138766044a334c6c50ed1198e3b18781075a1e322f9c5f30f121e541d6876a8c7f082c3a7837f0dad18de42385491189160e02786bf0b05134e09c88d8899311e421942e7873208643d788250d5625720cbc3190866018c0cb82e709910c66219831909a60b9e17388ea8c5f1d1c200834509fa1db43c5867d075a204427b89b0853f18bc30989650f820a7a317c7bb10ee1364346460389ea23b214bc76d052e1e822eec13b086900c600680308b4311ec499458989ba01aa1f7c00d07dd15fe2418842804713c401140058eba1c7c3838025000a256a2bac47508950e0639f875307ca1bda1bcc3810da20de436b426f84de1e3a2a8c471125100b60a88690805300b4014834b0ced150623d88d71129149e0d28270816f02dc36844b9897204c2278c477016112e626c80fe80d71c7c035876a896b1b1c25486e488b3210c37643b191c223fc47e410f822a0cbc1d8827f0562043c206419f897a06840cf4451854a1d9a213c78f0ec21d3c4198770816f045c0f780b684ef1b6c13b86c8882715d43df410f821e06921fdc73f0d9a1cdc39986e90e060fde1598373029207cc40b43ef859202c21f5c85d030d0e1e390871f0e02258c365421b84361cd2019c0350066016c25a845086ab074c389435189ba1982011c02301fd0c7e2a084ea86370c6c18f844a8327065c0c9844c8677104c274431d903e1d72179c033006a113a15bc44f0896066c25a40b1889e18d422540a1889a0c74227401f89f2007a011c4df084d007e00f80a107d213f401140a1803e02c427e80a10426015c45c42818e06148c389421b8e6e1c0c4b186cc8163007c05884fd0cd202820a1c4590ea21f8c3cc40b1803e13f401180a107d60fbc0a188b9003e028401183ef07a213d4058803d0b96086c4be427791061b1a10dc4dd0d8506e626e80fe8163230c10e8121073202c4246803e81cb03941414101873225042bf40e18eee148c39b40c58eaa148c399404b873216fa00fc4f91172031400f810109ea012c45740df8c7e1c9a025c0c512da22e427e801f00460f4406284f50096038410d88db072a1772025c0c5003e13f401183fb07ee082430680a901be01cc1a8835509de012c146410184261972070c9250772090428386130c2a185c43b889b0bb225c413b88bf020206e2062c4fd00460f44062801f09ea0cec17988af090a1f0c070878f0e7e1ea437b86db0e520adc3d340e193620a040f580e10f6a111c43e866a850300ec24289b10cba0e1c140426f8e4a09bc39d44478e5e21b43a242f38676031427a801f092620241798217072200f401c88ae8677031427a801f09fa008c1fd83f7067622bc10284850b4613bc1a882348677124c2a8880885e7124c10f42e589a613240cb81b68583254428542a387222022055c0ab0cf509ce27b88ae8417082c3a4837b0d9d082e1bb83850da103d609f8850818b13f41058603018a03d427882730e62186c3d487470f5e1c6437f86e30a4e22da139c603041603d406284fd00460f4419c866b0c2618642c5854d08b60b9416040f58c06082c27e862b0c06031401d820b003e13f401183f707a20ce433586130c2a185c30c858b10ee226c2ec854d08b60b0413983910cba122c0f585890cda03d411582f1054e178c22384610d8e0a8c1bd8117081a12e413842f185e60bc4181833a8b13162438d427389fa180c062833900460f44105866b0c32153413982c18f1e1cfc1ba86f70fbe1b6a139c4fd0416180c19c83b909ea1a6426e82c0818b180c10584fd0c5609cc00f83950c06082c27e802307a20ce433586130b1618bc10c84ef018a116e2d0872a818b19ac30c854d0c26162c06282e588b60b9426f863085cb17443b182790d39031639f83750dee1c4439481ed035a22ec138809102160d6c17280c48c631cf438788b70de918be48482738c06082c27e82730c5725743d74273841613f4301833900460f4433586130b16035c30a889b10ee0ee4139883b12e1180e00f86030722211210fc21f1199180e10584f50c0600f42e588ae8c0717e445745ed92721d822eec03d0b95174e39a86d103de1c1a2e5c48d042e00e22e3c391104d082e10584f509fa008c00f8827072a0d4445782050d5916260b886e680e701cc3f7420b803e13f401183fb07ee082c2a8c351101e01ce03988308417082c276420d841a23321dcc9110f461bdc23887528203040413b83b90aa115fe24b84e88aa322044c387528a8308741ce44db89b6109a278c5ed0f1d11ce3cc879b0f421bd423087d6884326c42834415893a160a205c049027606d200fc4e309fa007a1f6c62b0a110dae246853e84ff117c13f42b591c2011447e42438bba103a0f0c2b5087d06a62a881a882e3118442341138226102a0aec3650ea9050e10987ff1132078420a8637134502860508602814707b442040a1917213d42e980a100460fb41e880a30932141c30985c310ee050c102805702ba05c441986a482e313743ac415d8eba11cc3b341438146008c1e880a107da126428386130b16050c352835d0932141c309858b09ba1fe421087450916171a0a1c76b12b60b041cc848d1011028e01183eb090a0154051857f0a7e090a051c397066e13c402182cc8143008c1f6824080af0e5c31740398272)))) (q (q (q (ReplayFast.packedGroup 6 0xaec15e806f06f60b0a15ec36109720af4163c85505b50af625c82bb057a176c1bf82c38432173a15ec00d06c2002400584b904da0fcc1e880670fd60bd42838615113613a424a817106f90aee1b084ed097104c64aa81308573115427441d993621e542f981d881ff26c407f427389b2117424d83a684d713cc4574199875a151c481857f09be1d443d086d90dea14841ea82b90bae226c3494187842624b440c8155030d03ce30e80f3040a0662099c82b0d42113a055c077058a054423d80a1005a19e4179888f026602aa12fc27304d6097c1b486ed0eca23d43b3425f8db6097c36342738dde1dd447a877684d7224425a86db04bf23d436e41238e321df43b686e30e8e1cc4074c369095101861668061062e107421280e90245096e3ad83850f5e1ea437f81d1075a1db208cc43f08820ac4156802b0f7e033c08c8552844b1c6411283d511c6185a117c7050d921c341c286e503a20eb438342258e32148443741d1835a0cbc08b840f0bae226c13f41b587be224a07fc0ff0dc1064e39d870d0dae20a439240ff8e8a03fc38b40f38cda03ca0c3c18700f60faa079c0f3042e187207fc7b512c20e942bd40fb8516251a079c3ab00d6017c23e87f7036a089407d80b70f8613d430e87ed09ee198c0f58361072207440798503044e08fc172832301fe0eb43c586d50e721c8c378874d0b5611b42ce40ff8e6a1c1c368876d0e3e09ac3af40f3823a128418380d90326137c31c86a30ce61ad438386ed0eda1c7c3af80ff075e03cc428817505f2257a112c4f909e617ca0dac06b00be17b20ccc0fb016e1fb41b0805f09ea11f43e1806b0fee19bc2f68199022e089435a87070eda06d43af42258442149443d42218442137c3c04221822e137c38781b50f41076637087450e2e1dac3da8789022e0dec0dac3d510b61ef207dc05f04e601ac02f847d0fee03ec47f88fd016e13d433e8199036a1dc439d870d09521c920dac1990cfa23f40da81bf036219ba0dfc77309be1d720dac7210e3e1c04398871b0e4614941d68810836312a4383811709521c64385852504420eb442d4199926e1b4207dc0fb0432187207dc06b073a1fb2035c05f08fa1fdc185880700aa210c27484eb06c20e5c0f5806b0026251c15380fb016e13dc27a811d000a03c449581990eb61c6412f86e28333251c15381b081f711f4255844d02ae06640c9833b0a2102de02f88ae80d711f427483971086201c3fb80b700d6096c23e805510861fdc40384e9072e251c05bc2c9062a018c07d406b88fa210c02a894708fa13ac421830b00be1fdc007844b089e12b431a813f00d602dc457411d8c360d744c041038c8e1dba078c78109be1d7a05bc0a7039608fc001833505c9029e0df807d811e03b4281406b895611f427581eb09d20d8402a88070616017c3fb84c5115e13dc25083c9023a108c1e8806b0e8e1c643be86e309521cc2035c06b0e6a1c1c3ae88910da101ae49e835d0a1e184c2c580b51029017e23e805f002604d4274806b072e1f82035c1d90aea12ac23e805f0b460814009813511f208942748361093612740da821903d60d9c1b587f707da26c4078806b010601f405380b707a20ea434040b78842184c2b485c30436137438380b70eb9029e4d88717045e25842b283bc80d7072c081822700d60dbc30c854d09ba029a112c8b10fc1076623e805f026a10dc00984e905be1f8207dc4ad112d03c647e87b50f2e1c643be86e30c5e1622069c6d30ee2221c39b405f80be11f44218055021213ac14584370866127c24d81bd05860aec15384e906c2193400d839d01e2113425584af098a0fbc07d824101a6076207dc3c501f507663c484dd0ebd034e1d084ff01a60894122892f03630f7c3fe40f180be11f4421805502120aec00d84e90c9a0e74275828b086e10cc24f849b037a070415381eb06c210a43fb843d027e055c224819903260cec20b841b0a2203c406481b109fa090449781d90e161bc439c874d0daa092c16c41d987be0d1c2e085c90b86164c2c8861307460af40ec8707076a1c5a0ecc24b0af6076428c88f6857b1d141da8734836306c43ad88350e321df4371861b05b106c60d882c7057a1c0c28c8716858f1dec28c8736857b0af428c86cd0e661c6c374835d05b10af63ac86e10dfa14ac16c41b18ff206c4309836e8363162c2e180b50d961c742ff8720816b0d740e9405f88fa0dac02f805509d204240d8839705be1f1c05a41b1862a0b240c98157014102d623e82f306d6015408484eb03d613a400d805f08161fdc1ce8415009e0b7c15e82e3086e06f40c9800902ae16b40688091020a232c12087f9016a184c2c588bb0361064e0c98640821325142ba40a78dc21bf43a283830e5d017e23e82f303a20b1c02f80b1001218d415f8193100e0ff202fc47d03a20dac20587f700be029c0db810907ea034443188eb09990b1e23e82f3089a113c25782c7014e0fd4068849f0b750346068884887eb0fd41c683588b7711f415f81d106d6102c3fb88eb05c9011e28486130c2e16ec2ec83430e6a1d7c3688117008d0426053844902ae229c084883087db1dc41f6870d0cdb081430e43ed8aea12ac3cb847d116a1bcc3fb873b089e04fc25781cf049607b40ab81350b4623e410c849b0dae26c41f6466b8e1a0f54385436f918a) (ReplayFast.packedGroup 6 0x1d4c3a687050eb60e641ef805b018a269434e8065027e05ae04887ee80b7085c11e88a9038a05ac0b4827b00b61fba136c539065e005211dc76d0ec21d7c2288294843b0e54273805308ee02a4435823500b210bc092c3530519039e0738124820f09d444640b183ea098c10e836106b60d5c08380b111b108961bc896e816311e40584189831204f2058c31b0161087613182bf03eb0c0436f876906fe1d5a0f3c7a10f1a0f543c041d188a210220dec8a30896161415b405d847a083c0e2880d09a5016e03d863280b3016402e805b001106e625784ad001106ce394873f0e2220a436d417f840a084c018415787be143a0a9c20311cd054629484f3133103d615f847f01ea113a055c49b080d01de09581568017220c3e9800a805b00b4055815100ee1adc08281e480e3084411e827c80cf1c14383801f0e16054c38687110e32117c0d9817f0a2a1c5c038806683670dfc1b2890d0d9105fe383801f0e16054c38687190e2206d438480710ff1054e38c832f0a420eb41bb8224826304c4242849b081610d427586bb037a140a098c4f50e161c64388871300e62404109894b0e0a13b4384845f06c203a61ef888880e71c64388871309ee1c0c140811d00e6184c43b80e90e0e0c2c098803d0e0a172c41e80710c9e099a098c70309ee1c0402b82170dca118431b40e989ee1c0438c871305021c0c22a848d0c6e1b92038c4f3071a01c2039c28106dd01c638c84ed09d21154038870f090a123438986e509ee1c041098703050218da038c429102901be1ef888480cf1c24023c3df126100d6238882f080621a446a82d680631dcc39e84cb0e4d00963af8707004a0192017c6db0f521e0c3b2878f06f60eb40234023842608140f584f7043617242c886cd0e061cdc04e871b117613cc09140218e3a1d2c367874901d21c1200ac117070a103a006c0370475002e0fa88dc8013002c0068009002a04c200bc6bb0a0500560058009001a01c400a8017004205fc28a86070a460af2010c02f00460bd40058009001a01c400a8843004211841be402f88aa008600b800b00120034038801500420b6c29782cc804319ec039894d0372188c01182f5002e002c004800d00e20054018885503661984296806f0fca0e5c2e7861f0bb6027401082b308860df200bc01700de00bc1cb85db0732173c005800d0012187c0dc8623006a19ec039894d00420df41fb81d105e9008633d80730016002400680210afe172c2fb402f801a002c004802f0b4e00ce10b84ec805f002c004800d0cf6019c13681b90c4600bc04e85bf0b9d00be0a982f5029200bc16d81ed001600240068071002a11840194153805e0b6c0058009001a01c400a81ad0372188c00b806f00620ae40a981ed00961a2c2e785db013a00dc0f385f50979079e2b5855901760d2408583d10609054e006800b00120b0a017c02f10a901962cc83df10bd00ce4a78440805f002c0068009006a187c019817f03a200ba019c7f709ce06e4311800b001a002400b806f072e176c1cc85cf00e2005433d806703ce253401182f5056608742ff402f8372188c00b806f072e176c01882f5003e06d403240178576176c2008071001600340048035004200bc17880170fee0b6a00bc01709f20194005800d00120aec2ed861f075a0e6c2e781b90c460f4c018867b00ce2044136402f801a002c00482bb0bb6122c00b84db0599005e0dc840102fe0024005800d00e20aec2ed802f05ea188c1ec8031006a008400b850708aa184c17885c3073610ec2e7884d129900be2408032802f06e4311817f07b2141c30988770372188c0f083d9001600240068031005e005c28381530c26170c1a484410fb20b0e21d860a857706e4311800b00120034038801500460bd422f82bb088a05fa15dc00b00120034038801500460bd40dc862309f20194359821d8b8a1f4441e41b98016002400680350c3e06e40e8c4f10bed06e616c800b0012003430f81b90576169a0dcc21d071a01bc005800d0012187c00f8065075a0bd416183950b9e0e442ed8071002a00c40e882db03720b2216cc4eb043a002c004800d09ce008c16c88430b4d008e004800b001a00d401142d984260b6c161821d071a01bc1ca85cf0722176c005800d0012187c038801500620bd400f896703a10b260d986068587002c006800900e2005410e838d00de14b43038539057b06cc16d42bb891a17da0f3c25903cd08760068009001619c2038c2bd08762534311800b001a002401a80210586176c10e82bb05b601bc018861f05920e6c2e7807102fe13e403283ad07a6204429882cd89e6181a164c2c310a6176a15ec2c305790b1e1e988108587003400580090c3e17dc005800d0012187c16782bb090a14fc1a88485093610cc1508303009a0b9215dc00d001600240d986610fee1214455421d872e0872136c7ef0c1500c625c800b001a002430f80310c460d8c1b4806f0096173a10ec491126900c625c8361001a002c00482bb09da00c403782c306f600542e78539043a0b6a018c4b9001a0d84004800b057613a413683f30062176c24880150a460b1a018c00900160d84006826d07e612e415d84ed09d20dfc2e7821d05b6148c164803085770034004800b09720aec01882c3100e0b2624285f6858712e40378377057b22c42ed42bb8972)) (q (ReplayFast.packedGroup 6 0x4fc14b4027800e1cd42918769004a213c28385090e3e092c27e87070ebe0f7c1ea875d0ec20e3427b88af08ee18b2003c769004a009c003875d0ed200cc3b680250c721a8c33988af0ec613dc109880d0fee215438f87f10dda11541b0874900da1d8427a83990ebe1b441ef803700de143c30985af0b860a4c15783490136025c0bc81770f9901be12281870ba101b6259802d8a921a4a003c769096e00cc3b68025005a22bc27b894b0a8e2034481871f0ec21bb43a482a508d2148434988c10bd61c1c4018007030d00b61a2876900661db41328025087a1a8c3398477100e1d84290806d0ed6084c3e1865d0da200f41058749054a01bc27e871f01460f741ed80b50bde17ac2d788030f82093c3fc82d5005a16a43768471050d02d62908693097e17c437640a3854a1d243b08521096e18e435185070c2a185c44d85d90d2612fc062832b02ee05ec0d7406f8eda1d8429084b70ebe08ec1ea886080db00cc3b68769004a11dc40387610a4213d440689030ebe1bb43a482a507aa11c430740338ed20094135802788ee1fda012c769003e1d943af802500da01bc3b080a300661db442a83910736009c400848b04d500ce03787610eca009437680330ece118400f875f0a420f5445082790b8e1d9401980250dda1d9c03787610a42118400f875f07aa141c30a889b0ae2228413c875d0a420f54283861310ee1fa40f082f70c2e17642e186390d4619cc3ff87d506c21b4403281130136025c0a540a38ed21d9401280330ece01b410986ed08c213ac2768497014611041e0821d04f1028e3b48033004a1d9400f875f0ece01b40378761054a084c2758497085213b41b087490dda118431c85e510ee152c2ac85ef05ee1acc445875d0ac21b4401b82990b4a1382037c21300de0e5c276406f80de1db400f875f12961d741ef80330ece1d943a480c70fca1b42037c765004a1bb4019876708c21f9436884f3115e084c42a894b00ae0d84051875d0e9217941fb82b30ab21fe41a5825907cd01b63b480330ece009437687650e6a01bc383865f0bce164403688b7056d01be3b480250dda00cc3b38735035a1d94230801f00de02d40ef80f70ed617cc10284bd0a0217bc38f8877035103de3b484f300dd02d60198767016a039e29784f30ed502d63b280250dda00cc3b3846102e217bc43b80a3104d01be01286ed00661d9c39a87650eda148c03785ef02e101be01987670e6a1db429180250dda06b43b2846110ee110409f806e81470e5c1c683c080df1d9401286ed00661d9c230892d097a09142f5880308a501b6376870704f2028a019c033004a1bb43b284ed09d207ac22a8485115e13cc10284f704261c1c13c871f11061f4c05a4033804a007c3af806f072a0e343b0806d04c213cc3b683d500661f4430a850701ee1ad448a8209015221ac09583ea806701bc1c68761003e1d7c036826109e61db41ea80250dda00cc3a483950da200dc3b2846706c2110409f80f70c2615a4073873503ee045c0b580ba81cf09844008209015222a411e825710ea140c07384c7050503de3b6850f048a24b2036c0250dda1d94019874908ce1c1c44180250dda01bc1ca86d10e0e07cc3b2827900661d2401b838d0ec2119c1b084b70ce617942f3854b0afa1644192816502c61f240eb818f02fa03dc036824710820ade38f827b89f61db2037c0330e920094376801f0ebe1d943ae82b300de1c1c1fb83730da217941cc827a80df007c3af83610eba0094376876500661d2423382b300de1db42798261915e016e24280548067009400f875f0eca0e5c1cd839109221d8402a80278da20adc3764025916a016c1b582170ec622bc3b2801f0ece115c279876d004e00cc1b082610c120e6c012875c804f1d9c29185210e6a1d8442a8397004e0e343ae405b86d622bc02d810189e61db202dc36b115e204c268882700aa1d943b1876708ae098429185210e6a1d84080838d00b509863a487650ece007c3af82610eba0e343b0845111390ade13c870703e61c1c368875d063a21c40b042978fd61d2203ac283032a01d214ac7610902240c1d888ff00aa1fdc3ae86d10e0e1cd41e984a885030f942a4884e843f120c10f427b8ab21acc3b0426190ce21e432541a7834e1e5c3fb82218426074611e81cf838a005e216813b002d069e27a878b07a610041a281690eb6183437f81a70f52119c0ed41a788ee0c7c2d9416989161fda09bc13f10d1041e27b8401020d041625b840106721d1c2bf86ff035a04142a389030dc61d6c136832f08e2130a082c4f7080204143ad848111fe0154083c12309ea19f2082c401124e12dc19c8747059e04141ce86e3104e16cc27a8220820b006c23b887a81e31e843cd854f0ea103160e88760815f120c249848d015e009e1cc8361018a1e6c3a887990db21c3c159883d013a009a062c01f073213cc26f83450eda03c44ca40af8906007c1cc8401091a085c1b081cf09e604144b48169015e03143a8410589060d1424684f3003e11541b08831048a069c078850f0c26170c43b869707f102be1a2805b0906007c246845509ee085c329892d0fde04dc1228091020a1aec13080af00c601ec1ff81c7020e108c191827504f603c61ef80f084f71ea414b854484eb0d140ed87fb069103162418493068a13dc1b0874f0eaa) (ReplayFast.packedGroup 6 0x2364383803f09ee1c7c00589590dd900fe38387350496001428f84e311b21ee40138455000e1d94428850904f2184c09c848f0bfa071427282150601009e0038765000a138c46c83a70c721a8c0138735007e126c25282730ece000c29a84f30eda00943768139105a03ac38387b9042a1b4441f824b10a2184c2f1858b05120c4c0ea8253012a1f3a01fc027007e00141d380070eca1cd427188d912661bb403684f300ba01be3b6851f03f2119427184f70e3e0924427800b0bc6184c38382a70bfa139411287b70726035202ec6bb05ca140c19a8002807f0014003876509c6236449986ed08ca0e9c03680270e6a18e435187670a6a00ec3b684f509ee1d7c38f80b50492213c3a485e30c26185430c85830bfa226c2a680d905ee06ac1e6803f061d00ee00284f3074d009e0038765000a138c46c83a7004e00b43b084f309ea13dc0368933086610d43b6875f0e3e1bb409a851d07aa119400588a10e0e04fc0ff88a903ca020c048899d053a0a6c0c6874907121b42016c23d0a0601b435d4027800a0e9c11e80070eca138c46c849b0d7e09cc3b3802709ea047c3af84f309ee1db428d80c50c26185443b889b088212f409f81a1100a20dc13c4027800a0e9c27188d9094e12940c686d1000e1d9424d876704e61d841128533004e04e421886ed03fa139430085fb0fce00ec21f82a7113612ec19182ef08a1009e3b38533047a25cc0e28707041e13cc27b829e800f001c3b38005074e01bc39a802d00ba1bb423784e311b2129c25280270ec214cc063818d0c2617f404b402d800e1d9c00280270ec214cc27188d9074e168437680b709921d2427980c7005a1db2063c4f309ea1db4437875e816f001c3b3800509c623642d086ed08de0e9c0378735047a009c3b0853309e613d43b6875f07aa141c30985fd012e08442d881c5011a022409d8135009e0a7402c409789c602c415586d080df00141d38101000e1d9c00280270ec214cc1d3850509ee13d438f875f0492206c30986150c3217f444d854d007e01bc376403f8a6611bc0fc81ad079a13942028270804f001c3b3800509c623641d3802708f61bb401f8227046e08f438f87350a6a13cc46f876c807f001427188d9004e11ec3768479007e1d2422a80070ece0e9c31c86a309e613d427b876d0ebe1c7c28d80b50e6a02dc06286130bfa13940f581c5085a025c28140c5800a0e9c284864b048a17443ae883903fe22a40a9811f0c86023a05bc4e306c202c41b8821102421d74141827d040e065407e8310816b146c26b81f9035a092442786130c2a186425185fd1136153427282f70ae20f3406d855505a215dc0b38165024e007204bc0070ece00141d384f30eda146c27b871f09c62364013847b0dda11e422a86bb027610e40e281cb0316084410186370e69009e00283a7004e1bb4279806f800a0e9c27188d90b42017439a84a5027220b438381f1000e1d9c29a80030d7e1db41258851027e04e409681cb0a82022c02c4027800a0e9c27188d900da1aec00387670c721a8c339846f004e1cd411e84f509e613dc3af85030eda1c7c25286bf0a36063406c80b10da207f427286010bf6226c40182f70ae212ec2848507049e03e2036c4a70bb9009e0038005074e0404012c005074e1d9c29a846f108e17ac401884f00dd001e00284e311b20e9c23a849b0156102c00386bb0a0608f400187f305c9001e0038735004a00141d384e311b202ac37687610a6e1d240fc80d510e617ec40184f309ee1db438f881b0169009600280250ec2001c39a853709c6236423a83a7093610d409a8433081613d414d85830a2e1d7c02c84f30eda01b401385c30c26206c037406d8116071c33a844f037207740684027854e0afc0134025800a001c27188d908ea0e9c24d8435026a02ac219840b021203ec01282e4804f0db43ae402585ba22b2003c761000a138c46c8475074e126c21a813501561bb4219840b09ea08f427b84f30a061db418483cb0a3a063407686d1115207f4383810901f6174415382a101ea150c3ae40058ed200940028767016e1da401280050ece13cc0794005800e1cd4013876d01ce1da4012806d012e210c376804b0da213a41cb8749006e11c427581eb00aa0e341b080070e6a031438f800512b60a9c2c6844f105e04da04bc0970e3e0316013827a812f01b4013876d09f21d7c00380250ed2025c06282950e91031639a8761018a167c44d884301461bb2062c6d100aa1cd44cd87df08b1025e036801b0ed101b63b4802508ee22bc0138100806708143294027800e1cd401287690a46009c30a889b006611dc241876308d61bb2019c7690066009403688070ec2009c30b85d9000e1cd404b821f0da203141518748818b045c2918385065e10341ea80b589ea1d7a04bc7690066009403688070ec2009c30c854d0c2a226c00387350a461bb404b8707049607b4428813f0fd61d24051c47107c9025e10686ed100e1d8439a86d10fbe0924037c4f70e3d01b63ae80270c26162c003873500da1da2019c0270c26162c0038769004a22bc23b80330eba1cd4036c01b00aa1b44118870680671da401288af08ee009c30a889b00660e341c887610e921a4c22c40338ed2009445784770f86009c30a889b0c26162c00387350a46202431686ed0e0e174c423884108e2))) (q (q (ReplayFast.packedGroup 6 0x148c284887d1045002e1b584f7000e008c29180210a16184c2c585c3112606cc1a382a71056113c099819b00ee004c3f04007800a137c26e84d9000e1eac3cd87ad09ee1cac005879109ea13cc3c287af001a1ddc1ef80110616015436e871306d212a43fb874080231ddc22a84770916057449f400d89ee201c4a5838d08aa11dc24688270f46116c37c85b50e25002e00284dd000e1eb400584f50f0a0f5401d400b800e001426e87ad09b21eac27b872b09be1e6c00586dd06f6003422a8477091612343d1801f0df21e141d6801109e61ebc49f84ed043a1c4c0a4824d03e6220c3e98354807713cc3d74011891a11dc3d184f70e561a1435c8651042608142cd858b0b990036002800709b21eac2758005000e13643d5800b00221d5436e84dd0f5a07ac10982170df200dc2798741022e0dec20084dd0f5a13dc39587af06720034286833f0c2615a405e402784261fc2008c007000a13643d584dd0f5a002c36e837b09ee1cac27480550fee0e44389874109521dda006c51312261d02005c005000e13643d582190802137c3cd8547123e23843bb87550036115423b88890f45001e00284df09b2001c3ce88af09ea002c3c6800d092222c40df86830022233c36c401186c6137c26c879d09ee02cc0bf84ea801b001426f88af09b21e7427a800b0cc61e3427b875106ee003445a801109e60e543d081e70db2009c3fb8213047a00ec28181c7038a03b443a83cb001e013409e403b847a128426380e5038d009e39e86270a4a0b02008c00509be13643ce88af001a002c3c6875106ee13d40df839d0d06086400d861d08aa22243cc400d800a137c005878d115e13643ce88270fda1e6438784f70e4e13d43c088b510aa1cf4318858b0c261ef427987a08017001426f88af09b21e7427b872709ea1e04200806b0f3213cc45a87a10f8a1d440a180470ee6191441383330fa2252c2c68630800f001426e84d9000e1ec402f8485001600344588057066e0e5c185821300860182006c00509ba13643d884850fee00343fc800509ba1e5400584d90f62017c00f87890f4e1d140b688b511621b8432786fd0ef6052404e865b02c1003600284dd09b2016c3d8400b800a13743ac84d90f62017c3d3801f090a09843fc801b0dc200f42e586fd08ce0fdc3bd880712da0764119858d09f6111a003c49b000a136427984f509ee02ac01386fb0f661e1c396800b08aa11d424387a50eae011c3bc8007047a140c00685b900760e7c0278875001e0042027c8a90b621c540f58238807f1f4c3e4401190ea004403d89a103c500ee22a8211038a071c09a842f0112016414682a7087e1f4430a850f048a09344738714801b08f41e386bb027623a421c81c50422062a003c00509b213cc3d987a509ea1e1c3ab80470ef213dc39687430492001c200803b0a12143c1e8800d071e23bc1ab8715054e267a006c3e307c20f4400284d90eae011c3bc86890caa1af436f81f503ee00dc0068147087e248c02782a70766159c01f835e801b17942a5805d02ee003202ec5e70afa17942b5803703ee0a9c156835f012202e405d808504d200ac0b2404f87c60f440a3843f12460a9c1d9835f019e021404880788077001426c87a50eae011c3bc86890caa1af430986110ad2162c43b85930856110421f813f054e0ab415880a50dbe07d40fb803700760f441f1835f005600fe048881c807707dc01b8087028e00ec0ba81188077043406680bd067e0e8a003c00509b21d0c27987b309ea1e1c023877909ee1cb42dc81510f2619a428688a106ee001c30b813f014a176444386de8017126c21a81350866102c00284d909ee009c39684f30f6602ac37d800b047a00b428185b90f260c240c6804f0dbe03b445481c70e2a07ac126803b0f4a26343e4403b8e2a042407d82a7067a150c15f8778801713cc27a805d0015009e055849b12da1214274840b00ba0c640cb81b68017001426c87b31332001426c87930d12195435e87870cd20f5428386110b2613dc3fa872c800f1ecc3a18715039205240f68850800b001427188d9074e009c22a89750ebe002c3b0803b0eda0f5428e803f046e08f438f87350a1a184c2fe80070ece122424386ed01aa0efa003c007000a138c01389750ebe0e9c01f82370e3e00ec3b6823d0e6a0924113800b0ec20f5428e850d0c2215b411180cf019a18642a6861310ee11543b288d90c721a8c33988a5087e110437681910252123c1d98748814f0bfc17b817500df0be4012403f800e1d9401d876d00161d84002851d09c625d43af83d50a0e18442c9856d11b20e9c26a86390d4619cc27b871f05ee0bfc0ba82f9004a0994037803f0d521bb2012c55304a2155c2cb822d04460334302400b800a0e9c2798007000a138c01389750ebe11543b288d9074e18e435186730eda002c1138237047a1c7c39a82490a3e142430986110c3221dc2b6854d088210fc11180cf019a064409483b30e92123c24386ed114a1d9a005c76d004e001427188d9074e002c04b8735016a080437680a709360092053c00b000a009c1d384e311b2025c39a80b5038a080c36881cb0eda147c22a84f70a06029c38f801100f6213c21c855d067a184c17085fd06b607ec3ae40b5800a0e9c271801711b1025e0ff81ce801700141d380070eca1db4013845509c6) (ReplayFast.packedGroup 6 0x1427981cb0672047407180830a1200a40178613075a162c38587c90de1004e00989068013002c27b8007096e115423b848b091a0024009805303d6084c10284e709e6006408e80e300e600ec29185090c26162c0ea809106b20d6c1f882ca801313dc00384b7004207ac1098205001200542798338807f09bc3e98970802b0014245863f08ee007c2468455000e00fc02680450cce1a5431286e90dca1bcc36386f10dd60eb419780150baa162c43b81d5087e05340a78099012a0eca026c4f30239011622a8007008a00ec3814045916608bc385403f891a11dc3c787290db6239439f87830dee261408b87df075a090a004c477091a0084102815b09ce084c0f5800b08aa13dc00384b709e601cc08e825d01c612c401d85230a12184c30a858b1136075404883f506b20fc40cf80088077001c00284df11e21ba401f822a8043002c4a480208053001c25b85050672047401d40218052008201dc007000a142430986150c2e162c43b889b0bb209bc06b8381110200ec441866a80431234245847708aa002c27b84f3003208f42d881c5025e10b42818021075601ec02286e30f521d6c37f8719006e07cc44181490b79011600380450a421b5c38687250de61abc4b881f30399011602286d70e1a1c9437986af0641011600f8007000a019c02285070a9e184c3a98877130d01161e883d506be1c8c3c182a7049a178a01dc007000a1bc437583d50a9d00662798477003e1234245845509ee001c25b80050672047400c85090c26185430b858b10ee226c2ec826f01ae0e0413f8277045606b413683ad0de100a60058477091a02a411a886b00b210bc092882680471c8c39c874d05021bc200cc339091a122c23b80188043070c03e40198dc61e2c3cb825b0e8d002e00580190042008c245839d104d008e02a80188043006402a8019008a0084282800b000e12dc0118339056a0814002845508ee123400f867d0076212c11a80910a0e184c30a86170b5e170c43b889b0bb201a421380290692264c1c0863d0e96043c21f403b8016008400c8023008a11dc246801f0a0a19f422a8007096e0ce428388270c26185405f85c310ee226c3f78427027e11041c04023840a08f440088a90ffe18340e28477091604d44ab839c8033001c25b80190432008c11e87f7091a13b40e380c3018204ec03a80708047008c00c8909004214140058007096e0ce439b873b0e6600141ec850509ee047443286170bb2001c44083ad09ea1ce2011c0210a0a13dc08e800b000e12dc19c80050046007c284867d0c26185c2c585c30bb200ec245848d11c2248421383cf01ae22041d686f1116e1e0a01dc00b0042141400384b7067213dc08e85090c2a226c30988770b86162c00f867d003200ec48484270bf2001c25b83b901ae0e0444482e8807708641b084ee8047006423b801a80330084282800b09ee001c25b800509b223f401d804d0672047402783d910ca184c30b86190b8617642a680291216086c1a3832d022a1a1c00c82a7004611dc415844f00da04fc0cd81bb00ae21fc364809b022e0f5c293405788ee07ac3278825027222540b982ed0739008e010803b000e13dc00588fd009a013c1ec8505096e0ce408e88650c26170c1a383870436162c00f81b303620acc36486cf09a2008a027c505023a12dc19c889f0325013601d800b11fa008428284f709ea19f402686d70e1a1c9412687fb10990136282867d04ca23f4003800509ba136429085070c26184430b85c30ada164c2ec802912160e1c19686870032191c17f8621065205d4012403b8042141400584f7000e001426e86770d4e18f43b887210e12148401d826509ea0cc433e80478a0e18442b68593014d010e17b806e807713dc3908021049a001c00587710a421b4c47e8505000a1cdc01d801f0a1219f43b78617075a1764069403b89ee1c84126847703de045c290850910a2186409f854d0fbe09c437781a1042e05ba010c02109e61df2010c02108ee01540108477001613dc27a801b0fee13cc33e81228043002c00384b7004213cc27b8797034e18ac2fc81068043002c00f805508aa122c279867d03b5002e27b8007096e13cc1b5800b0dfe1df40d382e70e8e1b8c0d681f700421ea44ae8461040a1a7c435875b025e20f401b87dd02cd00863a381f7000a0da400384770cae01543ad8719023a00dc04e87cb0b1a163c01a856b00230d0405c400b86d613dc00384b700161bbc390801108ee195c02a87f70e961cdc07084710c6d0046003800b09ee1c841b586ef096e1dd423080110e120ba412687d104ce185428481eb01c20744275401180160dac37780070eea118427b87210802209c2318055040a21ac2ef86d3044204bc39b800d0fb60f0a005c36b09e613dc005845508ee122c00883df0442008427683610732014c01d8235012209d41ba80e9134900ee01084ed0732002c110801107be122c23b836b09e613dc00384b702620d341fd80238c9e097a010c00b044200441ef848b08ee0dac27984f7000e12dc0f58205043204c41a6825f07f50046003800b08ee122c27a84f7000a1c8c3a6878306ca0acc41e85e50fa2156430a834b001a1ce411e87e5012e040a006c523109d002e27984f509ee001c185805509d21fdc2758397023a07ac1b0800b07be1ce439181030e16)) (q (ReplayFast.packedGroup 6 0x23642538503000a1364004891b11b201b422a823f02760a3c00384f30f660eac0e581c5010607ac00886fb001e08443a1800d035a184c00584ce801f001426c800911b204ec48d823f0396071400886fb01060eac2538049051e13cc3d986df0316023c23c829b05c20bac007807b02b2078c3bc826307be004c1a187150b6e07a4401824502ad004624782150315002e1b08009000a1364003891b09e61ecc00686110c32153430a889b0b26092429186890caa1af426082710646042c21283d10fe900260038009000a137c005873d002a1e8429180110ea212dc00c869f072e195c42284728033002400284df002a1e8400580110ea222bc27b8019090223fc345890300aa0d8448280308033002400284df000e005445784f70e4e002c39e87a1001a18442c986b10cfe192400f878103ce198c3fa400b800a137c004826b0f42002400284df115e00443a880270f3213dc00384d10fee215422a839707221e340df85210016037c04885e08023002400284df115e13dc3938007096e0b3c00c81bf06ca004400d873d042608f400a87a10a4213d43c6878107be1fdc42a87e5015e1b6437a849700261c3c4548187038a09540c08283127610640478503001e062200dc009000a137c00380110a4609ac3d040118012001426f8011002a1e82008c009115e001426f801d000a137c0048011003206fc1b282cf07be06d43cc800509be002400384b70afe11a44bd88d1000d00460028009003206fc1b284df115e13dc3938007096e084c11e84f50f020f7c0da8799101a215437a801107321b6400980650e1e02440c387ef038a09540aa818103120a0c20c85028023001426f86f504ca001c0df83650c520b3c33f878d073a02cc0084019859e00244578007096e001426f80150f42006c4a5878d0a4200640cc801d89ea1e0200dc009000a137c00a87a1068a22bc27b80070e7a189c291801b0f1a1914403882709da151c22a870f03d6085c36c86f512f6008427a878107c60f8420f80370a461ac433f86130c32128c2c5854d078605943bf8111003a05142094021800a137c00488af00361e342a386d9068a191427682170dea00dc0f588270e1e201c22a8007002a1e8439e852309ee189c39386b10cfe143443f86130c3205140a084a30b1615341e1882304a6044400e80910ae6215c2ad82f90f01006e0038009000a137c00a87a10e7a148c45784f7059e1c9c25b832f06ee006400d83b70776008428686150c2e226c2ec840d022e1b643e1821f08aa25ec34d4021801222bc003800509be1cf429184f70c4e1ac433f864907b60f740d285090c2a226c25f401b800a137c00488af09ee00543d0873d000e148c25b82cf0032189c28486150c2e226c2ec80a304da1bd410f86d88033100400f81e70cc603c200ac00904d5004e04e81f3109a21c445d400b8bd212ca004c00b1212002c24588210012002c2458013002a015400384b7122e001426e87950e8a1b843bd83690ff203fc27c87890be60b1a00ac9010015004e0b4800b803215fc0054011865e11c41b284b30c26185430b85c3113617641a481a3081a0374028400b800a137400486fd00321d6400a877b06ca002c009800700aa13ac00d87f70ff204cc0f586e10e8a0a9c04e85ff006e17142e480350ac6004200cc00509ba002400a877b00161d643d380550ff2006c370803d07ee172c37e40158016002400284dd0eb2001c25b87c3007a008c3a2801500421bf410b8139007205cc00c818304010086003800509ba1e9c22f801f0f861b840108581100e17643ca85f304d900560118005001213743ac800b0f861b841bf803d0026001c25b802b0dfa11c401484f909fa090424c84eb040a04cc00a82c5071a0fa43f08857027602b407783a88057085c09c85a102e6061400c4029800a137400480230e8a1d6400587c30dc2001c25b88070f2a245c2f9832f04da15442eb402380161fda00ac15f0f8612dc099891d054e202c332400b8012001426e8759000e115423b848d0f4e1bf400586e1002a008c109894b09da1e5410e832f0ff2052432f81f3006e0dfc2f285e70ad6152c2be859111f605940e983410342091434780bc8047001426e8009091a1bf423b87a708aa1d1401085790fce002422a800509ba11dc3d3848d0dfa1d1401085810ad61b840fb803706fe1b0432c8023040a02a40298059046a0a1404880b9017610fc042810d08820ac40154023800a137400486fd000e197c3fc4021800a137437081f7006e001c1e18869025e04fc0a480330ff10056002800909ba1d6400586e106fe123437e84770f4e001c25b877b07ee0acc3fc820500a608d4048834b0b8a1f441a7400b800a137400484770f4e11543ac85470ef60d941598411000a137400f87890c76012c3ca4009801600542a38008802b015400587f70f86005427540198272250a00ac00b001213a41c8801309ea085c40384f7000e12dc00a812f038213cc19c801902660d4c45180810192008439d86d70f2e1c943a786f30e1a11c41e187db0f810086003800500420eb408283d50a0e157c1d140218e461e2c39c874d0de211c41404019800e12dc19c8005077200fc0718029075a008a00ac00b001213a41c8801309ea085c0f5880709ee10d43f08437094a0a3c14580030266001c25b83b9007e) (q (ReplayFast.packedGroup 5 0x427b872c8003001c00284d90012246c46c84f30f66000400185950c2605d40068743047a002c35f80d90021002e21980170871000e0008007000a1364004891b11b213cc3d98003086610e422a813902761bec35d801b0c2a226c42c87430a46211a001c8770012001426c891b11b213cc3d98007096e129435f84a70006036400581390df6005400780130a461e943a1865f023e1c5441c8587106d00561228249049a1d0c38a811f1071004e00284d90012236409c86fb026a10b448d86bf079203642528001000e13cc3d984b7001e148c27a87430f0e047c00986110a1e0f441ef8779037a0e2c0458063014222a403b40138012246c46c86bf01b215b40ba8010801f001c00284d90012246c27987b30802195435e85090c2218542b6889b02ea003c008c009000a136448d84f30f661a2432a86bd09ba13d402187868017002448d88d90d7e000400284d909e61ecc21b801900161424308801309ea1e1a005c009000a136446c8001086e162c00584790eae225437d891b0032115435f80d9094a129c2d7856909e61ecc20086890caa1af400385230e8623a44b9818d01d6020c38a86df016207ac45d81d304a605140a08037012a02f408d856f0ab614ec154832705220b4a005c00509b2002446c891b0032129427987b3000e1e944ba87870016148c3a1897301d61c540f5820f0f921bea005c0091236236435f800509b213cc3d980150a11000600284d90012236448d801d00161aec00384f30f661a2432a86bd09ba00443c380010b2a184c0ba82f7001a143c00d83e10d7e0364012401d89e61ecc124824d00321d0c38a802d047a07fc21881c48003162c004800509b200443c3891b11b2000400e8139085e1bec0168743000e001426c8009123613cc3d9800d0c2205d430a889b0ada06b4124852305ee0be417d84010d12195435e8179019612f425f822308e208a4020401d8012001426c80110f0e162c00082f705f6246c00586bb000e236427987b30d12195435e84350032006c308856d02ea05e40658223044e140a00dc00d10b21d0a00cc4f30f66092412687430e2a08f404b401580261842000c009000a136417c82fb0016001c48d88d909e61ecc34486550d7a129435f84310006004c308800d0e8625cc38a81c5031a09340f5820f0dbe22ec0e986fb04a60254000401381b2002400284d905ee0be417d891b09e61ecc34486550d7a164c0ba853d02f205dc29d80cb0ab60f8c1d1833f00f2024c04f86df0e2a02340ce4011801225d2007c1ad108e12fc23882fd061a0102005c00509b2002448d88d9094e01b4005807f0f0d002e004891b047e) (ReplayFast.packedGroup 2 0x2448d84f30012001426c87b300061cb426e800104ca002c30187868003001426c80090f6600043c986890caa1af448d80070e86003427a86110f0e19a42c983d50fe9002e0038009000a136400087930a421cb434486550d7a13741ea80468007002427b891a8003002400284d91236))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1093269 : (runProg 6 (evenMask 217) (s1093269,get4 s1093269 0) p1093269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h53 h54 h55 h58 h90 h106 h123 h125 h128 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1093269 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u90 Z1403 90),Z2435,Z3862⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1638 u128 128),Z2681,Z3966⟩,⟨(R u71 Z723 71),(R u6 Z1918 6),(R (R Z3182 u54 54) u61 61),Z4063⟩,⟨(R u70 Z1095 70),Z2239,Z3514,Z4133⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1428,(R Z2484 u128 128),Z3903⟩,⟨Z490,(R Z1741 u106 106),Z2793,Z3992⟩,⟨Z784,(R Z2005 u101 101),Z3272,Z4080⟩,⟨Z1163,Z2276,Z3618,Z4152⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1526 90),(R (R (R Z2616 u49 49) u55 55) u59 59),Z3921⟩,⟨Z566,Z1783,(R Z2884 u55 55),Z4011⟩,⟨Z900,(R u58 Z2137 58),Z3320,Z4098⟩,⟨(R u90 Z1309 90),Z2357,Z3718,(R u90 Z1309 90)⟩⟩,⟨⟨(R u71 Z312 71),Z1584,Z2654,Z3940⟩,⟨(R u70 Z664 70),Z1828,(R u58 (R Z2972 u26 26) 58),Z4030⟩,⟨Z974,Z2223,Z3390,(R Z4115 u106 106)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2396,Z3787,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1408,Z2456,Z3874⟩,⟨(R u90 Z450 90),(R u37 (R u1 Z1653 1) 37),Z2686,Z3973⟩,⟨(R u71 Z732 71),(R u70 Z1949 70),(R (R (R Z3233 u55 55) u59 59) u61 61),Z4067⟩,⟨(R u70 Z1102 70),Z2243,Z3572,Z4138⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1484,Z2541,Z3909⟩,⟨Z516,Z1747,(R Z2803 u117 117),Z3996⟩,⟨(R u21 (R u1 Z804 1) 21),Z2019,Z3276,Z4084⟩,⟨Z1176,(R (R Z2324 u101 101) u105 105),Z3651,Z4157⟩⟩,⟨⟨(R u70 Z277 70),Z1538,Z2639,Z3925⟩,⟨Z580,Z1794,(R Z2906 u128 128),Z4017⟩,⟨Z907,(R (R Z2193 u41 41) u59 59),Z3335,(R Z4102 u106 106)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2371,Z3724,(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1607,Z2659,Z3946⟩,⟨(R u70 Z674 70),Z1837,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4035⟩,⟨Z981,Z2227,Z3434,(R Z4120 u106 106)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2409,Z3823,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1413 90),Z2462,Z3882⟩,⟨Z474,Z1695,Z2690,Z3978⟩,⟨Z751,(R u7 Z1967 7),(R (R Z3262 u123 123) u128 128),Z4071⟩,⟨(R u21 (R u7 Z1122 7) 21),Z2257,Z3579,Z4143⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1511,Z2586,Z3913⟩,⟨Z526,Z1752,(R Z2853 u117 117),Z4001⟩,⟨(R Z870 u26 26),Z2033,Z3280,Z4089⟩,⟨Z1187,Z2332,Z3656,Z4165⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1550,(R Z2645 u123 123),Z3931⟩,⟨Z607,Z1817,(R Z2910 u128 128),(R Z4021 u106 106)⟩,⟨Z933,Z2203,Z3372,Z4106⟩,⟨Z1330,Z2382,Z3756,Z1330⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1612,Z2666,Z3956⟩,⟨Z682,Z1849,(R (R Z3104 u122 122) u128 128),Z4039⟩,⟨Z1001,Z2231,Z3472,Z4124⟩,⟨Z1382,Z2413,Z3829,Z1382⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u90 Z1417 90),Z2474,Z3886⟩,⟨Z480,Z1718,Z2698,Z3986⟩,⟨Z760,(R u71 Z1994 71),Z3268,Z4076⟩,⟨(R u71 Z1153 71),Z2268,Z3613,Z4147⟩⟩,⟨⟨Z187,(R u90 Z1518 90),(R (R Z2592 u113 113) u122 122),(R Z3917 u106 106)⟩,⟨Z551,Z1772,Z2878,Z4007⟩,⟨(R u90 Z886 90),Z2059,Z3284,Z4093⟩,⟨Z1212,Z2341,Z3708,Z1212⟩⟩,⟨⟨(R u71 Z308 71),Z1567,Z2650,Z3935⟩,⟨Z633,Z1824,(R u58 (R u57 Z2949 57) 58),Z4025⟩,⟨Z947,(R (R Z2219 u105 105) u123 123),Z3380,Z4111⟩,⟨(R Z1347 u59 59),Z2388,Z3762,(R Z1347 u59 59)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1619,Z2676,Z3960⟩,⟨(R u7 Z706 7),(R u53 (R u37 Z1866 37) 53),(R u125 (R u121 Z3143 121) 125),Z4044⟩,⟨(R u53 (R u21 Z1022 21) 53),Z2235,Z3508,Z4129⟩,⟨Z1393,Z2420,Z3854,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z1404 90),Z2444,Z3863⟩,⟨Z421,(R Z1639 u128 128),Z2682,Z3968⟩,⟨(R u71 Z726 71),(R u70 Z1944 70),(R (R Z3210 u122 122) u128 128),Z4064⟩,⟨(R u70 Z1097 70),Z2240,Z3515,Z4134⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1451 u25 25) u61 61),(R Z2485 u128 128),Z3904⟩,⟨Z493,(R Z1743 u106 106),Z2794,(R Z3993 u106 106)⟩,⟨Z786,Z2011,Z3273,Z4081⟩,⟨Z1170,(R (R Z2299 u41 41) u61 61),Z3619,Z4154⟩⟩,⟨⟨(R u70 Z271 70),Z1531,(R (R Z2618 u49 49) u59 59),Z3922⟩,⟨Z569,Z1784,(R Z2885 u54 54),Z4012⟩,⟨Z902,(R Z2139 u41 41),Z3328,Z4099⟩,⟨(R u90 Z1312 90),Z2358,Z3719,(R u90 Z1312 90)⟩⟩,⟨⟨(R u71 Z313 71),Z1586,Z2655,Z3941⟩,⟨(R u70 Z667 70),Z1830,Z3052,Z4031⟩,⟨Z975,Z2224,Z3403,(R Z4116 u106 106)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2398,Z3789,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1410,Z2458,Z3875⟩,⟨(R u90 Z453 90),(R u65 Z1670 65),Z2687,Z3974⟩,⟨Z739,(R u70 Z1950 70),(R (R Z3234 u59 59) u61 61),Z4068⟩,⟨(R u70 Z1103 70),Z2254,Z3575,Z4139⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1485,Z2579,Z3910⟩,⟨Z519,Z1748,Z2837,Z3998⟩,⟨(R u65 Z821 65),Z2022,Z3277,Z4086⟩,⟨Z1178,Z2329,Z3652,Z4162⟩⟩,⟨⟨(R u70 Z278 70),Z1541,(R (R Z2641 u113 113) u123 123),Z3926⟩,⟨Z590,Z1795,(R Z2907 u128 128),Z4018⟩,⟨Z911,(R (R Z2194 u41 41) u59 59),Z3337,Z4103⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2377 u106 106),Z3735,(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1609,Z2660,Z3950⟩,⟨(R u70 Z676 70),Z1839,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4036⟩,⟨Z990,Z2228,Z3437,(R Z4121 u106 106)⟩,⟨Z1375,Z2410,Z3826,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u90 Z1414 90),Z2466,Z3883⟩,⟨Z475,Z1696,Z2691,Z3980⟩,⟨Z752,(R u37 (R u7 Z1971 7) 37),Z3265,Z4073⟩,⟨(R u71 Z1142 71),Z2258,Z3591,Z4144⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u90 Z1512 90),(R (R Z2588 u113 113) u122 122),Z3914⟩,⟨Z527,Z1754,(R Z2854 u117 117),Z4002⟩,⟨Z875,Z2035,Z3281,Z4090⟩,⟨Z1204,Z2333,Z3658,Z4166⟩⟩,⟨⟨(R u71 Z301 71),Z1553,(R (R Z2646 u113 113) u123 123),Z3932⟩,⟨Z609,Z1820,(R Z2911 u128 128),Z4022⟩,⟨Z935,Z2205,Z3373,Z4107⟩,⟨(R (R Z1344 u25 25) u59 59),Z2383,Z3758,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1614,Z2667,(R Z3957 u106 106)⟩,⟨Z686,Z1850,(R u125 (R u121 Z3132 121) 125),Z4040⟩,⟨Z1003,Z2232,Z3488,Z4125⟩,⟨Z1383,Z2414,Z3830,Z1383⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1419,Z2479,Z3896⟩,⟨Z481,Z1722,Z2790,Z3988⟩,⟨Z763,(R u71 Z2002 71),Z3269,Z4077⟩,⟨(R u71 Z1155 71),Z2269,Z3614,Z4149⟩⟩,⟨⟨Z188,(R u90 Z1519 90),(R Z2593 u122 122),(R Z3918 u106 106)⟩,⟨Z552,Z1775,(R (R Z2880 u54 54) u55 55),Z4008⟩,⟨(R u90 Z889 90),Z2060,Z3317,Z4094⟩,⟨Z1213,Z2342,Z3710,Z1213⟩⟩,⟨⟨(R u71 Z309 71),Z1573,Z2651,Z3936⟩,⟨(R u6 Z647 6),Z1825,(R u58 (R u57 Z2951 57) 58),Z4026⟩,⟨Z948,(R (R Z2220 u105 105) u123 123),Z3382,Z4112⟩,⟨Z1354,Z2390,Z3763,Z1354⟩⟩,⟨⟨(R u65 Z396 65),(R Z1635 u128 128),Z2677,Z3962⟩,⟨(R u71 Z714 71),(R u53 (R u37 Z1869 37) 53),(R u125 (R u121 Z3144 121) 125),Z4045⟩,⟨(R u21 (R u6 Z1060 6) 21),Z2236,Z3509,Z4130⟩,⟨Z1394,Z2421,Z3858,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u90 Z1405 90),Z2453,Z3866⟩,⟨Z425,Z1640,Z2684,Z3971⟩,⟨(R u71 Z729 71),(R u70 Z1946 70),Z3211,Z4065⟩,⟨(R u70 Z1099 70),Z2241,Z3545,Z4136⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1475 u85 85) u89 89),(R Z2486 u128 128),Z3905⟩,⟨Z510,(R Z1745 u106 106),Z2796,(R Z3994 u106 106)⟩,⟨Z787,Z2016,Z3274,Z4082⟩,⟨Z1172,(R u125 Z2305 125),Z3620,Z4155⟩⟩,⟨⟨(R u70 Z272 70),Z1534,(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨Z578,Z1786,Z2888,Z4014⟩,⟨Z903,Z2170,Z3331,Z4100⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2359,Z3721,(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1587,Z2656,Z3944⟩,⟨(R u70 Z670 70),Z1835,(R Z3077 u59 59),Z4033⟩,⟨Z976,Z2225,Z3432,(R Z4117 u106 106)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2399,Z3791,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1411,Z2460,Z3880⟩,⟨(R u90 Z459 90),(R (R (R Z1687 u101 101) u105 105) u113 113),Z2688,Z3975⟩,⟨Z745,(R u37 (R u7 Z1962 7) 37),(R (R Z3235 u55 55) u61 61),Z4069⟩,⟨(R Z1105 u85 85),Z2255,Z3577,Z4140⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1507 u26 26),Z2580,Z3911⟩,⟨Z521,Z1749,Z2838,Z3999⟩,⟨(R (R (R Z840 u85 85) u89 89) u113 113),Z2025,Z3278,Z4087⟩,⟨Z1181,Z2330,Z3653,Z4163⟩⟩,⟨⟨(R u70 Z279 70),Z1547,(R (R Z2642 u113 113) u123 123),Z3927⟩,⟨Z596,Z1798,Z2908,Z4019⟩,⟨Z913,(R Z2195 u59 59),Z3339,Z4104⟩,⟨(R (R u90 Z1321 90) u122 122),(R Z2380 u106 106),Z3737,(R (R u90 Z1321 90) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1610,Z2663,Z3952⟩,⟨(R u70 Z677 70),Z1840,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4037 u106 106)⟩,⟨Z998,Z2229,Z3439,(R Z4122 u106 106)⟩,⟨Z1380,Z2411,Z3827,Z1380⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u90 Z1415 90),Z2468,Z3884⟩,⟨Z477,Z1704,Z2693,Z3981⟩,⟨Z755,(R u71 Z1991 71),Z3266,Z4074⟩,⟨(R u71 Z1144 71),Z2259,Z3593,Z4145⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u90 Z1513 90),(R (R Z2589 u113 113) u122 122),Z3915⟩,⟨Z537,Z1760,(R Z2856 u117 117),Z4003⟩,⟨(R u90 Z880 90),Z2051,Z3282,(R Z4091 u106 106)⟩,⟨Z1207,Z2335,Z3696,Z4167⟩⟩,⟨⟨(R u71 Z302 71),Z1565,Z2647,Z3933⟩,⟨Z610,Z1821,(R u58 (R u57 Z2947 57) 58),Z4023⟩,⟨Z939,Z2214,Z3375,Z4109⟩,⟨(R (R Z1345 u25 25) u59 59),Z2385,Z3760,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1616,Z2674,(R Z3958 u106 106)⟩,⟨(R u7 Z691 7),Z1851,(R u125 (R u121 Z3137 121) 125),Z4041⟩,⟨(R u53 (R u21 Z1013 21) 53),Z2233,Z3489,Z4126⟩,⟨Z1384,Z2415,Z3831,Z1384⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1420,(R Z2482 u128 128),Z3900⟩,⟨Z484,Z1725,Z2791,Z3990⟩,⟨Z769,(R u71 Z2003 71),Z3270,Z4078⟩,⟨(R u71 Z1156 71),(R Z2271 u106 106),Z3616,Z4150⟩⟩,⟨⟨Z189,(R u90 Z1520 90),Z2594,Z3919⟩,⟨Z553,Z1778,(R (R Z2881 u54 54) u55 55),Z4009⟩,⟨Z894,Z2061,Z3318,Z4095⟩,⟨(R u90 Z1306 90),Z2343,Z3712,(R u90 Z1306 90)⟩⟩,⟨⟨(R u71 Z310 71),Z1582,Z2652,Z3937⟩,⟨(R u6 Z648 6),Z1826,(R u58 (R u57 Z2952 57) 58),Z4028⟩,⟨Z950,(R Z2221 u123 123),Z3384,(R Z4113 u106 106)⟩,⟨Z1356,Z2392,Z3764,Z1356⟩⟩,⟨⟨(R u65 Z399 65),(R Z1636 u128 128),Z2678,Z3964⟩,⟨(R u71 Z720 71),(R u37 (R u6 Z1909 6) 37),(R u125 (R u121 Z3150 121) 125),Z4046⟩,⟨(R u6 Z1069 6),Z2237,Z3510,Z4131⟩,⟨Z1395,Z2433,Z3860,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1407,Z2455,Z3868⟩,⟨Z434,(R u1 Z1644 1),Z2685,Z3972⟩,⟨(R u71 Z730 71),(R u70 Z1947 70),(R (R (R Z3232 u55 55) u59 59) u61 61),(R Z4066 u106 106)⟩,⟨(R u70 Z1100 70),Z2242,Z3546,Z4137⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1481,(R Z2487 u128 128),Z3906⟩,⟨Z513,Z1746,Z2797,Z3995⟩,⟨(R u1 Z795 1),Z2017,Z3275,Z4083⟩,⟨Z1174,(R u125 Z2318 125),Z3637,Z4156⟩⟩,⟨⟨(R u70 Z273 70),Z1535,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3924⟩,⟨Z579,Z1789,Z2898,Z4015⟩,⟨Z905,(R (R Z2191 u41 41) u59 59),Z3333,Z4101⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2369,Z3722,(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩⟩,⟨⟨Z315,Z1595,Z2657,Z3945⟩,⟨(R u70 Z673 70),Z1836,Z3098,Z4034⟩,⟨Z977,Z2226,Z3433,(R Z4119 u106 106)⟩,⟨(R Z1373 u123 123),Z2401,Z3792,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u90 Z1412 90),Z2461,Z3881⟩,⟨(R Z469 u106 106),Z1693,Z2689,Z3976⟩,⟨Z749,(R u7 Z1965 7),(R (R (R Z3237 u55 55) u59 59) u61 61),Z4070⟩,⟨(R u7 Z1118 7),Z2256,Z3578,Z4141⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u90 Z1508 90),Z2583,Z3912⟩,⟨Z522,Z1751,Z2839,Z4000⟩,⟨Z845,Z2028,Z3279,Z4088⟩,⟨Z1184,Z2331,Z3654,Z4164⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1549,(R (R Z2644 u113 113) u123 123),Z3928⟩,⟨Z599,Z1799,(R Z2909 u128 128),Z4020⟩,⟨Z916,Z2201,Z3341,Z4105⟩,⟨Z1322,(R Z2381 u106 106),Z3739,Z1322⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1611,Z2665,Z3954⟩,⟨(R u70 Z679 70),Z1848,(R (R Z3102 u122 122) u123 123),Z4038⟩,⟨Z999,Z2230,Z3469,Z4123⟩,⟨Z1381,Z2412,Z3828,Z1381⟩⟩⟩,⟨⟨⟨Z35,(R u90 Z1416 90),Z2472,Z3885⟩,⟨Z478,Z1707,Z2696,Z3982⟩,⟨Z758,(R u71 Z1993 71),Z3267,Z4075⟩,⟨(R u71 Z1146 71),Z2266,Z3603,Z4146⟩⟩,⟨⟨Z161,(R u90 Z1514 90),(R (R Z2591 u113 113) u122 122),Z3916⟩,⟨Z550,Z1763,Z2859,Z4004⟩,⟨(R u90 Z882 90),Z2054,Z3283,Z4092⟩,⟨Z1210,Z2340,Z3707,Z1210⟩⟩,⟨⟨(R u71 Z303 71),Z1566,Z2648,Z3934⟩,⟨(R Z627 u69 69),Z1823,(R u58 (R u57 Z2948 57) 58),Z4024⟩,⟨Z945,(R (R Z2217 u105 105) u123 123),Z3378,Z4110⟩,⟨(R (R Z1346 u25 25) u59 59),Z2387,Z3761,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1618,Z2675,Z3959⟩,⟨(R u7 Z703 7),(R u53 (R u37 Z1860 37) 53),(R u125 (R u121 Z3138 121) 125),Z4042⟩,⟨(R u53 (R u21 Z1019 21) 53),Z2234,Z3491,Z4128⟩,⟨Z1392,Z2419,Z3847,Z1392⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1421,Z2483,Z3901⟩,⟨Z486,Z1731,Z2792,Z3991⟩,⟨Z781,(R u71 Z2004 71),Z3271,(R Z4079 u106 106)⟩,⟨(R Z1158 u85 85),(R Z2275 u106 106),Z3617,Z4151⟩⟩,⟨⟨Z190,(R u90 Z1525 90),(R (R (R Z2615 u49 49) u55 55) u59 59),Z3920⟩,⟨Z557,Z1780,(R (R Z2883 u54 54) u55 55),Z4010⟩,⟨Z898,(R u58 Z2136 58),Z3319,Z4096⟩,⟨(R u90 Z1307 90),Z2345,Z3716,(R u90 Z1307 90)⟩⟩,⟨⟨(R u71 Z311 71),Z1583,Z2653,Z3938⟩,⟨(R u70 Z661 70),Z1827,(R u58 (R u57 Z2954 57) 58),Z4029⟩,⟨Z951,(R (R Z2222 u105 105) u123 123),Z3386,(R Z4114 u106 106)⟩,⟨Z1365,Z2394,Z3784,Z1365⟩⟩,⟨⟨(R u65 Z405 65),(R Z1637 u128 128),Z2679,Z3965⟩,⟨(R u71 Z721 71),(R u37 (R u6 Z1914 6) 37),(R u125 (R Z3155 u117 117) 125),Z4047⟩,⟨(R u6 Z1074 6),Z2238,Z3512,Z4132⟩,⟨(R u90 Z1402 90),Z2434,Z3861,(R u90 Z1402 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1093269 ok1093269)
