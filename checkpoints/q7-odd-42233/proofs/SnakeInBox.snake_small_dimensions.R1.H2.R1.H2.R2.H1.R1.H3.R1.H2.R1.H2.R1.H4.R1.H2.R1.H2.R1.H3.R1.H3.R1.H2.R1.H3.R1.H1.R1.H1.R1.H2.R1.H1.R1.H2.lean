import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1543300 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1187975) (lf 155653) (lf 155653)) (lf 89464347826477860678565896) (lf 14832738501) (lf 1144046262788145326)) (node (node (lf 1695879) (lf 17046839422) (lf 1695879) (lf 1695879)) (lf 1396149973103861798) (lf 53332287348761) (lf 1148555359906676926)) (node (node (lf 101715094446217) (lf 138550948364346) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860085) (lf 122610245099679) (lf 3457321)) (node (lf 35736342749209) (lf 106115691421881) (lf 1044962122311188646) (lf 3441009))) (node (node (node (lf 303109) (lf 14362402902) (lf 303109) (lf 303109)) (lf 1417261) (lf 1712209) (lf 2056403)) (node (node (lf 10403094675) (lf 11274715176) (lf 10403094675) (lf 10403094675)) (lf 31339772813337) (lf 138003542139035) (lf 16711950529)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (lf 1135012671898730668) (lf 53332555735073) (lf 3522871)) (node (lf 12013838499) (lf 11953940561512599404548) (lf 66527500738633) (lf 3375485))) (node (node (node (lf 79791760533807327459983364) (lf 17046757502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 1794259) (lf 8120901689)) (node (node (lf 47830836387863) (lf 12885426228) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023577) (lf 14832853197) (lf 3383707)) (node (node (lf 6241361941) (lf 131956025983066) (lf 6241361941) (lf 6241361941)) (lf 69823216672815) (lf 15369789603) (lf 3457353)) (node (lf 1026915284114751620) (lf 127007486189767) (lf 136905372803301) (lf 10200743941))) (node (node (node (lf 1417349) (lf 14362484822) (lf 1417349) (lf 1417349)) (lf 106114751766697) (lf 14765555860) (lf 16980484317)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1414164371881811994) (lf 53332690001951) (lf 3227927)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (lf 7084410014100092207262) (lf 1044961022799544484) (lf 3375457)) (node (lf 100617059377319) (lf 128106595147973) (lf 132507057823917) (lf 14630469637)))) (node (node (node (node (lf 1335429) (lf 11275395112) (lf 1335429) (lf 1335429)) (lf 101716168319113) (lf 1695823) (lf 202317723664432)) (node (node (lf 927837191354318982) (lf 102264782405656) (lf 927837191354318982) (lf 927837191354318982)) (lf 101717107957927) (lf 66526963769417) (lf 17114833089)) (node (node (lf 828750302635278484) (lf 119859653066816) (lf 828750302635278484) (lf 828750302635278484)) (lf 68723839311925) (lf 140202699579551) (lf 3260715)) (node (lf 53330676293661) (lf 12953559201) (lf 62129454243941) (lf 3539313))) (node (node (node (lf 1351813) (lf 15033491552) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 62128917192781) (lf 1728691)) (node (node (lf 12013756563) (lf 109962437656616) (lf 12013756563) (lf 12013756563)) (lf 66524816023607) (lf 1126021967399051418) (lf 3162371)) (node (node (lf 120409073885339) (lf 139651399532616) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244535) (lf 12986944728738600452128) (lf 3277117)) (node (lf 1017911383462019235) (lf 15369576645) (lf 66528037642281) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 11275477032) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 14430134467) (lf 17114833147)) (node (node (lf 47832447049751) (lf 15033172020) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297257) (lf 139103053766813) (lf 3195149)) (node (node (lf 12684861595) (lf 125359358771296) (lf 12684861595) (lf 12684861595)) (lf 106115691405471) (lf 1876069) (lf 3178833)) (node (lf 30239321546787) (lf 127008023044291) (lf 136904835899561) (lf 425989))) (node (node (node (lf 1679533) (lf 15033573472) (lf 1679533) (lf 1679533)) (lf 12550856883) (lf 1540282755513507862) (lf 2089087)) (node (node (lf 48930482233367) (lf 136351656640566) (lf 48930482233367) (lf 48930482233367)) (lf 105015911276699) (lf 69825364451407) (lf 3473689)) (node (node (lf 86441664369572614550798358) (lf 138554572243056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9371810785588483047582) (lf 196819561537606) (lf 3514795)) (node (lf 127005338427555) (lf 1044945627757707400) (lf 1135039063399366860) (lf 15301640197)))) (node (node (node (node (lf 1597575) (lf 12214919222) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 6375989319) (lf 1657386792259289136)) (node (node (lf 663569) (lf 119856968712216) (lf 663569) (lf 663569)) (lf 855785096552530086) (lf 1794139) (lf 16980582641)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 106115557187757) (lf 9371954918371161129118) (lf 3375413)) (node (lf 106113677893785) (lf 4765294659) (lf 62129454243913) (lf 3375481))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 15906349229) (lf 123709085556937) (lf 991285)) (node (node (lf 10268876947) (lf 125355600674856) (lf 10268876947) (lf 10268876947)) (lf 35737953542185) (lf 53332555817037) (lf 3227907)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356211759) (lf 15101321425) (lf 3440961)) (node (lf 29140078370853) (lf 47833655337027) (lf 136904835916005) (lf 3473791))) (node (node (node (lf 630801) (lf 12215001142) (lf 630801) (lf 630801)) (lf 62126769446959) (lf 14832787653) (lf 17114816699)) (node (node (lf 118207768879251) (lf 16643981364) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 16980353229) (lf 3162383)) (node (node (lf 14832378013) (lf 138553498501216) (lf 14832378013) (lf 14832378013)) (lf 140200686117047) (lf 130307497681093) (lf 3473751)) (node (lf 56628540153895) (lf 8486466154191170060422) (lf 132506789159081) (lf 12482723845))) (node (node (node (lf 647185) (lf 15436226662) (lf 647185) (lf 647185)) (lf 12550824083) (lf 122609976533143) (lf 210015244501054)) (node (node (lf 84628054252196339615170568) (lf 109963645616186) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1126004373065261210) (lf 123710025195727) (lf 3277083)) (node (node (lf 14966595743) (lf 139654889193596) (lf 14966595743) (lf 14966595743)) (lf 35738356162593) (lf 196819494158374) (lf 3408231)) (node (lf 8486285992611741450374) (lf 745551) (lf 140203907735783) (lf 16107044869)))) (node (node (node (node (lf 873787397950718084) (lf 12886007872) (lf 873787397950718084) (lf 873787397950718084)) (lf 483373) (lf 14966972615) (lf 16175145169)) (node (node (lf 1712273) (lf 131951596797976) (lf 1712273) (lf 1712273)) (lf 855784546461073558) (lf 1558297154291458074) (lf 16980517057)) (node (node (lf 50031738740763) (lf 117661166649416) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021021) (lf 53332690051161) (lf 3408183)) (node (lf 1335331) (lf 14161600707) (lf 57731273269289) (lf 3473785))) (node (node (node (lf 1368199) (lf 16644104312) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 8855446076609906966672) (lf 1675407239156629556)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 68725987057693) (lf 3449251)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 15101206689) (lf 3547567)) (node (lf 125905692565667) (lf 56630687883331) (lf 132506789404841) (lf 1105925))) (node (node (node (lf 1286289) (lf 12886089792) (lf 1286289) (lf 1286289)) (lf 62126769446953) (lf 14765670596) (lf 8389369917)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 1116998273120665752) (lf 53332690034775) (lf 3293455)) (node (node (lf 8117414157133615939732) (lf 136354743648356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866543) (lf 128108474179749) (lf 3440987)) (node (lf 88858040197222780681601030) (lf 99135164195684672269221896) (lf 9150666052579047833768) (lf 13422362629))) (node (node (node (lf 1433745) (lf 16644186232) (lf 1433745) (lf 1433745)) (lf 11363464596172608667668) (lf 122060220711062) (lf 17114816735)) (node (node (lf 84122774184073) (lf 125356808634426) (lf 84122774184073) (lf 84122774184073)) (lf 35738222026805) (lf 140202833862871) (lf 3178789)) (node (lf 12819095703) (lf 11806208975238779568176) (lf 127008828350631) (lf 3539303)) (node (lf 89464347826477860678582308) (lf 761933) (lf 140203773452463) (lf 16912449541))))) (node (node (node (node (node (lf 286725) (lf 10200743943) (lf 286725) (lf 286725)) (lf 101716168335525) (lf 15906480325) (lf 1974385)) (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 1396149973103861782) (lf 66526426882121) (lf 17114833145)) (node (node (lf 101715631349897) (lf 139650460008506) (lf 101715631349897) (lf 101715631349897)) (lf 68723570860061) (lf 140202699612367) (lf 3522857)) (node (lf 53328528793625) (lf 12953575613) (lf 1071984270166769830) (lf 3457393))) (node (node (node (lf 565253) (lf 14630469639) (lf 565253) (lf 565253)) (lf 401453) (lf 53331750412361) (lf 2056371)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 66524279136309) (lf 1126021967399051474) (lf 1144052859925168320)) (node (node (lf 102815008792731) (lf 131954818023496) (lf 102815008792731) (lf 102815008792731)) (lf 1135012671898730652) (lf 53332287299617) (lf 3391803)) (node (lf 15235063971) (lf 13490495683) (lf 66527500738601) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 10200743953) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 1728707) (lf 1693419987324829752)) (node (node (lf 47832447000599) (lf 13422362676) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719513) (lf 16980353243) (lf 3178761)) (node (node (lf 85837127663781805736280084) (lf 136354072559706) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216672799) (lf 15504007363) (lf 3490121)) (node (lf 1026915284316102788) (lf 127008023060679) (lf 132506789388489) (lf 10201636888))) (node (node (node (lf 1679493) (lf 14630469649) (lf 1679493) (lf 1679493)) (lf 132503030833321) (lf 1761367) (lf 16980484285)) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (lf 105016045559987) (lf 69825498701903) (lf 3375385)) (node (node (lf 2080595991) (lf 138553901154406) (lf 2080595991) (lf 2080595991)) (lf 9371810785588751548590) (lf 1062975421309026468) (lf 3440993)) (node (lf 127005338443943) (lf 128106595131529) (lf 139104396091597) (lf 14630821978)))) (node (node (node (node (lf 1597573) (lf 425991) (lf 1597573) (lf 1597573)) (lf 128105521160357) (lf 663631) (lf 1657386792259289136)) (node (node (lf 139273) (lf 105563317338136) (lf 139273) (lf 139273)) (lf 101717107859607) (lf 53332287234073) (lf 17114800369)) (node (node (lf 828746454143238280) (lf 123158187999296) (lf 828746454143238280) (lf 828746454143238280)) (lf 68723839311917) (lf 9371954918371161194702) (lf 3326251)) (node (lf 53330676293657) (lf 12953460897) (lf 66527500755045) (lf 3277173))) (node (node (node (lf 1613957) (lf 15301640199) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 62128917192777) (lf 137454121795762)) (node (node (lf 7748434236364146507923) (lf 117659019165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772715033) (lf 1126020867820241050) (lf 3187075)) (node (node (lf 102815008776339) (lf 119861129461846) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244527) (lf 12986944728738332016672) (lf 3350935)) (node (lf 1351717) (lf 15369609413) (lf 62129453998121) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 426001) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1071961176731410598) (lf 14430134419) (lf 16980599003)) (node (node (lf 84023517546408279781031942) (lf 15301640244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614297241) (lf 15101305037) (lf 3244301)) (node (node (lf 14832345243) (lf 126458870415456) (lf 14832345243) (lf 14832345243)) (lf 140200686117051) (lf 1603338648727093284) (lf 3211601)) (node (lf 56627600613411) (lf 127008023109831) (lf 128108474212521) (lf 1089588))) (node (node (node (lf 918828892453732484) (lf 15301640209) (lf 918828892453732484) (lf 918828892453732484)) (lf 12282388643) (lf 1540279456911376406) (lf 25636626526)) (node (node (lf 48929945346057) (lf 138550679928886) (lf 48929945346057) (lf 48929945346057)) (lf 855787295844221082) (lf 69825364451359) (lf 3490073)) (node (node (lf 10805829787) (lf 139654083887216) (lf 10805829787) (lf 10805829787)) (lf 9371806279240076607646) (lf 196819561537574) (lf 3539297)) (node (lf 127005875298467) (lf 1044949476249747592) (lf 1135039063399366828) (lf 15301910628)))) (node (node (node (node (lf 1335443) (lf 12482723847) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 14027448519) (lf 16175194349)) (node (node (lf 1187977) (lf 123155503644696) (lf 1187977) (lf 1187977)) (lf 855785096552530070) (lf 6376104027) (lf 16980582625)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 9371954918370892693662) (lf 3391797)) (node (lf 123705863938201) (lf 581699) (lf 62129454243881) (lf 3408249))) (node (node (node (lf 581639) (lf 16107044871) (lf 581639) (lf 581639)) (lf 1062952877965025444) (lf 132505178579145) (lf 1024101)) (node (node (lf 10537312403) (lf 126455112319016) (lf 10537312403) (lf 10537312403)) (lf 35737953542169) (lf 68725987057755) (lf 3252619)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 15101321377) (lf 3473729)) (node (lf 55528357437477) (lf 47834058006599) (lf 128108608659657) (lf 3506559))) (node (node (node (lf 237573) (lf 12482723857) (lf 237573) (lf 237573)) (lf 35737416605737) (lf 14832787605) (lf 16846119099)) (node (node (lf 118208171548823) (lf 16912449588) (lf 118208171548823) (lf 118208171548823)) (lf 864792845495894168) (lf 16980353181) (lf 3211535)) (node (node (lf 12684861589) (lf 139653010145376) (lf 12684861589) (lf 12684861589)) (lf 105015911309487) (lf 125909316706469) (lf 3490135)) (node (lf 56628003266595) (lf 8486466157489704943750) (lf 136904835670185) (lf 12483338298))) (node (node (node (lf 385055) (lf 16107044881) (lf 385055) (lf 385055)) (lf 837769598262853778) (lf 122060220809414) (lf 210015244501054)) (node (node (lf 84628054252200188107210760) (lf 117660227125306) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1126003273486450842) (lf 140202833862875) (lf 3391773)) (node (lf 10671579287) (lf 35738222010417) (lf 128108608643239) (lf 3424615)) (node (lf 1384489) (lf 745539) (lf 132507192058063) (lf 16107217008)))) (node (node (node (node (lf 1089541) (lf 13422362631) (lf 1089541) (lf 1089541)) (lf 483375) (lf 16040714439) (lf 16175145137)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 122610379350227) (lf 16980385985)) (node (node (lf 50031738707987) (lf 119860189937736) (lf 50031738707987) (lf 50031738707987)) (lf 139101174472877) (lf 53332690051105) (lf 3424567)) (node (lf 303139) (lf 15235342531) (lf 66528037642341) (lf 3506553))) (node (node (node (lf 1630343) (lf 16912449543) (lf 1630343) (lf 1630343)) (lf 385063) (lf 8855446076609906933904) (lf 2039929)) (node (node (lf 17044108140563) (lf 139649252048936) (lf 17044108140563) (lf 17044108140563)) (lf 66524279119897) (lf 12839492372788972978204) (lf 3482023)) (node (node (lf 2214830107) (lf 123159932829786) (lf 2214830107) (lf 2214830107)) (lf 69823216705591) (lf 1013431976714698912) (lf 3342661)) (node (lf 125905692598437) (lf 56630687948871) (lf 136904835915977) (lf 139269))) (node (node (node (lf 1417361) (lf 13422362641) (lf 1417361) (lf 1417361)) (lf 91880723694654925561987088) (lf 14765670548) (lf 208915598639164)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 69825498701915) (lf 3326223)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 130307497435301) (lf 3539291)) (node (lf 96218610196643) (lf 99135754527523827993837576) (lf 9150666052578913616040) (lf 13422862408))) (node (node (node (lf 1695889) (lf 16912449553) (lf 1695889) (lf 1695889)) (lf 1499191) (lf 999917328870719638) (lf 17114718431)) (node (node (lf 101715094462613) (lf 126456320278586) (lf 101715094462613) (lf 101715094462613)) (lf 35738222026797) (lf 123710025162911) (lf 3309863)) (node (lf 14966579351) (lf 11806208975238779568160) (lf 131407143297191) (lf 3285391)) (node (lf 89464347790445215167578120) (lf 14027432133) (lf 1144046262788341966) (lf 16912523388))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201653272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335497) (lf 15906611405) (lf 62129454063665)) (node (node (lf 1695903) (lf 10200973336) (lf 1695903) (lf 1695903)) (lf 1396146674501730326) (lf 48934106505241) (lf 17114833137)) (node (node (lf 6789122479188201341064) (lf 109964048269376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977645) (lf 140202699612319) (lf 3162411)) (node (lf 53330676293663) (lf 12953575585) (lf 1071983720075411622) (lf 3482023))) (node (node (node (lf 1122437) (lf 14630838362) (lf 1122437) (lf 1122437)) (lf 4094042157) (lf 62128917192783) (lf 1859795)) (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 35737953558569) (lf 999920078253867162) (lf 1144050660901912768)) (node (node (lf 102814874558611) (lf 136352864600136) (lf 102814874558611) (lf 102814874558611)) (lf 1135012671898615964) (lf 12986944728738600517712) (lf 3440955)) (node (lf 12013854883) (lf 15369543875) (lf 57731139051561) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 10201735192) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 1728659) (lf 16712016057)) (node (node (lf 47830836371475) (lf 14362001460) (lf 47830836371475) (lf 47830836371475)) (lf 136902151184567) (lf 14832853149) (lf 3227913)) (node (node (lf 10805813403) (lf 138553095848026) (lf 10805813403) (lf 10805813403)) (lf 106115691405495) (lf 15504007331) (lf 3539273)) (node (lf 1368103) (lf 118211393151171) (lf 132506789388457) (lf 11274616837))) (node (node (node (lf 1417373) (lf 14630920282) (lf 1417373) (lf 1417373)) (lf 8855301943827497320592) (lf 1540282755513507910) (lf 16980353213)) (node (node (lf 18143619768329) (lf 126456051843126) (lf 18143619768329) (lf 18143619768329)) (lf 105016045559963) (lf 69825364451415) (lf 3408153)) (node (node (lf 4228112411) (lf 139653412798566) (lf 4228112411) (lf 4228112411)) (lf 9371810785588751548574) (lf 1062977070777794724) (lf 3473761)) (node (lf 127005875314855) (lf 1044949476249747652) (lf 139104127590605) (lf 15033171973)))) (node (node (node (node (lf 1204359) (lf 1105972) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 647239) (lf 202317723467824)) (node (node (lf 270353) (lf 109961363914776) (lf 270353) (lf 270353)) (lf 105015642841239) (lf 66526963769369) (lf 17114800353)) (node (node (lf 828750302635278472) (lf 125357211287616) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723839311901) (lf 8265145767599913156766) (lf 3178801)) (node (lf 87045020344130017658339344) (lf 7121298999747529801888) (lf 57731273498665) (lf 3342709))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (lf 12684992677) (lf 101553310987325458780586000) (lf 1024121)) (node (node (lf 1220629) (lf 119858042454056) (lf 1220629) (lf 1220629)) (lf 66524279136297) (lf 1126021967331868826) (lf 3195139)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 35738356244511) (lf 12986944727638820388896) (lf 3375425)) (node (lf 29139809902627) (lf 8412634141899923931268) (lf 66527500509225) (lf 3408255))) (node (node (node (lf 237585) (lf 1187892) (lf 237585) (lf 237585)) (lf 1450033) (lf 14698569923) (lf 16980598971)) (node (node (lf 87421443301523) (lf 15435874356) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184553) (lf 16980386013) (lf 3260685)) (node (node (lf 10805813397) (lf 131956428636256) (lf 10805813397) (lf 10805813397)) (lf 106115691372719) (lf 128108474425541) (lf 3359063)) (node (lf 30239724216359) (lf 7896134315035445444742) (lf 136905372803273) (lf 12214255621))) (node (node (node (lf 253969) (lf 15302008932) (lf 253969) (lf 253969)) (lf 12282388627) (lf 12617996333166656798742) (lf 25636626494)) (node (node (lf 48932092846103) (lf 139650191573046) (lf 48932092846103) (lf 48932092846103)) (lf 1126004373065261234) (lf 69825364418639) (lf 3522841)) (node (node (lf 10805829783) (lf 138555109113976) (lf 10805829783) (lf 10805829783)) (lf 1581121) (lf 1612345848116068390) (lf 3424613)) (node (lf 127005875364007) (lf 1044949476249731208) (lf 1080994217999302828) (lf 15435874309)))) (node (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 14966989007) (lf 16175194345)) (node (node (lf 1319057) (lf 125354526933016) (lf 1319057) (lf 1319057)) (lf 828762948696850582) (lf 6241869851) (lf 16980582593)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472891) (lf 9371950412022486253726) (lf 3424565)) (node (lf 7084274890716363292816) (lf 13356277955) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 1122439) (lf 16107233392) (lf 1122439) (lf 1122439)) (lf 401455) (lf 8265082710607389065360) (lf 1024053)) (node (node (lf 10537345173) (lf 131952670539816) (lf 10537345173) (lf 10537345173)) (lf 66524816023605) (lf 53332555816989) (lf 3350935)) (node (node (lf 981886983952629915) (lf 136353804124246) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956087) (lf 15101305041) (lf 3506497)) (node (lf 88255274414894044026257412) (lf 56630151028807) (lf 128108608659625) (lf 3539327))) (node (node (node (lf 368645) (lf 12483436602) (lf 368645) (lf 368645)) (lf 62125695672361) (lf 14161584277) (lf 1144052860663316666)) (node (node (lf 118209782161559) (lf 17046683700) (lf 118209782161559) (lf 118209782161559)) (lf 1116998273120780456) (lf 9298167940976811278492) (lf 3244303)) (node (node (lf 14832345237) (lf 126459138850916) (lf 14832345237) (lf 14832345237)) (lf 105015911309471) (lf 130307766132933) (lf 3539287)) (node (lf 56628540137507) (lf 1646665) (lf 9150666052579048063176) (lf 12885426181))) (node (node (node (lf 9961593105864873607174) (lf 16107315312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094074917) (lf 122060220809366) (lf 210015244501054)) (node (node (lf 84628054252200188107194376) (lf 119859250413626) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1126004372998078618) (lf 123710025195679) (lf 3408159)) (node (lf 12819095707) (lf 35737953509409) (lf 131407277777095) (lf 3457383)) (node (lf 57727112241161) (lf 1486237360290627650) (lf 132507192058031) (lf 16643981317)))) (node (node (node (node (lf 73733) (lf 13422878792) (lf 73733) (lf 73733)) (lf 483363) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 1234000593027235859) (lf 138548666662936) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737953558581) (lf 138003676373211) (lf 16712081633)) (node (node (lf 10404224882845128286226) (lf 123158724870216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472861) (lf 53332555800657) (lf 3473719)) (node (lf 319523) (lf 1017928977795809475) (lf 62129454227529) (lf 3187075))) (node (node (node (lf 1122313) (lf 16912539772) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 8855446076609772716176) (lf 8121032793)) (node (node (lf 47830433718291) (lf 12214255668) (lf 47830433718291) (lf 47830433718291)) (lf 35737953443865) (lf 15101305051) (lf 3514795)) (node (node (lf 4093911069) (lf 125358956118106) (lf 4093911069) (lf 4093911069)) (lf 69823216705583) (lf 15504023779) (lf 3375433)) (node (lf 774711505958748292) (lf 118210990497987) (lf 136904835915945) (lf 1187845))) (node (node (node (lf 1679505) (lf 13422960712) (lf 1679505) (lf 1679505)) (lf 91882494582086001678942224) (lf 14094467220) (lf 16980599021)) (node (node (lf 6715326495144419672198) (lf 117659958689846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228358203) (lf 53332690034719) (lf 3424531)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (lf 140200551833775) (lf 1062977070778040516) (lf 3178845)) (node (lf 100616656707747) (lf 99135754527527676485877768) (lf 139104396091621) (lf 14362001413))) (node (node (node (lf 1302663) (lf 16912621692) (lf 1302663) (lf 1302663)) (lf 31339772698647) (lf 53332287348809) (lf 17114718399)) (node (node (lf 101715631349911) (lf 131953878499386) (lf 101715631349911) (lf 101715631349911)) (lf 35738222026781) (lf 122610245099727) (lf 3375401)) (node (lf 14966841503) (lf 11806208975238511067168) (lf 1071984270166999238) (lf 3375473)) (node (lf 89464347826474012186542088) (lf 14832771277) (lf 1144046262788341934) (lf 17046683653))))) (node (node (node (node (node (lf 1204357) (lf 11274616839) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 1062970472298815684) (lf 202317723664464)) (node (node (lf 1695919) (lf 100065759117336) (lf 1695919) (lf 1695919)) (lf 1396149973036613654) (lf 66526426882073) (lf 17114833121)) (node (node (lf 720660063086346376) (lf 117660629778496) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738221977629) (lf 140202699579599) (lf 3195179)) (node (lf 53328528777241) (lf 12953559225) (lf 1908841) (lf 3506545))) (node (node (node (lf 1220741) (lf 15033171975) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 62127843418185) (lf 1859763)) (node (node (lf 12013723795) (lf 105564391079976) (lf 12013723795) (lf 12013723795)) (lf 35737953558553) (lf 9224371956933029675162) (lf 1135043461647171776)) (node (node (lf 120407060603027) (lf 138551887888456) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 12986944728738600517664) (lf 3522875)) (node (lf 15235080355) (lf 13758963909) (lf 66528037642313) (lf 3441021))) (node (node (node (lf 6198790635083801870468) (lf 11274616849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 14698602707) (lf 16712007864)) (node (node (lf 47832446984211) (lf 14630469684) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 139103053766861) (lf 3178765)) (node (node (lf 10537361557) (lf 139652607492186) (lf 10537361557) (lf 10537361557)) (lf 106115691405487) (lf 1035953273856082082) (lf 3342667)) (node (lf 25841275035683) (lf 127007486173379) (lf 136904835899593) (lf 11275378728))) (node (node (node (lf 1679517) (lf 15033171985) (lf 1679517) (lf 1679517)) (lf 8855301943827497287824) (lf 12617996333166656798742) (lf 1139548160517701820)) (node (node (lf 31338296188951) (lf 131953610063926) (lf 31338296188951) (lf 31338296188951)) (lf 103916399648923) (lf 52232909938719) (lf 3424537)) (node (node (lf 4228112407) (lf 136355548954736) (lf 4228112407) (lf 4228112407)) (lf 9371810785588751483038) (lf 1892455) (lf 3490145)) (node (lf 100617059360931) (lf 936859236700815496) (lf 139104127590573) (lf 15033475168)))) (node (node (node (node (lf 1335431) (lf 12214255623) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 778319) (lf 1657386792259289136)) (node (node (lf 401425) (lf 117657945423896) (lf 401425) (lf 401425)) (lf 105015642742935) (lf 66526426767385) (lf 17114800321)) (node (node (lf 828750302635262088) (lf 126456722931776) (lf 828750302635262088) (lf 828750302635262088)) (lf 95507501207548606221221916) (lf 9371954918371161194654) (lf 3211569)) (node (lf 106113677910169) (lf 1597507) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 15906218149) (lf 101553901283135817486237712) (lf 991333)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 66524279136281) (lf 1810525) (lf 3219847)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956091) (lf 15101321437) (lf 3408193)) (node (lf 55528088969251) (lf 1630279) (lf 132506789404901) (lf 3441023))) (node (node (node (lf 368657) (lf 12214255633) (lf 368657) (lf 368657)) (lf 62125695688745) (lf 14698569875) (lf 17114816731)) (node (node (lf 100615582834835) (lf 16107044916) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184537) (lf 15101304989) (lf 3326221)) (node (node (lf 12684894365) (lf 136354475212896) (lf 12684894365) (lf 12684894365)) (lf 106115691372703) (lf 128108474425509) (lf 3424599)) (node (lf 56628003282983) (lf 8486430125394151096454) (lf 136905372803241) (lf 12214902838))) (node (node (node (lf 385041) (lf 15435874321) (lf 385041) (lf 385041)) (lf 12550824099) (lf 1540282755446259734) (lf 210015244501054)) (node (node (lf 84628054252200188107210772) (lf 105565599039546) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9224227824150620029082) (lf 123710025195735) (lf 3195163)) (node (node (lf 12819112095) (lf 139654620758136) (lf 12819112095) (lf 12819112095)) (lf 35738356260913) (lf 1612345848116068390) (lf 3359079)) (node (lf 6715398561535624495238) (lf 745549) (lf 1135039063399170220) (lf 15436128358)))) (node (node (node (node (lf 1597603) (lf 12885426183) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 16040730831) (lf 16175194289)) (node (node (lf 1450129) (lf 126454038577176) (lf 1450129) (lf 1450129)) (lf 855785096552431766) (lf 6376087579) (lf 16980517089)) (node (node (lf 50031738724379) (lf 139650862661696) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 1843297) (lf 3359031)) (node (lf 8265006124671624773776) (lf 15235326147) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 1237127) (lf 16643981319) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 8855378520966094717072) (lf 827445)) (node (node (lf 702645114753925252) (lf 136350717116456) (lf 702645114753925252) (lf 702645114753925252)) (lf 31339638497305) (lf 68725987057741) (lf 3416479)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956079) (lf 15101304993) (lf 3522881)) (node (lf 125905424130211) (lf 56630687899719) (lf 136905372803303) (lf 57349))) (node (node (node (lf 9887797121271134814212) (lf 12885426193) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446957) (lf 14832672917) (lf 2072701)) (node (node (lf 118208171532435) (lf 102266795671606) (lf 118208171532435) (lf 118208171532435)) (lf 1116998273120780440) (lf 1826911) (lf 3260687)) (node (node (lf 14832607389) (lf 131956697071716) (lf 14832607389) (lf 14832607389)) (lf 140200551866551) (lf 130307766132901) (lf 3391835)) (node (lf 56628540203047) (lf 99135754527527676485877828) (lf 9150634525732254580904) (lf 12885991488))) (node (node (node (lf 1302673) (lf 16643981329) (lf 1302673) (lf 1302673)) (lf 3557072917) (lf 118211594469526) (lf 17114816751)) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (lf 1548349) (lf 123710025162959) (lf 3277089)) (node (lf 14966579355) (lf 96716463925156082222497824) (lf 131407277777063) (lf 3506535)) (node (lf 89462576903014139050622984) (lf 663629) (lf 140203773452495) (lf 16644087928)))) (node (node (node (node (lf 172037) (lf 14362001415) (lf 172037) (lf 172037)) (lf 1342104577880981538) (lf 1071978771065200838) (lf 2056419)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (lf 31339772813353) (lf 122610379350171) (lf 16712081601)) (node (node (lf 10404368998033204142098) (lf 125357748158536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864795044787617948) (lf 53332555800609) (lf 3506487)) (node (lf 11208532131) (lf 1613893) (lf 62129454227497) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 17046683655) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 1761491) (lf 8121032761)) (node (node (lf 30238650343447) (lf 12482723892) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023593) (lf 139103322218715) (lf 3547567)) (node (node (lf 6241394717) (lf 126458467762266) (lf 6241394717) (lf 6241394717)) (lf 69823216705567) (lf 15369789635) (lf 3424585)) (node (lf 1026913085091496068) (lf 118211393167559) (lf 128108608430249) (lf 1187973))) (node (node (node (lf 1286277) (lf 14362001425) (lf 1286277) (lf 1286277)) (lf 106114751783081) (lf 120960373522580) (lf 16980599005)) (node (node (lf 7895918115861830975622) (lf 119858981978166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638710399003) (lf 69825498701911) (lf 3211543)) (node (node (lf 2214846487) (lf 131956831289446) (lf 2214846487) (lf 2214846487)) (lf 140200551833759) (lf 1062977070778040484) (lf 3318163)) (node (lf 127004935774371) (lf 99135754527527676485861384) (lf 132507057823949) (lf 14362386518))) (node (node (node (lf 1433735) (lf 17046683665) (lf 1433735) (lf 1433735)) (lf 34638307581975) (lf 66526963769431) (lf 17114587327)) (node (node (lf 101715094462601) (lf 136351925076026) (lf 101715094462601) (lf 101715094462601)) (lf 68723839311931) (lf 140202699612375) (lf 3424553)) (node (lf 1318945) (lf 11806208974138999439392) (lf 1071984270166999206) (lf 3408241)) (node (lf 89464347826477860678582280) (lf 15906513101) (lf 1080995317645164718) (lf 17046741118))))))
set_option maxRecDepth 524288 in
private def p1543300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4e68002823b0f0c2be4053947e1f72001c05302c600043db800304f6032c36f86af0dde047c08e89f10fea08d416f87c904fa1b4c15987d50d421a5434787e50ff21ff426d84b30a4e27b633586e593c61d82369c021003e007407a82790da61b9213ec00100a6058c3db800304f6032c36f86af0dde08d405c87f50f92047c24887dd04fa1f5450d83778ffa287c4f642358fea014c0b180010f6e000c13d80cb0dbe1abc377811f023a27c411a837693b7091404449d38d721d8a1bbc377138e1a8434a868f0fca1fe43fe84db0966149c5158760938f1f54389c2b30f910dde00f801d01ea2854372434182fa26ea11ac7f500a6058c00087b7000609ec06586df0d5e1bbc08f8491023a1b8435986d50fba27c405c80ed046a09f616286a10d1e1bc43ec89c1077a26ec20c89db0a220d3c14942358fea1eec3db87d50f92274c17c87130d6e1cbc1bb8235138d000e3ee89f102c61f3400187d5068209f2501c021003a161c2e98a2686830d0450046d38f4a1c4a1a0c11100a61eec00087b70d421a54347869f0fca1fe43fe87f106820cec3e8811d0dde1abc369807509c6109433587a90d821d8429484af09661f8421f89f98ca612aa384c4ef08e909f64f880b9003e0074501827d0e1203d437186c10f5219b451647098de21f6438489bf93820f0c3f681d10f8a26fc4fc4a0393e2280c5044a2d8ffa1a2434787f90c5a1fd2375c7690dd5282650482a10f91282600f801d01ea28243714a03817203b451987fd0d1e280c3fa47098fea12343f2869b14591bc6245848f0fca1a843fa40038f9a1f744f881630172014c3dd80010f6e1c2400186f114360cc419487fd023a1bbc35786d300ea280c3fa8a1f0d161a343fc87f10fca122c21287d9138226ec1d783c309ae13fc3f687e1096614a42b889bd0ec1290e4ee866c8de31f3437887dc94830ea42b049c589162712378c2a714821fe451886f09483287c3fe8a339376135c33789dd8f5e1ae438d82808de30a041bd827f8e2e1eac39640038fba1c243e689f102c602e413f86f1000526fe0e283bb137d264e35c87948de31f744ee87fd0de21f7408889930ff21f341538a3293bb19fc4dd49938f9a0a9c1b687b90036287c3fe89dd0fea1a4c3f2848b0fb227044dd83bd09ae05f433783650f5219344c986c105e61cb417b837a93bb123424787e50fb210fc4ee49bf8fda174c0e887c480070a9c08889bf0ffa28fc3fa8a410ff2000c378c72d0d821ea4378866e80070dec1be82ff046e000a520c9bf0ffa0a9c3dc801b0d261f9424587d9138226ec1de84d70cde1ea4360872d0f920dec17c82f70fa219344c982ee947f123424787e50fb210fc51689dd899a11641d489dc937f0a9c010801f143e1fe4518837b137e1cba501c48d14061f9250fc6870d061f9424687f48e131f3415389f1003e007407a86e30d821ea450f87f90dca1adc3898021003e28c43844a3d8ca20bba51dc3350501287e50f87fd14730cd43364a378c4211d251ac6e70d721cc4519c37b14630c243e44a1f8d0628024f8c9f10faa273450f87f4945f14fc22183a5073928b631687f894571b043d4866e945309a41494a2783fa1f124f8c18b0fca27344f887f4944b0eac0354a238c9a0bba380c6bb0e0128863ea8a1f8f9227ee31a89fa943b179c0354a1b82c6014c00087b7065e0cd408e80cb0dde1e7c36f4a198c9e12b23d1c7a50f45285e29e85b10af928563e486b70e26274a509c9e30e21284631a86930ff127262e489c8935b26b43d44a0f8b62191a506c4db0cdd282e3b7856a94131b0438b8280940f27143f64a0589ae11d2501c4f9137527fe22089fe940327343fa49ff897a129a4fec3c308ed0c6e18d806a93f71a543fc49f9859a191a4fbc9e30e7927d60c589f38fca27c634989ef8f9227b631a87f893d71b043d4866c93d30e9422c49e78752133422c49e58f22278e3d587a893131b044c449e18f2a1e5c3c049df876a15a24eec62f0fd1276e3dc801b13b309b4135801893ab09a44ea829893af1ef43dc82c5052e0d3c1a6808893ab1ef43dc835506a602224e9c021003e09e431a82f90ff21a543ea49d187520fb23a1c6bd0e85273e3a787970f5d273631887c8939711941d785810a7a272631b87e8938f0fc403a49c58fb2270e1e189c1887e11da4dfc6b70e261c2613c87c88de3135c4dd43bb878616ec2c0862508ed01561dd85688007015402980030002047410f86f10ef61c224dec7ab0edd26ee21f8474937315842af84030bc201aa4d9c41b136526de2fc841b011126d60ef85bd0b0126ce1248088936307e44d7c76f135b1eac37e49ab8c520b9c25349a98a8218aa4d3c0c9018e267a4d2c56b13471c744d0c7850ee9267e0ea81d71307260c002499d8356158a4cdc12f094d26660618282932f074414049958ac615742e481bc898f131c035499384de09c400c49918da6263e02b86c98d5e1b22354c6a90009263600280570d521e74363498b8f561c5a4c4c76f0ad1261e19d866c930b0f0c239498380ea1ab43cf86d293031b4c03a497f81aa11da4bec1e50b0125ee466858f119d25e615a88d892ef25dc4968489123125de23f8483123925d64b988d9056a22f24b9c2a3055223022c5c58b12b225842c489668b17162c4aa858f12ad162e2c5859b12bd) (q (ReplayFast.packedGroup 6 0x1eae3d5877c89f313e45278a5790fa295631a884c94a7191c16286a294a30354165810c949f01ec03b84c3099a1442526c42b0912149227cc05900ba13e427f84d51497291c34188788d7b1af43b34a0b84b21b060e88a0b0d821df43044a4990f2291e318884c948b03544e04a3f93e221b251ec1d10ad528d6215852494670cd44ee86ee94631ebc38dc7970e35274e3d787738f2e1dca35eca030d7a1e1a38fc7530ed21c7a3cac9d30f2928b612c81fe9453030c2344a2784b21822511c2c90fc9288626184a2943f187c0f58584943707ac2c04a1583160dda42ac64d0c9621544328a0d865e28322a3c5470c551cde3da837b0d7f1afc39b4a078856181a501c42b0c21280626b84a293f7030c4fac329050527ce257839f08bd1c5e38b87ab0dc527c631b884c93df192c25146ad8f3e1ab24c8c99100e9275e2b589d580060f5a4e5c42b1313181c4c4877c93930614199837c8d8f0be41bd46bb8eea030c35d871d05091aae36380568d531aac35449c58432087424c811702360fcc1f7898c86470cbc33843218646019419049bf8882129a4d7c0a701b91f960f2821486370c7418d47e187fe0fec2ae47c58bea07a42bf471187961c423dcc7b90f8a22a42cf891e8f8b16ac2ce88b08f731ee44ab47bd8a7a15823ddc2b7007e03d23dcc9230b4a22d23dbc6490c9625bc26d8942898f1324263474d8c4a11723a0c1dd05291c4e3c287408e2317cc2be470983d60a52381c5330219148e1d48460800300043fa81f70f9218dc31a87e90ff2172434a87c505621f520fbc29b0c8d006e360876f0ad900063fa87c900021f0431b86350fd21fe434886830d261a543f887fd0fca1f5400d87dd09be07dc29186468d73157433084588a47171c2e485b10fb21f143f6847d076e1ad423286b70df907de26f8021003a0b2c16886450f9a1f1437f833504b21ea43d786c10d721bf4396877d0e9e1ad40fb837d0fda07144e585230c19006e3ea80010f8202e43de87b9003626ec38186470b8e1724025810d021605340b881968e0702e44dd84d700021f04010801d05960b443e687c50dde09643d486c10dfa080435a85ab140d1bfe26f86ef866a19ba370c4df046a1b6e4e784648dab1e5c3a746d38ada26bc0fe46b78f561d3235ac021003a164c359c259040113a60bf810c823f047c37143d98b1e2822000c0011401007e03a86b50db5000600f800086ef10ac295401f8f920acc37740038ede1eac39e4001800600044f9801f0316288200fc01d003e03d437186c10f520f643ea868f06ed0f6600e801f01ea1b8c36087a90f921b4c18487f90d060dde3fe836f89be19aa073c12f0959008e223870880031f7400180b90002039c38987d50d421a7c3f287f10536008c00e843f137611dc26b8647075e161c1b787d908560f6c29589d30e7d0dbe2e987c5056e1f2216fc395079d032e0e88a4280031f7400180b900021f5434f87f10d1e1ff435087e50046007421f89bb08ee135c1d780cb0fb210ac1ec873d023f1b041bb40cb937610fc23b8419075e135c1e186b70fd900063ee80030172007c00e80010ffa1a3434187e50ff2062c07a86e70d721d8c4dd84d709fe149c25987e08003047c0b383270fba02e43dd80010f6e0cbc19a83370fa21f34065826905261b8414c87c905921acc0e287c50daa0dbc16f807486ef1ea4335411f8fba000c05c811f0faa1a84347869f0fca1ff43f883770fb210ac011801d087e26ec23b84d7075e0f64515873c86ef26ec4e084d7083219bc3d487af0d821ae437e871b09d20ddc3e6411f8006007c00e811f0ffa1a3434187e50ff2062c51a80f4823f1f7400180b9003e00744dd84d7023e27d407a411f94561b8a001c11f00051bc609782f480a7177c03540038006014c3fa40ed8d7e1c0a001c7dd01da02e400187d50d421a3c34f86f10fca1ff43f887d9138a27041df89bb0fda0ebc26b86b78cd61ea43d786c10d721bf43b984e90f9a26fc2b78a030b26191c16687c489d30b144eb8647038a280a1bbc9bf050103a63cb86fe800727ec3e687dd01da03a400180b900021edc35b816701961f2437086b30daa0ddc19387c90f761edc19b832f00ea1f44204826913aa0a4c0e282c90f8a0dbc16fc6c10f5219ac26b84e905be11d21b7c021003e007437e871103ee0dbc13c46b793de1f244e487c50f9227c435b87e493930b244e4864693f71f7400180b913f60cd44f74a11935e15b24fdc9fb13df1ff450f89ee93f71f2435b8a110fc91ade24587d9087e26ec26b866f0f5a1adc3ab86350c6e1fe43f483a908b212bc26184990fc127c6336869d0f521fc436082590e5a0df24e3c4e30ce50b7e22387e08007000c500416387521572001c9f10006047c06187cd02c61f2416f86ef93f61f5216fc32702220acc36982f705be0c243e887f904d2288a0b1c00313e2047c37787fd02c61a3c4e346ef93e2000c08f86ee94130edc2b446ef82c60a6c50487d50d421a5434f87e50ff21fc426f866f0f521b043b0852b08561f6432385c70ddd28263898162939b0edc23246ef8c661fa20b1c01f003a03d437186e70d821ae43d4873102c51b7e1a28a288d5f07942bf427d84d20d5c51e416382c61f54350868f0fca1ff411ac4df0cdd058e1bd866d0ffa1a0c51887f8823f121c24089f30fe9) (ReplayFast.packedGroup 6 0x4de05a845b02b2111409b481d9122030c46f4811902224b42438892903311740aa8458902b0364149481188fe1234447480d929e24d4240889a901309cc01b8039052d201644282cb1179200647182cb11291fee2dd86468fdf0ca415283788fc7236c135826d0ebd1f4e0c582bd06fd1f1e19482a503a20a043dfc27f06f11e963298ad08f3f16242b440198fe600623cec7df0f3d1e5e3eb879c8f1f1f3c3cb478d8ff61e3a3c5c7e70f191dee3fb878a8ed31ffc3bd475f8fb61da23abc7cb0ebd1d4e3e187568e731fbc3a9472b8fd61ce2393c7c70e551c8e3e987268e171f8c39140898f7e1c2a01ac0250069012e012804a808f00940234049804a012200ec08b0039010e0458042803b00b400e4043805a010a008c0110111003e0078088801b00340444019906a00623cfc82100311e7640c80188f2f204400c478f907a00623c6c82900311e2e41c80188ef7210400c4769903a00623afc80d00311d5e40280188ea720c400c4739905a0062395c80900311c9e40a80188e47209400c470b9002006203fc07f003101f603e8018807700ec00c40398072006201ac035003102060408018806f00dc00c40578e56015a383c72b0e1501d63af80748d9b1dec36646b18ef61ac2002c78f00091b163c786c48e0b1e7c38346f58f3a1c1204ec7970139050e3d281428de71e943ab46ed8f4a1c8a36ec7390e4d1b6639c86ec8daf1da43a946398f1618e2367c78d0c7105a637a816882871bcc0a1409d8dba027203ac6d900e91b3636b807480af1b3c02b46cb8d96015a358c6cd00ad001635880048aeb150c2ba49a7805e269a4cfc031133d2b2601d8ac895a3113c07349b784d62b424dac2d115c51f162a287c484bb00ec4db41b5811e09720c6c08d0319008601081b483b300c40ec442d812210b2020c5451369007600e8040885f02442174043803a010a4d5c62313552bde2e3864685bf00ec16f49af806e26ba21dc09908750f4e01d83d2879b00ec1e643d180760f421e7c03b079d012e01a804a887b026421e4435813210d221cc099087110de04c8436816f009c05b4267812e099a0cac0950329011e01a8046809300d402449b3807626ca06ec03701b9037e01b80de83df00e40f740e1806e0382132c09704c9070e01481c2832f02540cb41f1807207c21d6c02b0759070601481c0837f00a40df41bd805206f257ac5c90c8d2bce0c582b306f527ae4f5877c95e30a844cc4aef872a1602576c1c5075e160238ac7970e291e160bb82ee8da31b4403a43a1884214aa1c8c3dd07be0e441d047838f061e143b24aeb949e0dba387c7850f06181a364c0c305420a1438f846c8d5b1ab4002425b84b6015c364870e847308e411b828095d30ebc1f54ae786de2b963d4860895c701140864ae1939e28a2551c27115452b7e27f86808e9f1e5c3a784688f57181c3b7c7ab0edd2a6654c856a8bd71e8c3bf40538bc2014a2f4c5e900d217aa56ec0750da21c3256dc1e505212b662cf8a2695af0cec1704ad5930e19b4569c32f11b12b460f582988bdb019c03285ec94f311045104365818629e4566434182f20d021b1c36501060d8a567ca4f130d286e2a28a1a959b030c242846a8eeb1dd43364acb8f5e19b2564c3cd0826106c30e420b89a613440354209841608241f64ac7870e0e0c1484ac580ce01a418f4ac3885616443034ac1854a2afe194828093b700e44ed4abd804e00ac22e4abb82ea12b255cc5c10ac92ade21f845a956b20e40444ab382f211ea368c79d0da12ac6340834b0d4d2abe1ab8298953f21c42c38591153e2172556c2690c551db63cb876c89f313e42618a568dcf1e5c37347758eea1ec2555c283134615a2554c5c10c8d1cfe3cb873e8e431ce43904aa7815204c24ecc7bf10022762552c4c309f12a8e05282ee954326843a84a9f8132024c400807b07d60fb41d183d293cb27943354a3f94ea1cca27cc4f9147d2a762c4856913a619ba51ac47d14692a6e2b48a9993a619aa54bc9930c852a5614187210e721ed43364a93864e0a42548c5b10afd2a36247864289f313e452b49d18b8e2742545c541135206842b144f989f229224e8c0990126274227cc8650d2221d427c85870b8e172442e88490d2621a421586830d2a220442c84db0cd609643d8860f14eb1e143c144f995161a4443a886509f2016c3df84af0c8e1a0c32f86610d26220443484db14ea1144546853d0afe157c3158203034a06f2546c3a9100201ec43882df08e619ac546886094eb1a4c43486830d220264049880100f615741f686250a7a14fc42e83cf08e6218423e8a74951f16445044a8d8f5e0e7c1d4879710ba1cfc2c8847d076e10ac1eb4a8b950e291c43c807900f61a0c3004a8994ba1192543c69114912a161d78a83887e11ca540c32f0cd929fe1db8a7d8db619aa53dc0c3054e28a419a8a798e3e0a0a53bc5af0ab929d644084d910ea10ac4f6852494e70edc538c4650ea21dd63c287750ad129be2d6864294db136c3354a6b8ea61da43d9866a94d31b942934a678316149c3cac7950c851d9e3b4876694cb10fc4c24a638c560ba42564575874a15742ba839c94c309a41ab865105d9297e0c58a290a4e297635b876089f3295c27c807b00ee130c266850c94b701dc40080fb013e037252cc42b0cd6293e30387a98f52))) (q (q (ReplayFast.packedGroup 6 0x1c004873917d22fac3fb802517a2161c2e485c70e4e1f6c02f81f105220a641658753007e018c06d86930fbe1f9c24083b70856000c2b44063800e018a02fc7d7000e1f6c2c3802517a2020c02f829105320b2c031cabd01bd017e12c81c50d261f9c215856b004f1dbc30740258f962fa43eb87cf004e00940058009000e0a7453d87c300c61ffc19a8bff050602e4083817f06861ed435f805f0d8e2f9c39143438f9e2af43ef8be90fae018c3ff83430dfe1f9a5ffcabd0fbe0d0c3f380630ffe2fa43eb87cf17f31c6c3d786fe97cf002c00480070c9a2f620b7c2591405017e3e7834314f61f0c5f487d7053a017c0138025050602e40b7810689db0d64176416f82fe065c0b7816b09d9018e003800b00122f9c1a1868300c513b65f487d70f9e0a745e8800b0012001c1bd86c705ee13b25d7c5b90afd13b6177872286670a7419980c905050ece27683b308c91b1e14e83290d8d2e662de864694f7002c004800717ce001c004800b17b2002c004800717f22fa43eb83430fce1f3c0058009000e12045ff870b09b229ec34187fe8687001c004800b17322f62031c05f0056009c031845d175e110426a40bf868602fc1414bff8056009c5fec4c317e7110422f4be9801600240038be917e52fee5f1877a97f31e7455ec43f15792fa6003800900162fa434a878c97ef001c005800917eb2f643ab4bf397d61dea5f8c6350ead2fbe06484688e53262c142430f8d621ca41874bed8c4a2af25f5c00b0012001c5f14be98c6a1f2a3f5c7eb0c6e1f2a5a2c32d168904f61be813d06f12f9e318877a97c32f843bd4a7d89da29f25f2c4d914692f8e318875697c318b43c64bdf8f1e0cbc134872297bb05f40bb82f0842f1d0c39a406180c200940148213042e08fc1324bdb84b21fba5ecc6350f192f5e087810b02da065a5eac6370ead2f4e292870f0ec92f463148abc979f2e1c1bd4bcd82e2065a5e5c46b17932a842b6400380060f725e3c39908260f4a5e2c637075225725e1c39507a52f0631a8970977f0bfc3e3423b8476067410f4bbd84b216a43074bbb850608f419986d0977321a4007800d0f152a4e33681c515252ede3b78608976b05cc06e423d850608f41424bb383ca0b241094a2588b611740ab8a24808b01141f445578aae15642034bb1801e004401b4baf804e00ac2304bad88ee106416f4bab891e121449a4a77875629da5d4c09101160f7c42d4ba7813e02da5d2c4cd097a251253ec3b314f92e8e1f0839507592e8622084bd08b52cde59b8b40973f1dcc5044b9d89f613dc5a14b9b8122023c3074a1d8bca28725ccc027005613342304b97899a2ada5cac2b90562244a5c9c2f916412e4625e8b8f88822d325c6c5b70c8d2d7615e8b5c96cb09ac5b24b8b857a062c1be4b89839615aa5acc5b316b11d362e383a90e9a15825c3c6bf0ed50ec61d88464970b0ea45c1c43f08b12e0622084c308b52dfe22084c316992a6e21f844116010ed61da8a9a84ab09543044429812210a25bec46d0d6e1cf2274c0b909d12dee1978b1385f22c4a5bcc441156e2d8c25246cd8d9a128a5bbc44f16eb09b43154b738b5e14f42ee855e96d712d45b54b71865e2dbe17c8af296db11f42158a35027e14aa213c4270c0d2dae08b849896d300fc1ed46f796c612aa366c177095506360c686cd0ded2d9e0f6858496cb079c1484b63828e028405b4b6185c21bb43974b0b806600b4585881a96bf1b9c3b14b5d865e2d6a2d1c5870b46165c2d688cb119a2d644614b5b85fe062c1bd484d909a0034008800f0ead2d6629e816296af10fc22e4b55801e1dea5a9c6ed05c1108e211852a96a3035414989c1052e09ac1368459072a00e25a7c3a90ac92d361d484589697111c5934a058b3215ba1ebc3af07ad1c6638c87ad050619bc05c8a049693245c19488ec968f07ac1e58b428403022c0478200968b0be40c2837a968700440068038968300fc1ef4b3f8a7a16bc2af4b3d96720b8259dc22d03792ce636e87b4966f1c4c3744b358b621ef2599c90d0b62243a598c42b09161492597c4d7017226ea596c86f105e2642595c18b01e52ca621f8b2781aa11d2592c1cf0396260a591c5610aba08bc0de4b2184b20de258fc0d505252c7612c87d296371d644e24b19873e06ac3de4b1788ca297451a4b158d7e1ed2589c25905620de2588c33b05052c3e20d83cc961b104c21a433f849e183a19ec33f067a26424c6c11b13192c2e21583dc9613252449784d9127921964328011001a003c38547c784b21f1a583c18d0d621bda582c8c709b2231215acb05057e0ad44504b05914e0ae44604b0396060ab415c88bc9607228415188a296032c04581893b09ca24b2581c4db09be24aa580c953127213644a347b78f6e253a57fc5070a12004257ec41508320faa57dc8a70b3e2442214c429084a264257cc05300d60eac2b14ae3848e06a2569c1e90b092b4603e80810a19210601d803708ed10ee20a843a9073062c2944835907220d241ec32f0676236241cc66f105a2b4a41ac8ef0dde235a418c0830a2120b619d866e8a1f10ac01f83dc8a17143c042850a9053020403e8512902320444148489091e224a414c91d091a2232408c94f1136122c492480d90222032412c5430af9012e049804a9043208445182a71105208615e82a5110d) (ReplayFast.packedGroup 6 0xf340cf8c03011101664f8886d17d60e9404b805d182e0f545e1809500b6016452b8aa50cce1a943ed85b10abe211431581a1063e09c40444845887e304a3edcbc310d221d42158beb073e21c42c88845087e218423e87da908b21d4438859100f60f545f582df1786305c4f8886d00ba295c5528667074a21a4215839f108a1f6c4308ab7012a016c02c84770c56027c5e3831e908b27c44368beb074a305c5e18869012a016c02c848b08b621140588089063e0f66137862a812f2954525887c8127169c049405d80ba2922049c3d9076e275202ec07900f6016c02e85ef0d0618045e1886910ea10ac5f583d513e221b41d28093087e21841e68aeb142e2a7a049c05b00ba17bc34188810cba21d44f8886d17d60e942aa855b178621a460b8859012a025c049807900ee01ec31589d9109a214452d829d0dde28cc3d881c514ea08446048848982f292452a869510f930564fb8b40981b10fc3154c0b89b612cc29249e193c2190a5f5cc0b09f22faa605cc0b07aa118c6068871012a27c443684f90ac2304c22c4aeb90ea2f0c4348aeb1101304e04a807b088a110c1e68089033e1602606cc0b13e221b45e18869012a157460688750f5710ac2c887ab1411302e5238879181621844f8886d0b6221c42c385c110ea0edc5e189cb10d1304613483570521303e00980b6981b27c443685dd14ad302e27c8b82981316ac5034c0785fe2f6a602c3a508bd300e55b809f13753006328862a94b713e45e1886909ae137c4308ab70c8e296c4dd4bff866a28725fbc1a503dd2b86570836e97db1b543d7836e97d72e0c43045a5802a02da271c5a50316096421586bd0a55108e271842297d31934556458d854a16345f3c1d10ad61de43908a3a8e9f1d3c3d749eb93d62b625efc4db0ddd2e7e5cf87ae97872f0c52b4bd38596191a420c25110812f461b482f48d6716ac01f82bd0d652f1e137808897871a4c5244bbd866a26624bec5b512f92ece22084a297630e6c1e743d387360f4a04ac095149114865de82590a420dfa5a1c12f05e51bee2418a7281330bdc13c409580f201dc03d8095168621b204acbb110ea189427c8459072e116c30f8099012a01e403b807b0a7a15045a68871079e022442e8591014202c404f84ab108a11dc432886115a2135c26c86fa97631a4452b4b9d825e12aa5c9c39707592d462c88ad0968f0e5c2534b438c6e213259ac6311099071e12781c703fd2be6087810d013e038237dc53b10d107661f58bc307d901d603a86fb03b1018e14a806305251e3e13782710f1d2b462428a7282af10140ab806a957f051409945b98b72078c2bf4abd90a2003c00680110f1d2ae653289c302f6037253dc91512022afc4754a25888212aa50ec29d050126e61f68bc707d126ae0a980b6932b228446688bd119e23043e388be9083095c4c8400380062e72414c003176120260018a1c8fff000c51247f780062d423f9c003168d1fae0018b428fbf000c57c407f800601fa3e5c003105101f6001807c806f000c01b40818006020201cc00300711d4e00188408077000c01d420b8006082a029c00300a50c6e001831a898f000c263470b800626e228ac003132901ae001806a894f100c1d643878fee000c3e583870c4618a431380390076020404485dd143a179400c84a7169a1e743af843708b6116428a80b5029a1554251853b0ea61604385878b09021ce426c859114e51f6e1db89d50ad114560018081070e022450e87cb0c4618a403e884108b6051c2558ad10d0e14523ebc55508b11f2e00183870112082c2f387f68f2f10ac5e9438797f6129c1c3879c894f000c3e5438780060e1c269807d099a134434a81970f2e1e2c04087db0872130c38584af003200dc01d803509b2129c3af87d707d6174c3938259020e1d4c0c584810a4e1dac35f8b8b0fbe1a0c3b444a780060e1c261870b099a1e2c26c84af0fb600643138039007611f42158a350ec61d9436a8a75139a1ce42c085870c0d0e1e00187db0032188c31480370076199c1c38797094e1c2c5fd86830d261da43f5878b0fbe11ec26d86710f3a1ebc3d986d50ece1ffc3af847d0fe611923ffc629169a1fde5ea872a8fe7000c3138039006e00ec01a83b708561ce4295858102fe062c322810d0ea5129e253869317f5129e001807d0c46199c25387eb0d062fea3f5c0030c5201f404088410a250e1e0018383070e0c5440444a78c4618a425389ab0fcf052409847df866a2f7a3edc69117f51f5e22b83e68f9f29d450147cb8c5221023e1c3390ce511ae26f8524882311ac20884688e47073c2b54435818603ba1a1c415086907c6272866a80c30304273846880bf036c14c402b89ca11a2014c4e50cdd009626c84688007000c3f5400b8b7a2eca004c24104c9001e30a8680800700ac0148beb0fee2fdc00187f30bba2ae2001c00b000e00245f587f700be1ce45fb860303e2009434a87d700c2000c39340258016001c0048beb0fee017c39c802505920b1439387d70007164c12c80030c1107c60048beb0fee17242e387db0016001c393858717ee1a4c3f3842b0d2a1f5c12c860f00070024003800b17d61fdc3ab82b100be000c19380250efa1e244f186bf17261c8c1ab866d0ffd018e12281f080bf00ac0148b34800700ac014800317da1582001cbf70016)) (q (ReplayFast.packedGroup 6 0x77427e84f1194a329e2e08ccc83bb0214043836b0a8232841b38ca7196e0774667c6a1199b325431a8ccb919a231446488d5119e230c5438cc2996f1704652cc7b194925de4bb8925126a11f44a74ca7810a021c1b58b2916f131ee31a8c7a994309ac65b4a1f810a32d40438cc906d60d9c220801700260c9c1d6806702622894252864b09ae13f42788a1f194e1a7c6504cab92e22a644b14ca78b0e329c3378cab0f5e1dcc3178cae9993110432785030945331e31b8956812710ac0494cc58ede2b0a661c8cd118a2a3c4614cc1834a18aa65fc94b11f6243c4668b6f112d32f622384729977192c18d866683bb09ac0ee81a899730f842394cb783d606a21c1c3830ccd32d6329826f088226a4659c653144a0b943338c9b82ae326a658c66f0f5e1dcc0ab8927126e28244b14caf925e2554504891e995b055c4b84cab92b218cc4b64ca9856a190a653c96f0c5a25c2652c96d0c62234a625cc4b12dd328e31888d49943055c64ac927192a25a264fc92f12aa2a3c48f4c9d8c66255a64dc95b0c6e234a64cc971126e137c4a84c7f98fe24ba64bc96b1266137c4a64c9592e224dc4a88963150e2a3a649c93312be29c4648c95f076e248a647c95d191b18dc46a4c8b8aee06a2644c93509be253a643c631119d32161308232990715143154c7582ae31d2640c667062a1a9263fc4df129131f62a283d898f718b44684c7598ea25b263ccaf1126931de3298bb298eb18bc4ad4c73933e0a02638c6330e5531be122836898db043c57a804a98d7170c0b14c6984e20bd24cdc44f13352ec6312853d08ee11d420c8bb0988f003c6234c4d8a7a077c6264c6788e611d41e580d3105127664ec837c93c312244f08a0298cb14f42da857e931b045c4c645bf878616fa631c0cf05b13186136826b070d317e29e85b3153d317631b872a98b700e414c4a8d84d601f22d6c5ad1519316606a82c3052d2bfe22e8819016d078657f81e1052d315e297845898ab19243154baf8be22eba629c3c900753146163804b020d313e16c829492fb14f44be4c4d8b6a1602625c62f12b931261a282ee988f00340088768988b0044006800f0f39310e17e842898831b0c0214adf8c9e2b7a61fc2150426089c1324c3d80d630ee1d584589873019c0a684370a7530de2a28543006d16fe2df8582986b27b42944c33834a06841084c31956e2e0c0a9840300d530be16582c9008d30b62e982c90c8d30ae326862a985306dc2b04c2784b22e2a587c57f161e1602612c635118907760f581dd0bb1308e21f863111890c4e189831100d5308631086250ac60eac2288c1f8cce307618c831700d5306e18c880898330fbc4c841578c6618d4465405980b2055a001c0590005202602c88088fff01643ff47f380b21fca3efc0590fbd003e02c800e801b0164006401180b2004257fc05915fd082e02c820a80a70164029431b80b20c6a263c059098d097602c825c8e170164385404780b2011a024c059009126ce02c89b280d701640354c1780b2025c0068011001e00ec2c14c1380b21314260806a97d713644e64bc78582121c3214bc38a7e15043bd4b5580b200445aa4a1f8832107450f4ab580b2140c2828ab4977b01645de85090a0e00325dec0590a12141c0078aff0ef52ed602c820b0bdd2d6e4b5833512212d1e19a8282965b16443ba487180b20a542c088710afd2c960a5887c95d7027c06e478582fa1e12574c6270b022094571c24703dd132e02c84cb099e01aa569c47d139919ce33989d30ad52a9626084aa9543095c3044a9f80b20ea45a6855d0ac22064202822f00d5292e1668af50d2a292a543c7770dae11f426f89cc940b07445024a77876e12145478aa108d9299e06c829894b706dc571475784e209bc3ab40df8106021c1e6801501bd295e2fc868090fb05cc43e4195829a065252ac5b30afd292e4658a498c66234a157c2af117908d63728234948f0d7c1ae884c93eb13dc27d884c93e3035c03e428786760a1a066c0cd00f9276e19788c093b3061421449d583da15fa4e8c29d13e9265631b88f89103230445f82ff132921f6052813090f3230445e8885117e0a9c1948b5a90530164006882890eb01640078011001a1e32438c179136521b6123809690d3036c23a409780b2025a430c2a7177921562468854902b09b440a45fd80b2051c03545fb8bf6021c2fe485d80622c92049c48301251bee2ca86fa831b02340c648598fda2cb242ac2c114cd177e2ef8a768fef10fc3fb4575888615d22dcc5f50b7121462a28ad2909315445a34845814a2ed23f5c3e908260fb23edc059001e0034008873889f322dc0f2896086eb01644ed4097801e1faa04acae908c901de1658af680b327c4436805910ba291c03b40898752117a03dc9e50c8501e619d828080ef274443c405d84b229d4304405980b2295a02dc33503a2287202cca87182e21645f583d5178621a403b807b10ea025c44080590c42017443c805b10e20b7c2c88a5510fa192c42a85110f5e1dcc504847310c1017602c809711022f0c43488750856305c42c84890b4e295c5e1886900f201dc03d864b10aa21943d787b10f66136c4c98a750ece190c30783750a55016e02c89f110da2fac1d2809700ba305c1ea8bc3012a01e403b807b09f216c42af86a30c9618042888a170afe) (ReplayFast.packedGroup 6 0x328c31888bf1182352e1978b3d15013186630862a9a1333d44e98d089a930a7c4684d47947a274c4c34d11852203ec14c4bab9a222eac24389189a8b10641e74d4389de334254bca970f5d350605280369a7f1d0c3c34b499692240a69ec8fb065e243a69cc17b1a7134ee19a88ee991332244b74d3982e6129269bc635130e22f269ac0b508b52fc6135826d17e134ce32784aa9a63252c504891c9967012416b820c9917248c44c88e719222b322ffcd17026232cc69885050106021432785590a9a128c314844f0d0201f464585fe9a6314143278131000d0c2618488ee996711043278cb29a5f18b443a4d2d93422812082c2d5020934ae488832911cd334e66988b08577027c01b42a385460aec4434d2983b606a2546c26d1519349e2fc81e30b09344e2518a251a26116a692c64f0946289422d8505143d348e4ac8d218c6e234268fc8ef066a235a68ec477013e1d4a631c2990522318c01b4d1b8946344c2554d178882345a68cc293052200dc0f388289a2f31d426189ef1a2b192c5128b811a2705dc50f4d11911e120c4464d0f83da0a62686c901067623aa684c901130e23aa683c4a50a7605ac6684bb791f20cbc4864a63875a100425145cd92020cbc48a434b86522432171c879119104c609883a5176d0a36278841e826304c42008d070b9a0a343298bb70a9a15642e48441182634241718a63088216c426184bd0b8e0d2c66684411506343423b4a6382622edc2208d0f18250d2e32983d1079e13f453142e386b20d2c13382e28b9b17042e683ac848309041194d0f8ab21534146865304820b8e171862a9a1b13f44144d0b8c5609c413787529a1305f455d4d01926e234c4758af1113933c627f8cbc99af25bc45b896119ae23a2171c2e3046532de46a88cf119a230c67888c491032204469428d976e0e9465b8131093a126c5db854d097a0ea422b84c31a02341c2d88ca702fa13f431583cf08ee0a344d78363059e0e146364d079a0604c2680c67f196f2edc09884bd0986340465b8d030b620ea42208327194e11cc1d78d05124e258c4b48b2d12e134165ba8635119e233459688c29a07130c6524cb78262130c65b8bb69a0304c42628bb7088215343278abb154e18aa67fc8f30186222267eccc3119d33ee493893712c62a3c4b44aa7954e12b267cc9a114790ba617c82e899c70c0417f88c099c3005400b8272976f04c45cec4c3193512a62618c74870709cc31542e9920223ac48a896312d21f1c45c42e58c6a233a098c2e50262194c2a68441144a0ba4315436b84b22eda1a8c6530945070e329844f173904c609881c30c960e0a0e1c13109520b940e18351074a11041d48ca50b6233841b5808700fe0f3c6688ce30d42144a671cab7013e11da670c5b108820d343508ca719c6338267ac8eb12c628f445c4cad92e22dd631a88d490fb18d443a436790fa12921a8c64f0882289409883510c9e0b942a681c30c5602a413941dd9296238451e88ae826312a4172854d038632b41b1836703ba33d43258667095605245ba813099ef0b8447f4cf5895232b41b381c303ba09041728559074a0eac03f845b01660c84679c23300d533c61db8b2c99df25bc492893512c22e7c3364cad888219fc32784a298e3241c482890f151e24423e5c2f905c10d86043836085cb070c22084a919de194c512812f05ca0ba433384a3195a0d1c1a58c7119e633d43e54c7189fa31c2656c44119de194c0e18a25025e128c172866705d212a46788cad06d201fc67ac3970c5532b63298359195a31c2678c65306a60d5c6788cf389e231c60088c7099e31104315839712f133be2548c9b0c96289450f8b8099db11046714cd188823342122c24512d933ae47588d3126e2274674caf119cb28c433a4ce389fa0044006875299c311d4541882901b20f1401d43e187c23322659ccb31449337e675832299a332cc2524cc9872a0f32638cc7110e932ce50f845a9963193c5d949798ea61f2a4b9c97311d20a74489497392e625e2656c503094611342278080943f028450f41dd889a113c03f41c383ba12a400781c3195a15042ac8cde995b32cc0e1c1dd0952003c1ba81c30ab2332253bc92712c624dc4b4889d11d619be0618a76848b18d446841c399c20914041844100260e7c2c38ce5038632c466481ab19a2174c2e6845b143e28943258cad09ae0c9c33787af0f621db453a854b12ae22c466c8609069a334e12c890c99a3020c009844119c6334a664c4410026334c65ac61f199132c62208cd10949070e67281dd19c2020c00b8013075a019c0348131144a129430f8cb519c6135c32583270b0e33a4658864b09de070c2e786a3149618dc31a895a99d72c545ae4ce98c9632b2673c62f0c62232a672c24919ca0f844284ce58a8a0774041801700260eb40338069196a04c45128ce30b7a070a671c64b18e9338632780830882004c6694cdf84de09140d44cdd86b20d6c0074cdb8ca6189433382e509553366458895511c6335e33689d31479335631a8880996b32d4254c17d02ea12962528621095132d61ba8cb51993188c0d44cb580260dd409884ab0c5206a20eeccb503ba0ea4042844100263324669ca2519a3287c22d4cc98c96326a650c64b1949287e0a3813083bb021465a808719920dac1b38a1f0a8215641d58cbb1942)))) (q (q (ReplayFast.packedGroup 6 0x12fe25f899b09ae13bc5cf44f1825e258427882f5107a1a92278c8d1116e12fc4cd869b09ae13c427a8913172a2a640068be7038a23a41a98c628de318646528b9d0a62329425f8cdb0c4e1bc42a0853f17c52e762618c808a631864652803d0ac62fec5ce81b70376131c6408667063201ac2988bf50ef5312e1aa8353001d2fee652803d0ac618645ce81b70376131c6408667063201ac2988be317eb113c2abcc57133514c622684a30a62155a5cecca5007a158c30c85d9173a06e42638b9119011866652803d0986199c30c8bd986320c5c5ec40e781ce02025cfc935173e19aa5ecc40700d52e762b181bd045a2d562618666968709c45a149d7889a128a41ec327068a335a3f3c00d16a91e3e134878e8e4f12f424dc44108b10e5e29f8541006d00f60038397007a16c45ce4479889a004409684ac826320f45a4410580960412087c8ab126228f446e4007807a2e7424d84790c9e04c41cb8007007a12f4220839f0b0e17242e383a51a9633c4087826f04d209c43c780190f3a1d7c39c878b0e4e11f421583b713ad11e601e8b9d072e00f425e87e70986110424d85c7074a043c32984ad025e333423c826f1a9511e601d803708f12a1e64e896894570b944b4475786260bc224dc03d0986126a24ec92f0c6e231224dcc9b007a04c424f849d0936352c1d2810f05ce09c45ec8756871b19141c647e7807a0e5c2e08b9c8c3723c4454892111b62b0448245d7862e0bc21cbcd0300790b9e13782f4807b00f400a844d072e175c325866709561b3431582e70fcd175e1d28c9a8ba3170464d434b869623e2126c8e9066a244a0edc8c900eb18dc4a4403d8882043c32984a303b60bdc03a8441021e194c098858709ae070c25586cd02520b9c2e886950d06191434886930c56352c5e689791906069c2fd8291007a13f4007824b049a175c64746158c6e25722ebc66b0f6a1afc69488cf11ce3424488829d06f100f618b806b0b0e0e7c5c083a71356332c57c803d0bae18dc497891f12ba32bc54389488baf257c4b2894b12622484682842b08fa28ac39e83de8bab2a1c50445d1821e076c329844109560b9c6a58c9a83b7043c32981310cce194c0ed840984de0bb20edc1c317e901d62ea8d5b1a662fec0cc8d5d0882043c32981310b0e31dc26b86cd1ac2175c0f985d10d32185430d81db001e102427e8c4b19ce20dc43b891312c233bc19b8339066a01d454c41db83b6092a2ebcd61021e194c22084ab0252356c6ae85d71abe199a6b0cd5d193517566ae810f0ca6326c333810f0ca611046ad8d5d095604a46b085d49a6734cc6ae8685193531de63b810e9a67043c2208d3302522fec1378d5d1ab6194c09885d505da358664d8d5f862e0e9c0354d5d821e194c220854d07b22fee08781c317f5356e220810f0ca6070c63e8bfa9a9b1a1463a4d2995ca19aa68cc26f0a8a06a40f4800e93af07444eb4d0996b6239a682c90f066a23923c6c6290c4a1e3266cc8e3121a0cd466c478d9a52003a235c12d05e9043e149810e8803331c467410f9936043c149c64b0882130c6894267907a2b543d787b50e361afc119828713a2099c59942338466239a133c1d113a2229a119c8a316262362087c46b0b8e172402585b10ab21534200839f04ce115c60982930f1a32b44ee8d05059e043c1c4838b0465277648089631172234c4758d0d03a2261c14f89dc9a0b353431a88cd1142221445e81d105560cec4ee89868f1b170425e84410b8e17242d885870f1a12746538b4b15060ebc440895112c6249c4b488b9113a15a4215848b0eee1d0c5a048818c6a230c46788cd13962322149c5c10b9216c4149836791020d9c5bac63512010d9e31a82e8852712f42e084410b8e16c43c6849d194e2a0c1d78cad0526258c49389690b9a2cb2149cd4d1a0a18d44ed4267888211ac2e385c90b621004098858704ce116c14682931a32356c05a836709ae32b45ba8d089ab72d8c6ad84a49a33171c2d886a1194d0a4e31185c70b621a841628ca70526205458f80db16c6129427e8d1896eb2dd433587af0ee618d44668d43914228f445e426788d617242d885c10802161c1338cd517e334244b8428d8882346a133c46b080215342e085c908821e34311855907560c84098845b04ce0a34351802301b6350a146c54d0b8216c4220878d0bf6171c65383d10519099e05a80b105963444035803916ca099a146c44108b6188c1d585c70b822d8c6ac84a5051a13d43228293013e34623c6c62b04d609b45f8878c9ab7140427e8aeb079e11da6acc437010a10546684d4b8a9a18aa1b3c36708e91006235864f1ab2352c2d885bb075a10046aa4d598d0611aa6abc995117d352e6a58c9a9aab11046894d4b88d61a3c6a5466f91e223ec33788fc9aa728f44544d25888234926a5c46b0c9e11042a6862b0b9217046a78d5311a6352c1744d5397e218d4440426784ce08ca337c8f3111219bc46b4d51921e0ca44724d4f9202353631a88be8bff18d446642e985d22452235cd030bfd08d64a78977126a08d42354d2d958234b438e4ac183a22b026a5c26b04da1e32678ccf115be106c1e7430999c60c2445f4d17962a2a022ffc5ff1a2e3294325866705ee353447f896f0756289418d81111a96244a6a6c5ff1a2e3294325866705ee0eac512831b0222) (q (ReplayFast.packedGroup 6 0x23c447e85ab1149214600b800f079a17e4428446b8a8a09bc0078cdd0bf211aa52bc35914ad37262fb83c70af9371e38d8d9898d331a403e47c58f8a003a6e2c915066a23aa6e1c8d317fe24526e0c419083a15f211fc243047e15fa6dfc92f11c62bc444a4b21922e2c8445d4dbd99f20dd44d9857e849309243004dbb807200ec2c04db992320dbc48e42478b0215f4123860088d7194c2bf81e908d6305a36dc4df0db61bfa67cc58110da15f2020c5bd079a010467c4c1b8afe106c2c044098812306c2ae4cf9879a00e42c0405b92c625c44b488eb00b622e438e859319f136de29f854101010c966c48324881310245914db5866a032a62dc01716450e5e1ec8269155a14fc1cb8c5a845f1584117855c9b670b4457a4db18fd220ac43589909b5f10142f74dad807600dc23d4d8d81aa0b2c6c68b1e9acb23dc6b2890a9b57173c2e843d98a820f6202dc96311a6245445c805b11d536a623a847301a20ef41cb83d90ea520a606d88289b4f254444e891511d6062c15383350e6d3696442863511390fee475863511790fae1f583e907f610e269dc283162234ea6d1c8f102de229204bc097187d359e6b3895f116616ac4904da1866a290a6cfcbe711d52fae54c890e89fb13f4280800f17d5367614e82a51141366e31b88bc97b32f643334d99853a0a0a6cbc1bb0ac936562c98be69b2706ec2af4d91888e11d442284ac9b1f090c10a432584620c923a0c0d50e8136361ba829495b324544758ad9117133664aa895712ba22c42c98cd89b13019c6c44d8b92d21eac4934d8980ca17ba6c3c7ab120936162b1803d0abd2af62c88a028f1f025c0088829157a1e3c5574b87970e14b26c1c63512d1360633589709af710ac6bd4d7f84d20a426bec8eb00ee249a6bdc8410c1d35e6494807711d90ee61dc85688a1f0edc2874c41988203ca6bbc593144d35d6159818b0a5618141bf837d060a0c1c5cec339173928fe3048a3f06fd35ce0c3852698e70cd414e8c72979700cc0178031179535c62e985d09ac7229c6b188d88e3f28a438f89fa93130edc4c44ad98b122b643b78a3c9ac31c7c57847c791b61f1c4544d15801a0044007875e931316244c4405d80ba1cca676c3ff087110a6214852a990316c464044e38916138a653c4c31a292fae2808cec93af194c4eb405980b22faa533c26d14cd31ce14180c9018e31ca640c5c7194d29e62b38a788f7f0a743df46e188fa1b82636c64d19012ac63288ab097cf0ac45f349e18b4e278261cc1551871314657b8c6c88f3194c23c428d88ae0a32618cc5102112ba600b8ae88baf19342eb4beb846230c252ac53d14a92ed62028bb494b7150452d4aa588fa2faa3f9c441154907b60f687f282630b6c0984bf586da35825d5c54117e92afe31d8baa8bbf14f42ef416b82d62afa02cc23100b135be4c786ab1302074c3544d6d811a023c1bf41d383a615aa6b5c91d120a230c5b8888c96730cbc5408b390f951da623a876908e535a65b7827f15e1359e6b385990b2222d26b3c9230b2622a26b2c8e1158222ba6b1c593147935866af82a711090d861b0868095772aec34049fb854e27ea6afc29d0542222a5dfcbbf12991746168864685270a4c2e84d5d8c6e24326adc8cb11422b644604d59889e12b2699cb1516e1341e12c8d288ba31744662c5ff12c52d2e6ac8d0694f3233c46488c3198a33f22e8ca791936001c39385d10b8e2d2c69985c90b0e1a3c6ad8969124e22e4013c951122a10ac12c802719f5356e53c8c9b000e1c9c2e88b4b0b8e34cc2c38635118623141db888097e30a7c15b88868f7f1efc50e4b4b94f2326c2e485c7000e17442c38d5b088e1c9c4dd8a8308ba0ebc04f8aff169622045f84d5b94f2326c2e380070e4e329a696c5e900790ba61748900993b1dcc64e810e992323f449988b5124632444738d2d12212efe45788e1177e242a699c64f18ed1cae006872a99b7067c01c46e1876e1b8266bc3b708fa29c22e8c5d114f132f64aa863312c512965b184a4993b1c6c3b98a090c3531de2238c4988ea2c962518b25095917ae17f8a270bd6196a5fdc7250f952fd62f381b90ac529e665284bf0c9e29e22f6c5ed0ccd0d86042836090df14fc2a080e6907b21bc41e885a8e57003c008872a97c7193c55d4bc381a200da5dccbb919ce25625dcc62f1a412e7e3d7871b10c11cde39b866c8aaf155c22d448d919212344424b9d866e10a25a1c26f03512b960088bb88e97130c3a549ef917e0c8c460483d8122022c42f83b707b912fe25f883d1a451d2e22089ee885f11042618458813319ac509809886931d2c2174347868e0d243f3442f930210bc0c28528952710cc203456d806600c42b6499b831214b241ec4bf19cd026632584c317e6199c05680988f43188c3d387a10ee6278c549856a8ed303641de803a8de32a0412c8ae48c3313bc65e44bf994212fa2abcb6314491326490895f140e252a25fc4bf0aae329225fcca5097e202426481291449155e0038441098614c2067c0cf006d14c668d845e800f15540034313862613c227ac77319f618d467e44f184d23122126c24d12dd131e49383b7126d12fe652803d0c3212fc29886250a7e15043b484c30aae320225fc619194a161c29886270a7e15043788961178613c42e58925097e320426383171685) (ReplayFast.packedGroup 6 0x238c1a58dbe838700e468140418072340c0208cb0814b15040dc855e812720240358667045a157a020c04100721a146524041807213fc27989770082135c04984af098602943168963126e249c1db81d88127193c2208d13070613cc27f80410072110432783d909360e7c1d281c300321e2c3ce877b0ebe024c39c43838072010427f84f319ce02964928935129e259c3d589608083010427f8441095214f405285f10b5e2b7c38887c71b790296254804109fe110432780a50bee17e4624864f0a7a110431584ff07b209c423c8dac814b193c254853d088218ac02084ff014a13042628382814b029427f80390882127c55840a589fe1104327802313fe1864052817307960f2412e803b164a337456f44a9807212a402084c18882193c27f84a2893f193c51043e18b4e247a1c3c59d12b10e0e32784410d022f8c553435b92d222e4513891484e7155401e40418072340c02041d992d2254449b892715122932020c0411a49039e68d8bfc8083010434280e70b5e09ca020c0390882193c0208a57070614f41ec862b04e232c426084c3097a2ac42fb8be10c9e00e4008835b025a07621c1c0390952193c0208bb286b309bc1c340418072110432785030a0a2144020853d0c5609c41ac8ab510de0e1c69743598c9e010429e84410c5609c401c84f30a0a140c428835900fe0e0c4f440418a06039c01c85db00820f8401e8821094e349c4374041807214142818041007213cc220864f06b211641c1c4c10986127c0ecc7570d4d039e220864f01ce11ac1c185030a0a07643e28cc90be233e460b8825172601fc09787f288d714f41d283d90cde18aa1c1c64f0b05076607385030a0a11ac6648cf90a8614f42f481c300fe19ec60b40e78072110432781d914ae0e0c2f886850d020d6c60b872b18ea0f64073472b8a8637221c1c1d90c9e0e0c220853d07b21574117862b176a275c337c2711b750e0e0ec874b04e5076601c85030a0a11ac1c18d4d03b10e0e28285030a7a08bc2b0878f19f206f4437825d0513078c63241d983b21a24139c03918e90766217803909e61a9a020cab50c5e1caa01cc03903b2110462f866e80731104327803909fe26ec59281d909fe2a0c1e484410c9e31f43d2875280730a240ec868f0882193c5df80390a7a16c4315838304e60e943c78361095a33246e780a90b02020c0208bf68f1f140c2828dce84e7110411785611826068422f80a304e50e0e327844103b214f431585b118fa1a0c1388dbb074a08bc2b0855d1646304c1018db308be2ebc6c480b680731a2c01c878f05120764220864f14f2298c00a80170a860e0a53cc78f0072076432785030a0a33242f48d5480731a2c3c78bbf03b2110432786450072160e52b8a630a86372423c4039977e1e3c322864f0882076463e85030a0a33242f481c319f219ec2a180390b0517a626084c3172617a401e8cf8943306241bd4531982614c23e3c64f15750d862fb83608f1f10bc64d42898c9e11040ec886d177e0b2c144853d0b622ddc3e38dba85132efc0ec84410c9e28643c782890a06332453c84c11aa929e61d68b9310de17e45b342898c9e29e453185430c560a2432285808f1f193c22081d910da09ec55685431726298c26085030a0a070c03f878e94330b2c22081d908ba2bfc5b1826d013e28642818505001a0d746874a19888228625dfc1d9141e19ba436c26b19051fae3048d5b0c6e334a1cdc1e5187d0766220864f0d0607643f584ff07361da44c48c9a87371fac27f8a8303b211043278c7706ae2ab41cd8cf08fd70764345868d10da19bc57b85c7075230bc3f58c9c90db1a0c346886d177d2b661588882931309ac4d4486f8a06141400841d98d161a0c346868f0882193c0ec898912a221bc27f8a83075e35646c88d711b522b626acc96912c6249c2c889ca90df1a0c0ec868b0d1a11043278d5910de326a6acc6830d1a26245dfc9510d16258c6c589369313076434184410c9e262427f8bbf1b2236a464d4bbf931213fc341868b15060ebc346864f1b22326c6d98d67110129e61ca8a6293130764345868d0882193c337886d10df171c54f8c9d0a0621ba0a6c197029a054422d41d98d161a0c34781d90526262432382d106cd26260ec864f18ee1a0c346868f1312240448a88eb06522efa4c4c86d0cde0764149868b0d1a110432783a9193a2a7c22e80851b6e287c6ac486d8d161a3453c4097812e21b46c741d98d161a0c346868f09fe140c0ec8d691311361e31a88c09313234c4b1896912a224dc1748db31ae2256c493842b131135a653c8c9b0b8e3272648c6351191076628184ff09ae1a2c341868d0d1e19bc0ec85c9193a324453b4c9d88822d341d48a9f09820f4c21c83e499231a3434584ff14f119be3418c9a83b3011c33784410b8e2d340ec84c108712b6656c8962977f240448a895111d622744698d69126d2b664b48ad912b51dbe3b7816e9093243c4458907120a229c35d88d89043212401e47c7874a2bfa337c66f14ee2efc64882ff10421f1a648c90f1216361c4834bbf9922257a3e3cd670f8e225c459894b121e09640c58a3e8f8f359c5df8c9d0f022b0c3e3890497ab2f543954a798bfe18d453c450f8902164c2874a05874a2c8a35dc3b7140a074415586ba9b9f0f3467c4dcd83ca0b244388ada9b97))) (q (q (ReplayFast.packedGroup 6 0x9921acc20b0cc2364a13fc2bb15d60f840ef80830c0231920b0c0ef0c8e0b2414d85d10d261a543418161040e0ea43b7827f156e1d5c575427f908a02e410586650cbe19840dd855f0c4e0bcc201891712a6227c46a88ed1206062c363827f13a1081e0778b83041619846cb416181de174421f81611706117457f865f00260054051854682c303bc2e886470592081c34186930d2a1a441d183a702c227044dd83af077e135c28c8511068205dc17784c9178a2352177c64d183a0d641774519887e1bda264c8350f5e1ed43b986bf0a3204c42c184c911962a74467451991fa23e43cf88fa899319c441a87b50d7e04c42c18075121a2a74488437186e223820b0c0ef0c8e0b242e881611702130c5bc817b15d5058605c80ef0ba2191c164820705361a4c34a86830d2213240b084d3156e300c4d585190c9a0a5c201c40315aa347c336451989a617b20b0c20709922a0c1d783a30d4e211405c82070d061a4c34a843f0ea602dc22d86650cbe1eac14b85190e361ebc0b0866a8d4f10fc0098c03014e197c2a3416195aa058228cc7f31a76239447188d90b121e72264c0b90d061a4c34a843f09ae05ec57580dd0a22116c04386650cbe0da45518297106a100e3d787b50e361afc1ebc7bf1a760dc645e888711b22dc446b429792d6245c4a988d511da240c5a489d104fe1a9a103c7470ebe1dba077c6930d2a1a0c348843f0b92174c32285bd01de00f406a8b2912fe1dbc20c8819085e2f342888a510682081c14b403d8b0e1a4c34a86830992082c5c18ab7073e1dbc05a80b900d6100c01e8c8f07ae0dc43f943d78e3a1c6c4d087af0cd6135c54183af0ad2341433643718f8e1efc503842b0f021df439f89e30cd60dc426b851907ae2a0a264c6830b0e1a4c34a843f099211dc23980b909ae323c33587af0f621c6c53a87c70fe6281c3dfc8c912161efc47047f39a1224444678d9911cd1f1e461890511b61efe19a8d98899301a434185870d261a541d78ba3170610bc25784c912d6254c49489cb12c9132626483718cd619b41b8890b09b62422264c7af0f621dcc53a856909910dc619a8d0911be236c47084db085634a41b88c348f5709bc179479d8f3a1ebc38d87730ad234144668d9911c91e763358a8102c103be2de85d301de1d1a338c89f112e225444c888902622a72077c5d30b7a1dbc2e4875f01b203bc5418ba300ce134405b8ab681df10fc2e485d30dee16f43b7875f01b619142c386930d2a1a0c34884d70a22021c077845b095e13445c98be9191e11e4338878f910a18dc44a478b8c6e2302338c66b0f661ed43b386bf041a35ac03a88cf1662232203acb7100e9083647b88f1166223f2077c0d90172012405680b700ce01941d68b9304ca005c5f481c1041a07140778beb1532225c69e894b119a23ec338877b962a2dba077c96b122e254c494889f11aa122c21582b3031603ba37bcb810986192c37b476f887e2eb44dd475f887e1d2c3abc08502f60b7c541474b95d6037422d801509a20eb23a3c43f08ba2bfc04f80151376351423b45bf8186120401240d79572270c532809f01ae2e042888afd083a08142df473994a20e1458f472b80a6029403547178e7a1adc55247078bba31aa353c91705f22dbc5908d71113d0d6613883588ce70ea45a684610c4a02b42b081ab04f1095e18282b306fe095c4b58691178119be25a8d7283c319fc0f041c395e2120438b81c28a2716f46e6426188fa324a10aca270f522b52109c215042609840e0439d8c4e18a41ce450d8a1a00e4289464f8ad6258225fc039097d097e0f1825f04291876311861f15b60794438458b854a07444d88a3c81df03bc5af852a87eb192c14641618986133447a84db11ed044e29e862a803f007c5dc811302c108ee503896682c325b434d84c30c9600e45c08ca7144a31b40a388088227321c00f81130d3632920afc16102be0a0a089cca508822ee4089863107ea169c11d897a87eb135c33587b114ea0fd45bf88c287eb281c464423b98be230a089c0391945007e30e801f0476259c4b081130b220fd449241138072093408984ef172233ba11dc01f0c3a08ea1facb91022508ee26b811309de18c411d866b0f5e1dcc2778b9119f908ee01c896512721bec5c88928822700e4352401f8c3a135c01c84910b16339c3fa883710ee25bc4748967049a244c4b0866b0eea19cc69487ad0f62075c12b840d07261bb453a860707ee0fd43a38707003e015c11d811305fa2b5a30ecca5177214f432580390882130c3528c57194e0eac51282730252024a30cc1bb0e150d863478360846708cc45e45e98dda1f2a2f0c76f1479176e2f0861c8b4314f42d7857c8b37243c490816f1165160e6a88cbe8a0b35944a5450385be157227fc1d103fd104636586ab000a1044063823c827b04f44ec44f383ca3192208c6d10d52031c20843e18a8a077c60d4387870e259c4ab85a112450e1e1f0838712490f862cd83e089c313845f74427884e35ea260c5b10a7a33e2254cafb1219127e17c87be8937366c47144799aba23021aec14d020d079e1ae81e704d60a620ecc1d9119510d64b9897511a10abe2e58c2885470a8c1578884870706ec107434b8b6614f411741c383160a9c21a4039838600e2020c53d180100e601c8b8f008100e601c8bb883b3) (ReplayFast.packedGroup 6 0xcb417d8c4285bb09640c58d77147e1e2435f82dd184d15f6412857c94d30cbc5068b1517151af635e803a939f062c15389ce94cf2f943c1c78302dd298653088e894cb1ec453a860c94c7231458284df007223524f6c9ed1661274e3a889a119f5268e2d589d28a0b14144d181dc94bf15a42cd46e18dc224da52bc5410379215626b885482df16ac0b74a4f875e25f250ac36f14231ea460449ff89b634a24ecc03b0316124c29549d7973e19b24e9c16f0f522a024e8c5bd0ba1273e5e7803a939728244e981f084e309c403e4577802e1514587444b983616045878cc918b510a600b801319b615dc2af4399810a0e621b4c47505df112c224807c852f0f2c6e08a8284af05bc48b41c38ba6191c46a8c2d11da1a5448b829d0d2225ac03a89390d26254c168889f01860a5c12b842f17020e9c1d180ad16c6070c19382ee84af254c0c589390186120414e883f0ffa251c58085bf14be1d5436a84b50e421afc3b1823d0666095c214417585e60bb40ba8368937f1ebc5ef403b885600ea4d8c8651357116c4f480b3816601f24bcc09f15fd075e4b2891711da22ec5608902835306a417681c503ad025e61f8083012d24ae222844300fa1894487c3a9055d21f62a183c908e711cc27b887588ee21bc2394871957e24d444d8485124921962658c3c86eb370467c407f98a6161403f8374889f25bc49a800f128511362bf8c1b0c010206227844d00f901fe0be8ab280fb01f4040807f0019213631484588be717d42f9800c85d713944a2416b85da0bac329816a8f8b187c3888621150611d406880d30f8a314a3f3c01515fd1f6e0cf81ee805700a44e7802a8ea7245c01c890882f313cc3f981e512fa26cc0bc829507922a32283c5090a0e0032386c8c10d2617a631a89148a5b00bc0188285101d14662728a7289cf139453844c18b561c043898a2d15da0f6a1afc35f00190fae31b893c8733021c1b441b58902297a0c0c89712be252c50a892082d30f0c2dd8a6515fa0faa0b0cb0f0732160201dc18b091614b201ac069037900360b0884d001a2b94349887c803304640c0832d09ce03042f4816880232844516400f80561394535400d80323454007800d0022213462e85170a32003c008800d007600d42e383ea803306d4622800f001a004428c801909821f6c2c8870d0baa311a386c00f001a004428c801909821f6c0da8c4500722194552875113422a3a260c00f0022003401d84c117a91bd62158a4e836b0044007800d0369143628684a28a332134348887c8847139451941d7864e28720eac4cd08b506d621f875282c32cd43f340d7993625444388915113a062c47582a712e20cd4469816105b61a8c30185c10c8e0b4c0f980d712c6108c38d8dc31b3207540eb80b91376135c6d3866b060a1ed435f837d036a1c3437a821e884723ac19a8aca81af16dc14d889d11d61a7c48a88d310ea10fc34e84230d16254422d845d12e205840c584af121e249c06b848b08d6194c28c490f9386299405c88f989ae083228cc971128a1cd428c48758d3e23e2211c8eb0b6e22cc469869f122a243c2dc81f305362274301887b10761a74388868b12a221d44b8818b02b60cd40b0892b0ca6251439a8bdf041a1ebc3d987b501721c6c3b386bf13862bcc1be8927044a08e40da848b08462b72495c43f0c56342c0518aff074a035a487c8b30d3e14f406b88f98d1621c434e895091671a7c16948718a2e160e2c1893685e30bc431182ea806f034c06887c5006d21be238817b19f121466e08cf902f611da414c53d142e20965718580903b011c1f647f392fa0f240f285b50a7a306c2798a671b7609ac4db8a5b10511f1e1648af48f57137c26c88ed0072237a3cfc43f156e11743cec3ab09a9143e38b850e8f1f139453f478584e61c9a3afc06509a91d2e2df88948e6b25c426d89448b07160c44e46f791b21a9e5358a288b07245447589711932160a338c8f30bdb2e7c37f4583973e1bba2bcc6d901e5151e220897900fa0d44668451994d22f7a264c32705da04c65a481311a3d100e40e892a86e3237c19a890884ff0bfc32d420d8dde0cd46e387ae840f194c4df416192e2254444e88eb11a6245448083bf16e1035e64d8075887e1a4434186950d2603bc32385d105360b240b080d7040e09fc25784d10986199432f84c90c4e150c2a28b9308ba0aec68e89bb0796135c288878506e2100c33587b30ece1e3c1068d6b08022cc446480751215132621f862b09923704288817b08ee0f241d6845d01462bfa264c43f150626ec1e480a7075a2bfa201c7350ece0efc46f88db110e239c47084db16610efe39689e30e621c6c41a8b2f1a750dc64b5891712a624a444f88d511da240c1acc18b091610ac5c386c684ff081c07785d10d06191c164869302c2035c024829b0d2a1a4421f8b83156e1bdc13f8359072a0f2c1d6806700d202dc60180a309ae14440418265042207142bc8c2b191e19ac3d787b50e361afc1b88a3b05020cec4774359887e11dc239817b0e9509fe101827f075a2e4c577427f80ce01a405b80130381081e07785d10d06191c164869302c2035c02486950d2210fc103853d07560e941ac8ab704fe26ec23b8419077e06ec0db806b01661d4a1dfc3a50a7a10fc2af88090bce197437b80b3022614443a98c330106)) (q (ReplayFast.packedGroup 6 0x222c4418b13111124ee4a2895109b224da47cc7351b01223e4a0893f12762b0c48d4821896600ea40ac97112c62514493889d126e1eae242878e8f4b272c49b471f81de2262384cdc512e11b7e1ba88bc8db724c42c988aa8ba3254448a818b113911c65038a2712090c26184865a880302d408343f5899e26c21cec8f711c2242c449871f12590d1627288dd066a241a19cc8af09b622b2191c3f5173109c660d809684d334346804261911e23c2093c12700f9069e137827082fb189c14a81a700c503be4678d8301de00f44a040ef84c2233c07788e70646244414e817d0ba222d41348d8284c3233c19c85870646233c077817d0c6a25a44af88e7116a07444d282608673172466343238672233a172c0b5098a116a134c6930d0625344b584db0739098648888e7116a257c0e88a1d0d062d6a077c8cf04d20b2c172817d04c224cc21f80d5164e25fc238881908320f3c077868f03c22f340258a5081df09a41308933087e20642388b270596191c1728339179a1a8c52880ef0095098619182e502fa0b2c3238587068a118c491894d192e0982191c6831b0509a6515817d0596191c2008007128215342ac855512be0b9427e893312461a5453c868312222a9436a87af064609a46108c2a89fb03543b74471887e315c59342e585ca0b3c57b8695150d0b9617288cf12d21a4c4a6868312d605f401e894109b635c445a891105620e7403b8cc6873b25ac4af88e71a1219ac188ca31132d05f60be893306220b944b48693129a11f449188cf0c6e255c1cbcb5907521984404838d816a1182188c8cf06220ce634a8d82862318dc4ab8911062225ac0be8a0f0596239c19c894d068b1a4c6c14339941e0a6c4998339038a2fe451d43398a7a16c42c083af0db505f60be83118d0628aa068c5bb13fa06cc0688c3682fb05f4149c2cf0d2a283c64d417d919e05f45078cc682fb233c0be853d198d05f603f843f119e19140be89410c6a00f44b4417d922225ac24888e7119e0a7414b863512d21a4c4a684db17be0ce43d780b90e3611d451d8511038a020c226416b802e0f24414407f8596035403f86290e120bba03fc2cb164e25fc1e5816b02fa01fc3138d8c82d720540b5407f92fe0f2c593817d1b1a26cc135826d00fd05ae6298471136d02de03a8546813f00f401c8cad0882191c139845d007a00e43c285c10d462bdc57a8587016e027c1498c8109ae13f43a3834d12fe31641d781c5110232aa04fc4410ca60d1436f809f072d02de01e80b701ef32444a840b7888209cc22c845d103200e42e08c1304e6161c01e8cc50f560c444d0822d044e06e43d8866b0cda135c19382930f4a0e3405b807d01ee05ac1ce89bb075e220464a431180721704139858708821eac4d087730f621e041b7866b0cda135c19382930f4a194c18883d9016e01f429f856304560e3407b89bb12322b0c64b47ab807a33d431a8d428ba719ac1f185688aaf12f427785d116f1151e32383f5859a1a8a1f1c4d71509084e2bb8212838316f416481c08747280444388bd056623621bac8c1066a23521a8c8e10f5623720d9c1b30239070600587e5044e070219cc96b11ce083446741af88ea2f34083412d91ee23f447788a511e219b43d4816e82530b245cc410d847e0842073c153045a0c7a01ec03d01ce0fd45c040e7807a130c220864b01cd00f621784c30d2a00f432588c1144a04a453f8d5c807b1a4401e88cf198e130c220864b01f211645c080b514fd03e626184410c96155a01eca8d0c961a4c261869505b61104348803908b22e045128129025e04b45b1819714fe0d440d7803d01f2043403a89b50946135c33587af0ee618dc64f410d8c6e336207cc64b05962ab4323810d07c6208201ec03905b6192c3498a8d0986110422c8a25025e04b45c08b630d2a04a40cb8a7f06a206bc34880f9007a07cc12c863712aa33642c98a5118fe34a201ecb810986192c2208459144a2d8c07c80fb017200e416d8693151a04bc09686950252065c53f8351035e00f455686471042174c19c403d8d222be403a8647007a228c47c8cb8835f1a4446581af114201d45448cca86a3192c261844108b228940948a7f025a1a54349819717022d8c0978a8d05b600e463e83510a8e135c2a183a3072a2ab41ba85870c8a16f4025810d01722a7445081af11952a76683820d11452a3632584c3088200e446a8459144a04a453f8614951326d461680e094ff0eac4048c1e94bb14ac52e8a2894f31a44349894c94e723044508db511a929ae46088cf13d6232a289c6290c4a144a51fca3f11162b644424a3f947e0adc15988a6947f230415e88a094032fd46af88c093f70fc460c4985910a2b44462488f9112122c47b48258c6e22121f5c3eb118d1dee48f863711851db609888f3125a223c462890711ba1dec3774705867626622a5c8a9141222aa055c0ab00f907660ec8637118a23044fd8884883b228419cc6371161087e46a88851182231c45f88c5117a139438f41b38b760f0c4c2841d10e906be2cf8a270efa278c31b8549117e06bc46386530882326c33584c3140106be31b89eb066e0ce4405884b0b3e289c3c0876d0a920fc44c08705035e341c319854b09b6234c1cf81db099a13945c188c4835f06cc0d7821e864725ac47e89411266139419142fb8656) (ReplayFast.packedGroup 6 0x1c0c23a472d80b618d44668a7311791abe6c3891486d70dac547430185ee0c04176812c886f1f8421b4671991624ca28fcbf1110a0aac45e4395872a2c8a28dc5bd0d5d13ae51384bb8f5207c225bc4fb10d10d3e1658746869b108461a413f827e03d202fc62300bd00de1e483cb006d05ce1a6834f0019005600a8173002500566a081730029109627587c284c316ec5294213859205e2096c8bf14b604b454288f6825b23f40968a1d008e22943ae8d570b62214447788890426145c14988f104c20eee01d8a890ec90a4e2d883a907d20fb41e08438825b22fc3ae812d0596283c4ca412d917e04b45ba425f83561d32096c75d025a0e5c6ab412d8eba0a4c45f8b75025a1a0c481412d8d222a1447788d70eba274419a812c83db07b414c4213950a084a078cb3701e1084e1098a7911f9084e47b825f1206109410984b709620eea212c4b9096a0eee40e890084bf23dc01c8a7f11e9084e1dd88ef04261a544804213877623bc30188f7095e1d7432b84b311ea110412f8213059e12ec22c425f8cae12bc5a68c9a8427222447b8213114a0eec477860311e2372c130842511ae097c155803f085612bc55b8b83015a0e7c5a0873d0e8a278c36c80f50a3619aa212c8f111ee12cc47a86570c0612bc3ae82c5084a2e0c25dca0f1a5a191a212c8f704bf28544794213877623bc33486030eba0b342de89d1016e1fec024825f084a0794109853d089910963ae85bd059a1fec4e886690c0602dc479826111ee235c67f84df0e9e0dba1ddc6690c0623dc3ae836d0a3e23c42dd86a30776222421288a5185a02dc33888d6884b23dc44486030eba1f4440981f304b2011c0b488f30902137c45f84250976108430644bb8eba22fc2dd83ed07522652212c25903161e1c3c487670d7e14ac3e98c27060a2e721ddc75d0ff60a6c1b6866913a20b2c45288bf11ae04c412c83bb0976109453289c689771d744e888a504b2195c3e88853102612ec1be83790a360c144c78981039a28ca25dc7310e5a1c6c4f18a3b17be073425d43bb86da1d744e487310e3628ec69d8333038a02e41dd88f28a3f23dc301875d07aa147c3b089d115192a760cf81bc8ec3147c47b842b07aa19a4301875d111209840c58a9d0b7a02dc47984df0a561d844f1836e953b0f543018a8d9b96368a28fc8f70856180c25787870f121d9c35f851f151a22240c5852b09ae136c26f88f516f223ca546c3d50eba2a341658a0f1aad2a363ae89d106da19a4098812c8a3f0f541b688f70cd21d74130851f08fa274447988a500fe096446b81311b3a0df2223c5bb088e06ca544c2bd007e14f438084c116321aca3aec8510eba2a163498d4e8ebb2a143ae48fb8e8e0e9452b475d91de287453c88fb1aae240c3ae86a294af03643b74439875233b421c81630aca01a452b48fb91f6287445288d714f223f445f8a851206365442888ee950b22fc3418b7494f3296c45f4a1d917e2874479807516e9287650e8a7905a2222416688ef11ae2a1447b868d120604c44eb4a858bda240c01c88f509b206d453fc4b30d06240253ccaf51aad296e3488b74943b1f1c6ab4959873e1d1a428c6951a9d207601e88f48ebb00f43ae869311ed1d7647a88fb11fa22942c9825914da1ec453a860f1b4610842e380770752207225dc6d10eba12ea1c3c631117d0cde19b866c85132344474820d1225008e01184ef097a34e466842878c3e02d4404855d07560e94143806a826b04d4124c96f048b192465241358cd2161c4b386230c3e256449283870b2216ac4b088b7051204d435784f9143a187420d82c701bf113412480df053104d64d982db11d20cec09a83af0cda1ebc36a88510c960912428c669126a249431089430caa13945668465113625dc3f9c1d5099a02d4136880910ca0a1e05280b0826b26cc19d8669126a187c2c08c4d038a261c3d7871b11a20a1c57880b9113626cc16d86230c42187c1238245010a192c51780b108b602ac26981348513259c4ac89250b5622dc2c88961070e19a42c386210c3e1fcc474828910a22a0a144c9b3130e1ebc38d833b0cd2188c31083cb0792296c6328289038a077c006828113e228dc0bb88d101560a84058889a94b7188c3008a5b0106188430f88d1048a192c53c8a370a222e5c05988091b26219253cc0b917860a0c150889a8fe7259c49285ab116e16444b083870b0e187c3578a1d0fe6106c1244121824202aa4acc58712b12976310861f153d2566310861f1a422a7c4ac4a1d92c2187c2c385ab09f21602500c4db14b127f621b841309ee2a0a1f1c3e30cd527a626b8a82936b0f2451749b391fe26c63268ca48ae715cc0f589a5826618aa4c2c951085625a22b6c56d1add1db64c288cc877f09ec1df43d78cd21db20ecc2db03b10e8e1d183d692ff0494631413785ca04da43ec48114b91d0609989b08a63110429843f582660fd21bbc48906ed09ae1358740825704ac634476985de3472172c44105c91126224887c888b0bbc3b4426d888627a2099c44304d90496135813280fb049403e4121824201f2095c12b00f9036606c807c816302c403e412f825e01f2054c0a900f9028e051807c814f029c03e426d888a01f2050c0a100f904ce136807c8137026c03e4015802a04ca009c0130265037600980dc81c3004c07048999132))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc0f8887f0d0619f4180887a82e723f443983c111de06ac04780910b5205cc0fdc0e90f0218420b9c08f011608040fd829b055a0afc0e2884f10ae05cc14848fd8b6621243098b5891df212c47788f78c6221da479c07100de01b4028804d009e23ca47ac69310cd23ce31b8db091df23b443d869110e600f4431884b11b21df44f1863710d614f42d8855f11de217c0f888f18d0621fa477c53d087e197431548ed8c6a212a46cc08f012218321cac39515d10fd62ae855f075606dc0dd83f500d51d060db81bb0e81235e41b87f5130522ee059845e8ea718943a948b3859a2bd230ccc13098a1862040c08113f122962d784be8a1b1b34286489f8aba08bc2f748898b6612fa434cca519ce133413648518cd607c44c384d7118a2c9c45e46b3950226b435947fd816211723f2c64b16a91c8e116815300d51856092862a824f192c0938a24868b19ac1a2866c86e306cc1e18a1b05dd0d161a2837089fb095418281b10f021c5413c44bb8b261ebc3d8877314ea1c8c12a8990824327c409044b183160af407944119166283a0b5c60302d50d5646a863512e21a440b543118c6a277212fc4bb0c1d095e176835506a60032014c66904f6233446288c70dbe22841888028835b06b4121416b82d61a4c656424395ee1a8c16681c3808e10e20b5c16b195906b62e387e10d4505ae4a9896b007a05ac4b281ad048622ec0e18075125224e4580859119ad090e4b2803d12a625ac2c9825712722c041218cd71251090e34a83d512d6164c48b824304b232344ae8af71af2040412f858a84af25ac34a82570486323c1d8c5c70752191c0808b56848707cc1214257922e10fc4b2859303e6254c494804b0bc223b427e8b2914a220645e641ad82d6259401e895312d6227c12b88bb076224e421f841112521a540d6441182d625944b5803d113e095c0238242876325ac01e889f04ae011c45d894712a6143c49482438486235212bc1c300ea24a449c8b0116a1090e21c8614817b030405e898282d705ac2d88c8e82d700f434a891712a625ac0b581c3016e2744494804912722c0444f842b031621f447682c9001300243f28243073505ae4a9896b117605ac5e9889f008e095c1d88625088604cc0f588d5161e18dc149895c87632f4c44f81ad1252317c64741ad835a245a12bc91712a625ac21f8169125206b62d5825700161e1a0b5c96b035a10fc32388d505a618dc068895d009614f40b586b9052e0ec45e180fb08b61984052820a87630eac4dd851102e2041c200828708ae024a0d6c8ed128e254c58088d50c6e25740d687fb072e0b4a0d6c53d11aa24e448b88bb054a096443f87fd107e24a422585ab04ae11f453381c50f0212d425880e90e361b540fc8333076206b40d8841090931bac52a481d807200f44b846eb98be0ea4099819f0f791aee4a8892711d624ec44e85d10d75002e15e803f0b56062c245842b0dd61d0c3b380f5168200ec05689f28013002c28d81e505921f943138291044e0022409c561033e2c8a3f0c2cf0c8d1f4e19489ce8fa307a45e141b589b206d23e1cd3314191ea6329812c8ed31c7c4a0894d1266239c6b085be8ec3053405881068ebb242425989148ea7153422e416b8b6205aa2f4c65105e5153e460872b1226150429f853d0c4a117440c80b10576153c2f485650b92171c5d888488bd320242f4454f8e56244c29f85410c4a117405884591182153c32382d30376082c2f4472d85e604b2395c63111811ca626c84df0ea510e61d485c707da0fa420984388bef0a6c55b826d12ea09ac0584585964615842ae819f0c262a42020c1a700810d7e2c282990bee0d7a381c8a311b605bc46c449f8c6222dc474891312ce23fc12c8329093d14263288d0a86bb0344381853d08ea1424283867b0cf22a4408981e901460d72381c69d01a513ee2888171020e16c42ef84010e5602c2239c473194a11cc46888c111421c0c46785a909f61a1c2468ca90f3229d42d48a2689f7230423988d1114222f46ce84fa8e0711cc46888bd11823674450868509f516362d485a30bba233a27dc4fb11a911ce16988a10b1a1c0c23988d48e07221446087fb11861a2c46782590b561a2c467868d119200e4463868311a612cc35e46bb885621f22c6c8a1117a233416988c11b3a1aec465858d11aa1a0c52446bb919a07444428af71186166401f86bb118a1d1c323876f0b8202e446785ad945a1ca437e45a5941e10da27dc8850cd21b7c46088bd0196233433687af0e36264c5a38999017223144e185ad118511ce3a682d30cd21b7c46088a108e6233c4f58a0f119511ce1698b8c889306ec10844378d26326a1e5c5a5181e1da21dfc69301a6326a07ec8c111421b7c4f540d3887e03bc3468db30e061a84349864717a60a6c396853d08e611241e5843701fa12bc29784cb08ea034c5e181b91a3204b41df82159186230445088d30b5617aa07ec6930d1a191c29e8449087e11cc1e5829b17a61a846d98ab701fa02d405884fb10ca06e468c812d077e230c46088a111aa16ac10a43bf826204b431a8971122a22e447583bf16251d3e0a982f081fb11d407e853a8e5b191c14d86930d421a3439647039b66012c21f86930d42191438180d50b621a3402d86351182233445e8d9d14e51d3646088cd114222f46ce8db48e07) (q (ReplayFast.packedGroup 6 0x1a441358827002220bc01784db03f6206c2dd8647101608344078c2f02d107ee1008695102e1a0c41f8691106609ac41381fb105600444178031005a167412b880300fe27444078807054a2f7c4d68a2c84af0804341883f04d6209c26d8695102e1a4441981fb1056138c12b411d823a20aa135c693040320ec0fd8633105507ee40581fb104e01de349807683f709ac0fd82c5102e202c008882f00fe200c10988070b6214f41b8881b005a00bc24584b10dd22a24100883283f707ec41d8693104e0a7c411880f005e1a0c34a883f102e136c106880a853f00f40b9426b8022283c41740b7816e20da134c2c704d5004640580110c6220da12bc075100d0806348807683c310640f083ce80371a0c03b4011901601dc405801b100e00c401680330d221a5441988170b260ac400840778c6a20ea00dc01b103e01d40b9401b80ee20fc00d868302e707ec41d401b906e095c00d858f106601dc342883e81232d3c047c1bb041501de0b98823006200bc0198076803705cc4118031005e00cc00d8837011a2f24237408d89ca13641aa868d104d01de272808f08dd006e5e58483090e206c4018091003615241d48077011a2a7a0b9c173106e0804413847f007220fc019802f09be11b4018808e84af18b441d420182e620dc100883b04ae09a440d8483179509a60b988371722024212bc58f0d2e20ca100c1730c5a20da0b9c039107e00c40168033088205cc39384bd073e1a7441982011006095c2b787770e861a4c41d863310562d3440d848507b5095e2c4859110562d3440d4201803600c45e986a11016203c40b829d1b4107ee31a880a82e700c40198173011f023c3a84173807220fc413816b89be00bc019846e823b18cc41d401b80360474405401b816e20dc2c38031006617042e3883302d6209c00d817282d702dc41b85c11066161c018802f00661a340b5856f0eee1b5c3c2882309ca11ba0b9c81b08fa2c2a08ec637105502de318880a812318bc415408d8a8214fc3fe40778c4a118c2b3882b1372158409981ab105600c401981b71016201c023808d106e2bdc03b829b0a5a1c74047c9a10ae10236018802d00660ae42cb86d2811716cc29e83c3023a16041f287bd033e105c177887480e3020c042825702e901be4a086911285014609680510f5e1c6c31a826880db0bac49b4051930e0d44335404f89021b22026c50718cd002642582bf055a21dc0b982ad10ee23c40488843055a21dc3488873011a217c036806f009e01c402680510012216404588470f561394047885b0b1230b4435884f1166030c42b820d1095024615688770d2221cc045884705a2024443f808f0b0e191a048c2ad0d0621da047c08d10be023c048825e811b0ab443b808b108e23b403a887a80130024476887a80130ab443b8691011a1a4c34a885710ce07ec334808b108e0ab443b85bd13a202dc3fd884310be01242f68009109d02360fd808b108e0ab443b808f011a0a6c16882cd0592210c42b884f066a0df4398871b10c201d442f41fb855a21dc43f88ed0d0621ea0fbc3a9125620620b0c62502c106ce4958c5e8117022c1568876811723b443d88f511da21ec0458173807a218a045c84b0116210c15b81f68117145c0f981fb0096216c036806f009e01c4026805102e62164476887b0d2221cc045847d10be1a5442b8201029b10fc5948a5102e20532045c1fb10b601b4037804f00e20134028817310b223b443d869110e6164c045885f0e2e20f2045c1fb10b601b4037804f00e20134028817310b223b443d869110e6164c04580910d2a215c0d983dd075e2914100c84f1b2a23c20d9c08d01221d1438980ed0eca06cc295884f09ae2ca20fbc1fb10b601b4037804f00e20134028817310b223b443d869110e6164c045808d1086122c287885f0e8e07dc3b78745017215e20fdc8ed10f623c4100886700da01bc0278071009a01440b9885911da21ec34888730b262e6c3be89e303f621ac5bf8a6d10c50806476869310f507ee31b884a83ef2ea44ac883c836701b4037804f00e20134028817310b2023c045829f09fd006e00d873c82e7212c156887706020ab443b88730366215c42581f702e6188c314862703e618dc46c886b0f1216c435f8d6d05f2214c63e8aad072a069a0d9c84b11ee212c0fb81730c52189c04780910c22210c33983c110e623cc2d8884910be1a840d9886710b607ec245820103561ef41cf8ba91a7e182a424c08f0d1e1a8443f8ae710cd19ce1e081f30c22011c43985ab0b3e216c43586a108711846167884b141e23ca2d4c3c908ed07de42581f710ee0ac442b8695057d07de15c884a82e7013c028806d00de01c402681731b6207dc317887683ef013c028806d00de01c402681731b6223bc0d581f70b52167c43986910c6621ea2d4c08f0122080407487810c6621ec348860b10e507de027807100a201bc026806d02e636c40fb85870b6e21cc319887b007a218c04786830d2621fc4ff886682e723bc0d5817310b60ab443b85b10b5221cc2d581fb03ee08020fdc08f012207ea2d4c2ad10ee0f0642583018d220afe31a887a855b18c4425417382e616cc29e86eb0b0105ce47e88730786217c2d9853d011e02441d48b59045e2ed40b988770ff621245a6829b0c42110430688630f021df4425871513c6) (ReplayFast.packedGroup 6 0x69c17985fd08c10bee1f7829d84320312044c631119e118c34488c1011225ec67e8ca9178e01161d485cb008a2212044c4d30a7a039c2c3858d0b4e160445088c303be02cc04440e78c7632a4321897d0869010e21787af00861cac31881f10d122352021c42f0f5e136431880430d0a19ac46a4043853a12bc1fc842f096a010c17d87af09b2339c31888cf0a4a230c5ac897b03e22354324863116b223341d482f7095e0db43b18a71075e148404485cb169e0114073888517b2062c1d0452186da1e0439888a1056a1482292c42f09b218c41f883778f920dca17dc6310f9210bc26c8ce7101217740a988cf07e2148c1b988c2808710bc14e84b507f212bc3d7876309b2339c31882fb101217743e488cf07e20dcc4618523016a22140c580430a550dce3c087630b4e0ddc2b68a0285f70db431886670c9a1924030c9ef11a9010e3d787310e4a136431888090bba1f24467842b03e2230c46a8523028e02d444282c1008622f413e88bf0ade018417d86d706fa1e6c1b9429d8ec610bc26c8ce70c62149c0c5829d110912ee1d585e5080d0a763b184d90a4a10843ac8499022218c43e484bb053a15c44048319023a22fa2b8c20b06da1ebc3b1857111aa27bc3268c1d07562f622b8c20b06da192434288cf146a230c1d48bd908c2054c18f429d8f920c5c14e88be897718c43b1852702fe149421087af0976179c33588d50d0a233c51a88c307522d645d588cd12f604cc3fe8a71075e28ba25dc20b0552202403583ab080d0aa605a815883eb2934244879481e712ec3d6404383160aa406185bf10fa1d5436b842b0db21c843cd80f3055a0a145e386c303ea010a2b7c7590e62062c5b5837b06fe0cb4166406180c20b040c582cd06fa0bec1bf43738c0a0b34321832d02320dcc170456d830a0b32062c1730436087412b80c504d514b633587b114ea006a287c2e10a0f125408e44ff8f5a125425dc6f3023910be31884bb09fe141c67384410986192c25581110946135c28783ab085d143e01c88d509861f9417b8cbb183a23044f788bf065e2cf2283c631118d13fe25d8631118e18b431d84410c96130c25184ab19ce20242ee8147003e2fcc2a883a518c112ee31d8ca4890f12f45a54315924e25a44b18591098e1dd42e686a11949081e2e58091011324ac04441a381f61172095c3d9025504be23982d50211026625d866311a2121c45283151226198c3328c1d035600e44b783ab17fa157429f81a3025e02c4103889b09ae0acc04c44bb8cca198c6c2853f0a8202060978080890f00e465284870882130c6368319062e2192243c7e5194904863118621024110564a789351912136401c894287cf05cc10d8256867b0c0419e417b9a46180c09a866b0f5e1dcc2b48a9902f60f9c45b85cb14b90f9e33587af0ee6180c09a89350772250c3d88a751712095433587ad0de61fd43108b4d095e12641f782b9136502f649a87f51136203405e844e82f70ebc33486210c3e0ea454f89c10b962a0c0bd88b70a22074420a88e907ce2914023446d960622dc6a488e888cf284c13c44278c6a231a20bc90d0bda2522019c03312310f9656988c287b70c1c50c43c384d605ca1e0c9570d22256a1cacc25126d0dc63a6863500b50d464908931127e225c0618485001d0d260368a768013002446b433d80122c1a008c011001212ea05ec011001202f2187c009002227ea17dc01105f504f6008813c86030044004842685df00242b6425b8012096a175c00918e50b460088d74859b00440048840858f002418742bf802200241a442b9802200244c642ad801200445dd42a58012004419e418d8022063214fc0110d590a76004801116350016008800484d700443544261802200244c0425780120044368420180121ac202bc00900ad07ee00486ca83af00244c7417380121aaa0b5c00910b904760088009138902de00489a6811b00244cf40778bda2212027c90b0e52241a019c9050bda2232018c599141100be4618635124d00b64f1898b106a075a00dc5a7140d004605b80110d6e07ec40f802f0066006c41f803910460234237401b82e6209c00886b703f605ac40f40118036205c350801b102e1a3c405801b102e07ec40f8827107e137c008882f023a206c2dd803100661a7c3f0869504c2200c027880e803707ec40f8031005e00b44078173104e202c14e82850e361ebc00d86ff107d00b63718011105e047440d85bb03f6207c016802f185a2f4c4038803101601dc4138481096104760fd881f023a11f414f411d83f6207c135883f04ae0f54008882f005e00cc100880313a2201c2d5811d104e137c5be8b0a823b095c008882f0402200c4e888070b5600c4016802f0d42205c08e85b1141e2f4c14d85ad101d0476349811c840309ac41f81fb103e080426f829f904e05ce34981728403202c01981fb103e00bc23687510e02095c008882f006200b4364880f0402209c350881702520acc40385ab1459080601981fb103e09ac41f802f040109ae12b83d503f6207c016802f006600e43468823104e023423e84670ea21d5438986d9161616742d5882b100e36cc347880b1006205c1598b2a84af20cc12b868b107d095e0fd881f10661a74413847d005e00cc26f820197da11b20fdc20103f600f441141fb84021a5440b8683107e))) (q (q (ReplayFast.packedGroup 6 0x5e40de806b03d623ac1698bff05ca1c6c4df8944837b25c448a869d12a2234c099845b037a1f7c609814b02a21cd40ce88eb05a6083405c8400833b049414580aa82f301942ed82270e1504be07383a511fa177c345869d141e14f430985f50be62cfc0978b0f033e1f6c09981bd0c2a0494145845b00ca02ac25084d4825f10fc55b8341025e06f44f880651376140426a412f83420294641806b0ffe304c0a582f10ca9047e07383a511fa249c2ef868b0d3e1a7450788b911a614f422a80f3167e04242f9811f08960d0409081a1014a320c035805f016a0b4a090c2bb0162028c14c8410823f02b44b88951033e15ec15d80b108ee22742e88c990916047c3dd4109967e14f42d0857f033e06f415d80a3044e18ac2ed8ac9068628da079c53d00a6184c05a80b30afe07ac20840e78a7a161206aca0f117214f42c389690b56249c1d4816306962c8c05b8461113e36241ff8c0f02020fb205bc53d176a058a00dc63b0036329203dc8eb122a240419487f90e621cbc38d86ed14f60b8410c819d057101864e98acc808b0eac1d2806b013604e41e1401b885e18c4673801b008a23244f38625184624ac383869b11421a1c46788c10b1a13ac46a4045808a006c31888c311921334030888500f61a1c46a80b70cce1a5c326869b119e22fc46085a715020b0454b40b78c62339c00d88c90d0e2354030888511861f2402288090bba04e446785a7016e1a6c39540b7885e0b0432187990f2229d44f18aa1066e1094187407b8c62018446180450c62006c464868711aa22142668ce7085e1a6c34b88c1119e0b042d386430f261e4437689e300ce307445f807b13dd019e1d5806900ce2194044c461181e04ca03dc49700f50186318801b1192230c0228ce7085e18ec43480890c4a1884099843f18461a6c05b86630d2e233c2d3842f0c62006c464868711aa139446084cd19ce01841d584070ac610840db825f04b2228205bc69b099a230c33386871012235400780b503261e3c05c8461020e23340848c31025e15541028b0e811318c400d88c9099a0114673842f0fe611642aa80b70cce193404440b78c62006c46484cd19ce11641d58045085e3074044c3870c621fcc34388d5099a161c42887af0ee6264c321869b195217dc2da869719f901ee17b831b13b60b82022c6311186120c611801b1192123c44288c50c8201ec34b804480f718c400d88c919ce133434388d508b21fcc2aa83ab04da10bc31181a7024a199c34d8387117a0bdc03086df092e2d4c38c404599ce18c446184831846006c46484cd08b2123c442845b0d0e235413680b10fe615642a688c50c7a1904217863b0c5619341c388510f5e1c6c3b9804500f622f40f58cb480f70cec52181c51969011646685d90ad209a41d788bd08ee02e4588401b99ce18c428b801b08fe12244618c230c620ea45a6845d04162eac24688c5011202c200dcce7085e18c431d801b1846231403d83a9170a317c22e820b0cc223345d580890162028c15d8045119e1a642e1809108e60b6403140458c6202c415d80a30b1e0114395868911aa136c4f28a990c86071414d8295054502261de8a2e80f718c400d842f19ce23143e488c300f6103c24984db09ba235434486851182233c2d380890c86039c654408988561e643cd8a750ece266c180407b8c62006c46180b7118a308c28b80f300f61a64044407b8c6223544618ce70c761a9406a807b119a14f409085af0aba2284537879113c627bc326846a8243339c2ef8b3f0a7a1714388855d037606dc03585b9074a082c059800d00c20484333407b8b2a01ea06ac631118218ec14d82c1086a0ad40bc888501aa29142e28b291762106428140f38c6210bc673801b1186231434486851182233c07980e7056903ce2d383ef07e2190c0fa8993096a0dda073c8c10c760a6c160843502f2221406a8a4503c22ca205bc631003610bc67388c50f9218ec40485dd0cc204e446783f107de169c05b80890d1223041b989930c860a6c1608435110a29143fb8a4708322ca205bc5a70f9218ec26b849309b6137446a868911820b3435e89e1110a2ca421a4089919e14b446a4045895e0aec058847510aa2212021c7110be62754006401b99ce10bc26c80430daa11941d78a2f0726103423489930ee618c400d804511aa022446780b716b214b446140b78c621f2405c88cd12f6190c2b5829b038a02dc45e81250529022634c863119ce10bc26c80430daa264c00d804511aa11941d7808901e6082c07388cd15a6230c2e180911142163465440e78c622cfc07381bb0b462282079c6311182199c30f864d18d622fc461832f0df623342d780e70b0218fc2d181c51142290c4be88bc811318c421784d919ce022403083ab080e177c21983e51199018617b8631118223543e4842f183a22fc030832f0f5a1bb4379850e81131f2425784d1183a22fc0798060808b18c434480450d0a233a022c465075e18c40228b5901ce169c46140458c6223043018465075e23344bd8ad319522f1c02288c28037339c21784d900861b54232846907261034404813900360c6431888bf0f920bec217401b8c62339c2ee88cf1012134c09c85e70bca1f2421784d900861b5423283af145e0e4c206846913261dcc04488d503e21ec453a801b11860ea417d88bf0c9a) (ReplayFast.packedGroup 6 0x22e04588a6833b00a42c386930d220a9c5e980ef0c8e1a0c14d8355039a118c0808d67033a14f426f844b0cd607143d88a750e0628cc16888a682031a441d484390202118422e820b175604ca0e6c029054e0b043498691041a0b8c0e6819d056a24b2171c0ef120e229c15a82d18b562412160c5870d060d543488bd304860e5c3a6420d81de161c5e988a311ba16ac15a88da839b00a42c386930d060d54323829b0d2203bc1538335039a0f542d58d67115614f401e82970672290c10681c501720afe22688311375073601486930d220a9c15f82b5039a22a215fc69101de1b6c1cb8918839b00a434880ef04b2161c3418355066a191c14d8693054e0ad401e87d9123619b452187b5039a1afc1ed89c906f20c1418742b5876210e2153c0290cae161c00d8d230d221a4c15383c11292232c15a87b91162164c341864712aa0d5434a829b0952334c15f80e310020324497843f01a1032619a87e909be1bfc1068a330f6a03240e686bf07b60de4182803d061e24f215fc691056a1ee434a84a90d060d541538657078222c42c9895511961a4c4a487e9008e225407c8169127a2c2424e848103e21ecc3da87670d7e0b4215ac5870d260a9c4a48657078201d424e82ad123e1644215895513a206f444a80490382238c34a8949121a105c0c5835510fa00e458442ad8d2630b46b8868311c6225434a841706a90a9e34986910c6e233c464859d0b3e230c4508c2d1ae201d43418a4b117a221424e83550bda2302151c01b126a226c0618913054e253c20a880d031616fc43e875508161b6439082ad18810a0e26885e3074e2a4a06ac94f09ae136c3db8a21128500a664d80d5005231ea140c133087e07ac0b0423985020a0c0e481cd03ef031c064800883af06f4099410d876e0d92014c0d5005222cc2c3810d029736cc31a888511821a74464818b0c061f2432387c70d160a6c45e86df06aa17b44628acb0e362d1c05c89bb09ae1bbc3d987b50ece1afc1be837b04720c2c1868659031620e429383f70816122c0eb82be821b00a46d980d50c6a221445988c10b0e052c34683550c8e1f1c14d88bd0dbe275c462843f021a14bc23a80b91529043621f88cf1b66161c5a68741156e01244618591119a14f414b81f713ea078c08641f788ea30e45d3414b9b6618d444288c10b0e23240a588d50072231c25981f7118a12040da41f78c6a161c0a588d5119e36cc32387c70546230c1d48b8303ee04a410442a3887e18d44648039118e12cc44288c10b0e164401d88cd0ed614f414b86bf10ea0b8c1e48040836b36cc442818b118a298c0da8527117a1d8c61686d511862a942328a4f1199052e3348546816f23244628a6315c1022e48285ab122100a606a86350b0e191c014868d0d421a741aa814b07522e4445088cf1182231c2c98259119a022c1a588c5016e07c423087b114ea183421083ed04d30404023414b80521a7406a8635048500a606a86350052052c121419d923a22bc2d5894c829703540148635029505e6682828311c9052e2c3868b06aa1a7c13483a50756191c14d88a11192230c4608599119a14f407a812f0b4215fc58681c502f201ac0a58133088207ac46382931179052e0e2829b08b613140a588c7052622f40f5819c85272f7c5188a3a81eb14f434f88c111862324450868b06aa0e941d58647053603cc22a8b3f021217cc07a819f03720684225806b19060d0405a805f082103d605680b1057622140c5848b007e03d437189e30cd6135c23a8a6284d3161c12188a11186039c2cc88cc8487228446185ab119d00a62c386470c6a0ea401488cd11fa089e149834b008e02dc0808460805318d42c388c911420ea4323829b0ace164c467869f0d1623540298035087e26e40148c2f1179014e31a868b11aa1a7c46088a1075211045a68a9f08ba2064609861f0c4e14fc2a080a100a612b40588b4f09ae22141168cdf0e5903562c3801b12da03544b18c9b044e22e42cc8593124e25a41d4868b0d3a1a7c4b88951048611045a68a9f08ba12bc30f853f0a82028425680b109ae011c2e8834d07d9090e49383a9003625b434f89150d3a2544345897111a6258c3fc894507e60fc453687af0e3600d421f89b9126e011c1758d7c806b0ea45a68a9f1032150402984d5006a2d3a113c5870c8e258c64d8db30f8e22cc475891501ae25a42c88927075224ac22e845910322a7c5b18ba7181e187c313812900d606ec5a7832505e6240419482090d1a2e4462b897106d201b46754209848600e426a4129875210141fe8209169d035664d801b12da161c06a8db302520816459807b01af1a7434580d680f7006c4b688d30366249c4598915141e0a6c09488eb1b66227429e896900f625c43518709040a24dc0de80c3090a0d94015820d075e25145d284d7145e0204033c067090d081629e801b12da234c4598db3141e0a6c0d9896900f61a8c1fa81290e1225c402488eb087e36245218865038a08ac224407b922a006c4b6812911d600e434689450ba20fcc1f78205126e10fc14b88750792142448082f900f61b1a102c4630d7507d649b897119321a9a0f0c0490a7a1a7c34585831446185c28d41bd83be15da06ac8d30a7a161c50780d50d3a1a7c34585df11fa254448a89710096039c1d2811f025e16842bf81c5161a)) (q (ReplayFast.packedGroup 6 0x348c29e8ca511d201f401483a907560e9422a8457161e024c66080b280531a6c20a855d101202d4014407d994a348c29e807d01160286117820b08c100a63448028811724d434d894f0d32259c1d4892503ae22dc50a804e80fb23a4691853d11a23294315808b00fa06940d08a41161d022e1d2855d0cc2117a03ec53d0c56069c05488ff0116117c1d5831b011601f4333880903220562045c69b129e1a644b384af09a620245ac8689124a25bc215833b046901f634d8415126a226c40682a114521d543908705009f1a244b74029929e24d44b7889b101a2b82002c01b0b0e00a4153804f011620242f385dd09a6259c04786630cba001403e896101420ea42ad89250b5622dc091810383be005c26981bd07c215fc21f8c610226049c3008083047e30cc1078049020604da093c43f0d1217e4132804d1965048e00d804f054e00a404585dd12ce2024269808f000a01f44b080a1075224942d588b703be156c5a140a18036013c1538029011617744b3880909a6023c002807d12c2197433185870ac206dc0d0819f014210241798123183636f2050c01b054e00a404585dd009e2024269808f0b0e15840508967000a06dc45b85ab124a2e140cc865d0cc604e42f388d10fea23fc298894307e60fc41f780910d36086410d80bd061e06440ad81368143006c0278005054e067c0d08029011617744b3880909a6023c03e89610cba198c09c87f50b0e00e44a1857f0b0219f412e82ed02b623fc022c21b008901f62c88593124a243c45b40058052022c33182a71012134c00d804f0142001447f807d0bd209b40d340bb826613cc5028c60800b006c027802901421a2448982a7011600e44a1880902721fd4002832d0656011610c830e800b006c02782a70052022c050803912860fbc34489131012011446887f50432087400282b917f5028600d8029009e0a9c0458809008a04cc32e84d311a21fd44b780a1122602ec47f8b39022212ac4a1821907de087415c40bb8036013c1538029011617744b386a513ce24942d588b70b22258446889130b0e1fcc44d82b3009225bc32e880909a6023c55688e9049a0b5c52181c504e23192050c01b054e00a404581330cba198c027880909a6234434d80d50cd61ebc38d80a111fe01f427882f105e623a41938385068e069c1548a2f11360f1463c407d8266051c602807c8143006c02782a70052022c40480450cba134c16d8219000a0fbc6aa8942808b134c1c783f3024e250a002c2a70052022c40481390036013c3fa81fb043a086c16d81330cba134c2f38045000a14c422f8943015a02d418782b9013a02ec44d409192261fd44b78b3904320ae2047c6250a7e15042a888ba8117013c15380290b0e006c04781810a7a258404589670b22164c4928091116d022e00d804f014223fc014808f099a253c2618943011623420c0c01b009e028447f8029011e13344a784c31286082c46882a70b0e058c2af8925037622dc2d5896701171a64342891312de0be404540a18b0e0a9c014808f04160294099801b009e197c3328243099a253c2c3820b014a130c4a1853f0a7a25840508b4f124a16444b386990d0a25bc26d8a6d0f5e1b545698935176202e406c8288814314fc31381330aa60bcc050845c811f0a9c0148587011e19343338135983a0eac2ae862508b1023e00d804f11fe23441538029011e199c09a86250302250c01c84ab1a3625bc0888bf307562ce418d8912830304d431284590036013c15381350a7a2584014808f0cce0bdc1d483ab124a0c6c2c8891312ce1a1434b896f0116253a09ac0290036013c047866705ee23fc46887f5054e161c0b1855f0aba24941d5809306361c8c1168149122628944a18135129e1a1c5cb896f126a13940f884ff167104d61f783f30036013c48982a711fe1fd4014808b12de1a144b385ab116e06dc022c219043a0112045c01b009e23fc3fa832f141a136c045408f8036013c47f88d10fea00a43258649026a250c4b786990d2e244c4a787b7065e0be4506808b8f5a1bb4379850719ed013e15380290b0e022c027892b169a01c63308090809f00a4153808b0d2a36cc03a8693009e07341aa8071025a00f45408b010f5e1ed438d86bf1ad6023c3e383d708fa087a047c0290b0e1a4c0e6835500e204b4153808b0d2a36cc027869115021ed435f8d6b0f661d9c3d686ed0f5e1b5438d8075007a2c04024819d011e0b240c0853d144608fc1cd408f8b2227344994071854e022c3e380290d22161c15381cd0d26022c03a864d007a142c34a808f0c4a18a4099844303ae06dc1e885fb0ac2157c1d58663087a107c038878c811f19341ec808f101219844d5408f8c9a090c1688459011e1592168c6270c9a0eac2a98c1d0cce082c0ba82c184820bb2121c55d0c560e940d34077917a01dc462421f912624b447080c30f7d06765808355025a04c41eb821f073a0e8c0ce8d6b0f96100c24a8be4839b1a0c014419d919e34ac3b4404f8d2a36cc03a86931116242c483804f120a122c0ce868306a906766d9888b0f8e1bda045c0290d2a00a42c386930d220a9c0ce80470872359c121808b039a191a106c12d065e2dc444c41cd8d221a4c0238439147e0b4c140853d0d061ae41aa83a5024a3184615865d0cbe04b42af845b035602b454082f908cd) (ReplayFast.packedGroup 6 0x75c235856104062bd2093c0190052326c07d86eb0a2e14f40028813020611ac099828108aa067c0f48127145604ac347847082572c04045412799360e940d3853d0d3e04bc345870b142e05d4664814907320bd2068c0291936006405d87af0ec61cc409680d1020604ac31a813714561a7c09388c0826f1bac31a88c3096614f440983a50922145c5f288c5087e044c14b861517ee069445e8083014e301c4dd88c10d1e1442095c029193614f400c80bb0e620344409839f020604b43d788d3025628ac09b889d17a61f84475891506522c4a09bc0290a2e1bac49389850ff2071400282b7007e122c5a087450db203b40fe81ff04ee06c412787bb0306061c187412b825a1a7c48a8127941a048e345835481a3326c6d981e5040a03366d98635116621e205dc029003202ec06880cd020722e431a88a0819b04b43d78c9b0a7a1e9c3c08005019a01ec515863509661f2413f865b07de086430483030436096a066cbaf019903460148c9b003214f43d784910a2e0b6c07d80d1020623f434f8baf03ae0d5455683448207326c6d987a70f021d8c002807b145618d425987c9110a298c462865b090219bc1f78609044a06d416340bb803200a464d851703e602ec068c53d01a203ec07ec44b0752089c57b40fb8a7a10fc4da8d0a81a314f454888fd0be6112c21f89b5068204aa05dc0291936006429e8a910f5e02ec51585f1019902ee00c87af092202ec066c3550193136c04540bb80520064002868f0c0607cc3d3878106b6289c3ae8308812b10fc3238113136a0134347812505a5022e3358354805300643498029012a022c02e80968153233c31b83c081270fac24d80930b7e209204bc49d03b6126c341869506aa01dc31b84171129017603a805d0c8d022e00c86930052076c04a808b0d221f84323868305360d5405480d10176032426884c307d6136c04b862b052e21d41e483ad0ffa068c0d282be819303445c1845b0cce03ec23b83c901620eb4641826f158902ee06886611706116c25380fb0b5102a600c8029000a274434183550d26076c24e84df0d221f8407780a58cd61ec453a87ea812f0d544e8849b0c4e15142a180b1037e00f4335845b0f5e1eb4257820b0cca198438d86f3012e04b416083eb093204445e880cd0155025e58880b90156044424c83ea812b022c00c886d0d2a2f4c01486930d22195c0ed8097008e02540b4868301f20d5405086370782243444a88b1123e002c3c3816e8143232c46788c1110a228446188c709b6138a04ac01900522f4c045886d012e1a543488005093a025446788c111421a0c07c835509d6231a04bc1c1185a012204ac6370d2a195c1e08cd317a6011c24e869303b6225424080050d0603e41aa8b01127a097c335842108561ebc48f86d50129022e01480190d261a443128133087e022c5e986950a2607ac50d849d18360ebc3418355153619ac3d787b50daa1afc232846f017226dc1938c4b03b6120444c8884811700a40458018812724f43a588e28117022c323829b0d2a1a4c3418355087e1a4424e82d301de024c471890d1162232c66980c91291024e34880ef06aa18dc07e408b8d2a1a0c1aa843f02661a4c4e881bd093a0ab431b88c900ef01dc460402980321a4429e803d00520ea41d280a1011618a4099843f02c2075c0f486830c8e07140cf83550d2a0a6c2af83450cc61ed426481750d7e290c119812c811714f401483a9074a02841d580190c56022c04b8d350125025e1d48db300961f841d2853d0d26134c10584570cc20294053857d0ec206bc0428cc8811714f401483a9074a028400c808b09a6082c40486470abe1a540dd82d28117006434a853d00520ea41d280a10032022c03a82d30c8d022e29e802907520e941d580930c562c3c0d280b308b500a600c853d0aba08bc2b0880904162e0c01488190a7a04cc22181b7033e2c3c57b839700bb1a5416940298d261a445e980290502144c0e140298d2a2f4c29e822f04161a445a68c61131201245178b2301760f1c16481e5012d006600d8ca51a4614f402e855d1012206400d8d23194a14f402e855d0bba259c117820b0bca20242b08029122623443148133088210fc0db8943126a22dc5ca84610272006c3fa8005015a17f439180b505e6226c47f8019043613f4187405d803600a44898d230a7a2344652800507520eac1d280a111d2022c22b8455012618ac235806502a602cc47f866703420be42ee810312ce22dc12c805d0fdd02861408c608117006c69183ab0a7a32941d489250052244c468800511d225cc04586290266110421f816103ae250c49a81c5033e22dc5b98967084609644b7849f183a06a4343871d0f9e253a045c45b0036348c1d48925074a0e7c01489130a7a2344652800509a6082c26684511012253c315846b18c2157c05288ff11d206ec0538329116e0b542be804b02160ebc44d881116de085c5b440298036348c29e8ca50d321a6c4b3894f005210fc54f8113124a10ac4da8c61034e23a447f807d80361a644b380050d122b3c4b740298036348c29e8ca5005201f41d2808b18c101f603e801b194a348c29e80a080fb006c0148ca51a461a6c49a853d0fea01f42ae822f101217942fe8139016a0c4c40688ff0a621a244a183f307e20bec227407d8a7a0e9422a8c608053)))) (q (q (q (ReplayFast.packedGroup 6 0xdc691853d194a008c630819907de0fcc468869b00ee342c343809111fd008e01b801b087e24d40cc83f107e6006469185af12ce16d445b85b3124a329400280230d36253c4bb842b004a23a4027896704be003c12781f6804b006c01b80191a4616bc4b385b3124a3294011869b129e10ac21f8977126a18a40cc849107e20fcc2da88b7000a15cc344896f04be003c12780b9017a0b0c14a4023803200dc652801b1a4610fc49a86290b5e259c2da88b70b66249429e891300ee15cc0118687129e25dc20a816f0f021b54012846501720ebc0f3835e8047006c01b80191a4616bc4b385b5116e244c002802280ef006c01b8913126a06641f883f30032348c2d789670b6a22dc2d9892511a2329403b87810f5e07c40b7896f00f31a1c4a7407791d22e5448989350e361b541998239066209340048687018e253c4bb80248083006c01b8d23194a082c020813308a22eaa020c0370036348c00c85b30b5e259c2578ca5099a16d403f8925129e10ac105822107de0fc41f988b70a7a23443fa8077175601e44b786891226318404d804111d223fc24f82f9043607245ed800905721cbc26e86f3093101fe00d894f124a28bc4da83af126a25dc20a8b1680f3006c4a789670fea001406a8c350cd61eb43d886f314ea126419f815d00f101de00d80370032348c2d985b50b5e259c4928ca5099a253c215820b0442134c257804b116e14f43fa8005074a115c63088e908da01dc344896f01aa30d433587af0f5a1ec438d86f314ea057c24c833f00f304ec187407791d2253c4b388d112261a9416a804117ae23fc1ac889a80a30c6c60e891311fe0cbc68b8b12806f00642d885bb0ef6055c2db80a90b7a10742b3803700a2096464d800500ee16940ed868306aa01e4041807f093a10ac01e825f07d5020e20e81570152326c07c80a107d618dc26d891f112a10ac245818b0f0614aa03ccc9b0d060d542d281db02ae02a420e82590096126c6ce807908e603e404b863707d610fc48f889517be002c3d9407999361a0c1aa83350cda0cd43d787b50e361afc5a384e906f901de322801880a31e2c5994037803216c4014c6951935008e275896e803300a400c8005193614f401b80f70d1a1a841aa80230d3a169414d80510c6a24dc03d8915020601dc22581c50106269464181eb088223ac0368a3280ef1a74515868d06aa326c5c884eb010901460148019006e03dc34e8a2b0d1a1a8401183551936001446288c100a22e440d9808509d6040a028c0190052008c64d853d00a21f1c140861508960e944094051803200a401b80f70d42230401188c50b4a0a6c3468355193614f445e86df13ae22146d9844b038a020c21189a5190611040424023803200a401b80f70d1a0d543508c9b0a7a10fc3238a9f136a03ec14d8121025a1a741df802302620b4c042870d00f60bfc31a88bd0e321e8c3768309092a2b5a01bc029193614f400c8005006e021401c84410c56014422383550c8e26d414b80fb1aaa21d414d812118260ebc117839f08ae01dc54880790c3204ba03cc12d0a2e28ac19186a302061f8403c8927113a23ac2458b6913ee261a03cc6351a6e1bd44614077993603ec09689b5038a069405389bb09ae022c3d7871b00f20fea028c029193614f401b8085088218ac01c85170032014404180770645020e375853d10260e94041812117ed0216213894480ef326c37585171b661a7c0f2868b03c20d5431a807680a300a464d853d00322a4402888fd161e184c2ba40518052326c29e8581183600dc28b801900a201ec31a88c70072110428681ad1826332411740518a7a03f201bc5170052326c29e801901761b540688037012a03f404a8019005202ec36a80d1006e1c6c2488517193614f400281c50dd6204c1d583a5010604845fb87db03de021c2af80851b82191c14d85ef1b1208c400982f306c204b41aa86a300f21f8402888bc82430a0430a408799361bac29e8813074a0f3450b808307560714081882917ee10a4323829b1936285c515853d048e17bc347867d046211c4176877f14f61e8c25983088107021c0418dce812b006401480bb0daa034401b84910a2e326c29e843f022626d404a81a501461e7c0328d89153a157a04ac029193626d429e8019087e185414b811301761b5406880370922145c5488095010617e428886a313761f844d740958052326c00c853d01761b540688037012a113201bc4910a2e326c29e88fd009604ac21f8647022626d414b80fb0d161a7c43a861505a60d8c01b89bb0a22020c0b88bf7020e100409081a10e1504ae64d88fd0922145c29e844b1026049c4938937127611f423283af142e326c08f812e824f23f402585170c6a12cc34f88c31182298c462847d08ca11a41d780b9142e17c41aa866b0f661d9c293817f0316221407a810681a3145c0148c9b003236cc068812d025623f434f814903c218d425981271109052664d8213026f052c06b412b993636cc29e807b145618d42598885024e10fc1098a9f116622f44618ce30fa62302093c8c5090206d445988c081a300a464d80191b6602ec36a853d01f6034403d8635118a22142df88bd0a262ab2068cc9b1b66145c29e88fd0d3e1a2c0f081d706aa18d45568076817712440148c9b0a7a00643c087af01761bac06880fb024e) (ReplayFast.packedGroup 6 0x2c403e8b8307aa0a8c55788e880fb259c4928a8f126a10ec23d4077811e2022012c01b1a46002c4b08011194a1a144b380050ad20ebc51781a70c9e0714344801709a6199427680250c4a1504038804f124a2a3c49a8bbd08f600541794071916e28f4474835712fd0096652801b1a461994005896100221a144b380050ad20ebc51781a7181a24d45478925009e22dc51e8a608013004400d88d11a46329400b89430016258447f86870d12244c01284af00360014004856909320ebc26b8a830829009600d8011194a1a144b3868912261a1c47f88d11a46005c4a1800b12c2001401280090ad212641d7841500e22e14492407180360024547849913d224d2012c01b11a223fc0088ca50d12244c17c868512ce1a1c4a78d23002e250c00589610fea001425a80710cce20240478569075e28bc012801b1226348c00283a90a4602cc05a82af113628fc16e88b680e3006c00b894300223294343894f096a0fe43448d23001625843fa80050cc60fcc2b48071075e0c7c5178221045a08a40b98077124a0ea45a78bab0b96026c45b8b8904d501de00d800b12c20044652868512ce00142b483af0c9e07145478935150619fc5de867b049501c60a9801b000a15a40388523124901c60a98065076e24d421f87fe804b249450380250efd00263ad86dd0eb20fc41f9801b0fea00143e58327065a0ca4195821d043223a418780090ad215ac057809d075e071405c8a2f024a0a62028c3ef07e6001408c82b9022e074c1874025843a0fbc1f986ed04320ae410d82e1065a0c3a008c01b12de23446918ca5002e250c0058961000a01c445b8011124a272c49a843f004a01dc4d087b10cd60354266869712ce11641d5805080ef10fc00d88b71a46002c4b08005147a15a42b588e9075e07145178a451312049406c806305320e0416c40258036002c4b08011124a25bc00280171286348c03888b700ee272c49a843f11a2329433384af099a253c03e84db0d3219ac4898b950f5e00943b988e90ad215ac1d781c5131228bc52280d9024a313a03bc01b11a2348c65280171286002c4b080051012177426989671402272c4a789350d3610fc55b891304da02cc5f3898911d1004600d8071116e25bc6918ca5002e250c00589610fea00141d483f307e20fbc03b807f0cce2e1440485dd126a04e44b384e503e213ac0088a99122601cc0e5869b071a02f203fc3ef07e20fcc00d87f5000a12bc10584cd04422eac4a784db14da2a643d787ad03961dcc379856909320ebc517809b02d609ac08a817280ef01c400d896f11a2348c65280171286001403f80770e0e170c2a08b3b169d01de00d80050016329469188d112de258403883a9116e259c02884d109762e1421884150d4a2a640e281d1109a2b1c4744071803625bc4688d23194a005c4a1800500e201fc03b892b0b96013c10389e701aa2d3c33587230f6212ec1418a750842181c4b3407f8fea20242ee813906320c744b388ff12260fc41f78b3902320b3424b8d2880ef006c492807112de23446918ca5002e250c00589610fea00144e58935087e01dc34d8697172e244c4b3815310ca088418b88ff065e2a0459c81190236045c59687af0f6210341c9877314ea0bbc1fb860680ef006c4b78071194a005c4a187f5129e136c33587ad0de601dc25784d1183a047447f40778036348c4b78005002e250c4a784db0cd61ec453a892500e201dc2e2823a80ef006c00b894309b62494691800b12c200144e5866b126a1ebc21f87730ad215ac1d781c500ee30ec21f806b02a61ffa03bc22d04520e0c108804901fe2702038c01b12de348c65280171286002c4b0800500e2249403b84af09a6082c26681bb129e136c03e85c504c61c2c54c89cb038a24d41078211176203fc024407d800a006c4b7894f09b60ed44b386a5085627b41b6866b186a1ebc3d687b10ee61bcc53a856b09322af40ae813b046e063203bc01b00e224944b788d11a46329400b8943001625840028667101217744b383f307de272c49a8a01129e1a6c5cb80b516c609b40598199012223fc0d382f280e307cc00d896f1a46329400b8943001625843fa80051256279c06a804f0cce20242ee86a50272259c1f78a991a520db411b822304b5013e2e5807080830bf408b8b6106f500de21589d8804b074414940238a7e033c0be401f80d21d7a00cc03f03a20aac00281fd0dfa26f451e4017994a006c69184410986006c22d8441098612ac68d8147013220243f2400b8036006401b8ca518f6348c29e85af0016250c22084c304e61b3425584a317e6287c556801e8017006c01b80191a4616bc4b385b5116e16cc492853d11a2329402080170266008c62a8687129e0094333868905ee244c5ca825902de1e043c387890e2a002c35f889b06fe05fc027845f074a31840538104809f02b40518279074a2672012c1330fad008e00b801b006e006469185af12ce16d445b8ca5000a25bc011869b122600942758934804b04cc5cb8113136a028a011c01b003200dc69185af12de005c09989670b6a22dc2d98925194a253c06a8a110cd5005e00d80370032348c2d789670b662494012894f085616d400b853d194a008c630846d11d222dc46883d911fe013c489825902de0be419487890d7e0de2027c03700fa3292012c0170036)) (q (ReplayFast.packedGroup 6 0x17040778af71b6600ec34680d306aa0dc44c48023155a04b418a86350429004e0088009000a002c64d864700261e14042868d06aa2bdc2e080d3007a03bc6d98103004e18d449380558f4a258a013c8c109d62312009c005001600240088c9b04da004c058803d0c8e17040778db315ee040c07b8027087e013e23884f50f01009e2a0861507b20d9a009c005001600240088c9b04da00f432385c101de36cc57b804b020631443a9810b156e116c230816d07a204cc22083ab0aaa156407080850026013c0358193028a03dc351827d025a0144013892680a318d425985eb1181013e085816d00ca2f5c34685390a6617ec20f800d04822d92009c16d0642053c0098b43051e0b9a01ec0090016004464d803d00a231441c4804e80a3001400580090022326c01e826d0162150434783550d4203dc32385c101de2bdc6d9805108b218541ec8273010a0c4450088c280a310fc666404f8c8e3144230819107160eac2aa855919e500f63508db315ee012c01d86250c5204cc220843f08a6114400f8c51021605440c78385007a03842028291153a158a01dc03b02aa115c01e8069080a2a2c058853f0a2900f604f84d48077191c628845d02a209cc3ce402d825a2edc197878a80230024341800900221a4c016807506aa00f43488657000a02a41f581db09b61a54052402d80120d5401e8b01005a0024348866b0f6229d43d786d500221a5432b80050152127401d8d710fd500ee00881db001200f432b8691015200140498c2d0fd500b6004803d16020d5434880110cae001405481db14b21dea008c0090d22002c002803d00760d54016869316021a5433587af0f621c6c3b98a75002219840198ccb18e201cc447803107e60fc4503847112321f6449088a905d61f1c46d403387522bdc5a685c71372118449582688023002401d835500661a44016803d0d262c0433587b50d7e1ec453a87af0ee603a434a8667095e082c11080110c8e014402784390202011a028c00906aa002c580866b0f661d9c3d88a750f5a1bcc3d787730e3600146658c7100e600c4012891912361f6449080550ad20ee424c82eb075e044402888db145e04b409282f2804b10ac51a8c3512621f744ef802480631c7c491848b19250046004800b000a171c2e48645199601cc00888b51266248c018895e8023002c63880050b3615a42b5854b075e07140e882b104b205bc35a81cf145e004430787e305220c9c09e4033801200cc016803b007a1a4c580800b000a199434885c70d26332c2e482f706aa1a54322866b0f5e1ec43da877314ea1afc638807300e203bc2cd856b0a9607140e882b116f60964008812d06f20c9c6bf40718d22083460e83190756022422c40338012198c17b802d007600f43498b0106aa1a4400580050d2a1994038866b199600cc3d787b50f8e2f4c3b986bf18e201cc09a820c80e734c44964071969a18940b1403380121a5401d83550d2200b401e86931602002c33587b114ea1ebc3b9871b0c8e0a6c0028071043e002c3d786d50ce21dcc638803306a22392019c03311ba236c46f87ab110d00ce00287af0ee615a420687b114ea1c6c00d8335168e00cc39b8001004901c634a86930d2236cc07781dd021e1c0c2cd8a091aa500b60048691001601c40398077077e0024348800b00e201dc077869500e610fc03a803b06aa00f4002802d1706117440c820b10122eac058853f145e0f143158563075e33841168079137602e400a85d7064e19b43d787b10e361dcc53a8a5f0f7d01e65ee8510805b00ec004800b00e201dc34880ef0d2a01cc21f807506aa00141d2876f01722f0c4d4826f025a04c403c8a8309ae19ac01687af0efa141438d87730b3600446b18d9d168d01e6348874d0a920ebc33682670f5e191c38d8773053615a40bc407780e610fc3a3805d1a961dbc3ab89ae80e701d4348869308720ad4023407180ea1a440388af70d2630bc21c4071887e262434a807500961a4c0a688fa80771a0c0044017802e0e941a7401d968a0c3a00bc43f069e262452b40118e06239a004c01b194a004403c801b194a00443428967000a00243b987810d12244c00b8a071249005e00d8ca5002e348c005896100221a144b380090ee61e046bb88b712562d3200bc0090ee61e043bc86bf0e4203b43bb87670dae1dc43798011003623446918ca5002e250c00589610fea0014257820b099a08844a78689122601c44b3803b124a013c45b8b9504b2183c03b801d00e6137409e8165093100ee00d8aa5007624d203bc4cd129e06241838abd06fe2494158804f116d00761f783f10036244c266894f041608843fa800503f60c04166830f0d8a249402788b7172a073c0ff81f9003a09d458e4071994a1a14008403b887e0fc41f9801b12261fd4002842b00762af444d8251004a14a426b849709ba2ca423a830f11d225cc05c830702860a14057808c804b06240c283008013006c01288ff002e250c004800b12c21fd410c8050804b006c691800b12c20044652868512ce00142b483af145e069c0388c0d126a2a3c49283a9004a193c0e286890c5624ac45b8a3d11d230441ab82d91a221182038c0250036348c00589610022329434280050ad20ebc51781a70c9e07143448687002e250c312854100e207cc03b8667183a0eac25d845f0576) (ReplayFast.packedGroup 6 0x1e000862300221f1c025800b002a0084003869f0b82191c08180f7005e369401f848b00660e7c020876f0172010c25886ae80871a2c1aa80050dd21b8c38989e307c62da2020c5c10c8e00cc1d283ab0f8e188c310861f00861c4406d834100be21d451b89b70af605dc05580f3021100ce2e087c701ce0d3a010c14d05961ce2003c015001600443e3800500421a3c1628355141e191c07b8103005e36943a3839f000e0214019842b145500ce2458b410e7a1c4c4f18765181623e2010c015001603dc0058a2b0022002c01084af00661f1c002802f1b4a122c02085b107761aba020c48b08561d1c1cf8b410e7e1e04561859a80671f1c081402197060e7c55b80ad002a002c00887c7000a040c5158a3f01ee00844dd80b9005e10ac6d2803f091603c2010c0010cf2002c35180158016004400086210d1a1a741df86a1096e005455b8b8304da06541d589fd0a7613dc2778655001a0d4c5b1874f0c460f2c5d381ed079d0056000801100161a74350868d06aa0efc3e386210c3e001425784cb099e14bc25e89bb002a19540818a2b147e2e9c22e83a501b206e45a181c503d60a2c14782f105ee0084493889d12c600fc2b5877901da28b448a40218002001431a865b0f422332005c693000219241aa864d025a1a5432580110f8e012c2a4814d002e006444188a9001622ba00cc00500321f5444589051212242c01f848b09b60fbc215866b0f5e1eb439f86f307222dac10c80570e75006600286f0802f1a44000864906aa1934096864b0cae006c3f8871f00de22d4488894d14d20fbc0c582bd065e1f0c12980410027015c36740118002326c32b86910c9a192403a8695086e04b4004835480170ce445688a7091619ac3728036801310740ed877b08f2268c05440018022326c000801107f6002400b8989087e110400c80130022002c00280210f8e00cc023c6350206230c46288cd14560edc02786a1110100ce004869d002e262421f8019002600440058005006a1a2c0044021913a258c4938937098e251424284e706aa1a3401e40178032004c00880090016001400b8033058a0b2408180210a7e011c346869d1456013c40a872717420a3425e8080809f18d446188c5119a0dac460404781ee00d4345804f145500f644e8963124e24dc49d8ad0806b03dc01a8635113a258c493893719322b42010c13300421852019c0090f8e00ca01dc635096606d44604033801600240098032806b230c531876c806704cc3238021024a18546a5806312f21d4a010c3a50fcd005e00b87c700420e943a34021824a036403140198002004c0088009001600844758c2d008e00cc57b83a90b8e0b141f68019084210fc5c18989095e14d422289510ba210e401a84d7186a2072019c0111935008600480010022002c64d863515ee0ea42e388bd0f8e30bc1f68019087e2e0c40c853507fa10e407b805309a900661d483e907da104c1e989b9153d00060098011001209ec00080191936040c2e4802112562bdc1d48a9f11662d3440c845d0c4e153c257812900d62d8c5d3820903761a345c8852f169e0d5404289bb064a0cd41ca81f109ca0bcc3d68ceb0f460c22010c011003228ac009800b004218d44668885118600cc46283b7159a1d444d08cc28067008431a88c30026221400480111936000408185c9003228ac13d800b000a1d1c32388b30ede009c14d80b915d62adc257803b075e2a0c26b852f006603da01dc635119a2204555868d06e90086004801119360004081827b0026002c002889d12c6234c15080210e8e22cc3b780b900762a0c1d782df1556106c19386810e1100ee010827b0016004c3a3876f004e2bac55b84af00220064493889d1456001426b852f12a200ce2458796804f1d5c3b740218022249c00589630026227400c8937098e018200cc0090d3e004464d8009000209ec00980110b82035c0a581028003004400480270002006431a869f1181006634f8914800300445158011193600140048033147a1de439081d1002607cc02380110016000444e82ab050a02e406189371376135c655868d08721dbc3a34001801200cc00981f3008e18d44428005147a1de439082ab132e07441428167003600043b9878104aa181c30483f70816093c12b86f90e9205cc20583f703a2001451e87790e420aac14280c3017218d42a480ed0eee1d9c0f98021003207f407580e5085a145c01d843909ae26ec48c403b8972149a010c19b004100ce008800b1989009e00981f3008e0044004800b000a009c019803b12c6257c44b8a270efa1e1c4f18767007a28e41aa403d92be00e4346893f0872252c4108920807700140088027141628aa019ca87141632f2013c0090022004c13d81f306da007e64d82d31551004e0088009001600140718c9b1b66040c00982cf00761a2c077801f0c6a230440282590d82233200fc009000a002c0088c9b00761a2c07780391b66004c16582cf004e03dc081891512c623ac01e8259124e162c1d485c7056a00cc0d58565003e36ba01ec5e101dd00ee00580090022001464d8db300260b2c167810301c60d5401d8635122a367c4b1403b86aa0a6c46688050dbe032a013c68d0d3a008e1b88354802700240058011193636cc57b804b007a004c011845318a2042c0a8816d0a6e065a011c4af0c8e))) (q (q (ReplayFast.packedGroup 6 0x1443fc893711a62454158821b02de299c3c484b50d7e086400e400b800e048a004c00706aa1a2c000800706aa192464d868f0d1a03dc0178db31b4a122c2e48039010a000c01d8c9b000a01ec01e4007800e0004005864d025a1a4432580090cd2000c00286930d2a2c04665866b0f5e1ec43d987b50ee629d43b386bf00e631c46b58031004a2dc459c84951121001e000800b0c9a04b43258009000e1a4c008800d111a247448d88c30f861a544824011859216f430e400d8002002c325864d0d2604b4004800d1106228445788ad0f861a54453400d8002002c325864d0d2604b434886570012000c00685490d2a006400b400d83b602a450a849c8017002400380030002188c30f802f1936002c2d88dcd08960714409839f0002188c30f8c9b0b6237340818da5000a003449b88d3090a0044350869d122a25a454487330f622dec335812d0ca601b2008c937090a19a464c80110d3e261460a808a80230adc01f85d10cd61ebc37380e90f7609dc0fe400d873e0004311861f193616c46e681031b4a001431a88c5090a003407b836f0f5e1ed439f86d50d7e2d042158a2b0d3e049c460808516ba1ea2006cda5090a188c30f8c9b0b623734081803f0d421a744608a3f119e13043d88a8103e204b43298084801700bc0048da50cd2000c002800b126e258c02a8ad1010a135c64c8ba1097a1292005cc9b005e00246d280030002001431a88c5119a17544e58ad101ee021426b869d0ca612f40334009800e2f4c0048c9b0b6217043e3802f0596000c002809f008e015404240098cd2000c00080050cae1a44325864d0d2a1a4c0778b01025a19ac3d787b10f6a1dcc53a86bf001600240118cc300e631c42cd8b7b0a95002e0008691000619a4349864b160219ac3d78773002203ba003c0030002001c3258695068a1ec453a87af0ee61c6c0038691001a000400586950c9a03bc00a801f0042008e31085b10cbe0a1c22d40218002001c326812d0d22195c00680290011005600580070d2203bc0018011800a36cc4e88caf0c6e330a006c693000f001c1fd400b8016000c006892d11ba1a4c003400d801a002c001800700221a4c449401180021934096833b0c961a4c33488c9160233a2006c00b11c21a4c1fd400b8016003444388db09020fec3e684df0002192c32688df025a29f41f783f306de003c3d686f316d60a72006c00b09be145c001800d111a120451486d50f5e36e2006c00b000e11f426f8001000a1a44325864d025a0cec33a87af0f621ecc36a8a750ece28a41d984e10f821c7c44883ef085608645b6833d0a55002e28b86690006000446e80070c961934580869507ad001e0058da51936001c2d8802f0cd2000c0068937090a07d434e85a50d4201ec169400d8016369401780030c6a231424280b70cd21a8436f89d71181002e64d80070b6219a400180010c3e36cc3f0864708960a6c0e2800b0c6a1b7c521400b9936001c2d880010c3e36cc001844b038a1f84323829b0cd21c245214007805e326c3348003000e1a742e080f7001636cc3f0864702060a6c00686350e121b844b1400d8cd21b7c008400b8d3a000c0028034800f00bc64d8669000600040038db31b4a002c096833b196e18d41508963021a24da005cc9b1b6619a43298349199a18d435086df196d001e3348003199e008a001c0070016005400180330206369464d802f0a3e00343a3876f004e0e7c1d280b901ba026c01b83fb020600fc515800500420d5434680f7091610ac1ef873d137a28f4662403787f6040c00080050ca2194c1aa808507e20fcc01b871d134233d451e85fe806f02fc11e828504c207440e487ed053d00361fd81031b4a00fc28f8c9b14560004310861f000a16c4507829705a621d4350868f075e03dc1aa848b08560f7439e89e313160034096865301920212019c0150016001c00080050cae1934324805d025a0d5401985b1086e076c3bd849b015210ac56740338002005400387470ede009c575865f156d00364168b2f1621000e03a80150092002c00380010c42187c64d85c9116600cc346855707ea016432a8d8910ca06ec117822b04220e94001876f004e211463782f080070a5c0ef81e3000600344f889ba8067002c03a8001193622cc2e4802f002a36945158007000a03dc2a3848b085600e432880850e1e1ccc3b280cd006e245200ac01500ea36cc64d4015801603bc1df8001002a326c20e81db0ef619343248695025a0d544d18478802b001c00580ef077e000400280150d2a1a3c167802f01ee0d5450780210ca628040424021820604b418888bd1a8e233200ac0070096002c07783bf00020054326864902620d5433687af0f621c6c53a801f0b62197c1438ab6803f00142828a070c350056000801f004600543288cd4803f0004310861f136a1a8c33b804d06ba1f44548401591a6016c32882e88017001c00080050d22002c6d5804b1936040c2e0868b0fc20d5400a88eb122a234c00f8be712c5007e3488c9b0b821f8434e8dab0c42187c3e28711023e21bc55b810702a206ba00ac00b0d22001c6d58c9b0b82191c14d868b06aa00043f0869d0206012c310861f0c6a22f436f8011136a039c3e2871101ea21bc27d82e5035d004606588cc80171a44003869f0016173c09b8c9a8017001c348869f003d) (ReplayFast.packedGroup 5 0x5c492400f8036000c44d88d1056e00fc0038001001a19244b78009126a192c4a184e507de0fcc1f8864d11fe004c3fa800503e2003c3d787ad01821b9c07486f30432007424c80c5028204fa00ec3ef07e6045c15c81c7061d004e001801b000226cc00d8003002625840058009126a001c0008621001a1924266896f08b2348c1d489250d360edc489832f1659005e4f38d228027000c00d80131a45005619d8ce50e09004e00d800300020034325894307de0fcc310800b099a193447f81d50c92002462f826d10e20074058400b8006329400380030002006c4a78009082a24d43fa80050c961934324894311fe25bc1f883f307de07c43d687b10de629d45b58219023a0a9417d86070a3a00aa004c00700060004002801b002224940048013001900260018ca50016002400d80030022249400380010c42187c325864d0c921fcc266894311fe25bc44d845904da0eac00f806b1012157c34d81ab0376244c35988b680271924009896e8013000c00d8d23000600041228003003600040048ca1128500260018ca5000e000c00d896f0022249400080050012004e4a787b714b1002600d80030002193447f865707de001c00a89610b6a22dc4da85490fea188400f886504421a6c489832f15021eb43da86ed0d7e00245bd82fd002500562a4801b0006004449280070c06000431080050ace176425f8943001a0054266845904da0eac2aa8559003e2194110800300360004324896f0c9a23fc32b83ef07e61fd400b821d0042244c048832f0c72002417e820080430c6c642401f972e006c00180010c9a23fc32483ef07e602cc00ec8d100331a6c0cc8090802f001439286ed0ee61eb42e940158c9225bc4a18a01129d004600380030002188400d80150016317c4448961194a188432489e7002225ba00ac0010c42187c54f800a80231edc0bd4007801a006c0018967000e1a64489400d80063292005c0031771001e00d8003000e23fc00189b10001001e00d80030002001c1978248800f006c001800712de000c1228000800f000c0008ca1000e19a416d801b0006259c00086970ca9002600d80030fea0b8408b81190089001e001801b000e250c0018ca10001001e001801b129e1fd41f883ef09b628343d686ed0de62dac003821907cd001e001801b02321f2c46840038002000c00380090c9a19241aa812d0d2a1a4432b8479015200b454087af0f6a1c6c35f800d083a30b4005400d96f629aa005c49b00ea35c40ec40098002000c64d80078c42187c2e38a9e8007001c1aa868f0002001c1aa86490012040c017868d01ee00e40428651025a000c002800b1456)) (q (ReplayFast.packedGroup 2 0x6c6528d2311a2192c3268649099a0754136894311fe02c41f983ef0031001600980030036002449a80070c060004311861f000a226c006864b0c9a19244a188ff12de139400788b70022249428c89611a4623442da801511d213cc27c897d0836037a00ac2a10029003e001801b000200340058621001e) (ReplayFast.packedGroup 0 0x16001400180010c42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1543300 : (runProg 6 (evenMask 217) (s1543300,get4 s1543300 0) p1543300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h53 h54 h55 h58 h90 h106 h108 h123 h128 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1543300 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3942,(R u1 Z5 1),(R u1 Z5 1)⟩,Z977,(R u70 Z1949 70),(R Z2856 u117 117)⟩,⟨⟨(R u71 Z310 71),Z4014,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1344 u25 25) u59 59),Z2230,(R Z3263 u123 123)⟩,⟨⟨Z567,Z4088,Z567,Z567⟩,Z1488,Z2421,Z3512⟩,⟨Z745,Z1614,(R Z2644 u123 123),Z3828⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3960,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,Z2011,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z399 65),(R Z4032 u90 90),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1378,Z2312,(R u128 Z3309 128)⟩,⟨⟨Z607,Z4107,Z607,Z607⟩,(R Z1529 u90 90),Z2450,Z3579⟩,⟨(R u65 Z826 65),(R Z1718 u42 42),Z2661,Z3873⟩⟩,⟨⟨⟨Z163,Z3978,Z163,Z163⟩,(R u71 Z1144 71),(R u121 (R u106 Z2096 106) 121),(R u58 Z3068 58)⟩,⟨⟨Z481,(R Z4050 u90 90),Z481,Z481⟩,Z1394,(R u106 Z2360 106),Z3341⟩,⟨⟨(R u6 Z651 6),Z4136,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1552,(R u121 Z2523 121),Z3656⟩,⟨(R Z896 u90 90),Z1778,Z2684,Z3903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3996,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1200,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u128 Z3198 128)⟩,⟨⟨Z526,Z4069,Z526,Z526⟩,(R (R Z1451 u25 25) u61 61),Z2389,Z3425⟩,⟨⟨(R u7 Z694 7),Z4155,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1581,(R Z2591 u122 122),Z3758⟩,⟨Z929,Z1828,Z2792,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,Z991,Z1958,(R (R (R Z2881 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4018,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1350,Z2240,(R u128 Z3294 128)⟩,⟨⟨(R Z576 u108 108),Z4093,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1494,Z2427,Z3522⟩,⟨Z755,(R u128 Z1629 128),Z2648,Z3832⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3964,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),Z2025,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z411 65),Z4036,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1382,(R Z2326 u101 101),Z3317⟩,⟨⟨Z616,Z4112,Z616,Z616⟩,Z1535,(R Z2459 u64 64),Z3602⟩,⟨(R Z840 u85 85),(R u106 Z1733 106),Z2665,Z3880⟩⟩,⟨⟨⟨Z189,Z3982,Z189,Z189⟩,(R u71 Z1156 71),(R u121 Z2104 121),(R u121 Z3132 121)⟩,⟨⟨Z493,(R Z4055 u90 90),Z493,Z493⟩,Z1410,Z2365,Z3373⟩,⟨⟨(R u70 Z667 70),Z4140,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1563,Z2541,Z3689⟩,⟨Z900,Z1786,Z2688,(R Z3907 u90 90)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4000,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1255 121),(R (R Z2193 u41 41) u59 59),Z3211⟩,⟨⟨Z534,Z4074,Z534,Z534⟩,Z1466,Z2396,Z3436⟩,⟨⟨Z709,Z4163,Z709,Z709⟩,Z1585,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3763⟩,⟨Z937,(R Z1849 u108 108),(R Z2800 u117 117),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1000,(R u7 Z1976 7),(R (R Z2885 u54 54) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4023,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1370 u123 123),Z2276,(R u128 Z3301 128)⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,Z1509,Z2432,Z3563⟩,⟨Z777,(R u1 Z1644 1),Z2653,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3968,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),Z2048,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u106 Z451 106),Z4041,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1386,Z2331,Z3321⟩,⟨⟨(R Z627 u69 69),Z4126,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1539,(R u128 Z2469 128),Z3616⟩,⟨Z856,Z1748,Z2675,Z3884⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3986,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1172,(R u106 Z2148 106),(R u121 Z3144 121)⟩,⟨⟨Z504,(R Z4060 u90 90),Z504,Z504⟩,Z1421,(R u106 Z2372 106),Z3382⟩,⟨⟨(R u70 Z674 70),Z4145,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1567,Z2573,Z3721⟩,⟨Z907,Z1796,Z2692,Z3911⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4004,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1261 121),Z2214,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨Z551,Z4078,Z551,Z551⟩,(R Z1478 u85 85),Z2410,Z3446⟩,⟨⟨(R u71 Z721 71),Z4167,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1595,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3786⟩,⟨Z947,(R u53 (R u37 Z1866 37) 53),Z2837,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u53 (R u21 Z1013 21) 53),(R u71 Z2002 71),(R u128 Z2902 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4028,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1374 u123 123),(R (R Z2299 u41 41) u61 61),(R u128 Z3305 128)⟩,⟨⟨Z596,Z4103,Z596,Z596⟩,Z1517,Z2436,Z3574⟩,⟨Z792,(R u65 Z1681 65),Z2657,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3974,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1118 7),Z2061,(R u58 (R Z2972 u42 42) 58)⟩,⟨⟨Z474,Z4046,Z474,Z474⟩,Z1390,Z2345,Z3333⟩,⟨⟨Z633,Z4131,Z633,Z633⟩,Z1544,(R u128 Z2481 128),Z3620⟩,⟨Z878,Z1760,Z2680,Z3896⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3990,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1181,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u58 Z3177 58)⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,(R Z1427 u90 90),Z2383,Z3388⟩,⟨⟨Z682,Z4150,Z682,Z682⟩,Z1575,Z2583,Z3737⟩,⟨Z919,Z1821,Z2698,Z3915⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4010,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1290 u25 25),(R (R Z2221 u108 108) u123 123),(R u128 Z3240 128)⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,Z1482,Z2414,Z3488⟩,⟨(R u71 Z729 71),(R Z1609 u64 64),Z2636,Z3792⟩,⟨Z973,(R u37 (R u6 Z1914 6) 37),Z2850,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3943,(R u1 Z6 1),(R u1 Z6 1)⟩,Z979,(R u70 Z1950 70),Z2859⟩,⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1345 u25 25) u59 59),Z2231,(R u128 Z3291 128)⟩,⟨⟨Z570,Z4089,Z570,Z570⟩,Z1491,Z2422,Z3515⟩,⟨Z746,(R u128 Z1617 128),(R Z2645 u123 123),Z3829⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3961,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u21 (R u6 Z1060 6) 21),Z2016,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z402 65),Z4033,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1379,(R Z2323 u101 101),(R u128 Z3314 128)⟩,⟨⟨Z609,Z4109,Z609,Z609⟩,(R Z1530 u90 90),Z2453,Z3591⟩,⟨(R u65 Z828 65),(R u106 Z1721 106),Z2662,Z3874⟩⟩,⟨⟨⟨Z164,Z3979,Z164,Z164⟩,(R u71 Z1146 71),(R u121 (R u106 Z2098 106) 121),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z484,(R Z4051 u90 90),Z484,Z484⟩,Z1407,(R u106 Z2361 106),Z3351⟩,⟨⟨Z656,Z4137,Z656,Z656⟩,Z1553,(R u121 Z2528 121),Z3658⟩,⟨(R Z897 u90 90),Z1780,Z2685,Z3904⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3997,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1202,Z2170,(R u128 Z3199 128)⟩,⟨⟨Z527,Z4070,Z527,Z527⟩,Z1455,Z2390,Z3432⟩,⟨⟨(R u7 Z697 7),Z4156,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1582,(R Z2592 u122 122),Z3760⟩,⟨Z931,Z1841,Z2793,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3947 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R u37 (R u7 Z1962 7) 37),(R (R Z2882 u54 54) u55 55)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4019,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1356,Z2241,(R u128 Z3295 128)⟩,⟨⟨(R Z577 u108 108),Z4094,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1496,Z2429,Z3525⟩,⟨Z758,(R u128 Z1633 128),Z2649,Z3847⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3965,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),Z2028,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z417,Z4038,Z417,Z417⟩,Z1383,(R Z2327 u101 101),Z3318⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,Z1536,(R Z2460 u64 64),Z3613⟩,⟨Z845,(R u106 Z1736 106),Z2666,Z3881⟩⟩,⟨⟨⟨Z190,(R Z3983 u90 90),Z190,Z190⟩,(R Z1158 u85 85),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨Z500,(R Z4056 u90 90),Z500,Z500⟩,Z1411,(R u106 Z2366 106),Z3375⟩,⟨⟨(R u70 Z668 70),Z4141,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1564,(R (R Z2564 u49 49) u54 54),Z3690⟩,⟨Z902,Z1789,Z2689,(R Z3908 u90 90)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4001,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1257 121),(R (R Z2194 u41 41) u59 59),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨Z536,Z4075,Z536,Z536⟩,(R Z1475 u85 85),Z2398,Z3437⟩,⟨⟨(R u71 Z714 71),Z4164,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1586,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3764⟩,⟨Z939,(R Z1850 u108 108),(R Z2801 u117 117),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R u71 Z1991 71),(R u128 Z2887 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4024,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1371 u123 123),(R u37 Z2278 37),(R u128 Z3302 128)⟩,⟨⟨Z583,Z4099,Z583,Z583⟩,Z1510,Z2433,Z3564⟩,⟨Z778,(R u37 (R u1 Z1653 1) 37),Z2654,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3971,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1105 u85 85),Z2049,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u106 Z454 106),Z4042,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1387,Z2332,Z3322⟩,⟨⟨(R Z628 u69 69),Z4128,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1540,(R u128 Z2471 128),Z3617⟩,⟨Z858,Z1751,Z2676,Z3885⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3987,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1174,(R u106 Z2150 106),(R u121 Z3150 121)⟩,⟨⟨Z507,(R Z4061 u90 90),Z507,Z507⟩,(R Z1422 u90 90),(R u106 Z2374 106),Z3384⟩,⟨⟨(R u70 Z676 70),Z4146,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1571,Z2577,Z3722⟩,⟨Z911,Z1798,Z2693,Z3912⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4007,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1263 u90 90),(R (R Z2217 u108 108) u123 123),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨⟨Z552,Z4080,Z552,Z552⟩,(R Z1479 u85 85),Z2411,Z3452⟩,⟨(R u71 Z723 71),Z1598,Z2624,Z3787⟩,⟨Z951,(R u53 (R u37 Z1869 37) 53),Z2838,Z3932⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u53 (R u21 Z1019 21) 53),(R u71 Z2003 71),(R u128 Z2903 128)⟩,⟨⟨Z368,Z4029,Z368,Z368⟩,Z1375,Z2303,(R u128 Z3306 128)⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,Z1522,Z2439,Z3575⟩,⟨(R u21 (R u1 Z798 1) 21),(R u65 Z1682 65),Z2658,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3975,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u21 (R u7 Z1122 7) 21),Z2062,Z3052⟩,⟨⟨Z475,Z4047,Z475,Z475⟩,Z1391,(R Z2354 u42 42),Z3335⟩,⟨⟨(R u6 Z635 6),Z4132,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1547,(R Z2483 u108 108),Z3641⟩,⟨Z884,Z1763,Z2681,Z3899⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3991,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1184,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3182 u54 54) u61 61) u64 64)⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,Z1428,Z2385,Z3390⟩,⟨⟨Z686,Z4151,Z686,Z686⟩,Z1576,Z2586,Z3741⟩,⟨Z925,Z1823,Z2699,Z3916⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4011,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1322,(R Z2222 u123 123),(R u128 Z3245 128)⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,Z1483,Z2415,Z3505⟩,⟨(R u71 Z730 71),(R Z1610 u64 64),Z2639,Z3823⟩,⟨Z974,(R u70 Z1944 70),(R Z2853 u117 117),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3944,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,(R u70 Z1951 70),Z2878⟩,⟨⟨(R u71 Z312 71),(R Z4016 u90 90),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1346 u25 25) u59 59),Z2232,(R u128 Z3292 128)⟩,⟨⟨Z574,Z4090,Z574,Z574⟩,Z1492,Z2424,Z3517⟩,⟨Z749,(R u128 Z1623 128),(R Z2646 u123 123),Z3830⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3962,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1071 6),Z2019,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z405 65),Z4034,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1380,(R Z2324 u101 101),(R u128 Z3315 128)⟩,⟨⟨Z612,Z4110,Z612,Z612⟩,(R Z1533 u90 90),(R Z2456 u64 64),Z3593⟩,⟨(R u65 Z832 65),(R u106 Z1727 106),Z2663,Z3875⟩⟩,⟨⟨⟨Z187,Z3980,Z187,Z187⟩,(R u71 Z1153 71),(R u121 (R u106 Z2100 106) 121),(R u128 Z3096 128)⟩,⟨⟨Z487,(R Z4053 u90 90),Z487,Z487⟩,Z1408,(R u106 Z2362 106),Z3353⟩,⟨⟨(R u70 Z661 70),Z4138,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1561,(R u121 Z2529 121),Z3660⟩,⟨Z898,Z1783,Z2686,Z3905⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3998,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1213,(R (R Z2191 u41 41) u59 59),(R u128 Z3200 128)⟩,⟨⟨Z532,Z4071,Z532,Z532⟩,Z1457,Z2394,Z3433⟩,⟨⟨(R u7 Z700 7),Z4157,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1583,(R Z2593 u122 122),Z3761⟩,⟨Z933,(R Z1846 u108 108),Z2796,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3948 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,(R u37 (R u7 Z1971 7) 37),(R (R (R Z2883 u54 54) u55 55) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4020,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1360,Z2242,(R u128 Z3296 128)⟩,⟨⟨(R Z578 u108 108),Z4095,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1497,Z2430,Z3545⟩,⟨Z760,Z1634,Z2651,Z3849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3966,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),Z2033,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z421,Z4039,Z421,Z421⟩,Z1384,(R Z2328 u101 101),Z3319⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,Z1537,(R Z2461 u64 64),Z3614⟩,⟨Z847,Z1742,Z2667,Z3882⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3984 u90 90),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,(R u121 Z2107 121),(R u121 Z3138 121)⟩,⟨⟨Z501,(R Z4057 u90 90),Z501,Z501⟩,Z1419,(R u106 Z2367 106),Z3376⟩,⟨⟨(R u70 Z670 70),Z4143,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1565,Z2570,Z3716⟩,⟨Z903,Z1794,Z2690,Z3909⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4002,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1258 121),(R Z2195 u59 59),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨Z537,Z4076,Z537,Z537⟩,(R Z1476 u85 85),Z2399,Z3439⟩,⟨⟨(R u71 Z717 71),Z4165,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1587,(R (R Z2618 u49 49) u59 59),Z3778⟩,⟨Z942,(R Z1851 u108 108),(R Z2802 u117 117),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,(R u71 Z1993 71),(R u128 Z2890 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4025,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1372 u123 123),(R u37 Z2285 37),(R u128 Z3303 128)⟩,⟨⟨Z584,Z4100,Z584,Z584⟩,Z1511,Z2434,Z3566⟩,⟨Z786,(R u65 Z1670 65),Z2655,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3972,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u21 (R u7 Z1113 7) 21),Z2059,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u106 Z460 106),Z4044,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1388,Z2333,Z3328⟩,⟨⟨(R Z630 u69 69),Z4129,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1541,(R u128 Z2475 128),Z3618⟩,⟨Z870,Z1752,Z2677,Z3886⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3988,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1176,(R u106 Z2152 106),(R Z3155 u117 117)⟩,⟨⟨Z510,(R Z4062 u90 90),Z510,Z510⟩,(R Z1423 u90 90),Z2379,Z3385⟩,⟨⟨(R u70 Z677 70),Z4147,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1572,Z2579,Z3724⟩,⟨Z913,Z1799,Z2694,Z3913⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4008,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u58 Z1287 58),(R (R Z2219 u108 108) u123 123),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z553,Z4081,Z553,Z553⟩,(R Z1480 u85 85),Z2412,Z3462⟩,⟨(R u71 Z726 71),Z1604,Z2626,Z3789⟩,⟨Z961,(R u37 (R Z1874 u5 5) 37),Z2839,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3956,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u53 (R u21 Z1022 21) 53),(R u71 Z2004 71),Z2908⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4030,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1376,Z2305,(R u128 Z3307 128)⟩,⟨⟨(R Z601 u5 5),Z4105,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1523,Z2446,Z3577⟩,⟨(R u21 (R u1 Z804 1) 21),(R Z1687 u101 101),Z2659,Z3866⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,(R u7 Z1127 7),Z2063,(R u58 Z3066 58)⟩,⟨⟨Z478,(R Z4048 u90 90),Z478,Z478⟩,Z1392,(R u106 Z2356 106),Z3337⟩,⟨⟨(R u6 Z647 6),Z4133,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1549,(R u121 Z2516 121),Z3652⟩,⟨(R Z892 u90 90),Z1774,Z2682,Z3900⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3992,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1186,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u128 Z3186 128)⟩,⟨⟨Z521,Z4067,Z521,Z521⟩,(R u21 Z1430 21),Z2386,Z3405⟩,⟨⟨(R u7 Z688 7),Z4152,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1578,(R Z2588 u122 122),Z3742⟩,⟨Z926,Z1824,Z2790,Z3919⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4012,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1330,Z2228,(R u128 Z3246 128)⟩,⟨⟨Z559,Z4086,Z559,Z559⟩,Z1484,Z2419,Z3508⟩,⟨(R u71 Z732 71),(R Z1612 u64 64),(R Z2641 u123 123),Z3826⟩,⟨Z975,(R u70 Z1946 70),(R Z2854 u117 117),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,Z987,(R Z1952 u101 101),(R (R (R Z2880 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z313 71),Z4017,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1348 u25 25) u59 59),Z2233,(R u128 Z3293 128)⟩,⟨⟨(R Z575 u108 108),Z4092,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1493,Z2425,Z3519⟩,⟨Z752,(R u128 Z1626 128),Z2647,Z3831⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3963,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),Z2023,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z408 65),Z4035,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1381,Z2325,(R u128 Z3316 128)⟩,⟨⟨Z613,Z4111,Z613,Z613⟩,Z1534,(R Z2458 u64 64),Z3596⟩,⟨(R u65 Z834 65),(R u106 Z1730 106),Z2664,Z3876⟩⟩,⟨⟨⟨Z188,Z3981,Z188,Z188⟩,(R u71 Z1155 71),(R u121 Z2102 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z490,(R Z4054 u90 90),Z490,Z490⟩,Z1409,Z2363,Z3372⟩,⟨⟨(R u70 Z664 70),Z4139,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1562,(R Z2537 u117 117),Z3670⟩,⟨Z899,Z1784,Z2687,Z3906⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3999,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1214,(R Z2192 u41 41),(R Z3209 u122 122)⟩,⟨⟨Z533,Z4073,Z533,Z533⟩,Z1460,Z2395,Z3434⟩,⟨⟨(R u7 Z703 7),Z4162,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1584,Z2594,Z3762⟩,⟨Z935,(R Z1847 u108 108),Z2797,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,(R u37 (R u7 Z1973 7) 37),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4022,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1365,Z2243,(R u128 Z3297 128)⟩,⟨⟨(R Z579 u108 108),Z4096,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1502,Z2431,Z3546⟩,⟨Z771,Z1640,Z2652,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3967,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),Z2034,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z427,Z4040,Z427,Z427⟩,Z1385,Z2329,Z3320⟩,⟨⟨Z625,Z4125,Z625,Z625⟩,Z1538,(R u128 Z2464 128),Z3615⟩,⟨Z849,Z1746,Z2674,Z3883⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3985,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1170,(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨⟨Z503,(R Z4059 u90 90),Z503,Z503⟩,Z1420,(R u106 Z2368 106),Z3380⟩,⟨⟨(R u70 Z673 70),Z4144,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1566,Z2571,Z3719⟩,⟨Z905,Z1795,Z2691,Z3910⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4003,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1260 121),(R (R Z2196 u41 41) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z550,Z4077,Z550,Z550⟩,Z1477,Z2409,Z3443⟩,⟨⟨(R u71 Z720 71),Z4166,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1589,(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨Z945,(R u53 (R u37 Z1860 37) 53),(R Z2803 u117 117),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,(R u71 Z1994 71),(R u128 Z2894 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4026,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1373 u123 123),(R u37 Z2291 37),(R u128 Z3304 128)⟩,⟨⟨Z590,Z4101,Z590,Z590⟩,Z1516,Z2435,Z3572⟩,⟨Z789,(R u65 Z1676 65),Z2656,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3973,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),Z2060,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z468 u90 90),Z4045,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1389,Z2343,Z3331⟩,⟨⟨(R Z632 u69 69),Z4130,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1543,(R u128 Z2477 128),Z3619⟩,⟨Z875,Z1754,Z2678,Z3895⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3989,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1178,(R u106 Z2161 106),Z3158⟩,⟨⟨Z513,Z4063,Z513,Z513⟩,(R Z1424 u90 90),Z2382,Z3386⟩,⟨⟨(R u70 Z679 70),Z4149,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1573,Z2580,Z3735⟩,⟨Z916,Z1820,Z2697,Z3914⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4009,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u58 Z1289 58),(R (R Z2220 u108 108) u123 123),(R u128 Z3239 128)⟩,⟨⟨Z554,Z4082,Z554,Z554⟩,Z1481,Z2413,Z3472⟩,⟨(R u71 Z727 71),Z1608,Z2627,Z3791⟩,⟨Z972,(R u37 (R u6 Z1909 6) 37),Z2849,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3959,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u21 (R Z1025 u5 5) 21),(R Z2005 u101 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z396 65),Z4031,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1377,Z2306,(R u128 Z3308 128)⟩,⟨⟨(R Z602 u5 5),Z4106,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1528 u90 90),Z2448,Z3578⟩,⟨(R u65 Z821 65),Z1693,Z2660,Z3868⟩⟩,⟨⟨⟨Z161,Z3977,Z161,Z161⟩,(R u71 Z1142 71),(R u121 (R u106 Z2093 106) 121),(R u58 Z3067 58)⟩,⟨⟨Z480,(R Z4049 u90 90),Z480,Z480⟩,Z1393,Z2358,Z3339⟩,⟨⟨(R u6 Z648 6),Z4134,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1550,(R u121 Z2522 121),Z3654⟩,⟨(R Z895 u90 90),Z1777,Z2683,Z3902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3995,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1194,(R (R u106 Z2168 106) u122 122),(R u128 Z3187 128)⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,Z1431,Z2388,Z3424⟩,⟨⟨(R u7 Z691 7),Z4154,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1579,(R Z2589 u122 122),Z3756⟩,⟨Z928,Z1825,Z2791,Z3920⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4013,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1339,Z2229,(R u128 Z3247 128)⟩,⟨⟨Z561,Z4087,Z561,Z561⟩,Z1485,Z2420,Z3510⟩,⟨Z739,(R Z1613 u64 64),(R Z2642 u123 123),Z3827⟩,⟨Z976,(R u70 Z1947 70),(R Z2855 u117 117),Z3938⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1543300 ok1543300)
