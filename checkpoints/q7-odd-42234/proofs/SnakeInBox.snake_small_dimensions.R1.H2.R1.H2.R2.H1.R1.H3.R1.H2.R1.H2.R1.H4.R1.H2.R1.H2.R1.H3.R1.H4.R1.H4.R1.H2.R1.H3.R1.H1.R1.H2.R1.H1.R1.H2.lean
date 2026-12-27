import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1680539 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8855301943827497320592) (lf 1761475) (lf 141304358756543)) (node (node (lf 46732801122323) (lf 16644784248) (lf 46732801122323) (lf 46732801122323)) (lf 104466222637226) (lf 139103053717709) (lf 3424537)) (node (lf 14832607389) (lf 9371810785588751483038) (lf 62129454227497) (lf 3187075)) (node (lf 89464347826477860678582308) (lf 128107668906181) (lf 140203773485263) (lf 12482723857))) (node (node (node (lf 1220741) (lf 131953878499386) (lf 1220741) (lf 1220741)) (lf 105015777091735) (lf 14564384919) (lf 70926889525345)) (node (node (lf 84023517546408279781031942) (lf 15704342630) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723839311901) (lf 140202833862863) (lf 3522869)) (node (lf 8191210140627843104918) (lf 141300197744801) (lf 131407546245323) (lf 12214902838)) (node (lf 102815948431523) (lf 6241755211) (lf 132507192107185) (lf 102264782405656))) (node (node (node (lf 9887797121271134814212) (lf 14631370824) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737953542169) (lf 53332287234073) (lf 141304224751809)) (node (lf 119307817394327) (lf 139101174472861) (lf 106390194929469984315408416) (lf 3162443)) (node (lf 11476967587) (lf 46734143692867) (lf 62129722662989) (lf 16644087928)) (node (lf 11879686309) (lf 6375989323) (lf 843863) (lf 105564391079976))) (node (node (node (lf 270353) (lf 138552693194836) (lf 270353) (lf 270353)) (lf 106115288703129) (lf 999920078253801626) (lf 3547567)) (node (lf 120409073868947) (lf 69823350956087) (lf 128108474179749) (lf 3424613)) (node (lf 99517413531813) (lf 47834058006599) (lf 9298240007368016167084) (lf 1785991)) (node (lf 12819226795) (lf 53331750412361) (lf 1711438235534458940) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 1387139475112755220) (lf 981902380739608722) (lf 140754602934462)) (node (node (lf 46732801187861) (lf 15033221216) (lf 46732801187861) (lf 46732801187861)) (lf 1548349) (lf 9298167940976811344028) (lf 3277083)) (node (lf 6375596055) (lf 35738356228129) (lf 136905372803301) (lf 3416479)) (node (lf 101716168335525) (lf 8560262138234951729288) (lf 1080995317913600174) (lf 14228267092))) (node (node (node (lf 188423) (lf 116561118134336) (lf 188423) (lf 188423)) (lf 104465954168982) (lf 1777753) (lf 70926084087873)) (node (node (lf 118209782145171) (lf 17046683750) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187757) (lf 140202699612367) (lf 3309885)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 130857723322538) (lf 13422862408)) (node (lf 129204361715875) (lf 14027432139) (lf 132507057856689) (lf 117657945423896))) (node (node (node (lf 1679517) (lf 128656283091016) (lf 1679517) (lf 1679517)) (lf 35737953443865) (lf 136904298930391) (lf 141303956250817)) (node (lf 119309428072601) (lf 9298023808194401697964) (lf 8302034753247350751392) (lf 3424597)) (node (lf 29139809902627) (lf 55531042054213) (lf 139104127639781) (lf 11275395112)) (node (lf 15906218149) (lf 14027448523) (lf 13872528070709319761976) (lf 14631108648))) (node (node (node (lf 1450129) (lf 125358687682646) (lf 1450129) (lf 1450129)) (lf 136901614280857) (lf 53332555767837) (lf 3227913)) (node (lf 1286173) (lf 140200686117051) (lf 127558718357668) (lf 3359083)) (node (lf 8412490009117514285188) (lf 963880284776317062) (lf 9298240007367613317292) (lf 1106022)) (node (lf 16040583343) (lf 62128917192777) (lf 14020102025498287898684) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 109963645616186) (lf 1597587) (lf 1597587)) (lf 103915996881045) (lf 1531272257522401300) (lf 70927023841393)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 33539064504349) (lf 69825498701911) (lf 3457321)) (node (lf 12819112095) (lf 96718788228421268288176160) (lf 128108474212521) (lf 3539325)) (node (lf 6789194545579406164104) (lf 120410416455883) (lf 111225898279995991999184976) (lf 1786001))) (node (node (node (lf 1630343) (lf 125357211287616) (lf 1630343) (lf 1630343)) (lf 1515577) (lf 48934106603545) (lf 141304359002305)) (node (node (lf 7896026205551422750854) (lf 136355548954736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665309) (lf 8265145767599913156766) (lf 3473729)) (node (lf 123708011454621) (lf 5033730115) (lf 1941613) (lf 1785861)) (node (lf 1053937981860438178) (lf 14027432133) (lf 9445818464106941382832) (lf 10201382936))) (node (node (node (lf 1302663) (lf 117661971955796) (lf 1302663) (lf 1302663)) (lf 101717107974297) (lf 136903762026697) (lf 9482770504547611443392)) (node (lf 7969822190145161576584) (lf 9298023808193998979228) (lf 9445746396616225063072) (lf 3318163)) (node (lf 55528894308389) (lf 125907840311491) (lf 139104127639725) (lf 12483354682)) (node (lf 7449468971) (lf 13893198023) (lf 136904835801273) (lf 128654135607336))) (node (node (node (lf 10134659219) (lf 136353804124246) (lf 10134659219) (lf 10134659219)) (lf 7084382990303170461848) (lf 139103322218715) (lf 3260685)) (node (lf 10537361557) (lf 105015911309487) (lf 1908841) (lf 3408241)) (node (lf 100617059377319) (lf 99135754527527676485877828) (lf 62129856929839) (lf 16644104312)) (node (lf 35737416605737) (lf 8855378520966094717072) (lf 140754468831420) (lf 138550545711156)))) (node (node (node (node (lf 172037) (lf 123157785346106) (lf 172037) (lf 172037)) (lf 103366241058964) (lf 121510599237829) (lf 70927023743041)) (node (node (lf 7822230218758660702340) (lf 131956697071716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35738221977645) (lf 140202833862875) (lf 3391797)) (node (lf 14966579355) (lf 106115691421873) (lf 1080992018976014504) (lf 1106053)) (node (lf 1400875) (lf 129207314768067) (lf 111225898279995991730552880) (lf 16107044881))) (node (node (node (lf 79791760605864921497911300) (lf 138551351017536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737953558569) (lf 53332287332425) (lf 141304358904001)) (node (node (lf 84628054252200188107210760) (lf 139654620758136) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115557138605) (lf 53332555735073) (lf 3408201)) (node (lf 8265006124671624741008) (lf 13624729795) (lf 59930565189709) (lf 835589)) (node (lf 7315234853) (lf 15906480325) (lf 991287) (lf 139648178307096))) (node (node (node (lf 1695903) (lf 14227914836) (lf 1695903) (lf 1695903)) (lf 101717107875993) (lf 136903761928345) (lf 3416479)) (node (lf 120407194837147) (lf 35738356244511) (lf 1603338648727093284) (lf 3490145)) (node (lf 99517145063587) (lf 7822338331541218279556) (lf 139104396091565) (lf 14228185172)) (node (lf 11879702695) (lf 16040714439) (lf 136904768684216) (lf 100067638165556))) (node (node (node (lf 1237139) (lf 15302606948) (lf 1237139) (lf 1237139)) (lf 1414164371881811994) (lf 139103053766813) (lf 3260687)) (node (lf 12684894365) (lf 140200551866527) (lf 62129454243913) (lf 3539313)) (node (lf 819750800901554310) (lf 128106595147973) (lf 69826438324327) (lf 11275477032)) (node (lf 106114751766697) (lf 1794261) (lf 2089087) (lf 109963377180726))))) (node (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 1482805) (lf 1761427) (lf 140203773386943)) (node (node (lf 29139004497941) (lf 16913219708) (lf 29139004497941) (lf 29139004497941)) (lf 104466222637210) (lf 139103053717661) (lf 3490073)) (node (lf 8117414157133615939732) (lf 9371810785588483047582) (lf 57731139051561) (lf 3219847)) (node (lf 89464347826474012186542088) (lf 128106595131529) (lf 140203773485231) (lf 12885426193))) (node (node (node (lf 1351813) (lf 138550948364346) (lf 1351813) (lf 1351813)) (lf 101717107859607) (lf 122610110881943) (lf 70926889525313)) (node (node (lf 100615985504407) (lf 16107044966) (lf 100615985504407) (lf 100615985504407)) (lf 68723570810925) (lf 140202833862815) (lf 3359035)) (node (lf 1318945) (lf 106115557171377) (lf 131407546245291) (lf 12482723845)) (node (lf 129204227498147) (lf 6241787981) (lf 141303419363561) (lf 105563317338136))) (node (node (node (lf 1417349) (lf 123158724870216) (lf 1417349) (lf 1417349)) (lf 66524816023605) (lf 66526963769369) (lf 141304224686273)) (node (lf 119309428007063) (lf 139100905971885) (lf 123709890961617) (lf 3195211)) (node (lf 11476983971) (lf 46734412128323) (lf 68727060930605) (lf 16912523388)) (node (lf 12685025453) (lf 7449731147) (lf 843831) (lf 109962437656616))) (node (node (node (lf 663569) (lf 139652204838996) (lf 663569) (lf 663569)) (lf 136902151184565) (lf 1810525) (lf 3383707)) (node (lf 837756402579759250) (lf 69823216705591) (lf 130307497435301) (lf 3457381)) (node (lf 125906229469349) (lf 56630687899719) (lf 8855504637150434525356) (lf 15033491552)) (node (lf 16040452267) (lf 62128917192783) (lf 1711438235534327868) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 11363464596172608667668) (lf 1744981) (lf 1153061708313116862)) (node (node (lf 99516071190675) (lf 128657893703776) (lf 99516071190675) (lf 99516071190675)) (lf 35738222026805) (lf 9298167940976811278492) (lf 3326245)) (node (lf 6375858207) (lf 35737953509409) (lf 132506789388489) (lf 3441021)) (node (lf 128105521160359) (lf 8560262142083443769480) (lf 1144046262788145326) (lf 14362001425))) (node (node (node (lf 1122439) (lf 117660629778496) (lf 1122439) (lf 1122439)) (lf 101167352037526) (lf 53332287348821) (lf 141304359002361)) (node (node (lf 118209782210711) (lf 131957099724906) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187741) (lf 140202699612319) (lf 3350935)) (node (lf 53330676293661) (lf 9445602264933595480224) (lf 1071986469458493610) (lf 14228168788)) (node (lf 129205167055019) (lf 13758980293) (lf 9445818464107210014928) (lf 14630977560))) (node (node (node (lf 1679533) (lf 131954818023496) (lf 1679533) (lf 1679533)) (lf 66524816023593) (lf 136903762043081) (lf 141303956119745)) (node (lf 6789122479188201341064) (lf 9298023808194401697948) (lf 9445746397716005191840) (lf 3473749)) (node (lf 55528894275619) (lf 55531042086981) (lf 130307900350669) (lf 12080021511)) (node (lf 15906349229) (lf 14027448519) (lf 141303956185305) (lf 123156577386536))) (node (node (node (lf 1712273) (lf 14362132566) (lf 1712273) (lf 1712273)) (lf 136902151184553) (lf 68725987057741) (lf 3178765)) (node (lf 6241361941) (lf 140200686117047) (lf 129757741613220) (lf 3391851)) (node (lf 8412526040113757855876) (lf 963883583311200390) (lf 1957999) (lf 15704580202)) (node (lf 1450033) (lf 123709085573321) (lf 141304224653533) (lf 12080431156)))) (node (node (node (node (lf 1597603) (lf 116560715481146) (lf 1597603) (lf 1597603)) (lf 103366442524836) (lf 1531274456545656852) (lf 70927023841377)) (node (node (lf 117110136316053) (lf 139653010145376) (lf 117110136316053) (lf 117110136316053)) (lf 68723570860085) (lf 53332690001951) (lf 3309867)) (node (lf 14966595743) (lf 96718788228421268019740704) (lf 136905372803273) (lf 3383707)) (node (lf 8560118005452542083208) (lf 129206375243971) (lf 111225898279995991999184944) (lf 15033573472))) (node (node (node (lf 40134926082057) (lf 12885737536) (lf 40134926082057) (lf 40134926082057)) (lf 35737953558581) (lf 53332287348809) (lf 141304358969585)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 9371954918371161129118) (lf 3522881)) (node (lf 7084274890716363292816) (lf 13356277955) (lf 62129722712165) (lf 1785989)) (node (lf 1053944579064430763) (lf 14832771277) (lf 9445818463007429755056) (lf 128653061865496))) (node (node (node (lf 1433735) (lf 14631469140) (lf 1433735) (lf 1433735)) (lf 136901614297269) (lf 136903762026649) (lf 3162371)) (node (lf 7969822190145161560200) (lf 1564735) (lf 1876069) (lf 3408225)) (node (lf 55528894341157) (lf 125907840344261) (lf 139104396091621) (lf 12885426183)) (node (lf 4228243495) (lf 14966972619) (lf 140754200363224) (lf 131952670539816))) (node (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 9150449853405299277976) (lf 123709890977949) (lf 3293453)) (node (lf 12684861595) (lf 105015911309471) (lf 62129454243941) (lf 3441009)) (node (lf 100617059360931) (lf 99135754527523827993837576) (lf 69826572574823) (lf 16912539772)) (node (lf 62126769446957) (lf 8855446076609906966672) (lf 140754468700348) (lf 139650057355316)))) (node (node (node (node (lf 303109) (lf 125356808634426) (lf 303109) (lf 303109)) (lf 846777897163456660) (lf 990910679573102740) (lf 70927023611969)) (node (node (lf 7822230220957683957892) (lf 136354743648356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738221977629) (lf 123710025195679) (lf 3424565)) (node (lf 12819095703) (lf 106115691389105) (lf 1630363545496281162) (lf 10201636888)) (node (lf 58827831877675) (lf 981897982156300482) (lf 111225898279994892218925104) (lf 92369177608216))) (node (node (node (lf 6198790635083801870468) (lf 139650862661696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737953558553) (lf 66526963769429) (lf 141304358772929)) (node (node (lf 84628054252200188107194376) (lf 139654889193596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557138589) (lf 106390194929471084095537232) (lf 3424585)) (node (lf 1335331) (lf 1630403) (lf 68726792478797) (lf 1089638)) (node (lf 11611234469) (lf 15906611405) (lf 1040487) (lf 98967321215016))) (node (node (node (lf 1695919) (lf 128657088397396) (lf 1695919) (lf 1695919)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3449251)) (node (lf 102814874558611) (lf 69823350956091) (lf 13134568226422339960868) (lf 3514795)) (node (lf 125905424130211) (lf 8412670170696942895236) (lf 139104127590605) (lf 14362001415)) (node (lf 12819243183) (lf 16040845519) (lf 1153058409375531192) (lf 102266661453876))) (node (node (node (lf 1269907) (lf 1785958) (lf 1269907) (lf 1269907)) (lf 1414163272302936090) (lf 139103322218709) (lf 3211543)) (node (lf 14832378013) (lf 140200551833775) (lf 62129454243881) (lf 3252619)) (node (lf 1384489) (lf 128107132035271) (lf 140203907735787) (lf 12080021521)) (node (lf 132504104607913) (lf 1745091) (lf 14093889002892771967038) (lf 116560447045686))))) (node (node (node (node (node (lf 1335429) (lf 12214648886) (lf 1335429) (lf 1335429)) (lf 1387141674337476644) (lf 1794243) (lf 140754603065566)) (node (node (lf 46731190542357) (lf 17047437438) (lf 46731190542357) (lf 46731190542357)) (lf 103366643761306) (lf 9298167940976811344076) (lf 3522841)) (node (lf 6375612447) (lf 9371806279240076607646) (lf 66528037642281) (lf 3375485)) (node (lf 89464347826477860678582280) (lf 7969930299079227113608) (lf 1144046262788374734) (lf 13422960712))) (node (node (node (lf 1613957) (lf 139650460008506) (lf 1613957) (lf 1613957)) (lf 105015642742935) (lf 14967038103) (lf 70926889394241)) (node (node (lf 118209782161559) (lf 16643981414) (lf 118209782161559) (lf 118209782161559)) (lf 95509714830349899919622172) (lf 122610245099727) (lf 3391803)) (node (lf 53328528793625) (lf 106115557171361) (lf 131407411765419) (lf 12483338298)) (node (lf 129205167038635) (lf 6241755205) (lf 132507192074449) (lf 109961363914776))) (node (node (node (lf 1679493) (lf 125357748158536) (lf 1679493) (lf 1679493)) (lf 31339638497305) (lf 136903762043093) (lf 141304224555201)) (node (lf 119307817394325) (lf 139100905971869) (lf 123709890961569) (lf 3342667)) (node (lf 93469629776035) (lf 55531042021443) (lf 132507057873125) (lf 17046741118)) (node (lf 15906250925) (lf 6375989319) (lf 712759) (lf 116559507521576))) (node (node (node (lf 1187977) (lf 14631485526) (lf 1187977) (lf 1187977)) (lf 101716973658265) (lf 53332555767885) (lf 3178761)) (node (lf 981871590655615122) (lf 106115691405495) (lf 129757943210180) (lf 3506533)) (node (lf 125906229502117) (lf 118211393167559) (lf 9298240007368015970476) (lf 15301927012)) (node (lf 12819226791) (lf 53331750395977) (lf 14020102025498287898684) (lf 14631206964)))) (node (node (node (node (lf 1597575) (lf 139650191573046) (lf 1597575) (lf 1597575)) (lf 103916265447589) (lf 1531274456747122756) (lf 140203706269886)) (node (node (lf 99516339626131) (lf 131956428636256) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311931) (lf 1826911) (lf 3408169)) (node (lf 10805829787) (lf 96718788228421268288241712) (lf 136904835899593) (lf 3473789)) (node (lf 101716705222821) (lf 8560262142083443753096) (lf 1974385) (lf 14362484822))) (node (node (node (lf 1237127) (lf 14631305280) (lf 1237127) (lf 1237127)) (lf 855785096552431766) (lf 48934106603593) (lf 141304359002353)) (node (node (lf 6715326495144419672198) (lf 138554169589866) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139101174472891) (lf 140202699579599) (lf 3408193)) (node (lf 53330676293657) (lf 9445602264933327044768) (lf 129758144315562) (lf 14362001413)) (node (lf 129205167022243) (lf 14832738507) (lf 9445818464107210014896) (lf 123155503644696))) (node (node (node (lf 918828892453732484) (lf 138551887888456) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288719541) (lf 136903762043033) (lf 9482770506747171700928)) (node (lf 7969714099905612644488) (lf 9298023808194401632412) (lf 9445746397716005126304) (lf 3490133)) (node (lf 29140078370853) (lf 97926681079912863791333380) (lf 130307900350637) (lf 12080701492)) (node (lf 3288719403) (lf 14966989007) (lf 141303956185273) (lf 125355600674856))) (node (node (node (lf 1543675923) (lf 128657222615126) (lf 1543675923) (lf 1543675923)) (lf 136902151184537) (lf 68725718556749) (lf 3195149)) (node (lf 6241624093) (lf 140200686117039) (lf 1062977070777794724) (lf 3457387)) (node (lf 56628540153895) (lf 1646665) (lf 62129856929895) (lf 16107044871)) (node (lf 35737416622121) (lf 132506252353737) (lf 139104127525053) (lf 128654940913716)))) (node (node (node (node (lf 873787397950718084) (lf 117660227125306) (lf 873787397950718084) (lf 873787397950718084)) (lf 103366442524820) (lf 12544200349672429617172) (lf 70927023841345)) (node (node (lf 117110136348821) (lf 15301656676) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860077) (lf 69825498701855) (lf 3211569)) (node (lf 10671579287) (lf 96718788228420168508112928) (lf 136905372803241) (lf 3441023)) (node (lf 8560118009301034123400) (lf 129207314784459) (lf 111225344864161882050265136) (lf 835601))) (node (node (node (lf 79790579942186610048679940) (lf 128655746220096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 31339772813353) (lf 66526963769431) (lf 141304358969569)) (node (node (lf 48930482233365) (lf 139654083887216) (lf 48930482233365) (lf 48930482233365)) (lf 139100906021037) (lf 9371954918370892693662) (lf 3547567)) (node (lf 8264866511433774596240) (lf 13624713411) (lf 68727060930667) (lf 15033475168)) (node (lf 4094042157) (lf 15906513101) (lf 991335) (lf 131951596797976))) (node (node (node (lf 1695879) (lf 123159530176596) (lf 1695879) (lf 1695879)) (lf 106115288719529) (lf 136904298930377) (lf 3195139)) (node (lf 1269787) (lf 35738356244535) (lf 1603340847951945796) (lf 3440993)) (node (lf 88253503491431971867082756) (lf 125908377215173) (lf 132507057823917) (lf 12886007872)) (node (lf 7449600047) (lf 16040714443) (lf 140754200363192) (lf 138549740404776))) (node (node (node (lf 1220755) (lf 139652339056726) (lf 1220755) (lf 1220755)) (lf 1531963) (lf 139103053766869) (lf 3162383)) (node (lf 14832345243) (lf 140200551866551) (lf 57731273498697) (lf 3457393)) (node (lf 783718705347707014) (lf 99135754527527676485877768) (lf 62129856897103) (lf 17046757502)) (node (lf 62126769446953) (lf 8855446076609772716176) (lf 139104060407996) (lf 102266795671606)))) (node (node (node (node (lf 565253) (lf 12483084346) (lf 565253) (lf 565253)) (lf 1499191) (lf 1761367) (lf 70926889590897)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 68723839311925) (lf 123710025162959) (lf 3473717)) (node (lf 14966579351) (lf 106115691389089) (lf 1630363545496281130) (lf 11275378728)) (node (lf 58827831894059) (lf 1053955576194228418) (lf 132507192107241) (lf 98966247473176))) (node (node (node (lf 7379382255801213173892) (lf 116561655005256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339772715033) (lf 53332287332377) (lf 141304224751857)) (node (lf 119307280507029) (lf 139101174472885) (lf 106390194929471084095537184) (lf 3457353)) (node (lf 2885984291) (lf 1663171) (lf 68726792478765) (lf 15704563818)) (node (lf 12684992683) (lf 8707854109071898132676) (lf 1040471) (lf 100066832859176))) (node (node (node (lf 927837191354318982) (lf 131955623329876) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614297241) (lf 14832853147) (lf 3482023)) (node (lf 120409073885339) (lf 35738356211759) (lf 130307766132933) (lf 3375461)) (node (lf 99517413499043) (lf 8412670172895966150788) (lf 139104127590573) (lf 14362402902)) (node (lf 16040468655) (lf 8781650092566125297862) (lf 2072701) (lf 105565196386356))) (node (node (node (lf 1220629) (lf 15705260138) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 139103322218701) (lf 3277079)) (node (lf 12684861589) (lf 140200551833759) (lf 57731273269289) (lf 3424633)) (node (lf 31339370061861) (lf 119311039013061) (lf 140203907735759) (lf 12080783412)) (node (lf 7084346957107568115856) (lf 1745043) (lf 141304358887647) (lf 117659958689846))))) (node (node (node (node (node (lf 1597573) (lf 131953610063926) (lf 1597573) (lf 1597573)) (lf 1387141674337476628) (lf 1794195) (lf 140754603065534)) (node (node (lf 46732801155093) (lf 125359358771296) (lf 46732801155093) (lf 46732801155093)) (lf 104466155389082) (lf 8265136760400524181660) (lf 3195163)) (node (lf 4228112411) (lf 1581121) (lf 62129453998121) (lf 3391869)) (node (lf 89464347826477860678565896) (lf 8560226109437932765320) (lf 1144046262788374702) (lf 14227767313))) (node (node (node (lf 73735) (lf 109964048269376) (lf 73735) (lf 73735)) (lf 104465954168998) (lf 999917878962077846) (lf 70926621089889)) (node (node (lf 100615985488019) (lf 16912449638) (lf 100615985488019) (lf 100615985488019)) (lf 106115557187765) (lf 140202699612375) (lf 3522875)) (node (lf 53330676293663) (lf 9445602264933595545776) (lf 130857723322570) (lf 12885991488)) (node (lf 102816082649251) (lf 7315628109) (lf 132507057856721) (lf 116558433779736))) (node (node (node (lf 1417373) (lf 13422608456) (lf 1417373) (lf 1417373)) (lf 66524279119913) (lf 123709622509769) (lf 141303956250849)) (node (lf 119307280490633) (lf 7084401006900703232156) (lf 9445746397716005191888) (lf 3391829)) (node (lf 1351717) (lf 46734412161093) (lf 139104396091627) (lf 10201653272)) (node (lf 12684992677) (lf 7449862223) (lf 2039929) (lf 117659019165736))) (node (node (node (lf 1319057) (lf 123159664394326) (lf 1319057) (lf 1319057)) (lf 136901614280873) (lf 68725987057749) (lf 3211529)) (node (lf 981886983952621714) (lf 106115691405487) (lf 129757943210148) (lf 3539301)) (node (lf 6641602578041397330052) (lf 927851487757353094) (lf 9298226494919463764140) (lf 835591)) (node (lf 16040452263) (lf 62128917192781) (lf 1711436585126035516) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 101716973625493) (lf 1531274456747122708) (lf 2105473)) (node (node (lf 117110136283283) (lf 136354475212896) (lf 117110136283283) (lf 117110136283283)) (lf 33539064504365) (lf 53332690001999) (lf 3424553)) (node (lf 10805829783) (lf 96718788228421268288241696) (lf 136904835899561) (lf 3506557)) (node (lf 128105521160357) (lf 1486230763086635074) (lf 62129856946257) (lf 1785873))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (lf 104465886920854) (lf 66526426882133) (lf 141304359002337)) (node (node (lf 7895918115861830975622) (lf 139653681234026) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399665325) (lf 140202699579551) (lf 3440961)) (node (lf 123705863938201) (lf 9445602263833815416992) (lf 130857655943338) (lf 14362386518)) (node (lf 837765199746654370) (lf 15906480331) (lf 9445818464107209818288) (lf 125354526933016))) (node (node (node (lf 9961593105864873607174) (lf 139651399532616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101717107974313) (lf 136904298930389) (lf 9482770506746634698944)) (node (lf 7969822186296669536392) (lf 9298010295745849426076) (lf 9445746397715736690848) (lf 3539285)) (node (lf 55528357437477) (lf 125907571876035) (lf 139104127639757) (lf 12214919222)) (node (lf 4228243499) (lf 16040730831) (lf 141303956054201) (lf 11275124776))) (node (node (node (lf 1812111379) (lf 131955757547606) (lf 1812111379) (lf 1812111379)) (lf 136901614182553) (lf 123709890977997) (lf 3244301)) (node (lf 10805813403) (lf 140200686117023) (lf 61029808136231) (lf 3285391)) (node (lf 100616656707747) (lf 40136939708425) (lf 62129856929871) (lf 16107233392)) (node (lf 62126769446959) (lf 8265082710607389065360) (lf 140754468831452) (lf 131953475846196)))) (node (node (node (node (lf 73733) (lf 14631256122) (lf 73733) (lf 73733)) (lf 101167217803412) (lf 14564368581) (lf 70927023743073)) (node (node (lf 7822122132367603810436) (lf 128658162139236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570860061) (lf 123710025195727) (lf 3375413)) (node (lf 12819095707) (lf 106115691421881) (lf 136904835670185) (lf 3473791)) (node (lf 8560118009301034107016) (lf 129207314800843) (lf 111225898279995991998988336) (lf 1187942))) (node (node (node (lf 79791760533807327459983364) (lf 131954281152576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 31339772813337) (lf 53332287348761) (lf 141304358969537)) (node (node (lf 84628054252200188107210772) (lf 138555109113976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139100906021021) (lf 1843297) (lf 3178821)) (node (lf 8265006124671624773776) (lf 1614019) (lf 68726792478821) (lf 15301910628)) (node (lf 4094009381) (lf 14832738501) (lf 991319) (lf 138548666662936))) (node (node (node (lf 1433759) (lf 125358553464916) (lf 1433759) (lf 1433759)) (lf 136902151184567) (lf 136904298930329) (lf 3219847)) (node (lf 1270031589472165906) (lf 35738356244527) (lf 1603340847951945764) (lf 3473761)) (node (lf 95119098552483) (lf 125908377247941) (lf 139104396091597) (lf 13422878792)) (node (lf 11879702699) (lf 14966972615) (lf 140754200232120) (lf 139649252048936))) (node (node (node (lf 10403111059) (lf 15034171488) (lf 10403111059) (lf 10403111059)) (lf 1414164371881812010) (lf 139103053766861) (lf 3211535)) (node (lf 10805813397) (lf 140200551866543) (lf 57731273498665) (lf 3482023)) (node (lf 819750800968704134) (lf 99135754527527676485861384) (lf 62129856897071) (lf 10201735192)) (node (lf 91880723694654925561987088) (lf 1761493) (lf 1153060608667254972) (lf 105565330604086)))) (node (node (node (node (lf 1122437) (lf 128655343566906) (lf 1122437) (lf 1122437)) (lf 105015777091751) (lf 14967054551) (lf 70926889590881)) (node (node (lf 47832447000599) (lf 139653278580836) (lf 47832447000599) (lf 47832447000599)) (lf 68723839311917) (lf 140202833862871) (lf 3506485)) (node (lf 14966841503) (lf 141300197744825) (lf 1630362445917274154) (lf 12080685108)) (node (lf 10994736874783114616866) (lf 5167996997) (lf 132507192107217) (lf 100065759117336))) (node (node (node (lf 7379454313395251101828) (lf 117661166649416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737953542185) (lf 48933972287513) (lf 141304224751841)) (node (lf 101715631349911) (lf 139101174472877) (lf 106390194929471083827036192) (lf 3490121)) (node (lf 11208532131) (lf 1613893) (lf 68727060930661) (lf 16107217008)) (node (lf 15906218155) (lf 6376005711) (lf 1040439) (lf 102265856147496))) (node (node (node (lf 139273) (lf 136353669906516) (lf 139273) (lf 139273)) (lf 106115288703145) (lf 14967070875) (lf 3514795)) (node (lf 120409073901723) (lf 35738356211743) (lf 130307766132901) (lf 3391845)) (node (lf 125906229436579) (lf 8412670172896167501956) (lf 9298240007368016167116) (lf 1785863)) (node (lf 11745452199) (lf 1712209) (lf 1711438235534458972) (lf 109963242962996))) (node (node (node (lf 29138736029715) (lf 16107913328) (lf 29138736029715) (lf 29138736029715)) (lf 105015911211163) (lf 139103322218653) (lf 3408153)) (node (lf 14832345237) (lf 7084410014100092207262) (lf 62129454227529) (lf 3449251)) (node (lf 26940786647049) (lf 128107132035269) (lf 140203907735727) (lf 12215001142)) (node (lf 8855234388183685070992) (lf 1794263) (lf 141304358887615) (lf 14631223350))))))
set_option maxRecDepth 524288 in
private def p1680539 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2417f81db0b5e14c450bc879142b1f24503823f046a1fda508c5a7141f0fbc1d985ee86330bb415f82c10632017438c894f009a17bc1d985ae93ff017446e89fe94130bf44ffc4af0c11234e31686b30b3a175411885310512234c27a8349137a135437186f70d3a081c043879b04b6170c3cf48d38d66155c2bf857d0af61ca43ab894f01e6234c420489b93fe282450786b30b3a28442e9844510d627fc504889b141e1acc508859d0ba61114228883f0baa08c4298828909ea281c3e3825b1427170c3fe4a0782a2281c4e64a1187ee21c2507c57f0afa21443ac885900ba12bc30482fd141b170c3fd4a098af615fc2be8a090eb21cac3598557129e03cc42988d391a6282e230833d073928261fc87018b8221ea33ac7010ce9281e47d8204940b0cd41ce4a0391021144420489b93fe226c44a88570d6616742e984451403170443449ff8c5a18cc45b4909881a242426c49fd85ea08ba4fdc4f306920dc4481840c93f318ac30249f78a6e177a2cdc1f50b351e5e27984d48f1b1e5c3c649f58a7e0d244f9c5df13e3252c20646c98dfe1b2232cc5910cb21bc24f7c90909a927b645e84d68dc31bfc37046818dfe1a023c6c78d13d70ffc3c849e98c6e175a35dc6ff0d75279e29f899093cb0d2420a46b193be1ac24dfc433137d278e169822693c30a742f149df8dee1bd24eec43313b70d8c1f4837093b31b34482c905040d1026007801308111b6e31889648db31b6c36c49d78a6a177a4eac53309ad1c1e14985e28cb3196438385de93a7248436949d184ba03424e7c2d30b2615ac30349cd82a2135a4e5c44d12b1272622585d8938f10f44e2c12d0979270e0438208938310e44dfc3e9097526f60a8820511f6122a0c2c1f5030926ee0fa8592937318842ef49b7869210324dac40701c5196e32d86c9081d26ce13385d4936311c42f949af8c5a17c2359c62d0bdd198633086b2935b119c207894b0bcd26ae1f486210b3522f645e86e09353094c10949a787d216424d2c62907d2166a4d1c5370bc114e629c834b09a9268603e82168f2f17043cb499f8c5617ba32ac7030ca919de33b804e933b049c16f83129337021c208499985160c3a335c66b0081265e2f189958e16196c34d82069327021c2074991869213524c7c087040d26361a4898b89aa2626484840c930f23ec26b46c18e021b02165c33507560d72164c2cb008e0b224c2c13f0446085a4c1c5f30be2120c4a7490f8582243a4bfc97f130311f42ad85ee92ff24942f785f108fe243a4bec6050c120bbc47245678776013423f856692f70edc1ac4979910e1124434497792ee210c224883e92ef112c22a886692eb0edc1ae497390d213cc43547858f0a1f4c3e184f90f9d1e163c2850709fa228a3c2c84b09f6211a3bcc7790afa01743a4875d0ed2112c27e87568ef31de43c6844b0f0a13f43cb497192da15642ab88d1009a25be16085f292db17bc2f882bf11a125ae1228033017525a64b388470a061f3a4b3c4f509ee1f0a468c47911a12596175860892c70af410a493981f60eec49c46bd82de08aa24ec6f70d790d9624e8365084d258629884e492bf071c026495d84d217524adc57b11c5256613485d692af07d40c34935854e084a495c92b126925064a084148d8f1b1c38486d2926b24d4396495584a617624a9c2bd0be51a3e37f868e92a325342f1494f8aae24e24a6c8bd0d35252e45e86c892930b94114494785ea0a0a4a2c6990cfd244630389110c11250e0f2805c92831b24260865b0da924fe12985d6927b1a64356493b84c6175a34cc7090d311b7e38486de9273156402646838db61a0a49bc5130ba51bf637e86ff0d5d24d61ff87309267145c47f4931893e1822343c7030d0d24be29f84f309ad1a4615982828cbb1a44186865d0d6124b600e8019082124ae2e087389253094c1144927851a178a0c1c69d0306197434849258aba0132491c26b0ba924863848706923f112432585d2923b11142eb491b84ae0bac1144919889218d424f84cf084e10041e585d306f60d9a48bc4450ba5245613185d49227112c2e948c785d2231a350c6610d412446257857f00b9243e15f804c8cbf197c366490d8c82175a485c41112131b8c37b86ca920f1b34482c6db0d3d240e35c89018e121b1a47fc2670bb123f626c88fb91aa1a72351c2570ba9198e33186a291f3006c00c820891ef095c2eb46bf8cbe1afa47ac5490be123ce22885d291e3094c11548ef8c8e174a476c2930409122e1a484d8875b040424583ad077614b246fc63508ae175a35bc3ad11bd0d36198839f071e0d3436087010d6d155627484e70772155402648eb89d2139c1dc835891cb0f6447248e9835a14ba473c5330a391c4e29b851a8dd31c4c37448e583d20172471c6330c0923862b6888891bf0ebc2f748dd85f20bdc02e48db8afa18b430248d98f5a021c3f348d7828e13aa46ac65d0dc5234e25584a900b9194e00081530ca5234623b804c919f0adc2a848cd8a5214bc0e583af009919de33b866d8082195e32b866c91970004329c0410ca61c0433548c98c56181a2a8c5510a9e0132463c2a70505231629f88c3853a1782460c349108522fe33b804e917b196c385443b866a149a21ac40108060052217c8bd085e214421a8854885f10ec2178866917b217c438842b111d) (ReplayFast.packedGroup 6 0x52345c6ab0d15013e377804e8ce31bbc33846698df619a2352c7030d851a1638486a48cf31ad4353466f8d6a1a12027c679009d010633780408ce319c402049758a0626f233ac4f51319019e033867492e313e44f34935806225f2321c64312e11c66310871891cb09bc506434d89ee27320aac01b02a9028601480a0806f00741a64017802e00da01ac017006900e600b803887eb190450743f384c624d2012c02512f50fc6012897486d700c41b5436980620da21b3c03106cd0d6e012835a807f00ac01f406b80d60fd21f7c06b07dd07fe03583f2813301ac1f840218042026204bc021012d026e010809a80d301a40ff41fd80d207f2099c067026504e60338138807700ac01d403d805600f209ac06702690d6601888e4815b00b405640af805a02ba0bbc02f02ed02c601680b0840300941ac416b80d20802011c02302d504de033813682f300bc0bc4175805e05d21aec02506b90d7e012835e82d3008c0b441678046059a502c3ab14090b2e01282ca942b143c2ec415982b205840d84a11825a0904187496780960b4242fc3970a59095612a82e50ff60ba442f4939872e149a2d8c3db079a16c22d6c5ad079e16ca37bc39707b91bb637b86ec8dff09ac3c4469b8dfe1a6a375c7090dd51bd608c82828ceb17c449c85f28b7319d40274561837e06c212ac2550ff615842dc46d181d6081a339c0410da219ca34ac5350bc1158612a87fb0ac217144284655897e1bd437b86d68ac309543fd885f0caa158232bc9670b21195612a87fb0c6e217a000c655000107de0fb80410cae1a52507c2ad0be1283628b84590bb527ae0a18280931717143fd485f8b7e218a2dcc5b910bd260e0d68280929314d442d45618ac21822090c0df02411e2628785d484ab1d643c482551292089c42c898310be05c44c589ea93ff1704428498b8c6e262a4f5c5bb10c5262e303860907b6047402e49838b6a21624b4c59312cf17844a2c9210de1250e143828101e623322b0c4a710a5157e2af804b0ac124de28089ba923324642df85c510e924663fe85bd1019244645485bd10d5241602480470ac523ae24184810099237623e847f0099234e024804b058d226e31985d28e330fa42b684f90a6a1642366c42b0819167e10b821301fa025a21ac81f051a20d218cc8eb004a13a218bc62513c1010e1ff87610085011628a89b280871b344f5863312220ffc43d863313d60c5c366804307fe01142bf81db05f6181424f8a1d063228442d7853109e2170c3ec87210ff220044a782c50be6260c23187fb069210e44c543198a1221e2022c9eb0d9a18cc18b805d095e0bbc17e81110236181448c859f08020d9c213844d008a10d42848318886b18cc021843513d6175413889370aa60c6221ac5150baa099c38f87e9086a154c0ad84e6808b18cc1ff8043008a14542ea82670fc9011636689eb00ba12bc08d8633062e10041b38427089a10a41fb811112320bf417788dd008a283442c404593d618cc18b83ff0d9a0174257860512b6226c469896902ee167c482859d135e04042438045009610d40d98719028924164b486330baa09c44828937935e16cc16181fc920b17b42ab848701fe086438cc14712120d2438c8846913718cc44d48d38c66118c44dc6b30be616742ea8271058a1ccc4a747198b861fe218cc8030b862252021c3ff040618cc18b83191136002c00687190eca14242a985d50ba617bc4d78445089204044bd8043056a121c27683b302ce06342d9489b8d9a27ac319891106321b34319831713d6237402189af0aa621e220cc02f12850c661fb86cd0c660c5c4f583190a6226bc20c804286331b3431989eb0632106620c86e38afe0bdc30344198ec227fa18cc633062e226c0218319085211342f9851508c61754118826b08311b3625688da8833214c20c8841069213d4206881d0f6220cc36680870516241220cc4190692210220cc4d50dc61bdc3658415010e1eaa18cc633062e010c4d785530a6227ac4b4831911a6182446d877912d20bbc17e8418863315fc18c860691a712bc2568778913718cc18b8043135e154c29889eb0ba613c428a859d0c0a181c25384ad095e1de418cc2ed05f60c6420cca15102e0a2c4164319903620c41458a16862f112c49b404387fe226c2f6810111a618cc4f583190afa15fc14483170096010c0e382bf141e00343b489450eca142427685d3083225ea4a2c9671289283e02e84af0c12044408d891907ee121a4a2c75514361d5a18bc89b0202234c18c857f0afa080c4f582c7062e12bc3bcc76100b913b628484ec862f18cc4f5857d0afe0a2420e86090db60c5c17785d70baa01743bc84450a121d5c3a787490eb21d9411a89bc913718cc4f583190d66154c2ce85d3089a226a469c63313d60c642be82030a2a17542e9826b04de112c224859f128a17b42a9889b87fe171c2ee889b10f2234c43d49458bde16cc08081c3058d167e2cf8a0e86330a244f586330c0a181c24f84ad095e0c6450c85d50ba610a4222844d0896251412d82ff03b628762d685b10aae0fba4a2c231040609c417d805d0eaa1d5c3b187490eb21d1c019812d010e02ec4a28206943318cc4f586070c0a12b42578319093e129c14484f10a12144c28a8a1114320bec02e87550eae1d9450dc749047e26f41fb87589433)) (q (ReplayFast.packedGroup 6 0x181a55cc17503ce2ae2566c12d016d2b2e3168608959318dc2ea4ac788ce1032562c6410ba92aa62c084a90c19168e30685a30c111c0e5548702958707940ba472f8b821cba560c1f5053a25a255fc9210d5918e631c82eb0c0d2af6159821894d307d42ccc3e90b3100d6534803495771ab449089e09573077c2944ab783d20c0a55ac1ab05ee0a1a4ccc23305aa2662559c29d010e119c21e8a449197123c46549d9810e10c44ec89929563175c2e9850f04e12abe311853f0bd1279621f89e48413021c1044aad88aa174a555c6490a26176a511c151144529be4ca85e085470a8c5374a3786922a2a1e1c3c306630cc41c742d983ba01a2015c2d9146d001e3178604800b1264304400380060014003802a955316d435343778942236a104c15106ee0822553c44d154b09bc2eb4aa382da060232dc65b0de51d0e0fa87429543054428081f508f61abc1864a9f81a6033c0878136953b04b44c986c78d8e12f254dc5c30d4d274e14e84c113a617a254cc5170bb12a5e2e086a6952b15342a5804c952709a4548c09304292a3e289838c87970cec1e5836a951b0b0c162804c92bf17c42f784e70202257a545c431010e2764208433386660daa544c3f911092a1e21889928ac30a0c14281e10ac12a160b184e69507054423d4a81926e29de36f86f085430a84094831488f71b8426b432588f617bc2f981cb14ee01341da84c709a20c94089813294ef03e407e8a768f270bd414046538f26002c00487088297052c3294a7f84a6089a53ec637145129ee31d893094f30454056410b821622fa03fc07f040d26de32489b691bb002c006802c8f23113c47b473388e21e4439988dc8cf319e4388498f8482263a53bc63f08f6106c26884cb079a0ec42e9837f013129d60e582c693ab14044ea4a2d88fe17ca4eac15113a90afe125847f057d24962ad8924857f092c51582bf11b915061a58541145929ce29984d494e31d1443c4a6f8a861782536c249025a0c4a52ac2db14a929ae1b1837094d319a40204105897604142604a41828e2902533c4590e7d29961f487c294c7139c275850d040125364a6870694c309144c7497d80c625f252fc24114912746052844d13a1281e1458a0694bb0a241034a5b8516284252cc03306e50e8e25f83a309791b460b9822685230a44368436187c20d841ba4a57851a2956096830e8efb1df4004800d00161ad2529c46710a529460058702949f1c3c36c84bc936f142435148cb87c212fa147c205051e052446546a58102103a000c5b9000222fa042c08501750d0e2f985f10aba2342000c66b0686000225cc38f0d4a22fa232c46514410dde34f86830cbe1a7424e8087087a00cc1a489b712d612e41bb4a4d828606ba525c96f0aa225b2524c28b147528f622c8a3c948f20ec16a880c948b27642074a43889a26b21a1c3430819290619f84ea947f10ac20744db8692136a51ec50d0ba525be23c896e945309b45144a3b810e284451cc93d040d28de1458127061d28d60068009005d28ce03780d6946315342754a2f80660dda516c15109b528ae2a885f0945311342eb446588d211943364a2786922896364840c9447140c2454a21887a264a50fc7950ece19da50ec5131169059e27484e50392059a50dc0a504510a3e147814d040928660fa8736942f209c12b87f8941f04042434a0d941a21542168842941b10ac219883c940f07d411f830c93cf143442349bd88a626b612e85d6931b114c4c647798f221de24c6c26d0bad1a1e12e85d4849717bc2f982c10aa1091e34388be8487091c12582430f75091e3e082470fb91d1614587448923221443b849110c925fe1e683d70715250e0d6894292fb0f9c1f1867692f7044c09a48e183c6079c0a248c580b60f4c297873d035d22ae3da87b10e321e923bac3d706d51dce2df87718b762012171c2db05c61fda3b7c56d0a351dae29b84d48ec31d84455853711311da645485c3101912d602a805109691d9608e80ae80cb2384445403d80ca00f23b1c7630f7a08ec3cd4763849208e43cf47618a6a14fc44b475d8a7e21e23acc8030e921f623abc8170bc20a4c3f247558e0e177c29f87e88ea30a4c29f8749129a17823a7c04901c51d36293873d0ad11d260a888ec8e8f085c10a81c702d11d1611f815104091d0e16a823906191d06228873f8a1a176239ec527037e14ba39bc12d04920c5239ac4f7140d1cae21589ac8e5319144bf47278c46231200ac73f00291c96397875c8e431cac3ac471f8e4e1d5238ec7210e9d1c6e3a187568e131cd43a847038e821d3237dc7450e911bbe39e87468d871ca438446b58e3e1c0a355c71b0df51a9e39d86ee80bf1cdc361405d8e3a1ad201fc7250d5500ae39986a6803f007c015403d803e00fa01dc01f007500e600f803c802f017c00b403580be00d2013c05f0071005e0138016806b009c01a4039804e00e2006c00d00b9002e005805c8013002402e40158ede00523aec75d00291d663ac80148eab1d5400a474f8e9e00523abc77300291d463b180148e9b1dc400a47498eea00523a3c76b00291c263ab80148e071d3400a46fb8e8e0052377c76900291b0e3b280148d6b1d2400a46ab8ea20052353c7610029014e029801480a3014400a403180620052017c02f002900ae015801480ab015400a402d805a) (q (ReplayFast.packedGroup 6 0x1e344924a4b8f1a292a515c78d1455257e3c6895e864b1e3419243438f1a0d0a51ac78d146925b63c6896c84971e3412549438f1a250a005c78d001500263c68008801b1e3400648eb8f1a23aa2b3c78d0acd243e3c6890e8e531e3439449358f1a24d2468c78d11a1190e3c68642919f1e3446745558f1a155201dc78d007500e63c6803886b31e341ac404d8f1a0132466c78d119915463c685508ccf1e34333490b850a0a0408b890a83a307bc0e88596973703e4548407f848201fa5ccc78d000617c40e4821894a31e340068a50950b181c5ae822e87731e340b18a8509d20ee407e4a4f8996133c1d9809886f7127c498860503d20bfc5bf8111084e0dec26748b18f1a127c498860505f20d64213840301590abe3c682ae911f119c4fb461f824e124c527461d911e187430f888c911f223c31088b08deb047c37a4b978c52203a5cac52d0a4e078c0d74b938f1a002c004800d007d2e460f081ae971f1e3423b8479000628aa573c78d15ce17ba19cc3d106720e6a5c6c0a9045d2e2e06e828497130bf417d877c8e2715f43024539885a27d225cc099098d0736310846713ee1c3437688e70e26277c38586e10a6e2c0429c85910b260d141f181cd09712e1e2168674970b20742e187f49707206c0a887be8eb31d643de4b81846608fc3de4b7f82360bfa5bec8210a7e206a5bdc08714dd295e11d82d514ad1d763ae887e96f313d4279884a96ef1e3400488dc96eb2164560c7eb1582222256fc7ef15be1faa1e4ca5310ed0ea61e483a903fd2a7621e8a9c96e705c41134acd810e09045664b7184b60a1c0a1817496df0bec5b44b6d895a2dae2c0860496d3160c3034b6783d216225b2c78d00160034004871a96c7188438c4b61828e24ba5afc869105621bc3e3829d0a7e1cd611f873496bb079c4a74b2195661ea24a7c78d129d26e652989b895831ec455988328b0f18845604209848a08222c2c78d01e20132244c58500b6161a242c48500921222582c4ff16092a8611f8aa0963714fc5774ac189fe2c82104c5030411052e3118ac08037006c0a54a558c36295252bc62514ad287e39c8a1e8e87188c3a14ad38c462c6a465c23f15a510ce21988ca8a8314042a0436188660d82462c3db1189042e031810a96b718544f04a4d83be293256ac14115a929e603b8a7896b31e340058009001a1a9a5abc78d00160024006871e822b01dc08a44198f1a10624a7c00b129d2d5645d85bd10e52d4e0fa86990d5a1cda5a8c25d14cd2d3e15685f2969b119c3664b4b801e057c2cf4b49846608125a3c0330492061a5a2c33d07352d0e17a822696830294128822a830700cc0c189c28683167c588800f15e90a3e2368341051d29be1498a6e967f021c11b82068e870a343a14b3d8c4a0afa59cc50f16710996132821696770a4c2f04b3988a62cde13785d8966b18dc4c64b3388b21462598c14102d12cbe15985f495070a74541870b0bc12cb60b7822696570b7c1874b2985d2181a593c33b06d52c963188952964714fc2ef4b218692119c5804a2991ee28a40564b1f8b9e08a2559c24115652c7629b89a309ae0a240a3821288db11b41a3840c8cef07bc33b4b1b8a8607cc2c94957806609244ab4961867e258258cc28d0bc12c5e14f830c939f273c1864b1583ea0c52589c24515152c4610b80710b3d2c3e09284bc831708bc0c58228961b03841424b0b8a6e135a580c53f16021352584c46713e714d44f94b07957e0c3a4c8c4ff13211c6638c84670de224844eb4b0587d20d242c88a7709a92c0e23384390ce92c0646a870d0bbd2bfe11a873495fb0e2c199838c930f140c0a889870e892bee28a8af984b6175257bc2b305012bd61158ac304512bc60d6852c81fb085c10980fd15e10ac610982af855e0ac40264af3842e084c27384e901fa0ee4578c1cb00992bbe3118968932314cc4c84aed880e101438e4aeb877604040264ae98be617bc15b890e95cf154416285f295cb12bc3bfc2ef0c111dde3bf800b0012003438e476580f21d92355c7770016003400486aa95c7089c115811b015d0f2e1c683cb071101d603a802095c317043f14adf8ada1fb254ac5c5151b170c435467783e619da001c0031519237600188dc924b000c4924a4b80062a52515c0031455257e001895e864b000c192434380060d0a51ac003149525b6001896c929f000c51a424b8006092a4a1c0031285014e0018052896b000c25a405180060142016c003005901560018054805f000c0174031800600c2033c00300cd23ae00188ea8b3f000c2cf45678006159a487c003129d1ca6001872891a3000c48746438006190a467c00311a115560018554809b000c02648cd800623322a8c0030aa1199e00188ce88cb021c096815301761194333802695bb129c3bc4adb8b761bea54bca970e492b660e1816a95af03cc0714ad5837606ba547c2bd01f617ca4a6c0fb0269242e07a80e482170efc0854791842a08641338168816f000c05b434b8c5e17ba15fc29d0bd1052e1a58345029502de32282be813f027c05b4181810e060239dc23f12e91cbe32587908c5b2534476400380061cea105c62d0c0d045608a80ae83030d244858a2282a70a640a9820a8007000c397414f83e2053c0c043ed87da2a3a001c3ff00052b4e145873495a302ac1174acf83ce) (ReplayFast.packedGroup 6 0x2f8c41b862511191d3e41585c110650c7e5008894860b0c7c182821f0e9e101456d4bed8872219a56dc40715b61a9a5efc02d15e926260048a508e9f0b2c55084b585ea0d7e5fc877707fe17142e4431f97be0c161658aa1043e2fcc18f830505962a845fc874f17da118218fc2cb154213c44c48305860a0c0418f8bf90e9d0c7e1af82cb08c210141ff840706b600b425a802f07020c7c115498985962fe419f874f13112fe6202840700a9262643a8461001a00245b283ff09321c8439286530dde017c215846713121daa3a7c00d00121d3c1ae4bf791122fd62e0886697e7087c5f74bed8c0217ba18fc31f17d922de03988b697e322cc41c862911212fbe202840700a52fb618e84d094e722744568a7311651d863b085e086ff16ec42c87cf112a211c3f5888904121ec21afc37f07620d7a570c04900960b32285c8bb1166186441c421f87f2087a20cc5c110e50de63b08ae11139087e10f801306f210642708be917d6002c06f811f08c228141ca81ad040214a4285858a97d707940d3814497d30bdc17c800a88330de410f82cb0832047c0058bdf85ee0bc43b44b558c221852570c8ad0a6622ca20cc46101be0ffc00582f7092d0de610f8ae106f20e045aa84e10a1a10645028bdb0016047c5ed800b0236109c2214bdb83d207842944b55843e004c1ae82cb154201245aa82248ed31dcc3b44b55801e038c23088b9094e2a52570c01306b6080427083ab08331064550c11f022e118220cc00b083207840a248b985fa0bec00548b781e2038a0d9c047036522962da88b91149087e1fc821e90e320542e0881c894b2b843f5421f80261294270821f0722187653184c987fe110a068c7cf103a20cc50387ea819f033c06880f70135110e2da8aa110e110be41088370fde223452f87b484fb170c453424390ba1fbc4cd87b4843f087c112c3ff092d087e25284e104fa016c02c8013001e0b4c19f84a910ea038c1ff8049008e03c407980ef0bea298c100821907020e0c1bc837f0a22142c26483dd0c3a16040d9814502ee089410f82eb01a210bc45b88b311221f5441c87b70486110a217c42f173e2a862da85c11149129613e80590026003c1ae82cb0092038c43a84a492232fa442b487589521182252c4a508c109f61fc827c9013194443a427d84fa004c40485130a120d6a404c27d122222bc28584a90afa0ffc4044911802609f41658911115f0ffc4574911895215f45ef48af8ca22f6a13ec3f904f922a645384898b86202a13ec27d17ce12242868beb094b129424bc651092e21d2326c5c11145184e43985c1114d125e2e088a8891309f45f3801305a60cfc1ae82cb06b60ec4578838107060de428b848917da129424b861316aa0fd459785f50bde0a24307864d0ca316ec488464d86b622d43eb889f115e1fcc550883a8c2717743098be10ca22462309cbef0c9a22d4309888c8c9b1844326465185ca193c4d6464d8c42224a30ac8b50c2a20da13ec3f917ce0cfc13e84a507a6125c578865117e109f65f3833f04fa0ffc5f5838106f20dfc5f683970c9a2fc630e8bf1117616ec4534bf1885e2fbe5cf85c112212fb6578848907b92fae1ff8be70026080440483ab15e21222326c4c709920c8432646518bea17bc156865097d3119c44348b98b7622e25f3c2f517cb0ffc54a4be38c4618844174be197c22f8c3d3843710a92f8e21584310f592f864338851087a1ea25cfc86710a221bc584886c952b2a543fe85c1100909f613e8391173d09f6230827d0be92026009820107560ec41b483dc8c4f0bd41ff88088c3b187445988b70c4e2242461c8c30bbe20a4233882e901316d440485c510e12f7e1fc835d06b60ec41bc83dc8c9b0e4400983f906ba14345cf864c94a316d45284b8b855e2e2a5eec04900960b3a516c0d3142a00f2394c645145a1ca2092c125097a042405c4a1d858615642f848af8a62227c165835d0a4e0ec4457838b0a6628725edc5b511712f6602682b917712f5e1ff87fe97ab277c24e859112c20dc201ac12b025a00d25e9c49f0c092f4625784ad129d2f3e29a814a950327542998a80979b0fdc42c420b8afe082a5e5c2fb05fa00325e4c4a1000d029e17e80a7045d2b4617e8ad0978f0cfc0a384e88253056c18c40858252021256ec28d0a6a19960fa8aee8b930034004800b0e4914162568adc804f16e433280268887110c28285c9175107060ca8193038205aa5e2c5810c192f0e1278b729783167c04b804702d11bf60af82168b6f059407e84ea8b6b16d42db886b07fe21ea2e4c6fd0b912efe17a860c977b09ac193832903f203ec0264bbb8dc6181c2be8b76857717b415d4bb98122085215dc2150122243a15cc2bb05720132599c52f0e7a2932353c405080e1a9a4aec95d1666256249ec30d127a08125dbc25d04b600ea5dac51708a2096c2ec4bb395c605bc0174bb185120a2c4a3881c975f17c42f7848100052eb64ea88fb0e912eae0de81b2975318a40fa8a6c974f17cc2f7855700052e9601d8384835306a40054ba38c0a181c08f84a105da002a5d0c1bf0be10aae142811701c90aa615582a900992e7e2fa8b9d856e0ad40264aeb8be617bc15b89248f1b1e3457540fd8f1a03f2158c78d05612ba63c68ae895e71e3457940b78f1a02da001c78d000523763c688dc924b)))) (q (q (ReplayFast.packedGroup 6 0x1bee062800d0756138426485090a1a08041f98b2f141a0cfc1ff86fb13b6184c5cf85c1152f228c42c88a113e72b0c4f946fb880e2bc454b443b8b821c92100c005044906862708353055e10ec140828301ba161437d81a104010eae1d582cb055e13841408283087603842c281a503422fea5eec3f7092d2e0e2228496818b03141124a9b84a61da2062c0c5099218ac1fc85ef0be20edc1f888cf038e298a539c8950f9e20cc3a287ea921322f426a471d8b86200a062c3f9018913662e0882a85b31704437420195361c72062c00d0992001419f84f104020d741ad82cb0092012c1c085130a2e0ffc0628637127618243038bdd09560b64193832b04da04d2062c00509b20314484881b1706206440988fd10292426506890910ae2184580885c921324245068a73113a1f5443987f102a223f2539c3170e161b243668869160221ba484ca0d14e62232062c04b080e03140b4813f14fe2a5247ec42b12111366002849b09b223f442b886110b2217458dc7c510521f8429f88ca91fb283460a8a7308ce22743ea88390fe2054447e874494e7224444387cb0fce20bc11f875089b3001424d8a0d0096101c062814702d205042968a7310ae218442a882909b20a3445e8a5894e70de45068ac3182a2c6c23387d5107222b453981f50ada1b7c5f1c6f10b252c6e44888870f9620bc032828d093b07d458d42018992003427085090a1a127431b86090c0e12ac2548be30402162224ec4f1067e003426480050a1214342708a6307fe143c20380c5183612721b8c9db1022208c40c881d102620841b88814893b28344ed849d081a3012506cadb17e1276e506883f17da214224ec6cb0d921274385831713b5306e26483ff001a00145ca85c118332b0c42c4b95972a21ca60bc5c310013056459846711192b0e56188a6818b012c0248c1315c218dc131893b0c0e085c2cf80c505b20cb2609c219042609a404b40058c6a0012608c367084d0c5e2f1858b10321f6c18b880e93b7229c43988b31122276c4264be78b162f9c3ed44358bc6177c21a85351042249c41b4c0f90220b6c4134c0d915a222c563885a9817253c5bb822c948f14d42c94825948e209224dc8231032119c409410d8936118408684cc849f093c1094c098b822052603c277020e035a600c5c510d505ce117894f02e600ba502c60d140a118250cc7cb111a2c54417499b8f4e1f1450c882884f321543f3899b0f59073e4198b150f9d067e13d8279039e067a5ffc7c710de2c5441545258a4a068c23080d900990dc61f48363158e240c1b84b5580ae01645aa4be7853a203a535c7f910021ff41f487f914d62012576cb59045e170c576417382e608ba5f1c8e117dd2e56433846710a1080619a820111ba002a584cb090ff52d562c4860c96130b544144ac388ce222246ec52703c614b20abc1570289096641087070fdd05c646e8171044e08bc12c8be282c305841094a0587aa2812546c80f05c21fd2528c22f044e09443b249898452089c016817316ed237600488dd129e08ba45ac81b05b620c2457c5790bc627dc21a48a59382209a37bc4a90b021bda42fc535032315b40a5401f803e0642313c58b0c4d1c7e31b893a8c331c7c42f888d0c3220ba42fc6170c3620da38fc893116a18a441d4615907e219c436886b0e3221ba006c4050019142e30a850a8e071fbc4eb87ec8df708641098251012d187607f8101043100361fc800c860b07a4302400d860a138400683b70c391bbe12882168cf3068c42f800a8c4f1c1c33c82768b170a4c14687dc8af3206c4938830860b0fe41824395819a09c2139c37904e50c16006827f880a0fc2139c6df1242177c53940e381ea045c071400d87f200342c582730a1a2292139c27f023e09cc0068bdb0b160cd429383db0af2262213fc58b04e600342708305080a09fc1ca8a631149162e5f3830488770abc10c400d87f2003210fc2f5152900361828273043e0b2c550840704fe10ec293860307b600341ad805514a2144c2c5443b83d210ec029427f88c209fc296430587f20c122bcc5090b150c161398305043e1014100850d080e1c0a1a8c40700a1080619a8351040112d62e485c116b10c1610f827307f20b2c550830517f20b2c006835d06a3012c5ca430583d2149a139c21f060a09cc25a85f5056a0adc0268351109112d610f830504e62fbc5ff84f10c4e14242878407096a1da456182e5080a2fe4353871f0e361bec377801500ba00b42bc853511e2052c3be462784e6189c457484987fe101c54b44a790921f44450886d094e1eca52cc5e308ce216c34a885c86bf201c2e188a284e709cc112433587560cd4100427384e6087c17682eb17fe0d7a180ca8d0ff909ce5ff821f04e62fbc18046158c2a2d54311883a894f0d8c52c427387f20c1410f833f04e6180424c84a70bde30042848b08980b2144601c5c110b12c2620284070e361bbc39087090e4a005456d842b1611300613984a708852ffe02c8a0515412ff61458278916f1fbc3f587df0fce1fb438c87e084e7087c1398405080e2fbc02882fe8a23016c17f4273860a138410f82fd080a101c017801f005a2fec1158461116e038c02480f301de08045318219070214440668272860b0fe41824bfb940a0cd402a4b8397061f6a5f9c64911ed2f8e03b80ae95b7) (q (ReplayFast.packedGroup 6 0x237c2eb8a5902e20ae4098804d01ae07e4262832e974b14644ae845517492fee0ae84c9092e001431a86050b06160454a8bf185fa2d745bb88f097c724fc54a49898f8a1994414415d82ba1062168c253117224a453f8989027e028c1a0415d9812057459184c905a2145c5f1843b108a226442b88970e32221a5f1c4c905a2145c591894a85a3280459184c9092e05741bc84f117da2834168870b0dc2135c0a38a9504a6085c109807d05122fc45fd806517c61f1c436882b03161992032c7cb105e01943324bfb90b61f14414856d0cc92fc6437885d0e5622325f6cbd91529057659184c902ba145c5c5ca011297170438ec86f10ce20fc428853f160515a64a586cc82bb057460442cd8b022e4a0aecb230b761324166889f0876215c443891110d210ac38e825317b2101c202857900be1c2c364840f00fa085c10a813f02ba2b8453f85690dee22e2166ca9509922c8c24b84f104a62f645068405080e170443787c7171620ac392853f0e161994370856b125e18340a388b904262b841664be388ce10ac4d1870b0dc21b2449789a1081d2f6631b89649343051c4d04bab881a252c5764ba18f8e20ac39d87e2971f115c4d64b7d827e00ba591cb23044911be02c804908de0e4406b4b23899218cc302857f0ec20ffc3048a9515ff0bf425a4ac38b82172249cc55b08ee17ba445c709171d055e0b7815717562e82362c2d514bd1a2e207801b8112006a0aac6c50d160552068c2d501a117d63e287cb0f761f04566879a873b0f541ce40078c5e11c40038709080e26c43048ad716ce0f542304525880e10145fc888a8a23223442e88370fde2b343da418b90d615b4437417180b2144206cc2fb0c19008e2c080230aa2148423080d901e605c42ff85f28047160c2c085ef0bea17fc469818b16ee00b429280228eff20043fd87d914421e7a39ec83705161fba384c05900ae1622239c63b0efd00fe525852108e600fa37bc581127100fe06c84608017002c0048709007d0da602d83970e7a14bc29381af0a96004c03586f707fe0da239ec3970e7927de525851c915f18240f488ae8e9b1604166c3970e9906f646681bd0599268e2ef85e316fa14fc1468836911f228c44a8c1916451dae02483bb01ad147e42c8ac315d914765ed83c38a522b54275401d8dbe2484375801c874b0a4c57f41b790a2219c447887281db0bd45dd8a84803b27dc3b589a30a6e2c2c00e83a5051203b40db82810cd60664360851d0786147a359c6050b3a1aca5d9c2fb0c0d22be17e8b6485a322bc24d891105a214dc58c8829111e20ba098c49908e604c42664b9f85ee250c0294b8f85de12ac3054b8b90e62e544158927102904162bb858f020a22fa00dc08100352cc64808a20963b154423c86670be52c5e26b801b09a9097e1d481ff079e149a0b0c25f057a05844674af1971e2b9a52cc405080e2eca4dac1ad02891ad607b80f90429169e2d38a59121d0ef60f08282862300341de40d7936a1182031c28b17fa0c4409580d680c3018c03084c0807f00fc38386b495db2074493883294b303e426647098e42119c38441879716013200bc017030d28160f88b1693e706ec59849ef825613024cfc6df12422c72077c0ef026525b60a88b0a8ccb0a34332490389be152c07e421b8122086a46bc69912422cec476853111ad22b6149827689bb1374006476189521c4a270c2b5119d0d765978165119d09861308bd883070a0c14281e1036105b611a816d030500361fc800d076e1384202835c85c70b8c41244e189c20fe400683b70ec21322445c0530b11212642a83e910791d862028a62806300c401684268e37170444446fb911618a441a44a78f8a216c42b882915021f8222fc64112d90036202800c87030e043f8443594b2222c21a8695075510ee443862111310e0642688610faa227444882090f6d0d6e40084670ff50b46502888a83af0a040eb8326859710b421887a484e71fb442d883511162b343d942439002170c44440c58c661b8a012cab30e41008e0b78227031e0512006c0c5001a0fe4203843b0596008c57888dd005e00b402a805115d9008e1ff849709920fe421d835b0a2e144c1c1838106ba012c02480c5004a003419f89ef133e001401183f9080e026c1ff84f106f21c6c37d85cd0c6e0b44139813705020a0c26a80d30332117c36e86e517c21834374865f0ad63034473824288770fe4264840707fe03142868335094e2bc421d44a789920ffc25385ef0c56125a253c4c907f213845318049018a00940068849044a0fe4203809b0a1a143c28484e107fe0cfc278800513de276c37d85cb0b9a18dc09b8a2d0c26129c3078761173d129e4ed84a7120630323b0c5090b8221644f988a28df7182430384a911c2162221dc43b0d4d0fc65cf88728757305442e4201853a1a520d0c1ad050d00961fc80c5001a08041db83f1004a0abc14180e103410806062800d0756101c597833f09e21bec1ae835b00921324289851704021d841ff871a8ec32bc45f18289054e0de4506827309aa235436f870d0de21d843ea88a7116622b441c856d126d2f8e140814118252816233885a84e728341bc8895113a22643e68831112e24442b681f504e62f8a4f7c0df0956281238dc72100be005438d87090e4a14fc21589ef158d22f63b588bd1345) (ReplayFast.packedGroup 6 0x253c0048ad9038e007a071c22507fe002c36d8a9480bb0ffc02e8a9480bf18ac4fc85ef0a42118202ec05f044a002c26489f90c56017428c83ff02c218242db80cb16ce0f542168463051e038c37d8385085e0e545cb8818885f22243148832872b1364314828b110e1f2c2998734870b1f7431487e6851f1f4c41087ef106e1cf411f8bfa81c7089400584c90c56182402e89f902c2017c28c85b701962d9c1ea842d080e038c1ff82d30ad607e414783850fd62ec441943858016132411289f90ad618ac0b0805d00be14642db80cb0c120b4c0fc84a707fe0a3c3e787eb111220cc3d8851d14750a3e2e0824f90d21f8c41587c7150221b20fcc42f10b9032e30482fd03d20b4c166858117122f2c45c865300122d5c3558721002a026e3148a5e80bf017428c822500161324315860913f2117c49a896f146a0bbc5b383d5079e10b446785ed038a017c2e8826d007609fc1c2405f8bae0cbc22c813480bb058400584c9044a27e4315860903d2144c02186430b3a236c01e86b3135e11e4144805d05fe2dfc08884070136017c2e8839480bf175c065845a80bb2e2417e8bcb11722ddc004872115ea017c361805d046225d20b0c22500161324315860913f207e45788b6707aa10b423b873b00060a3c0b0824f17490a3e00584c9044a18ac0fc8af113f218245b383d5085a1cec4ae828f174a094c1a0442d8c5618242f7890508591cee23b88cf000607242f840a981522bd235bc3431272000a086c50f09ba094c203840517be057c5a586fd09d6024449240d7936211c44b788d10d6e0ed408680d68e331fcc42787d704121ee2377c83110361fa444f8857110e1ebc16d8a5e8d9b0d241f48087025a25022dbc459135911be145873a82c319040b08952885b2a8406b428f88be190413182bd12a6233c0e4821283f318f450e88cf174d04c62e2880480170fe400588a7103a2c8c45184c909e2089409887eb052607e426e850f13ce0ffc3e7886b0a3a0a3c002863505a618142b581e9085a228429a846e885b16045ac803f08e613ac41981470c4607d449e428f90b210b445382930f2a1d9c39c8889183218843838a450e16020404486c90d360a3c366451d846a08fc4028bd9106507e6005881d114e04c43f58293044a132442c8b23114613c444a81f9000a18d4302851d0a2e211c1ff834910d616dc2c088a1152a22f45ec8623106516de31a860503d22d6417e8473022220144198a4f0466115c54587b08a3b089426481f90c6a18142b5800b114e2c8c45188950a7e04c43f584f10f9e0ffc237c14b17da20ca0fcc00b112a04c43f58225114e207459188a30992222460c86210e0e1c2c34d815d0a2e211c1ff86ef10d5057644a87eb0f9e29cc3a88bd9046a2012098c2250992002c453881d1646228c278815d09ba143c3e7851d000a18d4302856b03d207e44508b670a6a11bc1e786651066098c09885b7009907e62c08b59007e07e228ec00b0992057428787cf13ce08944538b23114613c44448c190c420fa428e88a10a6a275c32c870d0ad6277c302859b0c6e20ca28ec4c9001605744f38b23114622241f488a70c42306411284dd09e214742b586590a6207e6275815f0d4d0576264822500162c8c451889507fe21ac0ae8517108e1bbc31a87190abe00340fc47198e322a52377c859114e222460c86210a71057600588a71646228c44a853f044a132440e84f10a321f3c0ae863508aa181449d856b0cca20ca0aec00b10b208941ff886b114e2c8c45188950a7e132427888891832188421585df0e161b84364840f00fa05744508b0b028e2a5412986ef0681057660c885910d6229c444842b1146225429f86210bbe1c2c364840f00fa2a541298bd90e8e0854203840505a22b843a640658dc227343e7400b87f22c8c2648bfd044a0ffc287815d0016019454a4ac3846a09143cf406588322f6431a86050ad613c416c806506d217044c4c7c710562f3c4364949929226221b4c7db0f761fb456e87dc80cb18d4302800505fa07a42c08ac280170ffc54a83ff08322c8c264822517b228345fe850d07fe143c0ae84f10b8221bc40a87e30f8e2144433882b00ca2acc00583690f510b36304860516de0bf416643698992172c12e83690b0617fc2c082290146302a1b4c4c904ba143c286803d0c1a0da417d82fd16ee0024067400b97b218243028b6f05a60bf42c08b57140e2f2c55f800a97fb0fe41ff8a95044a13240ae8b2309e22f641ff8bfd000a18d43028c150a2e3034411889d0faa1fc441c88af119616041bc4c1588320bf417d8a0113fe0b64604858b0b8220ac2e4883f0c4616041a488bd10d92ff65fe84190a2e30362e08b5f96be1f8a58dc85d1636204a5fecb8b08312e1e437885d11322e1c4254bfb90de21744ec87b4974b1824302817116cd05761fc815c8e3318243028b6f0b022fc20aec15d07fe184a0aec3ff02ba2a5228ec4c90c0a173426e860d120614720aec22509920574287850d164613c41298bd907fe2e94032863511be18145a5852480cb283416c80650b8221b2032c56d0a6a019440887c30cca209a032c53513fe1c640328818974b137448184eb080e101452cc15f17bd13161a4884e82bb0ffc0ae8b2317f6157c006849703f3132400286350c0a1c245b3835908de0f3c1ea8ba504ce))) (q (ReplayFast.packedGroup 6 0x38c09840d1911220cc312881d16ea299c5a8826f01a2201201ac49704be03c40058a95006a094c1b1c3b9080e101452c8318806b002c078825f152a0fb450689ff13b6106439187811032126c40a880f0fb62044410836307d213e41b8833f068e13942988b3d0e161c3438786bb13be1b641ba89ab006a130220cc41917e910c60438241151625845374419801603c412f8a9507da27fc506846713b6002c2e0882b0fc6101c202839d0e4a0c6411f815b0f8d00d62cd803487db226c319868708b500d60f980348757057c18c43a595aa14b21adc26f0ba9097e12f849684f309a4533425f9812009450680f100162a54071858b13fe2d442038405074a09e45be8ae3176e032c2e783cb06a6138c12f86f706d60e2a13ccbe109d2139c19f853106b61784233870b0d9209e21d2ca0d001610d438586c9074a0cfc27484e5039215941d783bb0ed62a845aa43a597c22b1c13c40e384a6299c07140cb819618121cec62d178e0d6e4f8831684fb044409c416184de299a012c00b11c6226c319857f0afa11643048025102a2e4c17e85c50fe90096319860911c615f42bf800b02c20b2c45c8bcb05fa2e243298b570d56002401241618c661824078800b0baa226c21488e30afe0bfc088811702ba05840d9c6330016238c2bf895b008a05dc203840500a2057c2aa81b302890586164858b04e2101c202807500a2056c2aa84e709d2040c298833f08c627c42f3415d93162142078c3ff0c260ffc078815d0c96002c3518a9482bb0c7c4388c0502ba058413e88a31066211c29f862309fe0d244848b1884fb05840ae80f1152a2de413e815d092e002c16580f1000a305430242cb84a617520b0c0f108aa05740058161114620cc435853f0c460a342f0870b0d361714402827d0bb624fc12d8a7282c303c422a8a9502c209f631a849682c3057400585db127e096c606415d81e2002c0ae816104ae247c54a425990d60b2c3f587cf0f620604423416181e2191c00581610892174a0b0c0f102ba0584323800b152a094c12d825d04b2206c40a87db0f7e1e842188181155a204212cc15d152a2edc12e825b04a603c40b0858b04b2225443587eb0f9e1ec421881811626211c19f845507d9096650080f10c8e002c2e9815d152a094c2c5825b01e2058425b85c1174225da0b0c6470016174c42c844913fd0576078800b0c8e17520abc233046e1e8a078c22501e22f64454822501e22f641ce81570462098c135826d170a057421d835f0c4214fc44487e702c220020aecb8504b205741d58c191222119c1ad853f0fce05861d287ca82bb2e140b087550e161a6c0ae85c30eb1096642b87e110ba1d443e24157844a03c431b825881e30e7407888a710c2055c13e87f104a6122213ec8b3107222444118a0d04fa1edc12e88a884fb0a2c118812d14be021c16a820710161a6412d86ad162a1f520abc0f110720e74506800b0bb210a420c87b702ae0ffc13e80e310151066453844d0831055e41187f1051622444308a5f010e090416982d5040e202c34f8683159a027411440f181e2055c1298be482af03c41ce800b0bb2055c44a845f089a11645c5445f922228342bc87110cc21c3c36c88871062206c44c85d908521ebc0968a570982200c1f484771089055e00585d9073a28340ab885510322224446882f0a7e2c6438586e112e217044bb4157801617641ce8a0d02ae113422c845f08ce252c451886b0a72211a22fc00b0bb21134602415781e2002c2ec8429073a28340ab846708be20744518833111e1ec4096870f0e221b6433084c114ae0fa4402884708ef2724071445f82ae119c078800b0bb210a41ce8a0d13461c2c37086c9081e01f41ff85c110de2d8410b415781e20e74506881310b220a442e828d0a7e178438586e1125e051c203859e81e30e7450680f108be055c28e84770f5e20c44438ab30fd111de28e839d141a03c422f81570462136440c847711191476078825d17c913661ce8a0d01e2117c0ab8467062e1c2c36485c30b821dfc12d83ff16bd11de3f387ad0a7e2dea22fc231103a228c44a87eb16ea1d4413787ce82af204c42b885510521f8442e8b1b0e4e096c13787111612055c3d340f187fe0e74506800b0bb210a407888a310b2225460c888910661fac4fa8ab3108e11643d840f18b8221a4428886710561f8c38e80f116410e7611283ff17da0894319876111c60ffc1ce88af15290e76112863300160ffc2ea839d04a62a521cec2250c6618243b088e30afe002c1ff85d5073a2a5412e8b74873b2a542e082fd0b91096600585d482c31fbc40387b504b20a4c11b8087132903c622c85d881c7101c2028ae316fa167a04dc07301e2025a00fc3bb076616ca005c3f900161324112801f0a12026c06bc62b12720d0c30489f90bde10142a48925073a2d9c07988748137132400f8225001618ac1a184dd119e17b40e384ea80bb205442888671056026c3d4401f8992002c112862b02c2007c23889b10696072c2d380d7058e001c079805e803f0584112805d07fe038c00f8a94872b300440241578cc2296a011c36307d227ea00fc4c90a2a0ffc005862b13f2007c2f785f3080e101446981cb0046158a00fc4c904b6002c315860905fa14544fc81e9119e007c0ab8524803f233c23c81e90b0210142a88a2b0cf2) (q (ReplayFast.packedGroup 6 0x1ff43d48be1046204b409886af0daa1bcc2c9859103e607bc1f1802708c611a42f9897d05122caa013c12d010e2cc425e867f061602ec084802682631b24340869b06d101fe602862b085601fc35786d50de6193431485c1114204c43e7823f03ea2a04280859b139e15c42b783e705120a6414d85f3143e118c09341318c5210ac3158131108e00541a4899109fe15ac37286070d7e0bd42e28a6a826318ac1f6813085b3166c2c8856d0fa101fe215862b0dc21b24340869b125a01fc2e08795114227544c887cf108e0da447287b080ff10ac364837b125a1a6c34086e111461e641a687d30612118c2f9828900fe13d45bc836905b101fe1a687d30f321db426a8b17069201fc16c884a86132a1c5c382d991ca1ed2070c5ef09c217c200dc4430182283400d87eb0fc61f843f387dd0fd21fc42dd87f305b2037c23980e10ef90b663f587ef09e6119c215874b0ef61fb43818adf0c3e073200dc01b0c25038617c80648037006c18f40df8612038455a406581be06841a8401b8886301450682d90ece1e54435888910663064451842b053a14fc2f4870b0d921a6c5a68ac1081e0d2400d884716921164402825d0bb213c428b806485b3283416c853f08ee1c2c4614351880a0d4223bc53f0dc21b24497879708ee20ac41787530f0610ac233868a88ef2fd429f86e1069a2acc2e0871d0f8e1ea41ccc4590a2e2cda184c58303560c241cc852e88e70e5c2c088e917f111c61148b71045d110e24b80c1018a18cc3b08443095612d2221c633043e1822217c4550e7d0306060844287df058c0128179832e064c0ec81788183030421784970fd6001c25484ab16b22a5412982fb07dd10be060842f092d117e13385170ba910be00384a909562a542e087e30b92094c17d845e885b0e745bb894f11e10e7617d84348183110c1ce80c10932125a068c51501a1073e41d898f0f7103061ce842d092e073c25484ab0c6e2d64176860716ba077454a825711ee08b4193832d01f2030409a41cf892e12a42558b59152a0bec21a88a3039e09741f7c6d10d4d073e217881d10660a2c42c888904062dd43d888a7048204b44c7862b0d320fbc35681ce885b0e742168497095212ac31b8a9504ae0bac3038b5d044d11961768b6884db09b422c8aaa88c30bb421a442d873a125c54a85c1095212ac40a882b0b920a2c17d8435085a097422fc6d117dd10b6433882b10de18a442887a904822acc096898f10e61a64315842c886b18cc2bf8606886315b400a442d87de1ab45ff442584821e7a20cc26f0f110fbe12d83ed08b6175a1f6c51715f10f1e41f828b17410efe145898f0e8a1e6a1adc63d0a2a0d6a1d2c51308b2226a1cfc3b503fd0e760038442870b0f1c1df859686f70224234840e85cf18fc17340a9801e02a2100c62304010dc63228729130223421b4c24108c90c96223837a804710e401142e7889e0c920ebc2e703ad0d8e5338a2c8663012c5cc432183d22fc20c0c43f03010c2e21e8acc8613160c5cf42ff894611ca171c63b17450b361908a8e851f09d41714063860e018a126c24d12c509fe1cf833084bf17e43284247884a1d920e8c1cb0f1906ce596816f05f60702093c493024e12f2077cc0f1086209c3ef8a5f0f49035e5d487ba819711342ec405f8896125a02ec719113d00562998b04800f0ffc0038496801716cc2d683ee800f0054005862b0baa03bc0038af104c6094c5d2400781de00544fc862b0c1207a40058be50db61a1c17e80070196160423889b100122b5c02f4007802a18ac30489f917ca0bf41ac800b0baa2edc12d86870db6174c07783ff05a6001c5b3845b079e0e1c19f81d10686035c1448463051e01740d985c1085d06ce31585d308521754118860905a606cc12387e70f3a1f743dd8ba9144a1aba123ca8b0b821ec20e8c9f907aa09fc21641b393f218ac2b584a7068624e406b85ed12bd03c61c287ee80bb01743f140ef802a27e4315860903d2010c3b08aff002a038e0218a94807f1fec3ec880114921e7a01ac03509fa13e43e94035909613ec3e1401587fe0052012c15f15e5005600a800b152a1a8c31b8496802b184c0788025002a125c00580050c6a181416581e9007e06cc17f4015892e1d3c012863501e2002c2ea8035007e096c2e98455000a18140f482fd0f0a115c118856b01c6005443787e30b9216044c440e38c0a15ac3ed8821059a207c5e787be802b0bf430281e90016162c0718581080e2e245e586ab11721c8400a86230861038e2c5856b16ce0f3c1ea80e303a203bc231828f13b20da2077c4cd01de11820e8c79d0f6a1ecc5e7879a81c7252442e403f801618d42e98455000a18140f48ba505fe00fc27284e7066a0e9201ac02501e200d424b40d184de176a031c15704761e7201ac64700160014471889b0baa1d842bf845508ae2bfc17f8271080e10140948050804b184c078800b006a216460c8889106621ac312842b15da1c3c36c8025108e034445189c107d2123c24984c1025a1ec4031826906c62a52031c88910661894435842b15da1c3c36c84c10e161b2438886610e0a198c38689df17560cfc40e87950ece1fac35284e5073a14c4184830b0c4e018c0e8824681a3009424b800b07da2a52012c03518322224419862515da1c44330849710d603c401288a301a2) (ReplayFast.packedGroup 6 0x4742394479910a11de2dd887a88e70aa425843c98776121a16bc5b5110102c61e488828023004405841ed83da0b5c53643b58bde0ed4268445d879e0f6c26740d3812a09a42298b9b01a508e611c8aa288870af432085f0885b0014442430d853a07d43118abb0619109643184c5113d0cb6196885c81b3160c06c440785ea1822182c305126110162c587da87e315fc5d9432d92922182187c61d18250946430885d10ae0c3c41e84ff0cb1006e42a88290fc2296c3d3400985fa2f2c004801a8147028c12841cb8396207a167c8551182221a154c3f9000a13220e5c8111322206a00bc1f5002d03e6193832d05520ae40e580f9059d0fbe299899103ea29dc4d243c78fc620ac43483c710290c3e424885c847717cc18785ee813f04b411d809e82cb0594518425184a208a2187c90514e9038607087e6825704ac18743338ff2171441f40e1853a03820c5c33303150f8e11f879a8783201c3f783bd853a0d12070c995057d00b60708b5d00590ee62298aa48763143447943978c7e174a1c8c80f10421efc40f8823179e1f6a1c7cbc10e8d04de35a8136871321544cd885c86ff27cc14243698092259a1afc5bd107d0896431884f0fe61f5c3dc8181113d069e14e81a70c460d7a0d3c3790bd227b40d3421f80c61092003c26911bd001600682250932001c1ff821f0009019612d806486bb13ec4dd435189f6052a08ac115050d03de07b832e84b3170412c8894869b14fc33a43478ee220321a2c233132d0d0e1378a14834f0de40d3889886830ba4304431183ce14ba180c23713850b4613586490a2a1752158c44b153109e628f88a6849f0ef414241dd8b6616ac0ee81fc845718f457d41f383e620f421e87a483e710e422087a6836f09bc065418b87160e241d881fe830f206442a882f0f5a1f9c145898e82b329543ce415590521e9c11d87fa827b143c13383ee81df03bc40840d781ae1e72070c94f0381037e1bf805d90c6017444940c1904e2d8c41a407f84b61e22032c2f116e500de50a825b0ed100361ff800c805f112c28b85d2805b07740ca401d814a1af200dc02d005e08aa006c0c1001a007443580370c6e0ba430481f30c0e12a45ae801b142500de404801d801a007432480c100ca125a00ec00d0182007400680c1092e18dc23980df006d01962308761006f07cc127401d892e18dc174888b0c12181c2548b5d152a006e12b8b42801b030400d8203003a214443588671056125c01b886f001a25cc314886900ca21b4180837903162e5443981b70cb21c2c3868b0107ce0f8c37089df0dda0d14497893715a61dbc473838f027a055201bc0c50c661d840f985c8801b0074060849700360034032886d10e62144433882b0c4a2e54269886b10de185429a8b6313ae09e4386870f0f522f8437686d9025a1dbc25e83c1006e0fc200ec01b003a030424b8a950c661d8417a807f085902f63198044803b03840c380c10036125c1808a0d06f2056405e88590f0e20a442b885d10b621843e284f30ada170c49b87fb0de20bd400e40bd817a2a520efcabf0e6d069e44a88310f9a227444b84fb03ea15b457740bd82b2061c07080c10036125c180855f04a60bd45a18929034e003c0098143027e2614168828705620d04254839108ba02f45df85d9079e0c420d3c01b0182125c1298b4302b2061c070830106f21d1c0ba807d03be1e4c14485c1034e22220accc050036099c06080e1030e125c18085c1152a222444a88a3114e0bd42c389291786211c4998459162204540ac828686030acc31585f10be62414467873b037e2c3460941878182061c24b424f8b8a0d0a070ca950036030424b82f504a62d0c006840701c210145be80250dfa27ac26e807d051213ac298871b180a17040d3c72b114d061e2e0834c821b057c4da40e184a603742038af5080a00b2061c2690185037628782670771030e15782b1042a0594048804c801b1adc15980e1001a030c06e85eb08f20d742038c1281bb0acc59789250ab6157406e81870d2215840d38303023e016450540c3801a0acc129810d004a084c1ae892501ba1582006c54906ba13ac00684e68037030400d80c310a220ac3f18497049e0c02032c0df00ca0be423985c8849f0384439886705ea01941a385090c661a1c127434790ce189430a8b511641019606f8aa900ca1722090c4f90b3103264ed8b5117c1030e00d80c11806170444488330fd6125c07088a71832189414e85e30e1e1b6456080c311460d1c2b58a9516a22efc423848d137d030e284889b018a18cc2ea8761018603245ac84ab05f204821a3c5c10182006c6018497068e2a521a6c0df069a0be45ac8581072e23a435343478b1a20cc3f580e1114e0a744448625183210ac3ca87670e720bd41a688a1152e080429a870d0e1e1cac4ef86d901122b045a88847024e27041f48347091e19dc2cb434d81be2aa40328b588687253c5bb89fd0eed0c2614d897c83df0b740f78312849f16340628633049e1d8455981f316c9093e3da80c50c661d8435581f389560be430441318b261ac418a40e18c560d0c49c8b9c80ff12ac304401b8036125a013c9ef0cd9006e18f84a50036030431580e1163a14c4221874f17ee3014315807f0e5a1e2c3ad886b10de21b427986290862062c41f824f1502145c1f688e50baa))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac2904029800a087c014825b0ffd00a628e8005090a0c24553810903f600bc10f802902d200c42318789063e0c2c03288070c521fda032c06506250c2e43c830b10810c7e30c88790b3a0c2e18587e48627101c5e88b4286170d243d5882d010e04b436384148613001443d800505cb1704432421f821200a40b4800508c6087c4728aa713b62394553887704de21043c4831f0692103448086d30e0221bc41586291381087e084802902d20014242803108c6087c01788770f561f9443f82550c5220b212aca2112021b4c54e88a4843f04240148169000a1214018846309b21eac2e2886f0fc620ac3148a9c83d724142f841b58fca20b443b8a9d0f550426002885280530014429848d02d20014242803108c607ac30284070c1207a416982f90b56236c54a802f03f62a9c12a86cf120219bc33086d301e221fc3d58877105a087c185812d055a18a4495802902121fe41898a11098207bc0da8308855b18a415640f18fde1e743f380f10fba0ab43ef42558fca0954167ca210f5507ae00281eb11090ab61f485bc83d7001424281690062118c0f54255881e103404382cf08321eb20fdc02f08522a9425341eb892200bc3f2882d10ee210430d8439099a2bec521807f10fe1eac366887882d30014242825504d60ab41fa86410a620eec5de848705a60b9417480fb065e07ac0fd887b110a21dc43f87ff0ae6185c0b48491056221043c48b0510f105a643f86170ae605a438b89df024221041588524815f094c012816302362bd44aa8421015d046e1298af500ae046c0ba8a7e89bf06b414244c78382015c01644b38c822452252c5df110511fe0a88235138623ec511447586f21d5a1c9c2a910c90e3e3d487c7107e21440c0886886e318dc3514339855221fa198c5d9176e25fa187c56f098d0bb615482ed0a52149c5c8804b06710bb6154854b0a9a0ce45c8852e856712bc28242ab8a1e2b2212fc2ff0c6a1194127c5ab09422daa0e4c4a5124a11fc15b85f2837f18d42e941bb88920e5a0d8c2fd0b55060e2f9847f145505064168a710f91025e0b8860707b61822045c0e70272040a029c3490f4900c602984030061014e023805310c90156129821480a7014c315838f008f0fe4002403180a618f431580310566011c59780550116050410a80970136241414281ad00a2001420085368283014c0458055000a011c597863d0c56190401882b304ce094c0a082191826026c4828285035a0144200849682d317ec2b9887e82830acc0e489f302d22bdc14285010556004c08b8049120a0c0c297805b0735022e0458047165e15742a482b300aa014c31580310136060c54d8b4a81170acc029862b042a2af4129815f00a2100448c405580a618ac5ee404780a618ac01882b30bd6022c485804711d606ec54d8212808f0c3c0a081bb00a2015407f8047042a173419b84e480ab025c02682150f220edc2e684e480a70acc2f9805500a6022e23a800480ab0acc2f885f307760bb40078047145601342b080730661011e02380ff0f21014e15985f10be60eec176890b037e23ac026830f01fe05043c84031856609a45488213042a0014048808b055606ec02680310be20eec2f94031856609a410a808b04262a4400280910556050402881bb009a183c31f86410c56097c1b880310922014c02b81b10aa20e4c293856b00aa0b842fd4055856609a4548863f0a3a1c5436482b304d208540488a91000a022c1558213028206ec320862b04be014c02b81b10aa22cbc231863f006201f4254405381ca093c181828280a3015402980510b5500c6134821501162a44002844d0802015402884b300610aae15982aa86e318ac13482b3152210b212fc62b056609a45488005110a09a4159821501160dc412f44a990a628fc432437184d212a45a042ab85562bda176c2b30be217cc47a89250aba03d430e815f0305086e315826308860af438f8b2504360bb41b884550a31086e15e844304c618ac4ae892509be086a176c2ed0652182407d897a85db0bbc176894d065e071403445d18c6e11945b68ae50b5517265a38a41145d16f6096844109810c1624f83048b6b0b0c2f845ad838a05aa2d3c3f70b4d08b612b82eb045916ae15487788b4f00143bc459d881600144204599964a110c2cbc905079104de13489d11436044409b458790a621dc2c388828b2316ec442458b8c4a21da2bcc16309c600ec1c64571898e133c2b7c0fb0265159612d8a148ac70aa43ff882d10fe21f42bd863889df0aa43c7437585521ffa0c2c1f509f20fa4019812d09821b5436b868f0d76277c0c2837509de04822afc2a91059156e15484fe8aab289c36a453790ca0e3e2de888480e31d1c038838e8a4b17144324521899a221228fc855059e129c206437f8c7a2ba415985f1121e187407a837e8a3b001443b4501850a0a0408b8ab6851f20941478a8c89ff21e4441853710f913f604b80ff0bed13d63d48867138a20aa270c86509bb17143ff44d98b8a219a269c51511fd13362df87fe89930a2c51c899885c320b417087fe898b145431e891688231044206808708ce1ee41ad88ba896b0294067410f821e04e2258c1510a0214fc23d44ab92d607c4041866c895310045be8212894f07cc421843f0f5912962f885ef056a1cca24dc1d1175d0c4652683108933) (ReplayFast.packedGroup 6 0xfdc00283130a1e06ec022802910ed01160db800704b60ac401c81950382076c3688b8d00a100a61fb80050ffe143c0db831300ba018c014804507ee001c002882d0fca1eac096808710fe205c31484c880c7018c0ab87dc80bb143c0db813d04ce087a022c3f7021100a61fb850f037600a457583f7000a07ea021c02f0c560c2200fc62910fd0036003844f05ce175a003c05d000e2f3402e80430017011c2c84007801a1da40038257001618f403385f10bde007c23e88d0803f063400585130c7a007c521800d0a2a102c00382570152011406f40678aae16a44688067065d007e24b800d800e18f402180e317b218e4266891b0afa1262003c0ef00862a54077800b0c7a0fc400385a311b606c2003c0ef0c7a0fc400f80070202010c205800b0a2614540c681e908b624fc0ac85c10019007e00380ef0086102c00585130a2a06341bf82590019001e077863d000e03dc00f4007820203bc021800b0a2614540c6800702b217041e341818be2234c1a54009917200220acc7eb112a20cc3e7846f1039001e07780430816001c54a4101808e002c2898840800f18f450e8ba704d2001c0218047001614541f882bb03fa0d2c1d985af0afa0edc19080a281ef101c12e82f5045204745dd40ef808e11e202fc45712b101760238064808b093407b82110b3d00fe08087fe80630fd43ff400d871e1f8a005c03f0c7a00c45d3800b121e17cc16085d3001a112c5748531031a0aa41be400d82b218f42e985d5007e002c48780310be60b045d3800d008a113412e8a94808b063431e827100ba116c1128377008a0fc40d8405d831a1124021805c801b056431e85d50462174c01f800b121e00c42f982c105122e9c5748531031a17e400681810892070c2268271043a03bc0ee81c700be1e8c3ee82091051017e0e3850300be073c3f0405f8c360d2426a86e70d42198402f8a11077e1e82077c83d142e186c07741818c7a17542fc818104ba24620c0c63d0baa00c42f98289174e00fc005818d02b2243c1608ae90a620a3c43c823106be0604105428f82b200120c0c1810fca25d40e7c987102500362fc81590c7a175411885d3007e002c48780310be60b041448ba715d206341478c0f116a1a1c0068449039e082e3cd87c50f8e28dc3dd41cf83020b6c3ed8975102506063d187dd030220a2006c00d105a0b6c40b4159807e18f401885d50016243c2f982c10ba611441fc82310a62063443c83f90f920fe45d387e507f217cc1448ae902a2205c10281590d3a209c46a850309ad05664658987108d017e3f387db02b21f7201fc63d15f6017c2e9803f0892246201fc63d15f6017c2e983030016243c31e80310be60b045748afb00be0a3c2e984290baa08c41ad8ba70512063410581cf0b7e1fdc40087f50c3600fa0e7c7f31126218c21281cf120e1042105c63d15f6131454a405f8c7a2bec0714045841607a45654031801615642a3818d0c7a159c47580310b42017c02186070c0a0b1c2ea831b03b611cc0fe802915f6025a018c00b0ab2233c31e85d5008a096c191803112310c8e022863d0baa096c07142c78c0e047c3024045808a18f42ea818d0016151c2ac856700be010c1638323074a0cac1dbc5ab08e615fc471432b8ab2243c07d80f5119e0744298832b04e2251c1bec87b1402205c2e087e30f8e232c415432b85de0caa191c63d00be010c2e985d500161564475818d0a8e159c22d825d01c50b1e2d888da80bf002c0c6863d0ba6156447588cf08c614c402f842910f221ec420867510a50776418861b0ddd071e3e087bb0f7e1e6c3e282db0c36297a0e1c44b083a1f9c3e5884312f220bc4c388188203214c3f288790f56210423f87c8808b18f42ea8253003f038c3b4400b8c7a17bc2f881010ba6007c02681c30b66130c0058451001a0d2a00fc63d0baa0404025801f08fa12041d9832303ba00a402282c6831b18f42848553038e17542f785f10202070c191804d076e0ecc276818d03b9071e2a985090c7a16cc2e985ef0be2130c00f8101001601341be81c709d912e631b8b288093293c02480fb097113361f8896505fe1332029c0530f4d0f2606c830b14a10b162f983c90be107ae16281ea899b12842d54487855221e2216cb6d16de28242d5442185521f9220cc449037d0eae00983aa882b170c3ff4211842213f21fac5c310f50f4628789b281ef0af448785a901ee08521a5c5ef141e17c2161c3d105860b14492834a87a318bc1e8434b8e660d2a1f9c08d04310f462f885f30aba1cca0f4c4a103d10eee2838a68875f1824303870906b30f6c239432986b2109a18fc50905950c4e32086fe84fb1844283824903ea0a3416d865d12ad036e189808d01b60854141810304c609f2189c26917710a16194832f03b601a20f4c4a30b5503ce4c180f3034106ae29483d50a59026e04d805b03560a040f4816988020ffc294852f075e0e6a04dc1690136084a0b4c31304a605a40d6830a82d30a041428169022e29e42d584ad0b022db42e7842707a214ba189c3f3054e098c04dc9f3042a0a141fb809a8617100c2008050861308ac4318bb507ee2462181c44b123108ae205842c843f0ac401c4029800a121401481fb8c5611e20b4c2850502045c181406585ca21ea014c005090a00a4018822b0ffe001429240318086)) (q (ReplayFast.packedGroup 6 0x57424280b106b2102408c811302360834107810282372834274833f069e103402886c907e61c2c14485e1115102ae2e785fd15fa12bc05540fd81ba030c01d80af011a18245e2860d0b9e160c2918afd0af205dc0a2830a804b0374061803b015e02342a5854501fa176456480250baa138c18586350196116c09b838706760dac3ba811a826f07fc1e6811b82e22f12065c3fd07f60142061c0af04d2240c0658a94815f023406e854d0a96094c48180fd004a046c57a8079015e0144061833d026e0bec18883c8826f06bc2d585810a5d0236525854b026e0abc061876904a626a44818215011a02ba09ec4fb0b3504de2a482a90a9a292c2a585451536240c07e81370572098410a808d015e1da209bc88301ba2a6c2ea864f085e176422b814710fe1f2444287ab102e20b413e884082670b2408140cf888e0d92054c34f00a10296052825d007a02a409b80ce8133132c26884a1013104a622985d882132d0c17a86350c12181c25184a116b9040607b82b50cce23ac2f740f78be6120c51540f192a20812073c093153d018e031879f0fb209043fb40df865e0c9c088894c81af0be42d5407785ea101c30383db0e12162454281e30f260a1c15b807701c9030631f81c8813b07940bb401d80360c2c12e809d003a00f2056c01b01ee02b401e809d17ad02b6226830b154a09bc00e88010c6a0d1a04ec44d07ee100c12e84b480cf1c9c258870a80a7143c094404b905a2acc3d5401f803e11741e7830e806b007c0888a4e805b1fbc20287bb093a1fa2014c0290f460f8c3ce40298052091412087c080531f7412487ba803f293c02481328037019c1fb807507fe100c200830b01be00b400d801f0892127c1828605005222e41ec80528053127c4588b7f02e2304200fc30b0802100c1ff83f700ea037c016801b05a600d4003887b020222e417a842d095a060430285310ad6012c01487850abe007c0fc809d01821be43308817015a035a060c35d14ca0b62056ca5b140e1e6a04ec7e70f9620644dd86b1140d007e00f887680a7109c11085d68097165c11d40358616100420183ff07ee01d406f802d003600d401f88b917d2014c025887a80a720b42c588a70b16122201fc4ad0e2500d61ff83f701620c2c200840300ea037c016801b05a621ec506803f11720bd421684ad03f21f9430280350ad6014c37086c90d36055443e80c1013a278429a807f0e1a094428f89df0396297c4554053941a1b543858317015900fe50683f707fe04f200dc60f0c5618cc31a80f10c6a21ec3158485016217fc30782d30d9200fc08482f505fa0b24073813902061f9406083170e221984029801b1025014e253840f081a021c19f805313ee1eba084c6c901620422060c7b711222884430403f8d9218d4319887b0c5602c430780c1021218d431580b10d920554319860f05a60bd40fc8035007d0556414882f14421e8a01ac4f109f200d45bc8129108900fe364863510fa183c31981f90ada1a6c31580b10072027412d81b30b96143c01f81f30a3d030645b87f0807f1b2443e81f90ada1a6c058809d0aca0de428f803f04a2297c40b409d87220a2c196898f030e1e9406087b6805b037c1fb83ff013a00b425686090c1e18ac3198635027b02c407886c907ea1dfa078c0b10daa1c2c07880ad13c220b2056c8b310721edc44882ad1099012e058804a805b027406f83f707fe100c200830b06ce055c304860d0c1e18ac3198635016221ec0168427015a29e438481a10097012c18b870b0d9204262e1877e809720e43db880b0fe2224443086c5104500fe3d387af0cea1e92016c6330072173c2e5802d0b1200fc2638b7d0286065c2d6816b0a5a012c1cd403f8f0a04240a38319007d01163f787bb0f3a1f9c0c287de805b172c2e786350c5602c42b586330072015c2c188e1005a051c3c2804510721d8c09e40458f0a172c214887b0162183c45b8c1702aa16740608087105a09041e08045034d055642e88290f8a1e9c41e81550309055e04e80df0616107c25785ab086a055c30385d30bae23840c7827082af127c1fb80df07fe21ec257848d0c1e18ac2fe80b10156056445b88530c1e055c41787ad10020a74043834482b322cc3db87f11122095443041578c1e16740608a9d105903063da8b630f6502ae18581a902d102762018401013a12bc256824702e5027606f83f707fe1824306860f0c5618cc31a856b016202ac117822715a2027411885cd04b61e1409e80c10b02160c2d5413d916620e43db87f1112221841c0884d087a021c02240ab8c1218cc1fb80df07fe18d443d862b0162183c306830b02de02ac2c083d9027a08a404e80c1116620e43db87f1112221843ea884d087a09040c240c18f0a21ec45b80c1105221540f981568183129c0ab8837018220ba0abc9e10e161a04139851110be17d209ec5cf0446109a055c40106ce2d740558b1f084d04263d5887b10a621043f287ff02da1f2206fc0df02030ffc3ff80f787fe0fd2071c63708060c2c17f8a7b0892127c1718a290651037e31b88f7083e2f62033c3ff08f101761f481f507761bcc34786bb0b9100a62008028808b04b431483e9055a250436a86d70d022f541b780ba805300a40228772805300a41fb80050a1e010c442862b0baa062418c404587ee00140fd807e8053) (q (ReplayFast.packedGroup 6 0x14a016c02d01b1016614482930502022a016c02d019218d424f85d701ba038402c83eb019e117405f80e30ae1038606e849f083218d4185860901c62fa445c832481bb18d4064802d083203742eb84b70a32099c05640dd893e15fc2be85a50b56133c0888930805b18d45e9863501922f8c154802d10f5036e3058171006900b601682a9082900b631a80e10116121c06482a9009203740df85d711ee13c4118825b01ca144c06d802d0fe1036e06d87c881cb022c47b825b0fca210441684ff130e1f22070c6070c0a0bdc0f4402d8fba2b7c01640dd97920b1c5d985aa81b7220c43f8bad10f9035e31a82f50212101c303893104ba128c0f484a103c6035a06cc2a900c9035e08a8a84819b2b0c3ce823d0fb1032615480b590f6170405a40c38f56021c42940b588920e4a057c3750e5e2fcc22280af12362f6431c83db093102be1ba8b8317e5029e2be80d70c11029658385e2807f118401f8ae50b4d027e2ee855a804f15d42c780270209027622680a48093012405540978a1223ba047c63315f5003631a800c811b03dc24d8ae681170aa440b407b892a2c3a03cc09d159e05da03bc2a900ed00de314803680e718944e94063800e086a030c23f0619014e27d81908027004c029405b886e027a02bc629077501460478050809701cc028400f801e039201bc2490309009602d805708e6036200ec5310a8a152452580e9055200940088075003a00dc31a807f1529011643f88830c22221201bc04510a600dc43f80b10096220c2ef870b0e1a1c3c36489df0db2018c0b0882d13b6103c00c886510ee0184249848f10f61d7c42084f908da19dc4d5406397c2103c46c82cf0841012e05884a5006e21fc058870f0db22a54064804b16a22fdc4e0883f0b82211a025c70f0db221ec2e084f4806f09ac1558496803b004401282a90a92220c01b856508960072022c60f0dfe283201bc549055201d401b80b10022143c0db80250a8a14c43b485d1141a01e43f280630096011203cc2a900ea214a01bc0110a1e1064224803680eb004428783f707fa0fec028815b09d2105c2b28a9480230044154847680230aa4008888480d300443b440458fce1eb4417808701c1004600882a90061008631b84650c0a18242c082ef0b5500462a482a9002202342428025149600840228b510a1a112c1b8840902ce0d3c028807500f601e457a85cf16de05d411780a705ea04e40994045804a0074010808d00220094154854d0a9615242a2853108b60974022863708ca0bac03480f8804315241548011011a00942a28531015200845a8804591061e1419c8a0d105a21dc05887c90fca21040fa82bf007725144d540218022023401080c90a8a15240548a0d055202c4012853100762194045887b110620b40148045057e0a7438587110d9219841c48a870f55022e154808d00421024045850d002200942a6854502ce062c02d8581118a06bc306852f05da0ea41c5408b8a1a00840468011004a0aa42a282f50812059c0c5833117890086054808d002200941548a4b0a9615242a2801d06162d44286802105ea03ca010c403004200ec50680b1090a14c4164808b00b22b441cf8b4516660e342b5833f015e030c5f380970e161c44364866116ea0e242068413016a1e743da879b06a21e8a061c891107204b43db40af8052283405880af11661fc445387d51072208c0fa84fb051604c2057c02917ce025c385870d0e221b244ef866116ea0e2450c840d087a1ed43cd835d0f4502a631b88f6812f2f9c2f2408d855201ae1fb8064802318d4055801100932dbc17e824e802303f4055825f0c6a0aa4525854b0a8a025c035812f08ae28f401e80490132127c0f484a30c0603fc0f0852f019a00441cd406b804a097c31a8ab108922a52012c08d0552292c2a585490a8a14c406e80af018600ec01282af01fa046c25c8a0d00d61434086830b019602a45f084850162181406d8051066e0cec1e583870b9e0f7c10a807d06721f24429887b105a196c09e410d82be04344a18beb02ed02a62a582af0dea14341548a4b0a920c2c0658473090a0f5c1e680db01520e1a035c025011a152c157811b097203f406180af01ba0aa42a685490a8a01ac14189830b0a0c2c0658215016208c4199839517c228342e0886f10ce1ea43e38185105501ae089854b0a8a023401280fd00d60abc08d80af01ba0aa45258549013a0be417b8601021a16ac065848501b6014419d833d07b9044e04680250a960abc08d80af01ba181c04e810d0225046e2c185810a4616ac17c828081fb18d405582f905ee093a012c0af01ba023401289030b9a098c2a582a9012e2d1407e81130c0e1814297811f03510096057802502260eac1fb8a9481fb160c291817701fa044e1858a9481fb057c0a240ab8c6a1824303858303d10096046802508aa06fa012c02504c60374061803b015e02341548a4b0a9615242a28531026e02ac0b880fd0852112c228840902ba02c408d84e3164e0e1a07eca0d007614c457e8579071a0fdc19f80b101fa214c209840d00fa086414488a90bc21c443308243087a1e843cf87a30f6a1d0c3cd40fd81621b2438582790bbe1222055c5450a960234057802504c604dc06e80c300760aa452585490a6203f408985cf12fe02aa089c2630ba60ec430384290896) (ReplayFast.packedGroup 6 0x4b428485d50462189444d842901fa21f42e387310b8a1ffc03f80ef0f921f94559801910a619fc35686d3140625ac39b802b03da10cc04181f10196030406f846b07ca01ca053c08b018a029c302407780da142444d8687089a2a52036c0fd003e21fc014800d10ee02e4416860905a621ec03b87ab00ca01b42e188410ffe01fc3e480e3175101de43d85c30ffe290c1724029806221ec24680fd10fa02e4416807f0f9200a404582f50c0e0f6c066887f00ee1c244418b5d00a629fc3f240cd85ea181c1ed839d01da047408c8470805301fc3e4800d10ee02e441685c70e6204140038509113603bc441868708521f940148625051a00243d58ab30cfe1ab4369812d10a600ac0f68737074612fc50180dd07c20332082c07f0f9203f40068877017220b443f801f0c5201940368a4310821eac1f48057025a110432a40fd90f600c421682e48173001443d80b90ba20b92037c5d1001a0bac03740b990f603f44208005001a21dc183887d07ea1ffc05c88f701f221fc4418b6310a617042228864820721f443b887f019e007c2838535134d03f6002806d0a1a21941b884dc81f3003400382eb0db623dc46483af0566108c0f3822c81e720b414586290f922d4c0a040ef8c660c7a075c64113190176220805c81cf0d541e540e58d8209fa04bc641131a025a071c6b100ad025e04b8953038a23aa070c50b001a283206fc53d0a760302027c29b0255005e2778016808313bc020804e804f13bc020802681bb13bc25540db89de07da06cc04109de19da06bc4ef0082073206ac0410215000602084ef0001034e020897c819b010427788be819713bc02085b8818713bc33640c189de19aa05dc11906b1021615482bd0c620212057c2bd050a16d419781c5050902a6153834103ae0aca050c8cd035a06f2038c25300e22bd204fc1b510a5011e43f80071101007631f818280130aa416b807901de003402380cf0012011c0778879003a1a6404f80af166a0b4410e80bb0e921f2204fc0ef008e00741fb8865013e023c2e28374813f011c00480a080f303bc00489211676027c0238685003a14c43ae804d801a18cc4ad857b0c0e0b4c08f88ad033214ac1e983f7076d00160028884803b011c0028885008e002434289210526177400680b10bce1c1c298809f0c1e00742bd860705a622b40cc8528803b10ec29f887e80130aa40188005110a002449082930bba080c006804d0b1a01e400e8b3b0bc614c40588453082e235c272850f005101e60068921019a0bac31b800d0bba178c34a80b110fa1114010806f8c0e246c2c08498809b21fc28486330baa1a1c11880198d320a4c1038009018611140324009855201bc284887f003224841498005013202a40378509003a178c231800d0bba0aa405883fb16760e9c298827504060b2427786850d321a54151887d07ee032c012813b001208c412e88f9040e0a4446b807d0ce60d5c34980c1033e06640a181a301aa09dc02682d30206043c117400981960aa403c81ab018200241ab8227027e13aa03cc1990286278c13b406f8d32248403740198d32248400c806f8ba617643078231167623b4298814709cd006603c800509de1a1434c892105261424287801d01320aa459d85e3001a14c41d383390d2a0a8c00c8207170220b200cc5e310fa1774058846307f6006403e80eb083619cc338835701961a4c34480c10276067c0cc806f180d01e600280990c6e174c2848079000a026400682a9019f21fc066c62110ed01e634c8293000a033404c89e90462081c476814711f218dc00682a909de1a1449085dd1676178c0dc83a701620a443388689019601e40a2819904ee09ec0838a32819b09ac50a40bb840603343de82370f3502e641689b70ffd028634c8140800b02842058004814317e42dd8bcd092d0106154875e802f19cc02086a90cd2005c152408583d60b1200dc82d003621ea036c50d1225013e124812d0066110433f868d0d5a1ae43698085017202ec0928373145e12f403680a1078a0f9433d867d0cda013c0a781d3140902e60968249017102b61fd80cb035a03040d580ac801f045c00740c9819606b446684de818314a429683d5073502b61b480ac817f220c41687c90a7e052a056c28105e60bc42d540ab84ce285204cc22b1512218a04bc64104c60af4193832f02220b3409a40358a6a00d2031c20110f9017e315800d0552018c13383d10b322c9422183b9009323ac0e881c501bd00ee43e88410f9221e441683ef10a500d601d89d6805b09a422980d301cd007e19c82a910f615b443e401d8bba142c0068ada8037006c43e4005800a11da006c4b70c6a032401681bf0a1a003402f80ad0c6a00345c78a948037014c3e4400d801a006c24f80d88037097c31a80c9005a175c04b86050c122d9c18e845c801b00b406481bf0a1a18d404b800d01fa02ac024801d02e22f6c0f48034801b00b406481bf0a1a18d404b800d093e026400d80db0e12007a00dc02d019206fc28686350bae094c00d4099819218d406b88b0801b0aa443d82a9105a00b406481bf0a1e0aa43e4802d019218d404b85c110da21bc006805317c61f8a006c7a9005a03240df850d107e025c31a887301820b0c006808b0fc621441458a61010e10fc34f865f0d06103c4b5846302460ed404c40538a6a)))) (q (q (ReplayFast.packedGroup 6 0x2e003864104c60af40578ae701f60b12004c01910f60044004801b072d002643d801910ee0024420800b0bf218ac02183ed09c1002600c800910f5004600c887b0a2e210400888770013004c004401b88920b92004c01d0032171c000887900d6214c1a48047105a00242318629086221f457387e50bde17cc29882890b821e5c43286e7154e1a8400d401d8032001c2e3804700d6214c004846302f6000443c8731060e09ac320890d158a2d3c12584f10a2e022c43e801f10f621044c885330b821b7436f88650dd21bc4224851b11ce21dc1d0819d03360fa423480db0b29006600c887a8037263c3d5401980d60024058800d0015004e315800a8013002403588528013004443b80090f56006c47288410872004c441800110f2019422680d10031006e43d801b10fe18cc005401b8026220c008887700121eac00088790a7e21ec58183991081004e0fd80090f560e6442085c7008e004443b800110f22a9c43d802310c9002600487e504ce006c441801310ee18fc05a85d6802721ec00580090fca099c01288650562210400e848d0036220c00385c7008e004c31589b3004e008402f4027800221e441685550559009600e887b096e171c00d8883008e00243f2800110f210740118491108218ac22f401d90f60b9443d801d0daa006c44180070b8e011c00487e504ce0ac442082ad138220b430b84b30132174402f401d8b8e006c4418047000221e427980090fca099c37086c90b8221941588841091626844f2401b80121f9400d88411266112c032401b80121f9400d887f017a001200dc5dd0b1a006c067800d0089006e0008879003617742058587000221e4224853910c9006e00487e50026000443c84d3003321fc1a6887a802710a421f893310810026004843d10ee004600680048013021c00088790b8e004442089e50d961b3c48088d50d421b4c009882d04820024441804713220ab443e887714ba0072004c6c90e16000443c8009053a1454557887e8027000443c8087002221044f286cb11aa0b4443f8013110625c443d4013800221e404380111082279436588d505a221fc4c8887d04d602cc205890d016e116c43d85d10015004628b80111106004c1358ac4802700444418087040602cc0008879105a09044c986cf12021a8433086d302a6004c43285c50ffe0fb4315863f0922183c0da4013905a09042e380470a2e1cc40dd802f00860ac443b860f00f6096c09687ff05c207bc260804f01a5004628b8087081e002636786c90d421c2c00482d1105a2d6c14e8099167e023c3ff40098bba000443c887f0a7e177c307892301c1000600c8001105a18dc002400180021f9400482530061002600488410a1a2724032400980d60db400087e5003211dc04c863310fe003443b862b060e214c058843900121f2400887ab006e21ea008c01908ee0264319887f060e18ac00087e506da00243e481f50c1e220c00680b110ee141c01a887d04d221ec0088013066a13ac0b2814702be2ae400d8529082a00340138b43004a06ba00dc63310fe141c0fa800d10ee15ac2ff805714fe1bcc3ff868f0471004e183801908ee0264315863300021f941b6800910fe1f240fa860f1106003405888770a0e00d443e801110f6237429385ff0b0216ac05184148013004c0b180ab005200e406382648003014c43283f70036006423b80990c6621fc01587ab00a6219422683430f9207d400487ff046618ac441829d001a21dc307873110a602c44f080f1077a0184385870d0e1e1c440a38149029a01f4044808105ba0b7c36489df0db2198400080d3062a12ec091838506c614c42e684e68037006423b80990c6621fc01587ab00a6219422683430f9207d400487ff046618ac441829d0c1e01744f080f1077a1c440a3807d0cc20c5409183630b9a13a423b8099001a21dc00c862b0c6600ac3d5805310ca00243ff88830c1e21fc119844d0686017414e83f710a610e442080f1028e0c1c1a783530036298a02ec00d07ee02c200dc0690035014e00484dc805700243ff852508ee02640068877003218ac0158882801311dc04c800d10ee00643158883060e002443280270f5600ae1fb8ab310a5009e5a8844d0aca0fdc04e4009804e214c015835510820cfc101801908ee0264319887f001a21dc3158883060e21ec27c89dd0d7224840048063011601d4056402b804e214c20e8203003211dc04c86330c560c1c2e3887b00561eac02e80531082280c2868741176e039a029c01908ee0264319887f09f2014a02ec00d0ad6007c0128075015a0f0a029c01908ee0264319887f001a21dc1f4862b11060a7430786570a62139402e850f0f9100ae43d8203003211dc04c863310fe003443b862b11060c1c3078b3916a21f24420805310fa0094008802b09d6022c56a80790a521bc42b58056804f006423b80990c56220c319887f001a21dc307873108ce10ac4f0870b0e1a1c3c36489df0db22acc1bd81270f562d44420846d137e123c06c887b09f204844d28543004d00ae00880ac8053058c28782670326065c0ec8ad9135205e200cc005017220b40068877005201b4003850911061754312823100ee1eac09680a7051a0064432891710a602c405282d50ffe2acc07787e4803302e4416806d000e220c01480a7051a003443b80770f56) (q (ReplayFast.packedGroup 5 0x1c2c37080090f9220b403387e504d221ec4978147042600140068877000e21fc00088790a7e003c4dc870b0dc200243e4882d00ce1f9413480cf0bba02c443d892f028e004438689df137615ac3648013042e01f404884a901420c2a007c0090f92000443c882d000e21fc03387e5000a004c2ee800d001e00b4049826908a600f409483831526085c20d89f30759003e00487c9000221e4003887f00ce1f940fa8005002614fc00680cf002221dc3d580150ad60064144828d0116026c00788650dce198453682d30c1a171412389290ffd00660ef85e0801f0fec14484d7028e086404a80510192003c4c1401583ea19944dd896901161be4144866107f629b416982830502260c02581a50f21004e003887f000221e429f8005001a033c008887700121f2443e801f00261f9400a882d03ea26ec4b486f30de20a2437086811242267c58589b904d2094c0a383f70f561ffc10c886500fa016a00ac0130fca001c00f887d10fe000443c853f000a003406785dd002221dc00487c90e3e10a400c8853016226e400a80d70e161c3438788410dc21a044ef86d908b22c2c52387ab02fa05fc0924019800a004c3f2801901161c7c1318637000221e443e8007003e21fc29f800d019e004443b80090f92171c398898d140624743d583e9020600cc43286570cb21bcc3788297052a11ac37086bb0dd6030426a836101ca146a00cc2630c6e00344638341015202ec25c4013800e007c43e887f000221e4002800d019e177400880090f92080c4ea80bf0dba2354374870d11ce11d434a819905d20162003c011000a003443b80090f92000443c80071106004c3f28019105a189400d84ff1505006e00487c900261f9400c882d000221e40038883000a18cc008800d10ee15ec303801b01160bd4018401b847e18940a887490c5a2a0c34b8a530a62198c0264019800a1634183801910ca006c2e285628037004c3f280090f92006c3d58245000221e40a8800711060014319801112da1b9c35088ed0116029c066803080330064002401b800a29f4000887904da21040028b3510a60d240068007016200243e480130fca0544008887711fa2192009c87b05ca001400980198c6600fa009c87b000221e40038883000a18cc008800d10ee00243e48731105a189400985131082006404583f50ffe24fc00d87ab0b822194222885301620d2449389210081006e4168019011600240098513007a2104002800d10ee001c4418625000221e4319802d1396214c0588865069215a4493401990f6001431982750dc6029c15982e4802721ec002863305961052008c0090f92000443c84f710f5) (ReplayFast.packedGroup 4 0x443c8011000e21fc43b862900121f240fa85f10a62054411f80190516022c4a387ff053203a439886af0de626744dd859b01a615dc43d4003800e21fc00487c9001620b40fa8005001a21dc314800f110618ac008800110f20a2400985310a9e000c3f28151047e006623d86af0de6273a009c0070012001400788830c56000443d80130fca25742e187ff085a102403840138002001400788830c5600341a5887b0bde118c43b800710fe002c41686290012080c46985c30ffe101c009848d013d004e2db85190d0d002e002800f110618ac00585d10042219403784dc801700243e4800110f20014003800f1106002c3f28151001a18ac43f887d13aa1b9c350801301d61eac1228205051217c42f9804904ae00c2009c005001e220c3158007001a000400982890be224141624013800221e4003887f00120014007888300161f943e4887d13aa1b9c35081510c56081411a80f90ffd002e0068443012e002c042400f8026001400780210c6e21ec0378414802b114428c400f800e21fc00487c9105a07d400088790a7e001400680cf0bba004443b8731001e214c05889b90e1a1c3c38889df0db219844dd859b07ce006400a87aa803309244e38019054229b414f80c303aa035200ac005001a21dc003887f000221e429f800f1372))) (q (ReplayFast.packedGroup 3 0x11644ac4013801e220c001887d000e21fc000887900121f24005882d000a003443b8629003e2a043f2862b006224fc00a82ca8007001c43f80090f92002c41681f5000a003443b8629001e220c315800110f2000c046810101ee1f94045828902a208fc079893d0f560b544de87fe80070014006800f110618ac00185f3058a03fc00987e500aa00c2009c00f1106001431580030be6003416280f501d217c42988853000e21fc00487c9001620b40fa88770c52004400088790e62054411f801905160a6404589470ffe004c370868f0d36150426d8301002d004e0078883000a18ac00185f3001a0b1407a800b105a) (q (ReplayFast.packedGroup 1 0x21e400487c9000a003443b8011000e21fc00788830c56002c416862903ea000c43e801f0a662a042c987e50df207ac330801300760b1414487370f56) (ReplayFast.packedGroup 0 0x15482d70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1680539 : (runProg 6 (evenMask 217) (s1680539,get4 s1680539 0) p1680539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h45 h58 h59 h105 h115 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1680539 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1213,(R u121 (R u105 Z2104 105) 121),Z3247⟩,⟨⟨Z431,(R Z4137 u45 45),Z431,Z431⟩,(R (R Z1476 u89 89) u125 125),Z2372,Z3434⟩,⟨(R u70 Z679 70),Z1584,Z2660,Z3866⟩,⟨Z973,Z1839,Z2846,Z3987⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4086,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1354,(R u105 Z2200 105),Z3278⟩,⟨⟨Z500,(R Z4153 u115 115),Z500,Z500⟩,Z1497,Z2416,Z3570⟩,⟨Z735,Z1623,Z2729,Z3910⟩,⟨Z1035,(R u6 Z1914 6),Z2889,Z4018⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4104 u45 45),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1387,Z2241,Z3303⟩,⟨Z560,Z1523,Z2461,Z3661⟩,⟨(R u65 Z824 65),Z1695,Z2765,Z3934⟩,⟨(R u70 Z1095 70),(R u7 Z1973 7),(R u59 (R u57 Z3013 57) 59),Z4035⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4121,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1413,(R Z2326 u125 125),Z3339⟩,⟨Z625,Z1541,Z2583,Z3778⟩,⟨Z882,Z1751,Z2801,(R Z3962 u45 45)⟩,⟨(R u71 Z1150 71),Z2016,(R (R Z3180 u58 58) u61 61),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1293 u25 25) u58 58),(R u105 Z2112 105),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z440,(R Z4141 u115 115),Z440,Z440⟩,Z1481,Z2378,Z3446⟩,⟨(R u7 Z704 7),Z1593,Z2684,Z3875⟩,⟨Z979,Z1849,(R Z2855 u115 115),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1371 u89 89) u123 123),Z2223,Z3284⟩,⟨⟨Z516,(R Z4157 u115 115),Z516,Z516⟩,Z1509,Z2422,Z3603⟩,⟨Z751,Z1636,(R (R Z2748 u113 113) u125 125),Z3916⟩,⟨Z1043,(R u70 Z1935 70),Z2898,Z4022⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4108,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1392,Z2255,Z3308⟩,⟨Z572,Z1529,Z2483,Z3710⟩,⟨Z847,Z1707,Z2784,Z3946⟩,⟨(R u70 Z1102 70),(R u71 Z1988 71),(R Z3078 u58 58),(R Z4039 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4125,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1417,Z2342,Z3353⟩,⟨Z633,Z1564,(R (R Z2591 u113 113) u122 122),Z3801⟩,⟨Z894,(R Z1796 u115 115),Z2805,(R Z3968 u115 115)⟩,⟨(R u71 Z1156 71),Z2028,(R Z3184 u58 58),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1312,(R (R Z2141 u41 41) u58 58),Z3266⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,Z1487,Z2388,Z3512⟩,⟨(R u71 Z720 71),Z1611,Z2689,Z3879⟩,⟨Z998,Z1880,Z2880,(R Z3998 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4095,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1375,Z2227,Z3294⟩,⟨⟨Z526,Z4162,Z526,Z526⟩,Z1513,Z2430,Z3617⟩,⟨Z781,(R u1 Z1647 1),Z2753,(R Z3921 u45 45)⟩,⟨(R Z1053 u69 69),(R u70 Z1944 70),Z2910,(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4113,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1404,Z2263,Z3315⟩,⟨Z578,Z1533,Z2487,Z3756⟩,⟨Z860,Z1725,Z2788,Z3952⟩,⟨(R u7 Z1126 7),(R u71 Z1997 71),Z3098,Z4043⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4129,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1422,Z2358,Z3376⟩,⟨(R u70 Z664 70),Z1571,Z2647,Z3827⟩,⟨Z929,Z1820,Z2810,Z3974⟩,⟨Z1174,Z2060,(R (R Z3206 u122 122) u125 125),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4082,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1320 u89 89) u122 122),Z2154,Z3273⟩,⟨⟨Z471,Z4149,Z471,Z471⟩,Z1492,Z2411,Z3564⟩,⟨(R u71 Z727 71),Z1615,(R Z2696 u115 115),Z3898⟩,⟨Z1004,Z1895,Z2884,Z4007⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,Z1380,Z2234,Z3299⟩,⟨⟨Z552,Z4166,Z552,Z552⟩,Z1518,Z2450,Z3653⟩,⟨Z790,(R u65 Z1679 65),Z2759,(R Z3927 u115 115)⟩,⟨(R u6 Z1076 6),(R u70 Z1950 70),(R u59 (R u57 Z3003 57) 59),Z4031⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4117 u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1409,Z2269,Z3331⟩,⟨Z610,Z1537,(R (R Z2565 u49 49) u58 58),Z3762⟩,⟨Z873,Z1741,Z2794,Z3958⟩,⟨(R u71 Z1142 71),(R u71 Z2003 71),(R (R Z3102 u122 122) u123 123),Z4048⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R Z4133 u45 45),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R Z1451 u25 25) u61 61),Z2365,Z3386⟩,⟨(R u70 Z673 70),Z1576,Z2653,Z3832⟩,⟨(R Z950 u115 115),Z1828,Z2817,Z3982⟩,⟨Z1200,(R u121 (R u105 Z2096 105) 121),Z3211,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1269,(R u121 (R u105 Z2106 105) 121),Z3257⟩,⟨⟨Z433,(R Z4138 u45 45),Z433,Z433⟩,(R (R Z1477 u89 89) u125 125),Z2374,Z3437⟩,⟨Z682,Z1585,Z2663,Z3868⟩,⟨Z975,Z1841,Z2847,Z3989⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4088,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1356,Z2203,Z3279⟩,⟨⟨Z506,(R Z4154 u115 115),Z506,Z506⟩,Z1499,Z2418,Z3589⟩,⟨Z739,Z1624,Z2730,Z3911⟩,⟨Z1037,(R u6 Z1920 6),Z2890,Z4019⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4105,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1388,Z2242,Z3305⟩,⟨Z563,Z1525,Z2472,Z3663⟩,⟨(R u65 Z830 65),Z1698,Z2768,Z3936⟩,⟨(R u70 Z1097 70),(R u7 Z1974 7),(R u59 (R u57 Z3014 57) 59),Z4036⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4122,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1414,Z2329,Z3341⟩,⟨(R Z627 u69 69),Z1547,Z2586,Z3780⟩,⟨Z886,Z1754,Z2802,Z3964⟩,⟨(R u71 Z1152 71),Z2019,(R (R Z3181 u58 58) u61 61),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1295 u58 58),Z2117,(R Z3262 u123 123)⟩,⟨⟨Z450,Z4142,Z450,Z450⟩,Z1482,Z2379,Z3496⟩,⟨(R u7 Z706 7),Z1604,Z2685,Z3876⟩,⟨Z986,Z1850,(R Z2857 u115 115),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1372 u89 89) u123 123),Z2224,Z3291⟩,⟨⟨Z519,Z4158,Z519,Z519⟩,Z1510,Z2424,Z3613⟩,⟨Z755,Z1637,(R Z2750 u125 125),Z3918⟩,⟨Z1045,(R u70 Z1938 70),Z2906,(R Z4023 u45 45)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4109,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1393,Z2257,Z3309⟩,⟨Z574,Z1530,Z2484,Z3712⟩,⟨Z854,Z1710,Z2785,Z3947⟩,⟨(R u70 Z1103 70),(R u71 Z1991 71),Z3095,Z4040⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4126 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1419,Z2343,Z3372⟩,⟨(R u6 Z651 6),Z1567,(R (R Z2592 u113 113) u122 122),Z3803⟩,⟨Z897,(R Z1798 u115 115),Z2806,Z3970⟩,⟨Z1163,Z2042,Z3198,(R Z4057 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2142 u41 41) u58 58),Z3267⟩,⟨⟨Z463,Z4146,Z463,Z463⟩,Z1488,Z2389,Z3524⟩,⟨(R u71 Z721 71),Z1612,Z2690,Z3881⟩,⟨Z1001,Z1884,Z2881,Z4000⟩⟩,⟨⟨⟨Z161,(R Z4096 u115 115),Z161,Z161⟩,Z1376,Z2228,Z3295⟩,⟨⟨Z527,Z4163,Z527,Z527⟩,Z1514,Z2432,Z3619⟩,⟨Z786,(R u65 Z1670 65),Z2754,(R Z3922 u45 45)⟩,⟨(R Z1054 u69 69),(R u70 Z1946 70),Z2911,Z4027⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4114 u45 45),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1405,Z2265,Z3317⟩,⟨Z579,Z1534,Z2541,Z3759⟩,⟨Z863,Z1731,Z2790,Z3953⟩,⟨(R u7 Z1127 7),(R u71 Z1999 71),(R (R Z3099 u122 122) u123 123),Z4044⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4130,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1427,Z2359,Z3378⟩,⟨(R u70 Z667 70),Z1572,Z2648,Z3828⟩,⟨Z935,Z1823,Z2811,Z3976⟩,⟨Z1178,Z2061,(R (R Z3207 u122 122) u125 125),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4083,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1321 u122 122),(R Z2169 u122 122),Z3274⟩,⟨⟨Z472,Z4150,Z472,Z472⟩,Z1493,Z2412,Z3566⟩,⟨(R u71 Z729 71),Z1618,(R (R Z2721 u49 49) u61 61),Z3904⟩,⟨Z1013,(R Z1900 u69 69),Z2885,Z4015⟩⟩,⟨⟨⟨Z188,Z4101,Z188,Z188⟩,Z1381,Z2235,Z3300⟩,⟨⟨Z553,Z4167,Z553,Z553⟩,Z1519,Z2456,Z3654⟩,⟨Z792,(R u105 (R u65 Z1681 65) 105),Z2761,(R Z3928 u115 115)⟩,⟨(R u70 Z1089 70),(R u70 Z1951 70),(R u59 (R u57 Z3010 57) 59),Z4032⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4118,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1410,Z2271,Z3333⟩,⟨Z612,Z1538,(R Z2567 u58 58),Z3763⟩,⟨Z875,Z1743,Z2796,Z3959⟩,⟨(R u71 Z1144 71),(R u71 Z2004 71),(R Z3103 u123 123),Z4049⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R (R Z4134 u45 45) u115 115),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R Z1453 u25 25) u61 61),Z2367,Z3424⟩,⟨(R u70 Z674 70),Z1578,Z2654,Z3854⟩,⟨Z951,Z1831,Z2834,Z3983⟩,⟨Z1207,(R u121 (R u105 Z2098 105) 121),(R Z3235 u61 61),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4071 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1291 u25 25) u58 58),(R u121 (R u105 Z2107 105) 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z434,(R Z4139 u45 45),Z434,Z434⟩,(R (R Z1479 u89 89) u125 125),Z2376,Z3439⟩,⟨(R u7 Z695 7),Z1586,Z2665,Z3873⟩,⟨Z976,Z1847,(R Z2853 u115 115),Z3992⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4089,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1365,(R u105 Z2209 105),Z3280⟩,⟨⟨Z510,(R Z4155 u115 115),Z510,Z510⟩,Z1505,Z2419,Z3591⟩,⟨Z746,Z1625,Z2742,Z3912⟩,⟨Z1039,(R u6 Z1923 6),Z2891,Z4020⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4106,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1389,Z2252,Z3306⟩,⟨Z566,Z1526,Z2474,Z3670⟩,⟨(R (R Z840 u89 89) u113 113),Z1701,Z2780,Z3938⟩,⟨(R u70 Z1099 70),(R u7 Z1976 7),(R u59 (R u57 Z3015 57) 59),Z4037⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4123 u45 45),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1415,Z2340,Z3351⟩,⟨(R Z628 u69 69),Z1561,(R (R Z2588 u113 113) u122 122),Z3782⟩,⟨Z889,Z1777,Z2803,Z3966⟩,⟨(R u71 Z1153 71),Z2022,(R Z3182 u61 61),(R Z4054 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4076,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1306,(R (R Z2138 u41 41) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z453,Z4143,Z453,Z453⟩,Z1485,Z2382,Z3509⟩,⟨(R u71 Z714 71),Z1609,Z2687,Z3877⟩,⟨Z988,Z1851,Z2859,Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4093 u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1373 u123 123),Z2225,Z3292⟩,⟨⟨Z521,Z4160,Z521,Z521⟩,Z1511,Z2425,Z3615⟩,⟨Z758,Z1638,(R (R Z2751 u113 113) u125 125),Z3919⟩,⟨Z1048,(R u70 Z1940 70),Z2907,Z4024⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4111,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1402,Z2259,Z3312⟩,⟨Z575,Z1531,Z2485,Z3713⟩,⟨Z856,Z1716,Z2786,Z3948⟩,⟨(R u7 Z1113 7),(R u71 Z1993 71),Z3096,Z4041⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4127,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1420,Z2346,Z3373⟩,⟨(R u6 Z653 6),Z1569,(R Z2593 u122 122),Z3806⟩,⟨Z907,Z1799,Z2807,Z3971⟩,⟨Z1168,Z2054,Z3204,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1318 u89 89) u122 122),(R Z2143 u58 58),Z3268⟩,⟨⟨Z466,(R Z4147 u115 115),Z466,Z466⟩,Z1490,Z2392,Z3546⟩,⟨(R u71 Z723 71),Z1613,Z2691,Z3883⟩,⟨Z1002,Z1886,Z2882,(R Z4003 u115 115)⟩⟩,⟨⟨⟨Z162,Z4097,Z162,Z162⟩,Z1377,Z2229,Z3296⟩,⟨⟨Z540,Z4164,Z540,Z540⟩,Z1516,Z2433,Z3620⟩,⟨Z787,(R u65 Z1673 65),Z2755,Z3924⟩,⟨(R u6 Z1071 6),(R u70 Z1947 70),(R u59 (R u57 Z3001 57) 59),Z4028⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4115,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1406,Z2266,Z3319⟩,⟨Z580,Z1535,(R (R Z2562 u49 49) u58 58),Z3760⟩,⟨Z866,Z1733,Z2792,Z3954⟩,⟨(R u7 Z1130 7),(R u71 Z2000 71),(R (R Z3100 u122 122) u123 123),Z4046⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4131,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1428,Z2361,Z3382⟩,⟨(R u70 Z668 70),Z1573,Z2650,Z3829⟩,⟨(R Z947 u115 115),Z1824,Z2812,Z3978⟩,⟨Z1181,Z2063,(R (R Z3209 u122 122) u125 125),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4084 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1322,Z2170,Z3275⟩,⟨⟨Z474,Z4151,Z474,Z474⟩,Z1494,Z2413,Z3568⟩,⟨(R u71 Z730 71),Z1619,(R (R Z2722 u49 49) u61 61),Z3906⟩,⟨Z1019,(R Z1901 u69 69),Z2886,Z4016⟩⟩,⟨⟨⟨Z189,Z4102,Z189,Z189⟩,Z1383,Z2236,Z3301⟩,⟨Z557,Z1520,Z2458,Z3656⟩,⟨(R u1 Z798 1),(R u105 (R u65 Z1684 65) 105),Z2762,Z3930⟩,⟨(R u70 Z1091 70),Z1952,(R u59 (R u57 Z3011 57) 59),Z4033⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4119,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1411,(R u105 Z2309 105),Z3335⟩,⟨Z616,Z1539,Z2579,Z3775⟩,⟨Z876,Z1744,Z2797,Z3960⟩,⟨(R u71 Z1146 71),Z2005,Z3158,Z4050⟩⟩,⟨⟨⟨Z421,(R Z4135 u45 45),Z421,Z421⟩,Z1457,Z2369,Z3427⟩,⟨(R u70 Z676 70),Z1579,Z2657,Z3860⟩,⟨Z962,Z1836,Z2840,Z3984⟩,⟨Z1210,(R u121 (R u105 Z2100 105) 121),Z3245,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4073,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1292 u25 25) u58 58),(R u121 (R u105 Z2109 105) 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z437,Z4140,Z437,Z437⟩,(R (R Z1480 u89 89) u125 125),Z2377,Z3443⟩,⟨(R u7 Z700 7),Z1587,Z2666,Z3874⟩,⟨Z977,Z1848,(R Z2854 u115 115),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4090,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1370 u89 89) u123 123),(R Z2221 u123 123),Z3281⟩,⟨⟨Z512,(R Z4156 u115 115),Z512,Z512⟩,Z1508,Z2420,Z3596⟩,⟨Z749,Z1635,(R (R Z2747 u113 113) u125 125),Z3914⟩,⟨Z1041,(R u6 Z1925 6),Z2897,Z4021⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4107 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1390,Z2254,Z3307⟩,⟨Z568,Z1528,Z2482,Z3708⟩,⟨Z845,Z1704,Z2781,Z3944⟩,⟨(R u70 Z1100 70),(R u7 Z1978 7),Z3052,Z4038⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4124,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1416,Z2341,Z3352⟩,⟨(R Z632 u69 69),Z1562,(R (R Z2589 u113 113) u122 122),Z3783⟩,⟨Z892,(R Z1795 u115 115),Z2804,(R Z3967 u115 115)⟩,⟨(R u71 Z1155 71),Z2025,(R (R Z3183 u58 58) u61 61),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1309,(R (R Z2140 u41 41) u58 58),Z3264⟩,⟨⟨Z457,Z4144,Z457,Z457⟩,Z1486,Z2387,Z3510⟩,⟨(R u71 Z717 71),Z1610,Z2688,Z3878⟩,⟨Z992,(R (R Z1874 u5 5) u45 45),Z2862,(R Z3997 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1374 u89 89) u123 123),Z2226,Z3293⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,Z1512,Z2427,Z3616⟩,⟨Z778,Z1639,(R (R Z2752 u113 113) u125 125),Z3920⟩,⟨(R Z1051 u69 69),(R u70 Z1941 70),Z2909,Z4025⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4112,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1403,Z2261,Z3314⟩,⟨Z577,Z1532,Z2486,Z3715⟩,⟨Z858,Z1722,Z2787,Z3950⟩,⟨(R u7 Z1124 7),(R u71 Z1994 71),Z3097,(R Z4042 u115 115)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4128,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1421,Z2357,Z3375⟩,⟨(R u70 Z661 70),Z1570,Z2613,Z3823⟩,⟨Z926,Z1803,Z2809,Z3972⟩,⟨Z1172,Z2059,(R (R Z3205 u122 122) u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4081 u45 45),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1319 u89 89) u122 122),(R u105 Z2145 105),Z3272⟩,⟨⟨Z469,Z4148,Z469,Z469⟩,Z1491,Z2410,Z3563⟩,⟨(R u71 Z726 71),Z1614,Z2693,Z3884⟩,⟨Z1003,Z1892,Z2883,(R Z4004 u115 115)⟩⟩,⟨⟨⟨Z163,Z4098,Z163,Z163⟩,Z1378,Z2230,Z3297⟩,⟨⟨Z550,Z4165,Z550,Z550⟩,Z1517,Z2435,Z3632⟩,⟨Z789,(R u105 (R u65 Z1675 65) 105),Z2758,Z3926⟩,⟨(R u6 Z1074 6),(R u70 Z1949 70),(R u59 (R u57 Z3002 57) 59),Z4030⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4116,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1408,Z2268,Z3320⟩,⟨(R (R Z602 u5 5) u45 45),Z1536,(R (R Z2563 u49 49) u58 58),Z3761⟩,⟨Z872,Z1736,Z2793,Z3956⟩,⟨(R u71 Z1139 71),(R u71 Z2002 71),(R (R Z3101 u122 122) u123 123),Z4047⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4132 u45 45),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1450 u25 25) u61 61),Z2363,Z3384⟩,⟨(R u70 Z670 70),Z1575,Z2651,Z3830⟩,⟨(R Z949 u115 115),Z1825,Z2813,Z3980⟩,⟨Z1184,(R u121 (R u105 Z2093 105) 121),(R Z3210 u122 122),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4085,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1353,(R u105 Z2197 105),Z3276⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,Z1496,Z2414,Z3569⟩,⟨(R u71 Z732 71),Z1620,(R (R Z2725 u49 49) u61 61),Z3908⟩,⟨(R Z1027 u5 5),(R u6 Z1912 6),Z2888,Z4017⟩⟩,⟨⟨⟨Z190,Z4103,Z190,Z190⟩,Z1386,Z2238,Z3302⟩,⟨Z559,Z1522,Z2460,Z3658⟩,⟨(R u65 Z821 65),Z1693,Z2764,Z3932⟩,⟨(R u70 Z1093 70),(R u7 Z1967 7),(R u59 (R u57 Z3012 57) 59),Z4034⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4120,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1412,(R u105 Z2315 105),Z3337⟩,⟨Z622,Z1540,Z2580,Z3776⟩,⟨Z880,Z1745,Z2800,(R Z3961 u45 45)⟩,⟨(R u71 Z1148 71),Z2011,(R (R Z3179 u58 58) u61 61),Z4051⟩⟩,⟨⟨⟨Z424,(R Z4136 u45 45),Z424,Z424⟩,Z1468,Z2371,Z3433⟩,⟨(R u70 Z677 70),Z1581,Z2659,Z3861⟩,⟨Z963,Z1837,Z2841,Z3986⟩,⟨Z1212,(R u121 (R u105 Z2102 105) 121),Z3246,(R Z4068 u45 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1680539 ok1680539)
