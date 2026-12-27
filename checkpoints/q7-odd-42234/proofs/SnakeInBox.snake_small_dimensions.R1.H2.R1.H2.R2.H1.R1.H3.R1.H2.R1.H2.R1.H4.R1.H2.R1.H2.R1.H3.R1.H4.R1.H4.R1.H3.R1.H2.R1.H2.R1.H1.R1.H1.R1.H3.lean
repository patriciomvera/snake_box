import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 1053962173263995074) (lf 9150666052579047833768)) (node (node (lf 1187857) (lf 12483338298) (lf 1187857) (lf 1187857)) (lf 3557072917) (lf 122609976533143) (lf 62129454063665)) (node (node (lf 7969822190145161576584) (lf 11275477032) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026781) (lf 68725987057749) (lf 17114833089)) (node (node (lf 2886000675) (lf 139649252048936) (lf 2886000675) (lf 2886000675)) (lf 1450199766641705027) (lf 59930162274341) (lf 3309863))) (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 1695823) (lf 68726792478821)) (node (node (lf 29138736029715) (lf 15436128358) (lf 29138736029715) (lf 29138736029715)) (lf 855785096552431766) (lf 53332287332425) (lf 1024085)) (node (node (lf 6241394717) (lf 15033171985) (lf 6241394717) (lf 6241394717)) (lf 139101174472861) (lf 9298167940976811344028) (lf 1144052860462039232)) (node (node (lf 1026915284114751620) (lf 102266795671606) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 47833655337027) (lf 1612349146650951718) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 84022336846697872777953286) (lf 11275395112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638497305) (lf 119311441666201) (lf 2089213)) (node (node (lf 2080595991) (lf 92369177608216) (lf 2080595991) (lf 2080595991)) (lf 69823216705567) (lf 69825364418591) (lf 3383707)) (node (node (lf 100616656707747) (lf 116560715481146) (lf 100616656707747) (lf 100616656707747)) (lf 118211393151171) (lf 66527500755017) (lf 3547567))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 18143619768329) (lf 15033491552) (lf 18143619768329) (lf 18143619768329)) (lf 864792845495894168) (lf 1558297154291458122) (lf 2072797)) (node (node (lf 35736342749209) (lf 139648178307096) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 53332690051161) (lf 3227927)) (node (node (lf 89464347826477860678582308) (lf 125357211287616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 128106595147913) (lf 136905372803303) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 123159530176596) (lf 58827831861283) (lf 58827831861283)) (lf 6241787981) (lf 59930564976683)) (node (node (lf 663569) (lf 13422862408) (lf 663569) (lf 663569)) (lf 34638307581975) (lf 999917878962077846) (lf 13577312605488510795824)) (node (node (lf 50031738740763) (lf 12482723857) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860085) (lf 123709890978005) (lf 16980582641)) (node (node (lf 93469629776035) (lf 13422362676) (lf 93469629776035) (lf 93469629776035)) (lf 111063963566275) (lf 130307497435301) (lf 3506473))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 4094009381) (lf 139652339056726) (lf 4094009381) (lf 4094009381)) (lf 6375989319) (lf 110016824868412175078228012)) (node (node (lf 117108525703317) (lf 16107217008) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813353) (lf 66526426865689) (lf 696373)) (node (node (lf 10537361557) (lf 15435874321) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 69825498701915) (lf 3187075)) (node (node (lf 30239321546787) (lf 117659958689846) (lf 30239321546787) (lf 30239321546787)) (lf 56630687899719) (lf 130857454854342) (lf 3391803))) (node (node (node (lf 237585) (lf 3375485) (lf 237585) (lf 237585)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (lf 53331750395977) (lf 69826572574827)) (node (node (lf 100615985504407) (lf 12482723847) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023593) (lf 123709622493337) (lf 2089195)) (node (node (lf 86441664369572614550798358) (lf 105563317338136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691372719) (lf 123710025195679) (lf 3244301)) (node (node (lf 127005875314855) (lf 125356808634426) (lf 127005875314855) (lf 127005875314855)) (lf 8486430125394151096454) (lf 62129454227497) (lf 3227975))) (node (node (node (lf 647185) (lf 139269) (lf 647185) (lf 647185)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 120960776315028) (lf 132507192058063)) (node (node (lf 84628054252200188107210772) (lf 15436144742) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638710399003) (lf 14967087323) (lf 210015244632126)) (node (node (lf 53328528777241) (lf 105564391079976) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779568176) (lf 53332287299617) (lf 3473689)) (node (node (lf 89464347826477860678565896) (lf 136352327729216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8560226109437932765320) (lf 136904835915945) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 131955623329876) (lf 102815948431523) (lf 102815948431523)) (lf 13758980293) (lf 16040960235)) (node (node (lf 1712273) (lf 14362386518) (lf 1712273) (lf 1712273)) (lf 11437260579666835849238) (lf 48934106603593) (lf 16175194289)) (node (node (lf 87421711769747) (lf 13422362641) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311917) (lf 139103053766869) (lf 16980517057)) (node (node (lf 55528357437477) (lf 15033172020) (lf 55528357437477) (lf 55528357437477)) (lf 125908377182403) (lf 129757741613220) (lf 3211569))) (node (node (node (lf 319495) (lf 3277173) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 14027448523) (lf 132507057873069)) (node (node (lf 30238247673875) (lf 16912523388) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 66526426767385) (lf 8121032761)) (node (node (lf 14832378013) (lf 16107044881) (lf 14832378013) (lf 14832378013)) (lf 69823350956091) (lf 53332690001951) (lf 3252619)) (node (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (lf 56630687948871) (lf 130857387475110) (lf 3277117))) (node (node (node (lf 9887797121271134814212) (lf 3473789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 118208171532435) (lf 13422878792) (lf 118208171532435) (lf 118208171532435)) (lf 106115288719513) (lf 136904298930377) (lf 1925307)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 140200551866551) (lf 122610245099727) (lf 3162383)) (node (node (lf 127005875364007) (lf 136351925076026) (lf 127005875364007) (lf 127005875364007)) (lf 1646665) (lf 66528037642313) (lf 3424585))) (node (node (node (lf 1695889) (lf 10201636888) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 139654889193596) (lf 62126769446953) (lf 62126769446953)) (lf 1761367) (lf 140203773452495)) (node (node (lf 88520954929301) (lf 16643981319) (lf 88520954929301) (lf 88520954929301)) (lf 1414164371881811994) (lf 999920078253801626) (lf 1720444884026638398)) (node (node (lf 106113677910169) (lf 119858042454056) (lf 106113677910169) (lf 106113677910169)) (lf 12953575609) (lf 12986944728738332016672) (lf 3195163)) (node (node (lf 128104447402121) (lf 117661166649416) (lf 128104447402121) (lf 128104447402121)) (lf 1663051) (lf 132506789388457) (lf 3178845)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053937981860438178) (lf 119861129461846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15906513101) (lf 62129722712165)) (node (node (lf 10403094675) (lf 15033475168) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 53332287348761) (lf 991333)) (node (node (lf 981871590655615122) (lf 14362001425) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 123709890928797) (lf 16711950529)) (node (node (lf 125905424130211) (lf 16107044916) (lf 125905424130211) (lf 125905424130211)) (lf 7822338331541218279556) (lf 1612349146718330950) (lf 3424565))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 12684992677) (lf 139652607492186) (lf 12684992677) (lf 12684992677)) (lf 16040714443) (lf 139104396091621)) (node (node (lf 47832447000599) (lf 1187975) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 119311441764505) (lf 16712016057)) (node (node (lf 1302559) (lf 16912449553) (lf 1302559) (lf 1302559)) (lf 69823350956079) (lf 69825364451415) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 138550679928886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127007083520195) (lf 57731273498665) (lf 3440961))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 8855446076609906966672) (lf 61030076833871)) (node (node (lf 7895918115861830975622) (lf 14362402902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297241) (lf 1794139) (lf 8389369917)) (node (node (lf 12819095703) (lf 128653061865496) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751548574) (lf 140202699579551) (lf 3293455)) (node (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (lf 99135754527523827993837576) (lf 132506789404901) (lf 3490127))) (node (node (node (lf 1433759) (lf 1089588) (lf 1433759) (lf 1433759)) (lf 8855301943827497320592) (lf 1540279456911376406) (lf 9372026984762365821102)) (node (node (lf 119307280507017) (lf 17046683655) (lf 119307280507017) (lf 119307280507017)) (lf 855787295844155546) (lf 68725987057755) (lf 17114587327)) (node (node (lf 8265006124671624773776) (lf 128654135607336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953460897) (lf 15101321425) (lf 3178789)) (node (node (lf 8560081976655523119240) (lf 126457259802696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 120410416455883) (lf 136905372803273) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 139651399532616) (lf 32438747504683) (lf 32438747504683)) (lf 5436448843) (lf 1925227)) (node (node (lf 139273) (lf 12885426181) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 122060287959238) (lf 13577312605488510992464)) (node (node (lf 7969822190145161560200) (lf 426001) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311931) (lf 68725987057741) (lf 17114800369)) (node (node (lf 11208532131) (lf 12214255668) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 13134568226422339960868) (lf 3375401))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (node (lf 3288703013) (lf 131955757547606) (lf 3288703013) (lf 3288703013)) (lf 5436465227) (lf 68727060930661)) (node (node (lf 46732801155093) (lf 15704342533) (lf 46732801155093) (lf 46732801155093)) (lf 104465886920854) (lf 66526963769429) (lf 1024053)) (node (node (lf 4093878293) (lf 15033573472) (lf 4093878293) (lf 4093878293)) (lf 1135012671898730668) (lf 9298167940976811278492) (lf 1144052859925168320)) (node (node (lf 1026915284316102788) (lf 105565330604086) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 56629748359235) (lf 131407277777095) (lf 3506487))) (node (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 84023517546408279781031942) (lf 425991) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279119913) (lf 136903762043033) (lf 2072811)) (node (node (lf 4228112411) (lf 10200973336) (lf 4228112411) (lf 4228112411)) (lf 69823216672815) (lf 105784551419033653416149022) (lf 3227913)) (node (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 127008023044291) (lf 57731273269289) (lf 3424579))) (node (node (node (lf 918828892453732484) (lf 3539327) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8781505959783715651750) (lf 138554169589866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311307415701) (lf 110620845065368920025317422)) (node (node (lf 31338296188951) (lf 15301640199) (lf 31338296188951) (lf 31338296188951)) (lf 1116998273120780440) (lf 1558297154291458074) (lf 16980484317)) (node (node (lf 53328528793625) (lf 11274715176) (lf 53328528793625) (lf 53328528793625)) (lf 35738356260913) (lf 53332690051105) (lf 3375385)) (node (node (lf 89464347790445215167578120) (lf 126456722931776) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 128107132035269) (lf 132506789404873) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833058) (lf 125358553464916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7315529805) (lf 1630363545496281162)) (node (node (lf 1187977) (lf 14227767301) (lf 1187977) (lf 1187977)) (lf 1396149973103861798) (lf 122060220711062) (lf 13577312605488242360368)) (node (node (lf 50031738707987) (lf 12483436602) (lf 50031738707987) (lf 50031738707987)) (lf 35738221977645) (lf 123709890977997) (lf 16980582625)) (node (node (lf 1351717) (lf 14227767348) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 129757943210180) (lf 3522857))) (node (node (node (lf 1613957) (lf 3506545) (lf 1613957) (lf 1613957)) (node (lf 7315234853) (lf 123159932829786) (lf 7315234853) (lf 7315234853)) (lf 7449731143) (lf 110016824881924623227781164)) (node (node (lf 702645114753925252) (lf 16643981317) (lf 702645114753925252) (lf 702645114753925252)) (lf 31339772813337) (lf 66526963769417) (lf 13724936103171109584948)) (node (node (lf 14832345243) (lf 15436226662) (lf 14832345243) (lf 14832345243)) (lf 35738356244535) (lf 53332690034719) (lf 3195139)) (node (node (lf 56627600613411) (lf 119858981978166) (lf 56627600613411) (lf 56627600613411)) (lf 47834057990211) (lf 130857454854310) (lf 3440955))) (node (node (node (lf 368657) (lf 3391869) (lf 368657) (lf 368657)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 62127843418185) (lf 62129856929839)) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023577) (lf 136903762026697) (lf 2089179)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 106115691372703) (lf 123710025162959) (lf 3260685)) (node (node (lf 100617059360931) (lf 126456320278586) (lf 100617059360931) (lf 100617059360931)) (lf 8486466154191170060422) (lf 66527500738633) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 1187845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (lf 118761551593620) (lf 132507192058031)) (node (node (lf 84628054252196339615170568) (lf 15704342535) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 33539064422427) (lf 14832853147) (lf 210015244501054)) (node (node (lf 53330676293661) (lf 109962437656616) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238779568160) (lf 12986944728738600517712) (lf 3490073)) (node (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (lf 8560262138234951729288) (lf 128108608430249) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (lf 14832738507) (lf 15906726059)) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (lf 1396149973036613654) (lf 48934106603545) (lf 16175177961)) (node (node (lf 102814874558611) (lf 13422960712) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311901) (lf 121510733455517) (lf 16980385985)) (node (node (lf 55528894308389) (lf 15301640244) (lf 55528894308389) (lf 55528894308389)) (lf 125907840344261) (lf 1062977070777794724) (lf 3309873))) (node (node (node (lf 581639) (lf 3309941) (lf 581639) (lf 581639)) (node (lf 15906218155) (lf 131956025983066) (lf 15906218155) (lf 15906218155)) (lf 14027448519) (lf 139104127639781)) (node (node (lf 47830433718291) (lf 17046683653) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023607) (lf 123709622509781) (lf 8120901689)) (node (node (lf 12684861589) (lf 16107315312) (lf 12684861589) (lf 12684861589)) (lf 35738356211759) (lf 69825498701903) (lf 3326211)) (node (node (lf 56628003266595) (lf 128655075131446) (lf 56628003266595) (lf 56628003266595)) (lf 98531217785703672605851654) (lf 1908841) (lf 3350935))) (node (node (node (lf 1286289) (lf 3506557) (lf 1286289) (lf 1286289)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 132506252353737) (lf 69826572574799)) (node (node (lf 118209782145171) (lf 14227767303) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184567) (lf 136904298930329) (lf 1794235)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 140202699612375) (lf 3211535)) (node (node (lf 6715398561535624495238) (lf 138550948364346) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729796874311) (lf 66528037642281) (lf 3457353))) (node (node (node (lf 1302663) (lf 11274616837) (lf 1302663) (lf 1302663)) (lf 91882494582086001678942224) (lf 1540282755513507910) (lf 140203773452463)) (node (node (lf 84122774184073) (lf 16644104312) (lf 84122774184073) (lf 84122774184073)) (lf 1414163272302936090) (lf 1810525) (lf 2089199)) (node (node (lf 123705863954585) (lf 123156577386536) (lf 123705863954585) (lf 123705863954585)) (lf 12953575585) (lf 12986944727638820388896) (lf 3408159)) (node (node (lf 101716168319113) (lf 119860189937736) (lf 101716168319113) (lf 101716168319113)) (lf 58829979623499) (lf 136904835899593) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 1053944579064430763) (lf 123159664394326) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14832738501) (lf 68727060930667)) (node (node (lf 10403111059) (lf 15301640197) (lf 10403111059) (lf 10403111059)) (lf 104465954168998) (lf 66526426882121) (lf 991317)) (node (node (lf 981886983952629915) (lf 14362484822) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021037) (lf 139103053717709) (lf 16175079617)) (node (node (lf 125905692565667) (lf 16643981364) (lf 125905692565667) (lf 125905692565667)) (lf 8412634141899923931268) (lf 1612349146718330918) (lf 3359031))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 15906218149) (lf 125359358771296) (lf 15906218149) (lf 15906218149)) (lf 14966972615) (lf 132507057823949)) (node (node (lf 47830836371475) (lf 10200743943) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542185) (lf 136904298930391) (lf 16711884985)) (node (node (lf 2214846487) (lf 16912621692) (lf 2214846487) (lf 2214846487)) (lf 69823350956063) (lf 52232909938719) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 139650191573046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118211393167559) (lf 66528037642343) (lf 3473729))) (node (node (node (lf 1679493) (lf 3408255) (lf 1679493) (lf 1679493)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 8855446076609772716176) (lf 61030076833839)) (node (node (lf 7896026205551422750854) (lf 14630469639) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184553) (lf 52233044189259) (lf 68726792364093)) (node (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (lf 9371810785588751483038) (lf 9371954918371161129118) (lf 3326223)) (node (node (lf 26940786663433) (lf 117660629778496) (lf 26940786663433) (lf 26940786663433)) (lf 99135754527527676485877768) (lf 136904835916005) (lf 3211601))) (node (node (node (lf 1695903) (lf 12214255621) (lf 1695903) (lf 1695903)) (lf 8855301943827497287824) (lf 12617996333166656798742) (lf 1974385)) (node (node (lf 101715094446217) (lf 17046757502) (lf 101715094446217) (lf 101715094446217)) (lf 1548349) (lf 53332555816989) (lf 17114833145)) (node (node (lf 8265006124671624741008) (lf 131952670539816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7121298999747529801888) (lf 15101321377) (lf 3162407)) (node (node (lf 8560118005452542083208) (lf 128656283091016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 981897982156300482) (lf 136905372803241) (lf 3440993))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 6241755211) (lf 61030211084363)) (node (node (lf 270353) (lf 12885991488) (lf 270353) (lf 270353)) (lf 1499191) (lf 122060287959190) (lf 13577312605488510992432)) (node (node (lf 1269787) (lf 1187892) (lf 1269787) (lf 1269787)) (lf 33539064504365) (lf 68725987057693) (lf 17114800353)) (node (node (lf 11476967587) (lf 12482723892) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 130307766132933) (lf 3424553))) (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (node (lf 4094042157) (lf 136353804124246) (lf 4094042157) (lf 4094042157)) (lf 6376005711) (lf 62129722662989)) (node (node (lf 117108257235091) (lf 15704563818) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 53332287332377) (lf 827477)) (node (node (lf 6241361941) (lf 15301640209) (lf 6241361941) (lf 6241361941)) (lf 1135012671898730652) (lf 1826911) (lf 1144050660901912768)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 131407277777063) (lf 3522871))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 138553498501216) (lf 4228259887) (lf 4228259887)) (lf 53331750412361) (lf 1957999)) (node (node (lf 100615582834835) (lf 1105972) (lf 100615582834835) (lf 100615582834835)) (lf 66524279119897) (lf 123709622493385) (lf 2072795)) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (lf 69823216672799) (lf 123710025195735) (lf 3178765)) (node (node (lf 100617059377319) (lf 119859250413626) (lf 100617059377319) (lf 100617059377319)) (lf 127008023109831) (lf 66528037642341) (lf 3178821))) (node (node (node (lf 253969) (lf 57349) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (lf 121510330671253) (lf 132507192090855)) (node (node (lf 48930482233367) (lf 15301927012) (lf 48930482233367) (lf 48930482233367)) (lf 1116998273120665752) (lf 1558296054712582170) (lf 2089087)) (node (node (lf 53330676293663) (lf 100066832859176) (lf 53330676293663) (lf 53330676293663)) (lf 35738356162593) (lf 53332555800657) (lf 3408153)) (node (node (lf 89464347826474012186542088) (lf 128655746220096) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 128107668906181) (lf 132506789404841) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 96218878664867) (lf 126458065109076) (lf 96218878664867) (lf 96218878664867)) (lf 7315497029) (lf 1630363545496281130)) (node (node (lf 1319057) (lf 14228168788) (lf 1319057) (lf 1319057)) (lf 1396149973103861782) (lf 1777753) (lf 13577312604388730732592)) (node (node (lf 10404224882845128286226) (lf 12885426193) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977629) (lf 123709890977949) (lf 16980582593)) (node (node (lf 29139809902627) (lf 14362001460) (lf 29139809902627) (lf 29139809902627)) (lf 55531042054213) (lf 129757943210148) (lf 3162411))) (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 7449862223) (lf 132507057873125)) (node (node (lf 954848892909928580) (lf 16644087928) (lf 954848892909928580) (lf 954848892909928580)) (lf 66524279136309) (lf 53332287234073) (lf 2039929)) (node (node (lf 10805813397) (lf 15704342545) (lf 10805813397) (lf 10805813397)) (lf 35738356244527) (lf 53332690001999) (lf 3219847)) (node (node (lf 30239724216359) (lf 123157516910646) (lf 30239724216359) (lf 30239724216359)) (lf 56630151012419) (lf 127558852591782) (lf 3506491))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 118209782161559) (lf 12885426183) (lf 118209782161559) (lf 118209782161559)) (lf 66524279021593) (lf 119311307448473) (lf 2089147)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 105015911309487) (lf 140202833862871) (lf 3293453)) (node (node (lf 127005338427555) (lf 128655343566906) (lf 127005338427555) (lf 127005338427555)) (lf 8486466157489772093574) (lf 66527500738601) (lf 3375433))) (node (node (node (lf 1302673) (lf 1187973) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 138555109113976) (lf 62125695672361) (lf 62125695672361)) (lf 120960574849172) (lf 131407411994831)) (node (node (lf 84628054252200188107210760) (lf 16107044871) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638576050203) (lf 14967070923) (lf 1720444884026638398)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238511067168) (lf 12986944728738600517664) (lf 3522841)) (node (node (lf 101716168335525) (lf 139650862661696) (lf 101716168335525) (lf 101716168335525)) (lf 8560262142083443769480) (lf 136905372803301) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 138552693194836) (lf 102816082649251) (lf 102816082649251)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 1812127763) (lf 14630821978) (lf 1812127763) (lf 1812127763)) (lf 105015777091751) (lf 53332287348809) (lf 8892402629997261095088)) (node (node (lf 102815008776339) (lf 14227767313) (lf 102815008776339) (lf 102815008776339)) (lf 95509714816837451367415836) (lf 123709890928845) (lf 16712081633)) (node (node (lf 88255274378863047984037892) (lf 15435874356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377215173) (lf 1892455) (lf 3375413))) (node (node (node (lf 1122439) (lf 3342709) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 136354072559706) (lf 11879686309) (lf 11879686309)) (lf 14966989007) (lf 130307900350669)) (node (node (lf 30238650343447) (lf 17046741118) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 119311441764553) (lf 1693419987324829752)) (node (node (lf 14832345237) (lf 16643981329) (lf 14832345237) (lf 14832345237)) (lf 35738356211743) (lf 69825498701855) (lf 3350935)) (node (node (lf 56628540137507) (lf 131953610063926) (lf 56628540137507) (lf 56628540137507)) (lf 98531217821735768159698950) (lf 62129454243941) (lf 3375425))) (node (node (node (lf 1417361) (lf 3539325) (lf 1417361) (lf 1417361)) (node (lf 16040468655) (lf 128658296356966) (lf 16040468655) (lf 16040468655)) (lf 8265082710607389065360) (lf 69826572574767)) (node (node (lf 118209782210711) (lf 14228185172) (lf 118209782210711) (lf 118209782210711)) (lf 101717107875993) (lf 136903761928345) (lf 1144052859522465978)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 122610245099679) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 139650460008506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 99135754527527676485877828) (lf 62129453998121) (lf 3490121))) (node (node (node (lf 1433735) (lf 11275378728) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 12617996333166656798742) (lf 9372026984762366017742)) (node (node (lf 101715094462613) (lf 16912449543) (lf 101715094462613) (lf 101715094462613)) (lf 1414164371814563866) (lf 53332555817045) (lf 2089183)) (node (node (lf 7084274890716363292816) (lf 125355600674856) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953559201) (lf 15101321437) (lf 3211553)) (node (node (lf 128105521160357) (lf 123158724870216) (lf 128105521160357) (lf 128105521160357)) (lf 58829979639883) (lf 136904835899561) (lf 3342687)))) (node (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 15906480325) (lf 62129722712141)) (node (node (lf 84672462880915) (lf 15301910628) (lf 84672462880915) (lf 84672462880915)) (lf 104465954168982) (lf 48934106505241) (lf 991285)) (node (node (lf 1286173) (lf 14630469649) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 139103053717661) (lf 1144052860462170336)) (node (node (lf 125905692598437) (lf 16912449588) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 1612345848116068390) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 126458870415456) (lf 15906349229) (lf 15906349229)) (lf 16040714439) (lf 132507057823917)) (node (node (lf 47832446984211) (lf 10201653272) (lf 47832446984211) (lf 47832446984211)) (lf 35737953542169) (lf 123709622509721) (lf 136904835801273)) (node (node (lf 4228128799) (lf 17046683665) (lf 4228128799) (lf 4228128799)) (lf 69823216705591) (lf 69825364451407) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127007486189767) (lf 62129454243913) (lf 3506497))) (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 1744981) (lf 69826438324303)) (node (node (lf 1253401) (lf 14630838362) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 51133398212635) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (lf 9371810785588483047582) (lf 9371954918370892693662) (lf 3162391)) (node (node (lf 57728185999399) (lf 119859653066816) (lf 57728185999399) (lf 57728185999399)) (lf 99135754527527676485861384) (lf 128108608659657) (lf 3391829))) (node (node (node (lf 1695919) (lf 12214902838) (lf 1695919) (lf 1695919)) (lf 8855301943827363070096) (lf 1540282755446259734) (lf 62129856946281)) (node (node (lf 7969714099905612644488) (lf 10200743953) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738222026805) (lf 68725718605909) (lf 17114833137)) (node (node (lf 1335331) (lf 136350717116456) (lf 1335331) (lf 1335331)) (lf 4765294659) (lf 8302034753247350751392) (lf 3211559)) (node (node (lf 8560118009301034123400) (lf 131954818023496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1053955576194228418) (lf 136904835670185) (lf 3473761))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 119860995244116) (lf 58827831894059) (lf 58827831894059)) (lf 7315497035) (lf 61030211084331)) (node (node (lf 401425) (lf 13422362629) (lf 401425) (lf 401425)) (lf 31339772698647) (lf 118761685827734) (lf 111225344864161882050265136)) (node (node (lf 50031738724379) (lf 12214255633) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504349) (lf 105181121517887267174711324) (lf 17114800321)) (node (node (lf 11476983971) (lf 12885426228) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 128108474179749) (lf 3457321))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 7315267629) (lf 138552827412566) (lf 7315267629) (lf 7315267629)) (lf 5302214727) (lf 62129722662957)) (node (node (lf 117108525670547) (lf 16107044869) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558581) (lf 48933972287513) (lf 827445)) (node (node (lf 10805813403) (lf 15302008932) (lf 10805813403) (lf 10805813403)) (lf 1135012671898615964) (lf 53332690034775) (lf 3162371)) (node (node (lf 25841275035683) (lf 116560447045686) (lf 25841275035683) (lf 25841275035683)) (lf 56630151028807) (lf 131407143297191) (lf 3359035))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (lf 62128917192783) (lf 62129856929895)) (node (node (lf 118207768879251) (lf 12214255623) (lf 118207768879251) (lf 118207768879251)) (lf 35737953443865) (lf 136904298930389) (lf 2072763)) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (lf 106115691405495) (lf 123710025195727) (lf 3195149)) (node (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (lf 7896134315035445444742) (lf 62129454227529) (lf 3342661))) (node (node (node (lf 385041) (lf 1105925) (lf 385041) (lf 385041)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 120960776315076) (lf 140203907735783)) (node (node (lf 48932092846103) (lf 15435874311) (lf 48932092846103) (lf 48932092846103)) (lf 1531963) (lf 1558297154224209946) (lf 210015244632158)) (node (node (lf 35736342732825) (lf 102265856147496) (lf 35736342732825) (lf 35736342732825)) (lf 35737953509409) (lf 53332555800609) (lf 3424537)) (node (node (lf 89464347826477860678582280) (lf 131954281152576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7969930299079227113608) (lf 136904835915977) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (lf 7315628109) (lf 1630363545428901930)) (node (node (lf 1450129) (lf 14362001413) (lf 1450129) (lf 1450129)) (lf 1396146674501730326) (lf 53332287348821) (lf 16175194349)) (node (node (lf 10404368998033204142098) (lf 12886089792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311925) (lf 121510733455565) (lf 16980517089)) (node (node (lf 29140078370853) (lf 14630469684) (lf 29140078370853) (lf 29140078370853)) (lf 97926681115943859833552900) (lf 127558718357668) (lf 3178801))) (node (node (node (lf 188423) (lf 3195253) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 100949364644900102929465414) (lf 132507057873101)) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 66526963769369) (lf 8121032793)) (node (node (lf 12684894365) (lf 15704662122) (lf 12684894365) (lf 12684894365)) (lf 35738356244511) (lf 69825498701911) (lf 3227907)) (node (node (lf 56628003282983) (lf 125356540198966) (lf 56628003282983) (lf 56628003282983)) (lf 56630687883331) (lf 1071984270166769830) (lf 3522875))) (node (node (node (lf 237573) (lf 3441021) (lf 237573) (lf 237573)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 100615985488019) (lf 13422362631) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719529) (lf 136903762026649) (lf 1925339)) (node (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 123710025162911) (lf 3326221)) (node (node (lf 127005875298467) (lf 131953878499386) (lf 127005875298467) (lf 127005875298467)) (lf 8486466157489704943750) (lf 57731139051561) (lf 3408201))) (node (node (node (lf 1433745) (lf 10200743941) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 139654620758136) (lf 62126769446957) (lf 62126769446957)) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 84628054252200188107194376) (lf 16107233392) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1414164371881812010) (lf 14967070875) (lf 1720444884026638398)) (node (node (lf 87045020344130017658339344) (lf 117659019165736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806208974138999439392) (lf 12986944728738600452128) (lf 3162395)) (node (node (lf 101716168335497) (lf 116561655005256) (lf 101716168335497) (lf 101716168335497)) (lf 8560262142083443753096) (lf 132506789388489) (lf 3490139)))) (node (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 139652204838996) (lf 129204361715875) (lf 129204361715875)) (lf 14832771277) (lf 1941613)) (node (node (lf 10134659219) (lf 15033171973) (lf 10134659219) (lf 10134659219)) (lf 101717107859607) (lf 66526963769431) (lf 1024121)) (node (node (lf 837756402579759250) (lf 14228267092) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187757) (lf 139103322218709) (lf 16712081601)) (node (node (lf 95119098552483) (lf 15704342580) (lf 95119098552483) (lf 95119098552483)) (lf 125908377247941) (lf 61029808136231) (lf 3391797))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 15906250925) (lf 138553095848026) (lf 15906250925) (lf 15906250925)) (lf 13893198023) (lf 130307900350637)) (node (node (lf 47830836387863) (lf 1187847) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136297) (lf 136903762043093) (lf 16712016089)) (node (node (lf 14832607389) (lf 16644186232) (lf 14832607389) (lf 14832607389)) (lf 69823350956087) (lf 52232909938767) (lf 3416479)) (node (node (lf 56628540203047) (lf 136351656640566) (lf 56628540203047) (lf 56628540203047)) (lf 118210990497987) (lf 66527500755045) (lf 3408193))) (node (node (node (lf 1679505) (lf 3359103) (lf 1679505) (lf 1679505)) (node (lf 11745452199) (lf 131956831289446) (lf 11745452199) (lf 11745452199)) (lf 8855378520966094717072) (lf 69826438324327)) (node (node (lf 6715326495144419672198) (lf 14362001415) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297257) (lf 9150593986187708924056) (lf 2072701)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (lf 9371810785588751548590) (lf 140202699579599) (lf 3260687)) (node (node (lf 8486322024707362447494) (lf 109964048269376) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 99135164195684672269221896) (lf 66527500509225) (lf 3539273))) (node (node (node (lf 1695879) (lf 425989) (lf 1695879) (lf 1695879)) (lf 106114751766697) (lf 1540282755513507862) (lf 9372026984762366017710)) (node (node (lf 101715631349911) (lf 16912539772) (lf 101715631349911) (lf 101715631349911)) (lf 12685107371) (lf 53332555817037) (lf 17114718431)) (node (node (lf 8264866511433774596240) (lf 126455112319016) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953526433) (lf 15101321433) (lf 3277089)) (node (node (lf 6789194545579406164104) (lf 125357748158536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 58829979607107) (lf 128108474212521) (lf 3375457)))) (node (node (node (node (lf 172037) (lf 3309935) (lf 172037) (lf 172037)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 15906611405) (lf 62129722712109)) (node (node (lf 1220629) (lf 15435874309) (lf 1220629) (lf 1220629)) (lf 101167352037526) (lf 66526426882073) (lf 1024101)) (node (node (lf 4093911069) (lf 14630920282) (lf 4093911069) (lf 4093911069)) (lf 139101174472877) (lf 9298167940976811344076) (lf 1144052860462170304)) (node (node (lf 774711505958748292) (lf 17046683700) (lf 774711505958748292) (lf 774711505958748292)) (lf 43435608825923) (lf 13208364209916567142438) (lf 3424567))) (node (node (node (lf 79790579942186610048679940) (lf 3473785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488486564) (lf 128657893703776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16040845519) (lf 139104127590605)) (node (node (lf 47832447049751) (lf 11274616839) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023605) (lf 136903762043081) (lf 136904768684216)) (node (node (lf 6375612447) (lf 17046839422) (lf 6375612447) (lf 6375612447)) (lf 69823216705583) (lf 69825364418639) (lf 3547567)) (node (node (lf 96218610196643) (lf 109963645616186) (lf 96218610196643) (lf 96218610196643)) (lf 127008023060679) (lf 62129454243881) (lf 3522881))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (lf 12544200349672429617172) (lf 69826438324271)) (node (node (lf 18143619768341) (lf 15033171975) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 52232909840411) (lf 2072813)) (node (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (lf 9371806279240076607646) (lf 1843297) (lf 3211543)) (node (node (lf 89462576903014139050622984) (lf 123158187999296) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 128106595147973) (lf 128108608659625) (lf 3424597))) (node (node (node (lf 927837191354318982) (lf 12482723845) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538661720085) (lf 122610110881943) (lf 62129856913457)) (node (node (lf 7969822186296669536392) (lf 11274616849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738222026797) (lf 53332555767885) (lf 17114833121)) (node (node (lf 2617548835) (lf 138549740404776) (lf 2617548835) (lf 2617548835)) (lf 5033746499) (lf 1876069) (lf 3227943)) (node (node (lf 8560118009301034107016) (lf 136352864600136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1053962173398221003) (lf 8855486620552901755048) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7407782830ea61d9233fc001009e05044328287050a030c3af872d0ee20d0c05788ab10ee043c26c888f0cfe220c590879791662d1457a43439156013c0a0800110ca0a1c14280c30ebe1cb43b8810f021a1d84398875515f20d0c3cb4b3784ba01fa599c7df0ae62c7e39c87fa8f2f1e5c434886515c21c6438687070e2e225c45788b3114e14a427c856d0fee1d0442b86ed0ca619540354ae191062b6e15e88768f2f007c00e80ef163e1d921a1c8ab009e05040008865050e0a14061875f0e5a1dc408784d9021a1d843988755111e2be405780e7068619fe16987190e0e2ce4254888711162adc558843b0ab60d2c14e43439156220c33f8343116519fe5a288af060621dc1b58adb0ea61eda1a1c88315c221a443287950f2e1d0439b88570f6e1ba4375836d0a7a091c0354287911e2be40a0887b0cfe220c1a182869613008400e85b30bfa2cca1a1c34316051d4e42687968687013c434800110ca1c6438687070e2e225c45788b3114e0d0c19e887f021a1dc4396875300d614cc2238b2310ae1d043fb856f09f21b4c4494ac98a8a1212143caf9028202bc00f801d15920a1c59b80ef0ec61d0442b8b09112e2d2c02788690002219437586e90a6614a41268b3c96131c4c38c8b08966f12a44458b39110e123459b8b07956e0efc44f81b110e62d0416d86be95932be45648b06969722cc3808707161322bc34b88aa8ed720043b54b07960e0aac43b4b07803e00740778b070ec52b2605780e7159222cc3838b0911552b262468b4a895312a42528ac8966f22ac25788970e262cda5a5cb4f09092ce625684b115932ce444b467f90f6223c57c8141015e013c434800110ca19fc5648b4b16420ccc19588b3021a1dc4396875300d62c244558b450e061c1445788a7112e12b42528447110e222c55b8ab1073a0efc2928553113e224c32784f90ade168455987f6969721ec5a5888e95b312b42528ad896a3195c2d04b4b85622b944558b51115e2cfc5a54b51968a1c2c4598897094a222c5588b4f8a4a1bac5a6c85d0e721e7c1454b4b85160dac3cdc79b10b21ed2564c88f0cfe21ec57c80af05122b225a0cab516812d2639c883a8edf21143b74b47907620f43dc4b41913e17f40d8887295930ac456488b315ca22ac5a388af16821ed43a088570dd614945588b1c968f2b2445982b10e16225c252888b1562149437588570e821ed443b836b05fa1b1c43f4ae5891a12a425784b11116225c4438b370a2e119c1ca8ae495930ac4010801f168a22bc59f836b15921eda584c4a9095e222c5848896968b1bfc37d8897095e22aa33fc87b05622be400f801d0cfe03ba560c6eb085a1ba233fc76b0e7a21043b387390f721d9439b87970ec61d0442b81410cfe2b044574b27866e0a2a560c021003e2cfc560467f964e22cc19b86e906da091c33f4b438ece1ce43dc8b4186d62cfe1878876967b01ac08787531677211c3b84b278df62c0a33fc04f10d2000443286eb0dd210b403587530e5a1dc40878529112e1c2c38788ab114e19fc35a4af995f2220c55c8b2711552ce638c88aa966f1a5c4574b3585ae077c4394b3383ca21ca598c78706d21cec3dd4b2f901a166a57cc16d112e2ae457c88aa965b0e5c0314b2b8e761e1a594c883164f21dc566c6a315992c96320806296471c5c3738653114d2c860a0804f000221941988337021a030c3b888470ebd212e426884a963f21dc39b879715b52c76350888a96372bac3ca4ae38d462b8a58cc5f515752c5e25b86be962b0b5c5894aa19542215a589c1c9053d2c4638a86e90c9a229a587c54f09092c3629486ea961714942424b09896615342424b078e821e6c1454b058aaa122a581cab911552c0617e82ee863f0c7c0314aff95d61f3257ec16d15f7225c57cc70b15ef21dc57ac6a3115d2bce1c8846695e30e5428b846695df0e742454aed90722bae42c885695d320ec41e882495cf0e9c2cc4ae58d32226a571c70b115d000e434800310ca01ac0de87550eff20dc3bf4ae195b621da3d3c7410f4d2b7656e82a295bf21ac43382d305420d2c1a4807e95bb21ac433834f069a01fa56dc021003e0a0c35182fd159a220a56cc88b15af221c56ac3bf156d2b4e1ce8ab695a30e541f74acf8faa1e22566c70d115d1f5639e87d495971f8c41e885c95931cdc3cb8ac0958f1c5444b4ac5877e16b23e4c8370f912b0e32b86e88a6f14dc1d8847295830a0c43b4abf88e62af61ce85ac95771a9c44d4ab98d3a21da55bc4b5090d2ad61df84bf090d2ace42c8806956312dc2424aaf8b1e163420e863d00c52ab62c7858d083a0e62552c43d15492aae339843d00fd2aa630c860c954f070c2f485ac902721644094aa584c201fa551c807154321643c14a9f817e02f45424a9d8f422036414880c953702e41464a9983620a2a54bc5910b1617d40cf4a958ea61d1e028872d0e8d2a4e323859a8e4f1c9c0024a91800a014439388450e892a3e41c8a8d90b21e6a545c8070b312a2619e86e8950f0efc2414a85836a06dc541c00500d61cac423875295031d4c0354a7f819a121a53ec1c90b5929ee4ca85bb133129e615f89a294ef29dc50d84ab13e129de24b849b13e929d615989a3057e260a159c2ad0566261a539ca73149e29642da8a6694e729cc52485bb149929ce2db85c514ad) (ReplayFast.packedGroup 6 0xcdc138885710ba1d0439c87830f6a20843f181e90952077c1b685d5113e06944438abf0b560e542b486450b16185c344401b9106000443784cf015e21ac433801b1562051435f85f30bea011c08080ff025a05440bc4145815e2ac4292800110de008400e82d905be21ec439873b04e2215c3a0878303d212a42ea81448eb714bc39dc3370dd51cde1d487358a5e1cb4398cacb08e519fe41e87e28aa721643f044a9804200742df848984e207a21b1c3a90b3100060008b02828b2b5c44f404f8fea000e03587350eb5000600180008047113c2b8400390ee0af45664001800202e405b804f015e2bec43d80030d76008c594801d003e03bc3b387390f721d8c3a08857053a0ca41b5872d11661bec1a888af060621fa001c003004705b45944003803a007c07787690e761e1c3b387390ff61d8c3a0885710f6008c44187070e2e0b4c45988a70d7e1dc4297887f0dd615c43738b23067e113c32680031612221a011c01d003e03bc3b4873b0f0e1d9c39c87fb0ec61d0442b887b004221dc57a830f115e1c2437d88a7116614bc37585710dce0ca419c8363088e193414e800316690006447804f015e00040718145097612dc25f88971116221c5708023003e1c3438b88af114e14042278b3308bd0516011801f15b6220c38c870d0e2e225c45788a7028a222c280845f0fba1cdc3fc8b0b0ad905161528023003a2ac424385250d7e0e742d98145110e113c1ec8571163e1f420a2c5fd10e60b0443b40c387060f22000c88f009e02bc011801f003a122400084bb096e12fc35d88971116221c06188830e1a1c5c45784a9114d030e1948023003e00740b680ef0eca1cdc3ee845f0a0222bc37d88b3066e0a7443d40018912223c02780af0002220c38688af163a1c5c453870711661c344578719112e21ac4338023003a2ac42438525073a10ec0618887089e0f5c3e887390ff615ac27984f908ce224c1c18555079201fc0a2887b03a22b7a0a2c33d0da621fa061cab1090e10ec1ce8525077e2b7444f4001911e013c0578023003e007400088b30e0a1bec44b88af02da03bc3b287670e6e1ce43ee87fb01862ac4445850108bd030e29285530ada13e4449400189120514194888f009e02bc434800110ca0cc419b833910fe21ec061829d0ec20a8c43b82d70e620694439875515ee01ac3a084211616215c33f889f0f0a225c0b68af5061e2ae233fc6610dcd1226447804f015e008c00f801d0cfe220c38c870d0e0e1c5c44b88af1166229c24484b7097e222c44384a98a02113c22f87dd0e6e1f3c3fc83d70f1615aa244c023003e00743cb8887089e12a4445850108be1f7439b87cf0ff20f5c2b5839d0a4a1222254c44f0046007455884870a4a0e741eb84a90f991e5e58e8ab1156e149421d86eb10ae21743a087390f061e7c563879710f519fe447804f015e008c00f801d0cfe12ec25b84bf112e222c443816d01de1d943b387690e6e1ce439d87dd0ff61f4c22f8501115e1c24453844f0ae20f5c3c5c52515dd19fe027801f003a19fc45987050df6225c457816d168603ba33fc88f009e02bc33f888b0f16225c38586a1115d1e2e00f801d02da03bc5a287628cff223c02780af003e007455885250cfe2bf4077467f8ec612a63a088570dd5013e33f804e81cf18ec031404f809e039a1ddc73f0f15039e57288aa809f223c07380af009e220c24687190e0e1c5c59c84a9112e22cc453888711162b6455b83bb1562227c1ce852515bb1934373885710ba1d0439c878310162b1c43d8b070b3e2c242df86bf05b621ca563c2d315be1afc0d28b088f2f2c1c145478590d6219c0e88af881cb20f43c2404f967e21ec44780e701ca013c057800110ca2b8c0a280c310ee1d8439887550f2e0ca443b848d10d2219419c833100d621fc2108add053a069416b887315ee1d0442b8b0b158e1b9a57ccb0f00fd2b1e3308653113e229c56c8ac695ef008400f801d0f061e540ef836305052b8e57b8877163221cc57c889f15b22b8a57cc87715f22c4444b4b19891a0b5c58c86be968b1d0442b8b0b0dd52cfe447804f015e2cfc19b8af6967f2cfc57bc8b3168a2bda59fc87716222b8e57188969623123425684a5110e222c55885250dd6216c39b87ed0d461a9c457889b072a119c279851109c6224a57ccb110e2a215c453874104e21ed41b642e98a661bba027c04f16050a1e1ca858a809f2be4143867f009e21dc1748acd959a220a174c2bd15ea0ba4187887f15731b1c457404f850e2be433f8141157222cc027870715c12ae60a08af9050e19fc55c4b3d8c9a166255cc04f054a2cf444187190e1a1c5c44b88af114e14bc37588570e821fdc2b8856d089e1404443888b09961afc2f98ab8967b2b6c0274b15875211ca55cc69f1135013e00f801d01de1d8c3b387410e72215c3dc804e8ee30d1c14e475f839216aa027c04f11061c64383889711661cb629786ea809f0dac1b6804f11661bec59f88ae809f013c434800110ca1bac374853f0a72091c59e467f893e126457d88aa850f2ae41434343877e16a2143c04f028200044328287050a030c3af872d0ee2043c0868af9015e22ac1a182e910ee19fc57a82c1057a21cc4418b15113e1c6438687070e2e225c45788b3114e14a427c864d0ada2d063738b2195d61fda57ac021003e)) (q (ReplayFast.packedGroup 6 0x1ae3f9806a8e9720743a54733903a1cca397c8370e5d1d0e41b87428eb3211c3ac478d908a1e323bdc8450ef51d76422875c870320f41c047d9909a1fb23d4c84d0f511f0642c87ea8f5f1f043d7476d8f821db2217c801085d1f0e40087ee8ee720043f346ab90621aaa3acc82f0d551d5e41a86aa8e9f20cc355442f8fb210ba1c0c7c3070105263b9814880d71d64035474b8eae01aa028c74f00a11d263a480508e671d2c02840058e660012397c72f00092a7e0178a9e950b00c45424aab80762f02433c2df17b5116e01d8aaa84e7021c139416f810a05ba0cac0210329030601780c0837700c40dd41b9806206e20dec03103790ed601983b4876700cc1d9403f803a00fa228c08908a111662f98b42818700ec06144578056219a1e7c03b079d0f1e01d83c6879700ec1e543cd80760f321e4c03b0791011e01a80468123024422d44558122115213ec09108b109ee04884568157009c05540ad804e02b2047c08f04f505d6047827c811b02340ba417b811a05ea021c0350085011601a804482ef02340bb4aa580762a9206bc03701ad036601b80d883af00e40eb41d38072074a06dc03701b50e66015839884f3023c13c41a38052068a0bcc08d02f1075601c81d4873700ac1cd41a1805206820cfc029033d2f8e0138be2870b10441c24bf58bea1afa5f9c16d057a0daa5f8c3c50b612af642b86e890530e0c2d648179052205a40ac1a515791e6641e87988c63213440a462f8c5e18c403147518ea201aa1c7c3db07ba0df41c7424f849e09341454bef8a6a1baa3a6c0510fe61d325f6c53908e52fae27c8a0697d30e2c1ea4827904e20a43fe4be781720aac14787a308f51cae3958004848b0914121828a97cb18645074be3813204a40564be18d46262a5efc39d0b512f7642b868497b7010426a810097b306d42cd4bd78cae1b9a5b0c683100f2d844034bd58bfa1afa5e9c84b10450e4e1c9858a81cf18f40734bd180d61d443c74bcf83920a6a5e6c5c916112f2e54486e917930cc44d14bc7839e0a8a5bbc0b916ee2f121acc15902ba2ac21abc35900f20d5a5b1cb6315112f1605c849d08f12e765ce86e8978703ac074816d12e600f44fa4bc1878e10cc21e869483eb147428d806283e707d40f983ee977f05741ad4bbd889e191c2de861b0d052ab6556802b0b1d2eee1578bb986560a2a5dbc1990b192ea60d88ba90b312cde01c8b36976b009c015846a976717b42c94bb18d521a9c5054baf896e11a25d6c3f507e6081c54a4751908a1d421c2c38507f92eae51a84cb13e52ea654e828a974f09c43464ad189962b423efc83d0fbd201641e8804974b1aa448b4ba390ba1d9e41e8766973b2e7442f4ba185c21afa3e8c83d0fa12e7e25a8a868f4b1f043d24b9d901a16625cdc4730b322e6640687e4972f16d459e8b1d0dd52ca624a8b28972b2d2435a4b9386520a6a5c8c5db0b552e3e25886b4971b1b845ae4ad18be602440458ad097170e742394b8990be1a2c5c3c829104d2e1637d8678970717bc1434b818e122daa5bfc3310dd12df632683a916f71cc43734b7981720ac4587833716ef1e8c14647558eaa01aa5bac5d90b152dce2eb86b496e32c842b64b6f963e0a3241dc83b0d691ffe40087fe96db2dac37d8b5c96d72d3c49b45a38b16168c1c44b6982da2c3c5b3c56d16cb154c3fb4b638d06215e42b8b6190b220825afc69712752d7649d8b5b8d4624125acc6bf05a61c8a5abc2d902012d56323859896a7113c255856a8e7b1cf43ff4b4f8d3a24123eec0cd0fb9202e32286e68e73202c39c8b4b90ba1b9a59fcb3f122d2d161df85e7097e0fb25a1c4bf0d7d2cfe3548904967305b42b64b358362166a599c4a11653113c2b54b23866e2d3439d4b1f90ba1e7e41e879e963b217458cc83d10151cf656f873d10551e8e3f388010f4520ee58f883a962309c40f34b0f817211da584c2710d092c1e16b8320960719243734afd85ae0a7a57dc1cf0b612be60b6802292171b1c362890b123e2bde1988b0c8f7f218c1b5873f8e7e1efa577c3a915cb195c2cc4ae38a5e1b9a570c44f0d052b7e227868c95bb195c2cd4adb81722b66195828c95af13cc1c5846c951f2a3c146472b908e1caa54aca9500d52b364108a8b90b22a2a40fc165066a0db23a2c2fd06d51ca63a280508e4f1ca4393466380d6198c3ac87f3103d2b1e102820909c61384083810b07ee0fcc548432586621bb2191c32500ba0c8a190c1c903f90c7e190831e9573106420a858a90e719ac0e685aa90d3293c33d85c714e60efc4ff4797878a1e5a433c41b07311f8e3f1886512d617244fb48658baa171c4ba47e38fc629323fac2c1007a03ba3f1c9fd0b9e25ea3f0c6c10d8a29bc2948a348fbb12e424347d383820a7a3e7c8290fa51e5e33485a88f17185c2c547878af604023c2c39508dd1d960d2828a8ec30cf43964741866e1ba2254c1a5053d05163a087e108e5006e00d88ab028a21dc35386a3113622bc2fa870d10e60aec4414145854a000443786bf099e222c3548876803722ac43b800110de1aa435386a31116226c45784cf0e121bec385870d114e22cc44b88830036223c297814509521afa2b4c58b0dc6119a254c5f30bea176c4438873113e12541d484a908e6154c3c141458a5e008400e82d905be1ae443d88730eb6) (ReplayFast.packedGroup 6 0x34662a7854b18f52c9604480870d150cfe19f86550dd118fe31f8b249a2f321c0c989249a2b18cc014802b0b21344e013802b111a145c2374d118a2e11a2687c3311a1a30cc3754d0d85fa312a685c4c50a123282684c5e10d7d32c61638cb0876b12b41da4d07858e05b41b64d058356166a681c5dd050d34062658cea99ff1d0c3a44cfd8e7e200a642c18b190933ee1d0847299f30e5467bc4b508cd33d625c846899e714442344cf18a223282677c4d510d933b62c685910be60e62675c39508d5334e5588baf012e334a5fec08917f933a623d85530f99339e25b8ce58bb61afa671c5e70685224626a889096af03342618b56950f12fc54347c18f821fda670c331185b0bf46164cdf8c8a16aa66ec3310dd5336e2b88c5102c62a5266cc43304f9335e2278c7699ab132c6504cd3896e2ebc2338cbf01560e0c278805f0d9e10dc1fe4cd18e1a26e2667c62d0b15330e2ec86390b19304627d8cc282df15b42b5813b02de11346084ccd8662332e17e8bf299931254663c44f165204842b84cc5889618743414cc3820e138a3bbc03d07b11d2e0b7874b0eed10262b884090ad933060e5829a997f04a404c80aa997b0bc465dc7a90f6d0ed601e83db076a0f7260cc033005a30644674cb98bba0d0a65bc7670ff532d6533871113d1307632a8c1c99670d0419f8a8099630cc46564caf899a32822e6c5b30b9a175c4c98287131132b6181816d06d52416482800d0022003c4004beb8a022faa655c7cf07a932a60078830994b26dc652895c994f195c52c47758eea2a040b78445888a15c2652c5250a5e31645124ca3872a164a650c39508cd2a460c68a90993f025423b4c9d8986315a64dc9990c9a265264cc9970c92266264bc39d07a932562978476992729043248a3e9923308c1e18aac96172d34374479d8f3a216c14686eb015e2c2a647c9ed065626ea646c0cd191713041df84869913073c1e28c7a990f020c04381e8990b0e2c2c84c838c9a278a640ca4d0c92292a63fc9e50c92279a63ec2fd02ca0daa63dc011001a00e263cc60d080e183a63bc03d07b931d62ec858c98e71894226868298e319942d44c6f8c922a223d7c7af10c531b651e864d148131ae3268a8898d31f3c3b44c678bb6163a627c4ff189d31964f085db13c5318e22784ad0ad5318629280af15610ed61be83b498bf113c324868298bb24a44738a9498b705b40764c598972315e066848498ab06bc0d58a8298a712e42334c5189ee313e224856a989b163c2c5823b033d312e13883689893033414e4c4784e22162622c1b115b93096622844f184a26d2622c9d705a62692621ca5f089e27ea620c7ff0ad530fe1c5818b0b1d30f60e9801703062ab261dcb65165130e661c8a09092227d261cc48f092a27ba61bcacb0dcd30d63968bf318671cfc4314c3187522e6a617c5ed0b1930b613882bb06d130ae19e828c9853216c3734c27887a0f1a612c2d313cd308e2ed85a898430e441c44c1f8866115260ec2670d15306e1a0833f1529042e0858a909833113c1ed4c17811202142b84c15947628742938a2c923f247c008800d001e1eca426c2711099304e0b78c118e661dda1d9c033084e0ecc002c0050f952cbe0d88b2e981f263c293898c96772cec5404c0d981a0b2415f8962981b25a416189869817302c15b82c31305302e4b182ad12c9301e6038c09145614e450d4c098a5214bc50c4c07948e28a42938a388fc31f845214c058aae15640084c03886a10ec1f64c0186560c0c1b44bff92d217244f34bfd889a111c54a4bfb817211ea5fccbf912ca0b344a24bf985720adc4a04bf781ce018c1cb859097b7096c12f8188979307342d845e38bc616a25e0c03b006e121a5a1c16d0add23be47d88ee967b0cc419e89a291f71bac4728bc891ef23944da8b03136523ce323860a91df26f439d89a091bb237452f8621149923a603c855a91cb0cf437548c5889e00f41ed48bd917a231425584b112a523164fa84af129522f6521895d095a27fa045c8c51179011e045804691c323844b282b11281238616382af1289237630d8623149523664a880b9135523164628a1b093e254a46ac8d10a46119a468c46b026a119a465c0d30539231624b84af129d23063d984f9106522f65218a2509322572118c991131a125c4cd4185830a08c245cc94305b2260a458c5b512ed22864d782d912a9225626588918bce1afa440c32b055e0da243ac4cb10db17cc35f485982da0b1c1b742318462067a426c32b055e06c414588478f360da2422c5b5167900664548018907b22444224837911a20f241ac8b1106d20ce44c8834906322b4419482f916a20c240ec889105d200643c881c8fe721c440047ef91421fca3f6c89d0fdd1fae43a87ec8fcf22043f547b3912a1f9a03fc86d0f6500d60128034808f00940234043804a010a022c025008900fe041802d007d0046008807e801f003c03f400d801a01fa00cc8ef0031211646c8018907b235400c483791ee006241ac8e1003120ce4798018906323ec00c482f91a2006240ec8c50031200645e80188fe723a400c47ef91ca00623f6c8c100311fae46580188fcf237400c47b39172006203ac075003101ce0398018807700ec00c40398072006201ac035003101de03b8018806f00dc00c40518f660142002c7b30009))) (q (q (ReplayFast.packedGroup 6 0x5b4138844f0ae21fec3fe80e50fa22e1c0f48c770b022b7a0dec77d0379369e113822d06dd3696207840b0ae5111629984449b4714a43734c95891e32526d0c6270e51367e15785b90362166c6cec8110f4a2c9a55ec649157a2f326cdc5290e7536661c383c89b2f1fdc2b84d8f9b1e2d726cac539162931ee16c86be84d309a463d4145875205143e64541816e150423b4d93859e2f3a3c5c5d5091300f41638488885b0e2c3c54425884a10b43414d918c922dfa6c7c70b16d529f62ef8a7c9b1b09c41b74d8b866e2a6a6c4c0150155361e1b38ade9b0b089c1b44d83893630c26c0c06f00da01c435389049aff16f46ae4d7d8d4624126bdc69d1209069e13381a703cd35e62a9853e9aef06942d64d758206040404b80da9ae70fb469d83ee9ac318643054831853e20c414e4cbb99760bba6aec49d1861354e25b84669a9f107c09b80628bcb17946a3c1c70b5534c65cf8ad502b6035a696c5091a912ee64f589d3177226e2454c86f11fa1d3227fc2a70515113622684ff115134664c48999131a16f41d48b9b1a2b191c4cb4d1392c626544c18999130e21344c24d0d9532287a644c3e508ad31ee1378a94800f001c68c4c67800e34b231fc0070c7d2fde0038d46965b001c5964bc3800e32225e0c00718f52ed60038bf680eb001c03a4073800e01ca01bc007006d01de00380768073001c01c4bb3800e2f0201dc007007507d600381f481cf001c073462f800e18ba18fc007063d2abe0038aae952f001c54b4063800e018a5bcc5390dcd22d600384b7178122b6297848f16f122a6297856a914b11e42148476913b10d422a489982a60362446c539160522262f2875e910b1c2441a48018a4e11ca0c8c0d5004b1554242400b816e14ec23b400984d606440f04007800e002c00480251aa622723f9c0d5054512a605784a88fd714e423b47e782da03a21a8c0af06520a72125c5390dd5016e2938476805717a469840298b4e122a013c2d1019a1dc2012c02b0052092c4568d61004a22a431c8bb2804b002c0038009049622b43f987ef1ac23454452802b005219ec32383510b26185c013870d110a009402d87ea804f00a401583510b26185c6b08d15114a002c0038009049622b43f987ef0c8e009c16b82d30fd6221402dc5bf04e2016c34243518012092c45687f30bea17cc444800b000e1fac2d98d611a2a22943f786470e162264227870d110a09c4345805b8012001c005824b115a200415d87f300b60ca46b08d15114a1fbc3238027104220b4575873f1a1a1f9c1a886e9116920c612e81d48fe700ac0148c6680b720c4442867b1ac23454452824b115a009c015800b0012001c01487ef0c8e35742c9861700b61fcc16b80248fe70694005800700121fbc32387eb04e216fc342882516322b746a7405b8cf60024003800b1002009c14d82a3054a0b6416b80af0fe61fac13885bf0d0a20943b38d13176a1c2c446889900b612940518bc29a27002c0048007091a344c01e881d09a2132c44c888d02da028c0744d1381d603b4051816d1a2622626aecd611a2a2294005800700121fbc418824b115a17d42f987eb110a22242d980271aba09c40d286470e161bec44c88b5089e2b74403868a9ac30024003800b1ac220026aec6b9053521e642587b68497002c00480071ab9090e125824306d1009e01388789ab709c4438c44f0d15088e1118368804f009c438800b0012001c35488371ae6133c6ad4d73800e002c00486a9176a20da6b8c4b908d533fe67f803e9adf0c3c1b44d6d854e0cd405f828c9523063c548453f8a7e0e942394745854e0cac3a24d4d8c921ba243ec5e90d7d009e0058009000e356c00380090016009c6b047b38ed61ef2013c007001600240138d4d1079009e41888851ada226443e800b0012001c24c86a9106e009c3d9852716f2353a6b6c70b001600240038d60868b19743a840b5868a02d414640278056009c288846c8f631ccc3d848319ada002c00480071aba20c26b6c0070012002c6b6870d1069344e0058009000e20dc2638d129adb002c00480070d4620026b5c7a5051d35a605f84769acf2a341474d6587522f1263ec32f18f90d061a08bee85d3194c1744d6386da047c1b44b7b8a7e2dea6b0c6a31069357e2938b289abb1a744004d5b8d3a20c20ffc7d50f7901662d485ad0cd6074a012c059004a00a40fd81ff04a209e26acc27103c135366a686a91119220613888809aaf0ea45aa4d55962a2d945994d538d4e200202dc02b004a016c1f58cd907dd354637d88349a9f1bec45a4d4d896e2ed267eccfd06d5352e0a881789a9312cc2344d478c6e18d40314d4588f2350e5cc859c9a8306c405c83a90b8600f45e287e50fd22cac3b687a503ce03b41b282909a7f0ebc1d88a829a7b1a9c3548a53072a285a69dc383079d059e189816706dd20ce491800f001a20ca5c9c6e9034a2e4a69cc4b7090534de40386849a6b054c06b4d33851a092c1474d3183920b5c0fd4b2d88d211ac09b8b2c9a5f01041f54d2d801e004401b4d2b890e10ec0614d29896212745124b75872e2dd2693c08901060f744884d25812e02aa5bdc653074a2dea691c0ed0eda1fa2690c7191219347e1ef8383073531a628484688a8731a463b404f809e150a687c2bb1a1d347658c83629a371b9c581864d14a9) (ReplayFast.packedGroup 6 0xa82700c3c30075087e70282a31a7e087c70080369c0b0d543f94e038bbe16b2700c3c30b6120be0068011105d088e111826b03d137fe13b821a8cdb19bc3368b3e8053156406a80289bfb0f0c1e2800d00752fc60e7800f0ce22fc241ec011001a003c41e4b8d8c362e326fdc1d11786122a0cac4af0ba606546f241fb83fa07ec11a82789bf3018c1cb84669bef017c096827b0af937d62f585ae968f10cc1e34249899236f4234421f8ce219cc59f4195968e1ad20bfc17f0492087c0ca4df3968215ba1a2c65f068937c632b89228ef32ebc6a98133083a018a0cac1bb0ef206526f7c2d905ae010a6f6c5fd09960b5c35f4deb8332163a6f4c6570e722b726f3c6a7143937961388d06984f16ac61385ac9bc71a8c4c6431d842e003a0e0c1cf0382180218cc319062e018a18dc31d0636018a6f0c3f3152936161a3829a8cc71ba45608662845308b46c242238452088a6efc2af03522c9a6eec6991325376e34f8d4f8d46264a029c0531a9d001e02980068c7f014c31f4bf780a62fda596c05316592f0e0298bc2976b014c5da400f80a6003a006c053001900460298010980b014c60241f580a607d2073c05301cd18be029862e863f014c18f445b80a6116a557c053155d010e0298042808b014c0224aa580a62a92031c05300c5376651b824b14e1147e2ba851e8a1f014c289850f00c5375e2938b149bab04c42344dd38596127c35a4dd185aa3122654c053002232a26e7c43b087e2bea6e6c05303ea190a6e5ca6b066e279a6e4c33705192e7632685bd1739371e5aa8a9d051924fe029829f0b5a24fc2d54dc597a61a0a6e1c09701ad370612f81d29b7b014c28a851900c536de3528a149b6b1bbc6d4cb1d0b35366619b86ee9b1f1a844c54d8b80a60e54650858b0b1e234420f823b00c5360e16d8bf50e1a31726c0c80f0ee612542978b149aaf14bc5be4d418362170c2ce4b99875212744858b9908f50fee21b838707f52b162f58ac49a7f034c1514d3583322f6a68ac07900fa0f1c689c01501b12d760a98b5c811b04b40464cc78c36265a656c5d90b553246096857c98cf195c4cb4c5d9326315634f899c85730ae44c1477b8dfa26623bcc77b0ef1313e1aa835312092fae4c4849b13192f062a5854f12092e96068807285270cf41494b8d970e1a125c2c16517f92e0625d848296eb07442d54b6d891e149c2b54b6b854e2b625b0c6a713912d7e4c389850606344a5aec09b022d2d6e4c38983128626145a7c2b1065632b259fc053001a319a59bc9991a2a265257fc5990b7216d44bd44fd97d6282427e8a2a95d3032c2424ad182be219a3f3c0a3057a1f9a0bdc17902f604b402080fe906b014c0078011001a20d249fc159154924ee12f806e926f0354242406f80a601ba497c49d125d24ce1588d8a922f176c48b467785562a6a33ac0530252018a290c67500fa19da28fc51f00be14820b7cc1702dd24be1578d40925700cc69f492780623152491c5c11b05246e3238d7e8e9702143a5491799723242489c89f18b918ee31d8b74921f128462743b386fe0eca485c5bd1aad179633585e4920312cc68848b7886e366244cc09b1a691fbe029800f001a00443f7486b813622621b3c97d03922962038c053166d01be0078bc080db0b64677405380e201bc03689051b02249c0298913169e24dc5688ba480ff0e542364057867a0a2a029c05316b9015619b81b109fd014e5c0886b121e014c1e88d8f124601b4038893316da24fc02b807f126e015449580c30b7a19345ad893b0d8a242c2ad885d16320d8c69c891a80ff2db449f8d8f124624cc227886b121e12ac2e88b5f1b1e248c037806d00e21b0c362890b125e247c42e885f10c219242948b49170e1ffc35a868b06ce15c202acd81124e014c02b839116da015443583d11b1e01bc0368071171a176c2c687230d861b1433c855b184616ac1e381831b6201fa02bcb6d127e363c4918933089e245c2508b5d1b1e248c037806d00e21b0c362892f123e192429484f5168215aa02ac05500ae36f436f864290d72dac5ad8da88eeb2bfc63b440d8a5213e42b5413d95d21ad2029cb6b00a6246c5c68b3e810300f416381e880a70f440408471027a24ac6c089270b1e2dac206805500ae162c6db8dbd0c8601bc0368071120a31343ba83c7002a014c5d247759b02249c0378071170a308a206c071002e060c1e385ac827b02046c089271b1e248c2c586171b6e36f4499892f089e16f43238b611aad02065a789371b6a246c6c78923092a360449385db12560ea42d985ed126617d44808081127e01c4037806d027a203c3b984730a4e1b2c48f413d810224fc6ab86c9125d02061d48d8f1246113c24a88b7010221ac297864d15161fdc41087cd198e15c4345868307b60f54133827104da103401e81db0e8e167c3ba880d027a217c3774dbf8a5e2c0a6decd81124e18cc5ae4dbb892a2c526dcc013015536de6c089270c722d726dacb8d169e24dc59fcd53167d36ce354890498bf175462f4aa786062202029cd81124e01c45c6805308da0e4403f83c7154d014e0298db3099e02aa6d9cd81124e014c67282df015536c65d78097156136be19b84fe9ad70e4462647b19ad6204218ac7b1062936b600980ac9b57194c3454da98e1a24ea2e7c6bb053916062e7803d058e)) (q (ReplayFast.packedGroup 6 0x25ba129ca41147a28fc4d6821b12e5036636280d8822f0bc44e840d981b239ac365835b00fa03cc12982591c8e161c08b8391072e01d41ab846909de027423f857686af029c191823f00c5045e06c85250d96391c19481170bda176c2f983570d6e28545388a2714d2280452d849116f91ade3508a1713de28445028a0d07bf0ea45ce43578a8a1c8a08bc6cb01b2391c08b8e6b06b6098412e807d07be16c419485b30d6e34b41ab8e328d6f17bc38f43578d2e34b208bc5450e41036673586cb06b601f41c280f304ba09841ab8e47065216cc27886c5022e363c2348391072a123406c807501360a7c15286b707be16c469686b50d2e20e45318afb14e134b65378a6113fe289452c8ac307522c7457246b79a5a1ada744c9db13ae278c48589e69cd701ec1c28e6a9d070bf41784d8f9b1e39fe50a86a91339363e3518d8e9cc3398427843e587ca29b2633cc67132939f633b8e71963e1bc2733c9bb055a267a730c11708d12f262a88011001a2eca1e0c48509062cfc06983c100750f7e1ef86bc97333a2c66e46bd87060f1a06ccbaf099e1af414f809b01b129e6531865714b51ade35b872091bb003400c42b38942286a10dc1b11525068e0d189b7054e27a20d1c2b314f1045e04c821a81e71b4c07981a3001e09640388117100b161c0c445839402298c52d8a2714d2257c2c189b88aef15dc2ae458381722e621f2c6a31335068e0ae81551cfa13c208bc6cf0d96096412e80791cfe03cc009838b0b660e145e4811707ca068c0c4818b1c5e17f42fc86c51cda149419486eb10ba217c4028b870b0629447338a4d12ea3a0446e86850692394e13889e08b07160c34f8e828347394c2784117979203cc1c286cb00f239fc00b80130736017c030811709e2398471785250d8a0ca42d98e891ce21b142a284b7034617ec3918d830d4e1a8c5284e8b986632c2744c6c51cd92f261308e8907be2f22744c0f3070a005c1cd80611cc238bc2f481a29d0f23747418a509c5f1b147174e85842a0622741ca630c3229a257dcafb14b53a064ba8a49149626bc5618b1d188939fe0798e730b0e398473ec6cf070939ee60586b49cb31bac3748e570c9a396273cc6a316bd39867308e6b82ba05542784e61801e01c412c818882030d541a9800e81e7040407983951c8d394e10d84689c8f1b1473443f98d8a373a10dc129022d03ce03d86d300fa1b2c1af810107f2161c362821b01e615442a386cf1b9e38c62f68e3481e71b3c03d807d06be086c1ad8e311c5203cc38c8e359ca637fe35180f9932a26344c8899f133226246c083e281e718040e08dff059e0a7c02280f301f211a253bca7713fe289424a8a429c6301ec03e835f04360d6c62c80451c5237fc669ccd31a7137fe30081c1059e06246ff81f69c5317b46e7ce471b6f1a8c7184afb95d62b0a10dc07d00f6004c36781cf0312373c10d805d022e13c421b843915f50fe603d86d300fa1b2c1af835b002e004c194839b00be104408b84f10d9e1b1429285510a8e373c1fc87171cc10fe62d98e6b0dd638a442e8b190d3239ba1f1c995131a265c48589888203005c6db858707c60fe46768e34815b03fc080812d015939de354899a9ceb28f44e589e3132a332c4ab4d558d5226621f1cdb70b0e1b4c03e807b002e1b2c1af835b1cea38d42f68ced05a601841f185250aa2151c367821b0312069414c870d00be17cc2fa80470bda004c2d98e531c9e02b473b80ff091a355273bce391aab35543508a0f1bd228326aacd55145138d63628e3487c701ec00b80130d9e13c4290811700be0e641ef83e3088139d62c3807d002e1b3c2ee81cf07320624030821a9c7b29c45318de914b536de369807d00f61b2c1ad8e3d0e1a36da739c6c51b6d38f63628e3c9ce31bac42e8b191bb628045138a6315de296a737ca4b143a292457789f69cdb376c5384e2b8d2e38aa735ca6f0d2e29c2734cddb1cb9329e6538a609ccf292c32b8a489ccb303435a4e638d3a267a730cddb1ca728047298a689cbf1a7c5264e5d94a21a9c4ce4e5b94e2289c2978a449c7f38fc50e4e59947a14bc50f4e5794d6288c2978a409cab30cc6f24e5394e2289c5318a4514b636044854e4d944629ac52b8a5f1c9a394632b8b9a9aab291c5018a1714ba14046aa4e4f94d6295c6f48a5e9c9b295c1d489fc9c97294c71dc6a7133d36de71d8db714a139263548a149c6b38d434b86a11425391e536869d13393916512852f1485390e34e89989c8309dc11f4e3f8a5e28ea71ece3b1c5629b271dc69f0d42282a71cce391c76253424c8a089c77123c24989529c73286c50284a5129d38de34d898a9c6b29b4719c69b142938c634b899a9c5f38a4716c69d1bb938ae34c8a509c53293c34f8a6c9c4f02342be4e258d5220da711c25d06b93886351899e9c3f06bc32d859a9c3b153c2a5882f801e20ba70dc4c51c2910b60e18e0287ab2e1c3e78683085a0f5270cc483090a0f140658b3e99ff05ac0b68cfe970b2e141b6413d895604f456f4e178bbe16aa085c107021537d61df8df49c2b17746c54e1392be29a44628a44843f0744151821f09022f22708c5d7171d383e347858c9c1b033416882a09c1711ac46880aa980b30140e282a09c1315dc70440c985aa0322704c57508cd381e6de84691bee02aa064c3550192) (q (ReplayFast.packedGroup 6 0x36746224ca994c62d54534450d801a32a2285c50b0a193c3e42f86e69e1b08e41934f0b8bb639a259ecb3d191d3c264b78a1f166a26a2783ca09089e27ba091c1230e513c164b681b1134d3c0e35189969df311fc4824ef38d522642727c97b14ae26d40d88e4e9cbf397c5344ee39a1a29a268ccd1913293aa65d8898b0d4a264a751c9bf12d627e44d28bbb13ad036636280d89d4310fc33c4e899d12279206cc0d91b1e0e447344e979d2e272274fc3a909222e6a749c6eb1d022c0c2304e85936e0cdc4f44e8193ca1cec4d94e7393321aa45084e278d4e294a5c4cb890dcd372e6c083629aaf1f34559859c998317b47344c998a8e1b9a5eec9b3066e279206cc6d301b12d36581864917b905c60b88acd839a003a45bc21103111fb6353899689db1bec734447f8d4e1fb2230cdcb13690f7e4f1833713610e164d789e1066e3a021bcc00f039605c21bac85d163239ca0b8ce85001d036636280d882071a7c51d40ff8c9a367a06cce690d8a0fe42f985f5008e176c2f685870d960e2c2d98d8f01b21184232850f0a120e1423f8afb07be1adc27682dd020603fc1ba837902e2031c11f8bb3041a084c7498547073a0f2a35bc9d314b629a44bf899d13723a8c0d8864d15120aa45a644ed9de613a63518999132a258c4a189830362193415a833d169a2a221efcafb07be378c3518c99131212544c8447f8bda14242f985f50bb616cc36784e91c62327469c839d15f6151c1e58a4514b62804534897f12be166422784ad101e1f5463b43cb8d4626244cc89951322265c5668bbc870b14242f6872281b3363c1fc85f30bea176c2f686cb01b216cc1c286cf079611a466086b709da355c054847f0a4a2bec2a388b71d41355e65f8f0309e11ade2f985db0d6d33062f985db0e320b4c718829d1196312427680d5197e13c42a88ea89933378c3518989133226546ab8990916f3884373885d16321a8c4ca854992c62cd44c14521892a2df21c2cd8f07f217d42ed85ed0d9616cc36783cb070a39e4220cea114e10f2e2f985db096e32621c2c3f90d9617b42fa8d8f0b0e0e5c367832301b211a4220838507961c8a276c8b709da34e21e5ce9f01aa3b8a1c2c5ed0bb614842f98e3107960e12220c0a9014a0b647538063007233040c38ef8870b11a41cb85f30bda32fc1c28f0109e211042a486b9053a025c7544385870a13b403d84311c4d3c0e2aa85511b860f242434f0184f601ec21a8e6088ff11fc2424eff96c2261277eca490d4e265277dc69f13912d7e3518b5e9df3023c11f4ef793c60cac4d84ef593a63bce3518984856730e44f882b3140934b669689ea9b5306c46d48a889d8b19345bf4bbb83622eea184c3091d8a2612778cc3316fd3bbe34e89849ddb337464186e69dd720e4575869d1dd3267c773c98519ba261a750cb5d163a3a82753c29b01ea0a8a694cea71a52127c4f84ee588760f22771c545096639841c2843709053b8635189949dbf186c3424ed591ee3b544e643df94d2296c5138a011d460f7a5cacb9510b9026e04d8036998f331c4cc4edd8faa20aa647cc8f13a93b6e4e5833113c53b663e78c769daf0cdc4de4e459c8a29ba76acb03139d3b4e4e3852f1385320e64189e69da328f41b189f49d9f287c58789569d9b288458789589d971a744c84ec98d16089c3414ec7929a25b462389d89b1b278c6c689769d8b0c3c4de4ec3934a2c544d84c17982e2482760c9e7065626d2729ce5312e924ae0db80bd12553afe04b80369d7b0ab416289449d773aec32689b511ca273a75dc9cb11ca26c20dfc1bf03113ae60cb81889d6f15142414eb58d3e26ba759c6a313213ac64de833713413abe243809717653ab65138a5b162a2802755ca21147e3a643964ea9853a0a6c01b81cb167d3a9e4a7849b12953a960e882a29d47274c19e89b89d43274c52d8a631372195c544414b89e215f40a58e609d3f12cc5644e9d93920cc44f04e9b93a60cc44f54e99939a0cc44f24e978656278274acb5b1321151e2a3864d0c9229522a3ca570cae297a220c54708813a4e69c84870aa22cfa748ca27133a26e433b895e9d1f056459f40d98d9e0362644c99f133226544c483df131911862308c8896bf2d7c4ce4d37942e33b6354899e8a1b143403140d999da13a406c4ced9a6e33b41c88e8b8d8a363a714c0710b6133b669b80d919da142423085110d9638a474585db072a0ca47188483073a3a3c5008a5b14d22e745384e8f9c421a8c746c999132a2e744c44e2981b233b42888e291a6d3a2e2888dce9cef0f8c4cc4e7394c628045138a5b121629a2676cd370b0e036420d8ced1cd639dc5094e6b8d3a38da6becd7d1069065616581949c67376c41a415582b2055404e80729a5b0bf4696430986120c0c4c34d3781b239cc2888e689a5b274c4dc89eb14b629a4426897e81b31b3c06c4d0d8d4626622aece2d0783293c353899a81b31b4c06c435f963a2b0a079c2710c8e186c69b40d98d8a03647358e4701e61b2c6c78391072a373c2ed83c106be01f403a83850792343469687190ab934b65d784b7012e121a686c5db1cc234e464cc4c71c610f062ed83490e3238c425b8bc907812d7653189b914b631144bf4afb9c4229c238fc6a310691ade38c8e308aef32644cf44ef939619344e7447f96ba13c21abc9a91a1a) (ReplayFast.packedGroup 6 0x3d4c3d085bf165d3ffe19b81b10c9a2c2a3f6c7ed14953ff605c89489ff726343518a269ff3005c6264ff78b7a0d7a11dc58f0476162a3a0c5470e8124be5138a5b1402257c4bf892f137136ce16f8bf4906f36cc41b492d94b625fc4dc81b11c79228e45188eb125a2a527fac89b11c6249454a4ff3883e190a7f8c0cd05b23f0c6244f7b938e3dec4ef4fef8bf63f7a02aca5b133a27ac4bf805513713fb6710870914e12cfe06a8b3e9fd7296c522895f13d626e4531816d05620cdc3df4fe99d020f7c37540a3814603ba250c4a113de12944a544a1894212b44a64fe792861a8c4af4e8197ae3a027f2c9b91fc71a8c4c14fe187da0fac20a827c9daf0a346158ed69d773aec47d8eb10ddd3f7e16f8f8495ff2bfc4f24ef39de628227eec9bf1ab6259a418c83101593f6e03781fa9faf0b5c5ea4f7d85b23e1279ccf7d14ae25dc2ea89f895ff28fc79c8c430ae129562a38fbf10ba217c58c8b8715fe278c7eb8a549fb3278c6f489e4979328fc52f89fb12b216044bc45518aa215540078bc886bf0d7c5724fd794ae25dc30c8bcc9b3f29546cf89789fab0a9c15789629fa71a9c4c14f639ec626627e8c2a705193f3e4d789b30c3226d22c9c19d0b253f362b88b2117ad3efe7df83df1f7e2f5c5ee4fcb900e086a7e4c19d0b193f1e36b87229f8b09540fe47d3819a1f4a7e1c071053d3f0616e8cee870b29245268a5312ea16fc1c24fbf8a8e1bba7dec05f00ba190a280c50116d13eee4038b088417082c63c48718b7a21c27dcc6a314d13ede22782690d153ed61d78598918b0ea44624fb38bda333a340c2bd02da15c4340836f06da0c2c186833986760ce25c9c16d172505a60b4856c9f5f217441287fb1f5e15c27d8c1650ae13ebe37783650d153516019802f006235127d6c4d51ed317f47b4492b854e1e7c33f8d6d09fe0a3449584729f573ad44dc4fa9855e2c9a7d3c69f13c13e963858d8e9f471bec4ce4fa18e7e37944a14f9f90ba19fc64a4f9d92d2086c4d14f9b961e1e8c56d4cab8fca0e2c6554f998b7a0d8a7cbc7a30ced3e563868d8e906f003400888369f271bec4e9481d801a0044007881c9f231bec50a4837801e20da7a8c647141d106620c827c9d272ff42b84df78bb637da542c649150939663728e588b0312b42c04831802620c25e4c55517910076042801c843f0d4c10f421b8b7e086a718c67316e91de633d8f5080a7014c3bc4df78be638c26cec6e51d25211e15388468e6f125439b4cff857636720a5c5090295007600e8cfe843f19cc10f413d8ba204f209ac1351bed1136247844c8fcf12943f34b6d89ea2db27c7c49116293d462ca8f508ef308f43bc4dcd883e37326ebc4951bad2f0e0e88bc2967b0b9c59e4f7586c23dd270ec51108cd34a63568d288a9b153470e4053847a014a328c7470e522a0432887269f1b18cc2c646518ca206ce0d9859a9f1714bc5eb4f8993ea275c4c48ccd12953e1e1988b7f0f5e3a0a767cecf13613e1626186be9f071c246c74f818df6363a3b7cccb0f3619da087c76f021d3dfe58f8c2a9efb3df42e185bd12f53df64fe85bf12d53dee4d68bbb12e53de63518a7086af287c511896f0b7e0d5a63dc4d318f53dde35189429eeb3dac15889429ee70eec4164f71999a30cc3964f6f85be33ba7b6c79b15b70ac456d4f6b854e0aac4a44f6985be1afa220c6c508813d9e52686a713313d9650e86a713193d8e4c98619132d3d864c98963179a261a418c0d310612a2e54588210d153d7e4f786a913113d766198ccc957b186455e4f5b8e1629027acc2af16453d5e7708a5a9e033c040a54f558d46296a220c6cb08813d361d483ca86af3c2454e8356993b0aa41608944908f211c27f41ff94d209c4522895f1c2607fc42c444187f239a42fa85f31e323d342d98f551b1e3d3c25b8ab11a7211ac1ce86cf012e382c64e84411c42151c1e54f5587f239a42f98f191b1e3d3c3678e309dbb3b741ed414186560502696cd2d13a53d4e534864d14e13d462a3864714c93d3e28484c708cd237600788dc9e9b33041fc4f4b8f362eea148cb1f05213d260c180389e8f292434f8a5a9e8b005406b4f4398ce267a7a0c2a913352f4e1818b0917a61b7279fc81310411906320819b0b213cf64f389b5177625ea79dca5513ca26cc5dd89789e7328fc0b689589e6f287c3238a229e6b0b2c4a14f33934e1aa44c1437b93ce0bf44cc427784ee0dea2cec59d101e1dcc58a4f318dfa373a797cccb13391f6e49487db12213cb606380369e5721743cf89328f7f1efc5614f29932212bc4a142c5930a0b144a34f27963a211219cc33917f93c962978d98857f278c15f89949e47110c3454ec594d227ac76289d29067004441947db8112020c48c83a907b511463ed8450876319841d8859888a32a0422881650add3c86042808706d93c7e60b89150946248278ec0af01d13c6e01980310b392e4e05780ec971b195c427884916322bac5c9859a950b2dfc1388b8d10bd0b3634e82cd12c505067418b6b028202545424429902e217a062c0c5006d10962128429104a2c64572414793120ab44d2413f828e04fa050c0a1124d0b3616182cd128504fe09f80ec9e33161406c4f178dd61b9c230864d07bd3c562a386e89d0b3a145374f1394020ea45134f11869e0d340074d9d8362))))) (q (q (q (ReplayFast.packedGroup 6 0x266228dc9cf139221144e541f78a363aec431873f167a39d40fb89e1172e279a1b7c36f1359158605780e91fbe12dc35f82d703e20a94385870d0df61c2436186c706ca151c2b0879b97963ac4374456190ba218c3cf873f07bf421476b836f930625144d18ccd13410d9653589ed148e267c4dd89d5191e2dac3cd836e83e312dc04b907b1a5503a6385870d0df61c2425b85f50bfa1ae42f480e906ca033462c87dd1a5610ec4688e1d1a96156c5ab835903e20a821b2c5b30e161c3437d8d1f03ea354c5d7838b1a5602a40578063083a03643618e4b07be0d9484143df8a8e1e843cf880d10ba3efc2928d39073a16641ef86e886cb151c84090851f9e113c41288210fa22bac7df83650a4a158464b8d389a3f1bec2d9870b0e1a12dc68f8487090602bc29286c31c96151c7df885d10be1e7c5c39081210642147e7cfcf13c2264c83f89aea10b26444ef907f1359420e23089e713323f444da4fcf9f9e2b82840c98913ae269483fc3371fa13f3e7b186191f9e2f747e889e4a00b036470e4d1f80c2347c7ecc6e11aa50d9637386e906ca277c29489dc86cb0cdc2308bdd135626947e789ad0a52113c5a683651be503a62f485fd096e03a404b451b92c2255c4aa895b128e2cf45cb40e98bfa17a469585f520f6034c0748d391a3e017c28d80ab175d03a625b85f50bfa1b142f48d2b20f6035435c85b30e161c3437d87090a4a156c03e80e90dc211a26dac9e10ddb1a9c4c341f7999a4012074c0d3015e011404f80ab00be01741cd8279002e1b1c0d081f7034a1b0c07485471fb236d437689569b6b37a474c8db48ddb3b6c51e899513961bb483ecc33199503a653589ed148e280c4b0899f095a113c15e816d01d134ae25b8d2b156141ee25b8d311dcb01ec0ad8df5818634e2698cdc301ae11a400a851b0735025e2358e0b012e0054679cab11dca121a0f7c0b90932016a068cd3115aa2e7c04b80d119e6156c601843f03de37d26d0c6251b41359633f8d6486e72d5c1b98c48a0f3039c82a8062a0ef1f342a98dd6a0eb060c6134cb783922b12625c63917050dbe4f682fd1996312c7d6896084df0c2c15e836f04de29ac3848f78980b0e746114bcf87460e9c541416989f605a227ec4fd146e291427a8a14894f12844fa84a712a51be637c8c048f032c2442b8bca87271d7c53e834b154909d6031863f072507f60e3827503f91df65e781c9127d14b61ca88d08757157c3928e8b0a22335472540e981d232dc2b841bb83761df43c0872b00d614b41d58472a0e71b2c4e24aa78d46263a46ec01111b921e61818aa710f21b72838c7a91d0535066a08b34a0df18f434a506d8bb216a277bc9e313f2356c4bb445f8716117a73acef71ce93dee7bd8a3ca0d7030c2c55069830e074a452ca0913b2262c665894c83cf06c40f34749936a0ab44cc472f8e921ca439788a5017a34ca5c2cd63170932ee137861f0d090cb617e832d040e32ec616506797fa1a2a064ca7d03924194064845aa0cb072470b4479806600bc23c88d684db187c1368684914b1d4439380bd114941362e885d312d5172e0b6894a803b00741ee45c58b8a299c52685cb13f917162e2904d13fd413e4e389ad0656277a2e2c5c5209d35a6557819d00c514c62988d68a0c733147db50618bb610e282fc5e91a8d2ffe5ff89e0a0bb1bec743505b8df6298a82cc6a713c13f4e7e989aea0a7113c1d28adf20a615c282bcf07142134be2668d2e9a2f240c68b88fe9d7b188c4ce4e979d2e264a0d1c1a314ea266a6f5c5f71bd50ae675e82b91285406e2ee823a87730ee41c44e97935e3a5c80d5045a08a267282ac19b0b19414e0b282689e5f29144e98f2f13d541466fe85a8a09f17444fb504d8b8e293a825ca6912fe2c244f5504994d2298c6b08a50a08f275c4d2888112d541164e98e8313d5410e4c8899915be2622310ca61149e18845365041838e385a81fc16b06d535d60bc8d74a07b07240fd4d3b9a763f8281dc2bb128137562678db2900f201c800417982f204b46ea4fdb93121a9c4fb4fc58d4e25523b7c9d30ede27aa49dcfdb12763f1281cd03313d540de1d48b768edf26e4195876e9edb3db45a7503596ca15c23b7c9d313d629144dc895f133a1dbc51350338d46261a545c3a9089e2a2a6a0c8071ab5231624c85bf11891ec61d481b1056a02e43d88d409a8f19bc6a35031878e10e21cccaad189a067c0308398a05f072416b893f179d40b64df89cf0baa259a815c6170b163a1a814cbc913c907fe4f5897f03fe280213ec41704f9409e3cf8fd090e721cc007502593d60cdc4dc5023933a36bc4f55021887610fc2d4501f84aa09442d5501d84ae096c2d5501b943a26bc33b8954a0331a9c5265017878a2e0280ac9fd0c9227ea809cc8114a5404616e8890989727b4625898080e310e40388aa50b55403e13086788853182c21486e8807300e401d85aca01b27c44fa89fd1b7e27ea805cf752011097e2d685a904be19e2649cc93148d402619b8b0aa00f2644802c6a714753c9629787311e4910e62d6893b0b5110de21c84370b51400e2d5843d0b591d0638587410d3e0e12800c5bf16111d0652d8a7114d227ac4bf89b914c61d0458e821a81e303c42be4b2f94ba29ac4f689bb133e260418782710362211a02aca5b14e229a44dc805512fe) (ReplayFast.packedGroup 6 0x258405c86c706c905ee523816d145202e424c82a711f222cc51c8c0703de2da43f4867f09f61e9439f87fb1a6635b41378e92815b135402085fd015a219c00a817b00f60f3c7f04e818e161bec5048529142d35ce37d899e95a32174430867f0ffe11dc594856d015e2b444c4427d84fa35ca728c64d16f138ce42e8d9a9c57156401d4e259332250c4c88987131211fe227847e9c1726247c7898c9bf304ac0314deb898e32142348af3014f029c03945938b26296a337c6cf07f618520fdc1fb00f224ea0cbc3951bd505260cb81491d71098e01d81cd063a19bc1314d7d878635ee241854b1aa3121c84084829a5334a4512895d093a27fa642cdbd1bf130de2a78485029a15f25edcbdb1d4219e421e848298072584324895888731774810843897e725844a88011129d2f96413868889af29bc51280111469122e2d590030cf101de2458485077e135a03ac64914cd01ce039807700ea00ea334c66b0cd200ea5e8c00709152ece29c8a3682df223443087ff0a72216c3ec8c110c621ea4324833d05ea05bc26e860e82df05bc30f860c818f1e5c2418485018e032c4398e0095e30f240618aa5802a382a48fc18303a524162648d109183092c56587ea8e6314e4398824a916b27b436589dc82b3419401c81c914fa2a940ac829e910b0b5c2fa877c907b261c38586a313d520de2fb8286906714e474f482f8a72394240ac5d516561f3c588881507b10d561aa803a903b1a9c51647ef9ea228423c8c07d06b91c7e24c8b68883b1074233457392ae295c51e8af913f114ee25b83bf0bce2e7c6018fe0810302046428c7688ff05b42568572845f27dc30c89fa836b2f945054149845e07e201dc1b5001b241400688330e161c7a01ac1b1161500660848161065e14ec05b9071029100463f58539186d003e29c8b7c801b006440e800f001a0044482847f120a157c442800f0022003401d80350be63f842658e24803320dc41e800f001a00444428019116a1fbc2de8791105e19346e54791801e00340088885003222d43f7844f106e157c41e87910d96247c2938dd70cfe1fec2b588c11aa122d60078011001a00ec8308ef8906f003c008800d116a20da46ec52716d1221648287090e3d1e4648286a30f2223740da8011001e00344424791801a003c008848d036a2ecc41e8791103a1254419870b1af91e4633d8837036a12340078011001a00ec01a87910d720fac7f0870b072a38ca3c8c011001e00340da883710ea3be23c7c53916451e3637f8e2a8a1b14e4105c64d171107de2628af0836f2bb47c541b59af6143209cce7f1cd2291484489eb12be05b44dc82b114e20cdc49c88af133a07dc17387230cf617b435f82e103b204e452d8bd10f3e408c7e881b5036e02bc558852517e6298c53c8feb1d021e74185830d10c618c439f836d04e61e3c3c8878d04161d1a5f9c5ed1f66362c6954bd194b626e419b885d158621163688a62906b0ea46c08844844b1afc2fd8722827304e438b908c827326e42f0908b133a1c5c4f585e503b20a944af867b127223d438a87970e06291441a8a7102da04e419b81f70da628dc73a8d9b06de21744308863015e1e7c3ff873f15aa2fcc1b68a01044a091413984ad088a2f42846c70321121c54522508b8e2e0b82844c55f06fb0df4513508789922bca841c0cb018e21cc01b50818902056c21c4dc1a04210e40ad84869a7f308c6e085ac967f010c1f7403994fa0f0c0e485df2006419469f8039178e34d459f507f85ae2fd283dc91d0d9624f2813c52f0a4e26ec36589aa9fb32ebc23583970a4531066208860918b26c44dd864d1b4521c683b88c48b2f09c42de844f007a05b42b987fb0ffa03943e88b8716220f6c2cb88709f9f19347e1c5bd1b953efe78c8f4e922f308c1e18cb90bb6245c0c181ed07313aee2638c689d6305b44de4e7594e214a451b437d86fa257a6efc9df135a254c56d89c686fb27ac1be89b89b63286c51384f914310df65388e5b06f934f64e18d319e561d6a1becf2b0e7502c63b680ec800b00f40b687670f3e1f440768ddf07b631dc1da80b106fa001202cc38300b1323e3e88c7696e313d45b84b3d991e2cf475848d991b2286268fc9ab066e277259cc94f14362ce44ed4c97a0da19a48304bcb86061b725cbc54f09761212414cd2b018601ec6e147c585b2316462480cd0fba10ec1ac8fc28b2729c47a986e688571f143e3875100a210ac764436f8e760cdc813885c84f326b429489aa83ef29c4522895f137226744f589d301a233320f8ce6901571b8405540d18f6a2bac3dc879f11de318476b40ab83ee03a47ef86fb096e1afc16b870b03e2034402282a50e1a1c246a98baf0d8a164c4148383078a0e6c02f8061015636c4292855b00f209e40fc81a50d8e1b0c7258d9d10ba218c3cf873f06de2c9c145833d137920a6243848302b634c22c9c1ed0b2620a41cd459380be01840558013034107de07484b703ee0e5c1c88593175e2dac0ce819900c6029c5d94b6b8dbe16322c9c1f50dc63f220f8c4b701d21afc16b8fdf03e207dc1ca85619a561b845d7851b9dca370a0fbc0e91aa607d4371859283e33f640748fdf096e1afc16b81f10df61c2c38687090ac22adc558839d0a4a1b1c0fb8d3d133d07de75d885d10c62c6439f851b167a39d40fb8993172e)) (q (ReplayFast.packedGroup 6 0x283c33d88a50d523a2c64d8da3131d117e25288a50d52267c22f8fa513221f7e29487de894b363c45286a9094a124a22fc8a50d52117c3efce8b131d117e45286a91b1e117c27a84938e16264222fcd8f0e1a363c38588a50d52261c4cf8d8f132205b42b687f707d32bac159c6c71dcd02b66c786c31b1e1bec45286a91f4a264456888ad132e02b41598043131a250c2498a0f133e36fc419885d10c21f7c33f87ff08e60e74745898f09ea2db4631856d08863d7c06f845f07d12b464c68c0f0a5e1b2c4cf48ad914a1aa44c680ad1286124c507867b0bb617cc68c48339f3e36fa159c8a50d52263405689430926363c507867b0e1a1c2c37d89871322267c0b688ad0a5e260c4428e8b1936263c5b886e6815b363c45286a90566258c38589910df6267c41988a50d522634745898f0a72283c33d8c9b132a0b7c6c7855f091e00445be80af1ebe1c340564833914a1aa44cf82b312c60b7c4c68d8f141e21f4386870b091a261c4c8852f110a260c3ad8ad109ea1ce6362898e85672294354898d1b1e283c0ec873913061c2c036899105663d7c22785d51f02267c2978b7d132a176c2d2870d039e261c1cc8c4d04e20e0c2d4864517111ce645286a91b1e35cc50788a50d52263439c8f5f0baa19ec6aa89951d16326c419898e9aab2294354898d0e7207646c785db0b4a06946aa84d3132214bc7ac870d130d35566c788a50d52339438582a505ba26444c38abf8a5e2c8a39ccd8f114a1aa42f986fb133e1ce480888910e16261c1528991091e1d6c297885d164619fc0d28abe8e73076450788a50d5226542df88a50d523a2c4c78995050a283c33d8c9b0a721ce42a44ac5873a2b1265bc5d51ae92a767bd8a9d04a5172e2e589d6979b166c77b4ac58c8a308a507c8a51aaa283c6c74a138e6e289a507c8a50d361aa4384899a914b39ac0da486d8c3e081430645418a522c0a0dacd8f142606d475c43ed873a380a0dac1b5142e3e04509420b834a16920dac3ed13b2082c5098e9f141e19242a0885f170e21b42ed85e9141606d45e6896c90db284c6c7820b10da1c2c504854110c21ffc1f689d91d3e283c32488a51a7625346ad89ef158a32dc0d2900b134d356e0b684ad089e15c429486c5140d22965098d8f041621b43858a090a82218c39f885f170e21743cf83ed13b23a7c507864912da22944d382af1b9202bc55a89ef140b17546ad48a59efa25b43858a0913b225346f283311d4121b66c78a130e160fb4754886d14263a7c5078649114a27043638d8e91170e7453e486d940a2824297820b1d52262c2a088610ffe217c5c3885d0cfe1e7c1f689d91d3e283c324888b122a234c4f782b31e0e2dec66484730ae20e740b285ad20c606942ea896d14fa36bc4d347ef8c2e1832340c6e50e4515065098e9f141e2c0c7458a070a523e9450444599b7e215c62f43ed9b1e1c34509420b94263e541054163815e0042050c2c101da03ac0b180a08417284c7c18a1108b225b45068e9f141e276410589a70436204458c87a5104a3be450b8a1113b209c450685bf0fde283c76f8f908417363c50986fb08b225b47c18a1113b209c450685bf1d3e1fbc7458a07141e285c105882510ba3b7c5818a150a521c2c504420b88b225b47c18a1113b209c450b8a0d0b7e3a7c5078b191b1e2d541ce85411f063aa4506845912da28442df8e9f0fde3a2c5038a0f04163a0443685f3160637bc42f83ed170e3c8a2a0ca0d08b225b47c18a110b7e3a7c5078b191c3e19fc4ec8a1704e21fbc7458a071116234c246868114121c8c294820b16062d3426a84bf10be218430f894d140a2e1c3ff81690a82419a77cc96d134e3c147d4445988b23aa258ec47f02da136c2b84afd90ae2c0a22cce8b140e283458e907f1f0628443408f9508b11a0624684d10e0a12ec4f78a17001e281222cc9d91d3e28347c187ef14222c7483f848d05ae3a2c5038a0f1412363c37d8e81142e2c0c43088630ffe1cfc3408de9034a11645028011015e2bf222cca090bea3a2c5038a0d08b23f7c82b894d02da3be2340c98b1116234c2de86811ebe01b44a64b1d9b1e1c246c78b1d14221c343858e9f141a1fbc37d8d37114a3a8636389c0963b363c74f8a0f13de3a847c1870b1412128438689d9141a25347458a071412415c0b68b1d1df314a47e64eb98e122842750cd8f134e17d450682df1f0a28141d485f505be3e145028e9f17ea1c34384848d09a61bec4ec87ef14123c9450b4e9f8d86363a749cf2b0dd12cc62ea82c704e20c0c1988b31091130be3168c2e914b262c4ec833116fe218c39f8ce1114a3dbc4b64d759ab6215c5bf4d3b8bd23f7a105c9ef0b861c24386870b1d02284482b89d904e2082a67ec8570dcd33b667e847e963b1bec50b47c386c62c745bc47ad85e2139c3e187ac9877005c6134b698d461b0c53848678996362a3c8c6bf0bf21c8a2d2d0030b5a309c35e8ff8879f005c0098f490b4a16321d5c07b0f210d961e290211a7109f66ad89ec810309c42ea8ba70c2e0202137c4f5147105ee61d8dd6808317f43858ced142e02ac6f684cb0e121c34137889502f601046ba807b04fa34ec233417b99da285c4cf870d13da1c245358ded137602ac3858a4712c20eac0bd426f933e33b450b8ded13761c344f682a70e1202ac514870b05be) (ReplayFast.packedGroup 6 0x256a821c6330d922bea67ec0ad201618b482187190d921b3c31986171e72419c5348a7114b628dc7a98a0119fa2912833cf391c4241863518999131e326c4c4899119fb14a467e8ae0a08718cc364862d165f2cbc81286a320752cbe02a8b2f2086320c4f1898712d2268c1548034a0873f8c7ea86a31c9e2652812d02514e140ee7a88982894f12842538a08a04f287c2df896ea04729144f5816d12bd40465708b0913ad402e2f98866a0130c2436e492f925e27aa7fcc9f513e6252c4d289d709f23fc624c88dc9d9f02a426780fc9d873b3c7618477162a02e44a54fe18a3237aa470c8e1129225a415a89a29f37271c4d689df12a63e6c50d4fcda08e26fa7e1c4cb01593ee629c89a9066e276a7d9c6bb0af93d6e26387229e4725cc29489709d03400c0fd4c41988226fa704c64d1c122912706ca71148a296c7a98e09944e3f0c5004b6993aa26fc4e38fcf138506fe0cc81be957f2da44cf48318c66373a074c0e90159118606682d9008e20c2074c9991fc203a45198fb30d961c8c07486c5146503a64cc8fcd08c2266407489b51fc2279c1538e0d13fa2afc52b8e811bae288c7ef897b1c123ee2740c67f10ba366c7408a6a88c31184452cfa914d511867f088a501d2383455f89e7136a1b944cc82a71e46288c29c846112f617d480c4f238dca266469580af1e461a8c2948f5b14d13f867f089989caf02a42898468914b3434534870d099e34345348e1d1466266407489b5114a25ec1548abf1c131c2c37d8a4114d614a423048a59332375480c40e99332229416c84cf1c1a2afc72b8a23019a315c53f8e0911a210ec1e480e90e0e1be46a5804716ad03a645284cf1cae288c4688e0918ae0b6435f8e0d1fc2352c3918b5701d2011a72bcfe11d02383455f84cf05b21afc2d98fb308e227f452087231cae12543618e4c9d031bec7dc48a593323ee455f84cf05b21afc7b38f191466295c7068feb144627f43868e810df6279c6eb867f10ba1b1c4524feb819a34aa704ce0918ad39ce36487229c1b34344cc8a6909aa39cc3538a4d0be60e542b4446194d6295c4da84611e2e2c7c54c4abf9c1a288c55f848d1a1a29a43858a41092a123c4fe8a1113321a9c526846f9a060e54371863f015211ba55fc999157e3f863868fb8957f1a9c52680ad13ce3ea45358e0d099e339416c89b5157e3f365208fb38e163ee255fcce5054a288c7d981a5157d3ece2ed8b910b5a19141ce8f249f5f133c0564e0d9c1a3ea637d8ee29f4b179c21f4e0d9c1a130c7cfc2dd19ca3e563868e689c1b26642618e0d19ca4062706c8cb0986266435c8e0d14661a8c3628a689f230f0c6a84e0d93ce29ac26c89b513320a9c73983650d4629a438586c3148214a46cd8f2310ba02bc3cf8485164e156c0d280790915380600b83c31a7d232e16c84c318ae29fc70688cb1c0138362618a7f078a315c0ae8ff09bf701c48019021053237ea700ce0109022f1a6fbc15d00e115260558f5e88831b143658afb1d161afc78c86c50d963efc2f6872310ea2fd42d985470a921b4c2208df70a4a154404b834914fe38341ce81a5079638f27c7ceb314893e0e7818a628a931b147ab85ed0b661524406885f1932149436984408a93151c3628b5d0d4615227c0c4cb0f213df63518c669eb30d443964ae597ae3d645724f6b8a1215147ef8cd29ebf12dc35f82db0e453d66292839d1a7116be33485ae805717a416b802a9ab7356c4a28983057a268a7a8c987066e267a7a4c9ad204e26a2795c4cf05be21f2012c4c30196009221fc43f068506862f4902e805700ac190823503413c8e53589b506de2662783c4851a9603f2782c9cd138e273c4de8967137e19246a6885714093be66a68eaa9d730b5c43e4ea9a03e07e2750c3c30b51347668e8fae9d3f15c45b28b0e9d2f09740eb4e818e123d6a735c64d2011393e2ca898712c6267c64d8def866e00d26f0c6a30aed368e4cb898713322af44c94d8f9b1e252481d89429b1f363c16082bd12d1363e4c382c712c5332e6658c2d128135d653489eb12be291423f8a0084df09bc50b4d73946614a47274d5b9eea3dac4c34d558a522f5a68cc0ab015933be1fa8de099db250c4c68f431ab931064a384ad138d303e35389628b3b0ea42ce4bbf8f6226325c4ca1f1bd22882503cb3d1386286c4a7898d13b626a483e873a8d531aa45034aef867a2a6a56dc97912d62bbc4b7409d813a01ca067ce970d4e26344c38adb128500de067803696e326cc4f28a3f1b3628c25b6c6a7135d2a1e4cf8943130e263c4c2898d130614e47cd443f897e179c1df8a87087e3542507c2710cf626242ea9042915b1c2c4e348a594d6273c5198a230a723372413cbbf06b615f403d827a815b2294354869b015a266a3efc64916c51cf61988af71866341a252c73d08fd0ac60b682b119d9124e6af8827140902b60568ea888bf310466e40ad9b1e1bec6c788a50d521c344c38493141e2294354899f094a217c5c388ad015a1f7c22f8943098636cc4b187a5140a3d7c0368cef13060a9419b8dc9153202bc55a8994894b22b405688a50d52117c4a184c3133e3e944c884a50dd2339416e88b9066e261a456c8a50d52363c507867b10651f7e45286a91b1e283c33d87df10671b0c2bb47df914a1aa44cf8fa51322218c3ef86e6894b))) (q (q (ReplayFast.packedGroup 6 0x12a45a84dc189f22d9a6c9c9c71dfe41fc24689cb0d961c1c38186fb138a273c8258b651bad351e695846a96cf149c5b38dd69a6b0e2c04b4d1585ae08925e2c70d1de92e162af8b68967f133c35f48ad9baa02b2309c6130dae22b405648f78d46274a456c9d31baa3bea3f8c6c5115a27144e589cf12ce16fc138864d06c21fc442f8b870d163f7422185f300da132c1ca8b3e90d30aec6f747f18a5213ba283c7510fe2141a33cd07313a9184e38589d28b8b117405645a38bbe0e4c6c944ff8b9209c440f8d63170a1d446d08ba684b702a431f858b072e0e4412d8062885b177c6a386131f21108625a8d8a87cb13346c540e181c20e1e537811b8d82373a070c0ad0dca16cc533886913fe17142de85d514b225f4070811b0ebe0d9c7ef877d087a309c16a86bd070e168c308816f8916403c68a82a2823727fc74f82e714ce26dc19e811b073a05bc7178a610c921ba442e867f20861b9451289ff146a1b5429c8bc508e6257453b83d79a22145c0548af30c7e321412dd055014905be74f833d144a12340b786cf0e6228d20b7c48d1d3e0cf43728a2514ce298432486e9133621743cf867f0cee25742648e4508e5046e74f833d0dca289445588f114ce16b42d4842d034a1914544885d10c21e7c3ff899b052619dc27f80af017e25748488a6104be0f9408d84210d8a12342648a35148639142278cc902de15c4103874a82373a7c173825f07ca01ec21b86c518420294234809d0a3a046a070ca6710d227fc2ea897d0b7a29642e286e50b66424482889b701c2096c6e0848284b7299c53086491d3e2a2442e879f067a1b941e283c304b6385c82081a5038600ec1458ba5090a055c4cd809d055602944ae425b8cf234d403c899b07ca1b1412d84850ab62404053863f1f92321212dc0af1e5a0a34155895c81c33a7c4db833d14ce298432489ff0dca123425984b914862574227899b07ca1f8447b82ab10ba2184585879f0fa21ffc0d28c2b18c615c47018e17091613cc070839d0786096c0df83d70716162c23680a70c7d414653389ff0baa25f42de8a590b8a16cc3af8fdf007210f48074f919f2219b48284f9180f63e445d246138332070c2c68613031121a6434909394c2424636183e49c5f1b0c6e74bad806e0446088809c94e70b3c3be48698dca16cc3018869144a2eb47228539098a28d46c58e2e90d316cc53384b51b1629cc4348b9f2042097a5d6ca670c921b942d98b0310b60f046c58287091a13344ae86170c6211c474f88ab11e2299c49a83e50d8a18fc51a84d7023a02dc436860d175a182a847ca3520871b141f24fdf94b216cc2ea83670b593db630d86490a522bf657e8ae09e2f09ec219854b09053b0e5aa8b03073a14942414e9f93a238263638dce897b12f462b4d59948a113c5344cfd8f1611fc4b946519e3619420a2c495028933b6676899481a30a14068446191961182503c6e5140d1cd67048a70819f0b9c06743df9ab60f7a247c4711d85046624787348227126474f4059802e0162011c4ab004501ce0898072822304440394115822a01ca069c0d300e502960528072813302640394093812601ca00ac0150231004e009811881af004c06b40db8026036a55fc2c71ab1165e1638596891329a44bf89eb091228024adc95b12922504616894691bb29c47a990250dd120a642b8ae08f0b02a428c87848edf28dc5228527144d164e09680ac8b1339d42c9412d825a17d45fb862d063a16247ef84b7012e41fc69586c90a9214646a488291b86153c69c4589825a3754096831d0d9e18cc316876f0e32131c83f870519fa162455f476f825a0c7436786330c5a1dbc83f848d1eda1c1c67e8f1711ba28ca78bcf1720853db6096876f20fe1234368831d0d9e18cc31686171dc63e3c7fd90890a4e3db4825908d9c0e28027b6c7fb0ff219fc4258ead09f240223b7c12d063a1b3c319862d0ede12347b68ee31f1e3fec8309089931e41c63518a36a0c3149c761867f0ff6412c7fc8a00a097149c2278d5f0ae213e48114f6d8ede1234096831d0d9e18b43838f6d1482410e5158a3d13ea286c0078a469edb18b431986cf025a0c743838cfd0ede123478bc8dd146628e451789f31f9e286246ec6a31332267c4ca8989001e26323b7c12d063a1b3c319862d0ede360c38386a319f91dbe3198f8f0c5a18cc3678ee3025a0c74368876f061223744d48db113e2253c4ed89c306560ac246ecf7720663f8c7b689c51882251c27c88dc9d8b263c4c18989132226344c3894309f212b446e45899bc6162478b885d0cfe3b0c7bb849d1c0f1a8c4c44cfd94d229c452d8a371402257c51387c5893a003a18ec5f510cd04b6056900b20c218b431986c92086185c79c86d1025a296c7a98ec510ae412a096c62d17ee1b3c67e80ad21121b4483090430c6e1f147f0831d02591f166f1908d0b1314e4553412d8026131c28c8d4920e21f1469c8e07025a10cc7d9431d99fa18b45fb80ad21121b4428c90612086149484690711aa6153c2a585891a560c7414b8188a11b3ce46f184ef10ba2c64351899519360d8c4c444ef8dce3bb42775089a0c218b43198e72a0c318b43198bf70d9233f405690430d9e185c169871920163ce4838906114b628dc7a98a0120fb1f0c51350619e724182838c4b711a2161435f506781d2) (ReplayFast.packedGroup 6 0x1afc63d82a513aa35ec6be83c5138a115c07b84f30aea36f424280cb1e5a00ec82a819b039a185c0b88b91047e19142858989130e258c4ce85d517a503de385870509761afc6be8d7b078a0a9463d87191b662ebc07b80a9014a153c642803b20aa066c0e6861702e22e4411f86450a1626244c38963133e17543c0450b967a08fc3518a7113d625fc4dc80d11859115e3c384bb0d7e36cc63d89d51afa35ec1e289c50a161c2c38c80470e0a0e6455681850336060c0ba8b9108ae30dc03882630daa03dc2bd848101fa36b45f1813305f103de25d848501ee3eca22bcaad0336147c22b848515d2162c4e682631fe5142e25d8545159203dc07a8fb318d2142c22b823a93ab12ec35f82a50e161c6438289d48f0f12ec6d980470e161c6435c8787019a176c3828b2e96b3261c4ca89831faa393a569c987132a258c4c18fd51ffd1e1e3c3848493ab015435189951c9e260a1abca211e6e0d5a079c0f3121527361308e8e9393260c4c48943177e258a4e2cab904f5270664e8943056a260a4dfcc3d0b4926f60d28b90934317a43af49679612251e42b8b78926f02bc56949099e5a3c1a47bc33b17dd23262a7893690ff12dc05646db896e1b6a3cdc4b70d7e1b6e16c80968aaf155c7154121824203ba33cc11505f10d2e58f876086930f0c1e2908282a70d241a5803a802b00540a98012802b026c0a980148cc312cc1e284828a0b1984573450385b22242174c5e716b1094616b8158847f02b44c2879b04a208fc4e34251939e1414281804312ce094477f85db178a26f44a382e90abe14cc4df8c410ac711fc2a1cc3f0ff9140e1288eff0bb62f144de8505128e0ba477a87091a321c2c4e189c70a0626846f681c920ca0b5c0228e808a67176c265839507d60fbc1de84188a0b261412884cf0a0a0b646728b608a0b261447b82510a0a3bfc237c4cf08dd141612884cf1f3e261447b8d650e1208fc4de89a104a23cac19b86c31e09140e6988ff10cf1001600287b8888f2f0c15142e9847e0ba2075c54301d50ba61748b69139d0ba64e3844713aa1414174850309ee14ca282c50509f614ce4e986c51389111e4e386cb170a2712215c5d5174d0ce630d845885d3364c372867b138e17144e0825106c210ac4df85e70e460ba44a3833912ce37b42a48d3d13410ce64e3894702da19ec12885e710fe23240ec8271008614ec4e184990a5e261419c8447088615c42b187fb0c8a19fc283cbdf08e5111e12889850996179c1f7839516c10ce6138816d105620b43ff873f0ae221646f2830b06710ba612885c51382225415283610dca3cac16c8967130a268459e82710a66141c223865305d2217c5c385638d161a242e486171a062722283c2510b8a2704795896704e21b5c43f89091192141c1b683690ac60c2c3a38a81035a2c8a283c7b90f6a1e7c5758b271b3606b4283453386c2094440f87b90f3e3b5c6b680af156a270a222c183033d10ae1e889c70cf609442e289c108563cac81685331fba19244e683610dca1b0c391442b8a6617144e08445138e113c1e883610dca19ec1288947008a31040b6842b0bd215244e1852f1a6215c44d087f705ae2bac81e8dbf20be2732215c44f07a219ec43f89091192259c8168fdd174e00f432a827f10061f5c29a83db1bde10ac1c7427f858e00f4138816d0eda0eec39f80ef0f1621646d3827f0db60c52299c5c5138211144e3844f0cf613cc43f8909119220ac41687ff0e7e14cc29a82691ade251c0b685710a4a14a429789c519a6270a6b7c3d10b8a270412884cf1ade0b646728efe9adf09442e289c11e56259c1b086e513422cf415789851e0a35bc36189d28a670f441b089c70dca17144e082511882159c24a8f2b1386259c465827113422cf47ea836c888b0f4433d89c704a214cc3298d971c5e40b47ee89c9104220ac57587ff1b322684222848d18820b6467244458ca614cc5758d99134209446bc8445138605b446589469c5f259c329853307a209442e38fdd0b0220844a38aeb1b32268446589c3092a35e26cbc9c70a66113c1e886e50cf609442f48f2b0a92251c62089c302da35e46cb45358a6a3ec26f7c5c7089e09a47db868d0caa1d446d04c3f858e00f45958815187e1e2a309c3bf1d6d1186261846084a302b45e28613047f1c2c77a408f842608fc0c48251011d359637d89d48c27359430949cb872237ba3f8c15f16ad184e4de861316d2272c77f89d50fe21c8a6f7c0d31a55106620c82869397272c309896713422da44e789851aca27544348d93978a26f2434c64d10d135964c286fb11ed2da63cd89848c27261430989c3015623da309cb690c26261416f894705b626f44e589a10f36273c6b289c70e0a275459e864d1d25359669889d50d962714293871f170b13e47c9479b8e1223da309cb691dfe17d44e58875137e2c5c4e186130e061c5c38a89d5167a1cdc4e346139dfe17d458b89c310ea26fc4e58b691342273c5c289c70e0a1c6430989d5128e19343cd8d6510b92e162af89cf1dfe21d44df8b6908e212545c286cb0e0e1bec4e28dd520c12e1623889cf170a272a5b4ceff20fe0b5c6f68dd5098e12dc4df89471386364c26389c7096e270c4ea852f139626fc1d4848d0952273436189d30d9e2da44e289cf1b821c5c75844a997ae217433f8b1908f6)) (q (ReplayFast.packedGroup 6 0x150c57f47cb8dca2dc44d98bdd10c634c439f8a211bca15244bc47a38d8a1e04372854709ca02b43858c930a521c3463f86490c8a2cfc15282d9136615dc3538c81137a2c8a3c1cd230fd5139627285470dca176c80986a70aed1e06519864914611a4e8338a3314821a4c5114779970e10aa349c9b51f2e07ba331c4cf02f2029407e465f931e250c4c181ef0f462a6a272c65f0df6139232fca6b0a02176c32ece3b2025188e25685271992336a272cf0b09c9184e51686a7131d17e64ee84f913d514f625685968a031de452e44e5895e13063518b36895f296c534864714c5127e7a98a5a889312ec5c084870a9e3d1221cc5db1c0110664d68a4719262a22200c5db0b15043667784e509c2043429e8b3a868b12746ca420f896e1b5c1a2820f15e63afc2344345896e1214243843b068a0e541c883971a5601142ed8df7080211a405380630dea1c8c5cb803b1d4a1e02200c5db0aea148c391805d1f7a155c37b858d2082067a1a2c4b7090a119c46885750a46018420f8a96866b12dc2ed85f3012d083e107846b11a2362475f43338d460012107c391072e10041ca84f30dae083c3918d0d1e06186c366900910a61a8c3ff8e24841f0e441ca87051b7a14642ba820f1a710c5634e89868527149c29788b485230e542f984cb07de0fac219841885130a946a48af314ea1f4c052427f81720e746bb8292849f31342c7858b03061a3c5c8422d87221642111c965134a28144d14195991613040658439090505c626186f5090904fe38a80f6809f156c0a880fd015a176c31d8ecf20f20292002c04f000a267c091c6c1133900160b8898f009e267400180051336250c4c189871faa258c43f8123027e326a0b8c003000a266c4c189871faa258c365899f10fe1b3c633404f800a36da001c0051b9e000c002899b1286260c0b8898d093e02e4027899f20762302027c04f0dfe2642027c98d0172127c4b1805b0ee6210402741718dae000c002899b1286260c4c38963120621dc4618171133209c42e982230dfe2644794816d032a399419a8333065620fc4208843170e1ffc39f8859049e08b413f81690a4a2e7c71b427f862a2ff46d28ba6845b174c1168b090c8a32e46ee424f9286261c4c8816d1332240c43b8989141e38946d284fb04fd088e4c38005133605c44b189831faa267c419887e82e3000c002899b1286260c37e899f024604fe38789908247261c4b184af0d36366c4c5885d1692399434c899301ff174c2e686391331013e37e89990ba63992001c0051336250c4c189871faa258c4c786cb133e000c24f8d311322013c3d288430d321a6c5b989931316342c4c4404f9306250c365899f1266261a001c0051336258c4c189871faa263c365899f10fe40ec4a180ff0d9e12344c686451336263c365899f0b2a260c7ea8963120621dc46189970cbe19740b88989007a175c5c7883f107221044218b2b0f9e2bac3b5873f0dd6088c09f83450006013c3e5816d076a03bc1b58449024505c60b8899a81ff263c4c680051336258c4c189871faa1b2c4cf887f0c8a40ec4a180ff131205c665c8e2c81ff261c4c7898d01fe19ec365899f1206230c01e85d7171e12c441c884115d61dac0b889970cbe19743758525027e12145c9804e82e32a3457586cb133e165448188c30c06093c05a866281ff26640ca85d31322184c5648989015e2a3c5c7400585c2260c4c38fd512c603fc0b8898d051200144cf42899286261c1488989007a1b2c3828703131e26444cc816d095a09c42ea8501096e262c27a8e250ff6200c3b380e50e7e03b458882891bc9140638189990e0a2644365898f19ca264c37d899d0c4613e425241719306261c4a18291131217144c581710d961c14381898f13222664293816d09a3113c08941719286260c4c382911312127405c899f207634c44c888c1098e1c544c78ce513321b3c0b889928523179c44a86bf1316123425f84d1131a26446988ad1133e14047d140ff815a258c4c1899505c2261c7ea87830522132c4c986bf0bf2266407f899f0df63152148c98312c6261c7ea82e10f0626540d8894313121ec44c684b7012e34ac35f80af0bfe1a4c38a870301b226444cf903b131e0a446cd4783932a06c44a188751312170c01e87b1131a12dc04b8b171a5617b4057899902932c446b38782800b0b840568005132a1e1c3848e6910ea17b458b89c8800b02b417089431306261c7ea86e52076258c43b88c30b2a22544c488dd132234c4256898d029212dc6728d090fc626643298de5089e001246ec0ad098e339422b487f92861b9481d8987130600d44ca86e910ba1e7c5a4869b1316372454d80af131a2b54708898882930b844a186e52076261c4b1887f02922664374885f10c62e1c39f8de5132212ec67289931ec21c2c75e487f9306261c7ea86e52076258c4ca803513051e1e3728b5882930b8443f8d088187011406b807b0186176c67282e103860522107c045174a034c6ad878115f602bc107839d0f0e1b443518b3d1d191e1e1ce86a31312266481d89971fee26523c0c5db19ca37f480f82e1038e15ee0ce81f8841f29a481289b9051a1e7c42e88dd0dd2353452d864514c637f45fb820f0c29147e6c48db91d5d142e07b84578e1639a20b8cabd132d03de07484bb0e0a36cc3c387190e16) (q (ReplayFast.packedGroup 6 0x245e11c813300c522d637386e91f72347a459c9691346278c6418034914b16fc42e885f16322e1c70f826d152904465d2811090ff17cc32e8633050d212e1cd85a48083388453887090d860102076c16d058e03b2421c4b7012d20fe8458ce48f9719145c847798d461ada3b5c9470d151cbe32e80ac8cfb409c784465d84fa3f043914041808215363858afa84fb21d439182db01eb010c14840418b8a2bec5238a1714d6141c36280f514ba09f42a68981008202ac5018a29180e15662de865c8a9b29743628a4714d6141c2df854d1452301c2ac8a030cbb0ea4325c495173515662ac8e3b14a621d407d8d008a9b29ac386854d0ab2392c2fcc5f3072a2c5c07d8d708a9b27b452e85bf03b2133c5238a03008e35044dd8feb18b22d5c4688d4a84fb03d452e86c5148e285c535850712c215344c085f914061c3413e45f9942e03d452e850714d61b144b0854d008615664cf82911c4d153602080ab140628a46038d7e81eb03d450b4321816e02cc54140f581ea176c72540f58d8a141c38689ed148e29ac07a80410a923cac50180451452301c4b0844f02da044c4dd82d704ab26841908255207903d65238a6b130203d420d896104fa280c2658e151c9509f64f685d504fa063e2a6882a81eb29ac07a818e8a6715343de40f5962e12dc4cf82e10d4e3e94529804708720d942998f2d01ea11a4371905503e914ce25b8ab10ab6054412d80fc831f26ec51c8a47180e267c3538a53031e225423782e0831f267c51489ed13020abc138893d116623e450185a50baa09f424a8493034a209427d84f701ca1e7c33f81e11ada33ec0c6818f0e5d141e06587050a66388429980cb0e0a1c2c53844af8e0e2792065c4af0196130405681431bb5139636586c514e1130626086fb09ca14cc32e44e5819612bc29981430df634da260c4af01963974137c0ad0287132c70a40cb819609bc37d8ffb041e191427287cb095e032c13786fb0d96050c2608507148a28043b78d59092a3974611839d08e61f9421587cf0cfa2fa4815442b946e29143f2867f170e1fec2158d5f12fe3cac27e45079d66381c32287cb095e09bc3658aa7092a149c27c8d5f0ff619fc23986a30d3e0e746118992898327744ef89d713d617e414984951abe1fec33f84730d3e0e7461189e082871f2c107826f0d96050c06586fb098213465228a0113721dbc4af902309a1130610780cb04de050c36586a31d89059e24a904a828702b413786cb041e032c25787cb09ca191420d89a10df613044fa89fb13ae233c4438911129627c44b589f31402192c24c816d04e20b1c293861b09f215b43fc880310961f6439f86dd09c6138468381670622050c67744c184de1bec7c7820f0c8a1394257826f0df6106c4d086cb01961f2c2278507098225644a0894f12a2257c24a904b0c361de43fe4507841e40e2260c4ad0f96113c32284e5095e268436580cb02da13044b789710a4e15c43fd867f0d9625c4293850689831f2c256844f095e1394322803d058e13042a6882b20ba10aa2a6c2c7007a17540b684ad089e1dac3ea87ff01de31dc23f809f15ad07362ea81cd0b5113062ea8c23039b16ac1ce81a50399106e16c8b3e84df1f2c2998a0304de26042ea8c93019628a424a844f041e12bc27286450aee1c8c35386c514a6301c61185a5073a0e6c655847284df09bc2998a031926032c3e5844f041e27b425786451e5625840b689a113761304362841a898328a4603811284df14cc5018c93019628a424a87cb095e191450b84c10d8a28e4603826f1abe1a943fd8a530cfe2e2c61144c1841e1c8a20dc99f0a663de21cdc58f030631321a1c2dd167d032e065820f8e1a14cc3838afa819713942a180ad09ca083c06584af0c8a16a42d58343156215644218556868712bc27286451d4216ac065829706863afc0e182e0868712dc10784af09ca191475086cd047e338c2d5883f0e0a1b2c06584c10f962ebc23584f30836148c1cd8fbd0b1a062c0f6834312be25244a289410c3621e21a1d03906862914500897f095a158a1a1c61b06062f2c427885310aa03943ff873f19fa3f32107c83f019612bc27286451d4214cc5388723097602b41a18457184616ac1b289c50a9a2ac414b887f18d235246de820f018611aa43fc2971d7e370c0c1814d0b1e11947d9454d8a9e1534421cbc3038e0b8241fc6fb0c8a139429984af01961c2c15287cb133e27b44b08c93107e346465c8c23130216ac501839d034a12b42ea803d089e07361ed8acf1621032e25784e50c8a3a8429988cb05be032c362870b0df6267c3538a53184616ac1e28917039a01e448f8b6a839b156c01d8ab1027f073479640cb895e3e9429980cb1cda04fc39140cb8c8a12bc2728ea11cd2308c2d583c502e2032c5668f2c8a031a8c4b144c18a662994781905a895f1f2c299850109821bec25747cb8a6622923c0c70d05c114ce29987cb14d2419c37286c50f021c3463f870b192615dc42086c7139d21067ae8af68f971b946f047a38da608fa299c6e50c9214cc6f08a628a872c5c05645338c92151c37284e50c8a1b143868c7f015a1c2c64987a318061f2c4d084e50d8a1c3405685470e161b9464987a30f0214a402185430aee14cc41fc6a72025150e32489790dca300c6498c7f0a8e40545e484ad1902) (ReplayFast.packedGroup 6 0x14bc017803308f902c634f88f4814702c405188c28163022447885b3006200cc2f685f311da02c446f8d5703b902c604488f10be6233c2f688ed0b6600c401780330e0a1534326859f101e1dcc05888d31f7e236c29c847c83bb233c24a8c18816311c4248847881471a9c47140898d3a230a043cad11321021651987091469020e5d98a2680ef3cac056406981ba419c51389eb0ede28046ac842b08e5019e24c8be680cb1bec7c7404d8aae3862025c4951b8101264818a5d03ba285c49a84d3011223f40568a17126a1c24498808512320194033804b00d201240268083122601dc47f87c50a72021c48885b5099637b44928907130202e4486836f120502260568a17126a1c24498807711fe0b7c2678089127a021c2d986be8113285c37d8934810f021448c806500ce012c0348049009a020c489808701121432042ca17126a01dc47f84111a3224e2041ca471206285c49a8709010601dc47f870b0e1a0efc48a887d091a24344908931077a021404480a3057a0a9c47e89071f5a130c0e489111232079c2b887fb0ffa19fc05884730b8e0b0c49243bf921a24841de86e500ee23fc50b89350bd23cac2a4889511fa24640228d3104aa241a051c07711fe285c49a808310fa1234386890d0e1624841de80850112028c48c81e70ae21fec401867f0e7e325479080af066e2c4c48340a380ee23fc50b8d191269020e1de807711fe285c49a80870106021415282df05b60b5c48188fd121a241c19b836d0f721d9c3cf8933051a2464057870b01562ad449089150942028a1deca17126a24f420886fb127106561df8194859312d429642c380ee23fc1ce83a91c0624a215bc4c907ad054e21d815283cf149c297907a83c7316405640b1970e1f3c592864500ee23fc04180890c9a24a40e485b10ebe0e742f583db122101de4818a29082224e4269841112721c24498807701623a2c48e806500ce012c0348049009a244c2df864d164a208457586e70a5229aa058c411127229ac208893901620776362891c8163240c0ee88fd058202c20eec55f03b2078c023891100ca019c02580690092013403b8913082224e4384893103ba125448c870d121a079c0bcc4cf18b22d5c0a8817883bb078c488806500ce012c0348049009a01dc489841112721c2449885bf03ba246483b87da83bb078c488806500ce012c0348049009a01dc489841112721c2449885bf01060224386890d03ba0f6c1ce87dd03cf241c43484d283bb021404487d70f9e0eec3fe81dd0ae2241c0efc52518b102c60f1891100ca019c02580690092013403b8913082224e438489310b7e020c04288fd095a21c448c84b7012e077c69587d7015e02c20f1c4111272134c0f1892100ca019c02580690092013403b8913082224e438489310b7e1b943268b2510422bac0f38925015a132c678887f123a09be2948c9883cf0194033804b00d2012402680771226104449c8709126219342df8b25104a03940ec857f120628e468b41e388221c2c49c41df9a4e34d43ed41dd80ca019c02580690092013403b8913010e020c15481e683270f0c224407780ee064c49a804b009a01940338069009228c20c9ca5300960134032806700d2012403b8ff514ca062c0c981dd0b9209bc49841dd809601a402680670092019445180870112321c07288250d3e24e438489310a0e18643434193809601a402680670092019452988a300ee3fd40c985b30bc224c430c869f12721b1448e80870df61c2c49e89210a522d320c9c2a500960134032806700d2012403b8ff50d7e077c246892103261e243ff8c170d3e24e436286fb123a14a449e419380960134032806700d2012403b8ff503c617240ee89310326240a0f1ca650316021c04181e3034a0a9435f848d00960134032806700d2012403b8ff5010602242d685ab073a191415b83db1222224447e82c112050ade04380890fa2209434f868b12721c24498407794ca062c52980870106022403b8911142e24d42ed82b71262141c2ea82c9190e078c15281a50d7e16b4246839d1dba2c920efc1df1a410ade50b893504df240c3848a5c80ef299415b826f058624d453a82b703b2299413782c30bba16b42f186450cd219ac0c18667127a247c03b8919126a0ef43878a0e877b24842978b411e3d01de042808901aa2c145e88c8d156e01dc48e8921122a149427a8df284df062c1de826f12690ef649885dd0ba6021c04185ad0b52069432281e305933dcc59242b7815a0adc0a18934856f340c30b8a0312620ef4532818b010e02242e982b701ca209434642b7810e020c64381e3054a0adc16481a5120e24340a9829a9407280c49a82c38e120b0c49c4a03940629d66258a0e94cb240c5328a2894d71c2c4904a65882224e448186a7124a176c5b544d38df624f2161c1430d4224520efc2a5058e1afc26988fc8327064c043808303be0aec161890d0e2e24d252ec6a31271294e3618a4792721046351890287f718b466786650d9e185420883fb18e128e615d870d121928c634c8ff494531a7449a4a178d3a240a507c6971271280e34d891493db28dc5f68a2693ab162c2c68397033206747f08062939b06640ce8dea939340846fb498185b62fd24b0c2ab1efe23924acc6e716f22a24292898d097a260a4a3cb7f15421e2a274c4e90d6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eb45e143e79486289472285270d9628d2136c6c114de1b1c4e8855f0fc228d433d80e111561ea4318826d0c1a31e430789ff0c3e0fd4373885f10c22e1c3ff83e709f6137424882f487cf113c631856f023e0424083830f8b6a012208fc2f305ea047c248426d8c622aa4527855f0d821f84537815b14b21fbc68180ac82b70f0433d8a4301c22f5c42e8b1916aa218c39f867f1bd2069432486e5146a056c512826d12fa0f944ae808b03de135c4db80af053e0a8c15282cf0652266c4f4816d061d0f962fb83e5015909b65eb885d1632192433d80e1144a3ed41d88a3510be2e1c3728d051c3e09b41f380ad17ae216c3ec88ab099a328427984e309c20fcc0858e9e87cf2894455895d01160c8426b415b873a1b940568395084212d455b85f70906056c4be855b036210d44db83e70fba010a187c7bf061e333453686c713a11d56605897d1e8226da3a8cb1b0505043e0b58165021e0a4a3a6c9e11a6228ea3a5c64d1682318a3a3ca2f162a27ca186c30d207d1cce4c689890f62250a274c4e9047d1cae526870914a11ca61578a988e4f29244f0897510d2264a051ca7901450d164c6898f12860d144c446f98f0e1a8c02a469b944e28043d8895e8b07020c2c140498092304a016c02d00922292086c049005a0432190c02d00920c82311c02d0092188a343c049005a33ba328c02d009237ba27fc049005a13fa050c049014117ae0248da08bc701240168a908b7700b40248bce837700b402481ba8b6f012401690528b6b00b402490628b63012449545a9805a01247db45a180921942134c02d009209a20a0c04902811146016804908a1042e016804902151536016804919651246024802d183511f6016874a88f700b45fe4475805a1caa224c02d0e4d10fe01680491501104601680490ea90f66024802d0ea101ae016804900d50f5e0248732877f01243a6405180920142174c0490e8d0a4e024872884a3012449341e7805a012456341dd80922a7a0a4cd31128504063848e688163277c14989da814725fc4dc8a5b14023c4c2e18ba8811336f46a4406782020a6a019c15d15d100c62a5854f007500be2e88ae0805b00b404488f0805b00b42a9825111ae00bc019803111f21b2c46d83bf08f900c61ec88df005a154c12881dd11ad00b601688cd0e3200b44668707118600b446680ad04a2235c46f88f90a5e028c47380b1119e179c01880330e2e132c1a1870d05d222ec03388c6805b094446b8031005e00b446383d911be230c153828f0f3e2174224875b11f100b61ec88df118600b446987630162233c05188e7005e1f9c28188ba805b1d8c05188e70162233c2f3825111ae00b40178ded083622fc45d88c303ce237c24c80ec8163094446b80b1092a11d2058c25111ae0f5c47c8411015a0f4405188e7005e00cc21f88bb1e5622fc2ea80b111be14bc6748c188163104405680a311ce10fc45d8f2b117e17542678031005a00bc38c88cd0162176c6728c7b054a052446340b18e1602c221fc3d711f2094446b843f0a5e11d646f83d98e160f6221fc8c30066094446b802f08f61f945958411015a028c4738031005a2f9c463843f11be1c6426388cd1d720af445f85d5162110fe019825111ae0f5c47c802f08f619fc42e87e50f9e10441e880a311ce30642e385d511c622fc405906487af104405683d104a2235c016802f00661b2c38288db11be0efc24a84750fca1fa43e7876d1832171c2ea88e3117e375438388c31176233415e8c5a84a30f5c12886c511b5094605188e704a23e94467425187ae1c3446686fb11f21c24476843f11be094447180a311ce00c401685c7092222ec4658d3b118e22fc1578d9b15422c42248c3d70df623e421f88df0a521c34466870911da094447185810d4a22fc05588d2816302c4471443f8e160f5e47a82510d3e238a128c8c304a2237c0f3c70b03cd09462a683d705a6233446180a311ce232c45d8251117e176c21f88cf005a00bc25680ed0ed230fc24888ec87af0f5c47a870b11be168446d88c7005e1bec38688f9119a14a41b788c28b431b141ec454d8146239c296c5db0a8514360c28614897b152c25e44d385aa1f4a051c8c301461a7447844918e12079a23cc43b0df20f22051c8c3014623e4224c6fb03cd028e46181e71186028c45f8031005a00cc384870d11da233432685bf0576167c1decaa31621079e35188f48147028c46b8d1907b1028e0f388f901461bec1ec40a391e20ef405185bb11da079c37e88f88587328c0ce81f483cf028c0f388db006200bc019853908fa1f944068b5111d60b0c47885bb0b8216dc47688cf11c618b45c180ac8587079c46d802f006614e423e87e5101a0b0c208c8ed0e120f6647a83d78d46230a051c1e711b600c40178033014623c41df8d4308f90efe29c852700821c1446f40a383ce236c01780330d36234c6a2849b092e233c46f8f1b101e1dcc23e853911f21e3424680a31b15079e0f383f8877b1a5c47a41e78d9623e4018802d00663a2c0f384c71e9e14241c5871511da19341de88bb077e167c40787d50e1623d434f88e31942233c24e83d8877f16d42de88e31942233a1dec0a30062106c38c88c3118e23341538e6a83cf1b2c47c80310066079c3f2880d16a21b3c47542c3806200cc32685a083cf1b2c47c88df03bb) (ReplayFast.packedGroup 6 0x29a481789b9080a1b2c38384d0880b289c05c82ab14e2396c58787e90cfe1e9442e828f0dce06943e543e9808a1c5c381837d160e1a444d043cf838630ea134c99d0b6602b44bf8269099612dc50085a50baa0e6c534839108c60fa461181550d1e0f3a0aacc971a7e055401b85ce87d325fc05684cb1402133c4af803d096e289c2638a45091a0e741e3807d07d2074c38b89eb0d761c0c5388e5b08e61fa433f876d10ba3d6407643e9834a289c52281cf13722f9c29784e50edd09a64ce85b3015a339413487150e2e1c0c31d8143148a27ac5388047049e0e441a9835520da16ac0d28c1f06fe0fa403181cf13720b846d78e570f3e38cc51b43e994e227ac38a8a45133a02b4234819f176a143c09581311cea0edc4dc82e106de02bc76743b7852e02721bfc05d20de08d45574355815a093c1c881430c761c0c38a8ce50d1e19ac334866518ea0d546138183123e067c14b846900ba0274275852286ab06140568baf06b20d540cf8ba500ba2ac42aa852286ab02b482a8063165a143c09582f90da90d4e056824f0722050c500863b0e061c5c38a8ce512fe26741448c75056619a41a985a506b20d5482a80630fe602a41704355815a3afc05282a3107d0d4e322809f14e2291405681830b4e3afc052848712be408c72d84ad0fea2e8c37342b398ea41b42d58183033e3afc11a906f155622742424289815a039c34780a9014e16ac0e7883e84d325fc0568a690baa3854500402f8d5a00bc6e741dd937227ac4e9832b115e1ee43db879f0f522ee417782f1040a06040854159884e108c1ed413b86a60d52071c10b05e900be34e80ad1c5a00bc07181f71321038e071802f0d3a26244c8813b12861b0c37f899f0e1e1b1c38989990aee26144c385d116fe0b2c5ca413d815a018402f8c8482771a74017899101c638b421286c30d8e3bbc34e80ad056e1bfc09d899f0a2e13242d9895910ba2c645a486b50e26399414485df0e1e39da071c69d005e26443878e2d015a123434e8989093600bc4c8851708ce0e5c258894308d202a4031821d0dfe267c57980a502fa0adc2c3898d10ee1abc35984250d5a1b0c363899702763bbc1fb83f312b2042c42e885b0f3e2c643d480e3027a260c62c81cf178208340c4413d867a2c2c17a811f834a08040c440e3933226543008b5509a60e744c18487015e30aa017ce2d0d3a0fc42af802f092e12ac4c480ad091a1a741ca8ca108d607d43208f29131a047c052402f9c5a1a7405680e3131a00bc3708cf8823f0edc610402f8d3a109401785290f1900be34e87b10d3a10940718989027a263443b855f0c060fd41f981dd133e05643888999005e2c0c30f860910b621843d487ff16a6008c26e86c7023e26120acc69d133e262471686ad0e4a056413489950566258c5b983e910710ace71680ad0c7631d42f887970b1606740cc80630bca0e440538111007509a62e08b9517ad056634e89870d5a02b415282cb034630340ac89430fba17c462c843b20d5077634e84251c5a038c4c4898d015a1c0437e8987133209a40ee8c0c84d317441f983f50d6a1e245a484fb0b5107764c386ad054a0b2c0d18159128603343ee847918b104f634e80e3084a38b44c688770d5a02b430b863f0c6618e408e899713320fd41f985d1027a00bc38089870ee62d2435a82a50596068c4a187dd1892313c21d8c58827b174443b86ad0a4a136c294852b133e1c044c38269094a04f44a18c59034500be4cc8997133e15dc0178b028277267c2bb85d918cd03fe3cb866916ea00ea071c0ad1c5a109429382b30cfe11cc1bf842708ee2d2458c869d10ee03fc3bd899f0b5a26643ea836103ba340c2e68989080a13ec2e886b51066113c2e886e710be21845c387ff1d92008c09d80e30091077634e8877015e265453d8c9b0d6a166c15281a503ba0a7c4c145cd8a4e02b468189891abe1fdc5758b030f6116b6388869d1c5a109429382b30cfe2d2407f877b133e11cc1ce869d130e02b436186c7132e2e0c4c28989066237c44ca85d920da1f4c2d686450d6217340d28963161629f44c1480f8f521f640f382ee8ef71a7438087d50ef5202e2f78ca28fab11cc1ce869d015a1f5468187d30fdf17444c447d58d3a261c33d8473073a02b44ca8a7b1b7639946e987d5131103fe34e8e2d0c7226643198997015a18fc08e861710ee0fc42128527056619fc239839d18420dfc213847716922c6407f899f0aee223442d87a90fb218c430687e70d8e26123f3c3f310da079c3edc4dd017503fe34e8999015a11c4380898701fe29ec73b8e651ba61f561ca85f71a5e250a07fc51d0fa616cc07f85d10b5a258c4c481c3014e01fa3e9c6ad1cca1ad453e81a28567109442e82b3062a1c44293869d0e021b0c4cf85770dcd16a63fd802302ca174443b88250ee616a430287b18d86265a3b9c8250ff61744011877315bd0ace21285270d3a0d8442e86c10566267a3c6c6c1133d1e265a984ab107500be42f8b87005d1dce0b2826881770a4c24882f5040e08241ec80bb08911ce6178843185de13740f34425884a1a7439c44258d5a373a1fec64d084a1b9c42e885b163218c42cc842711e50dde284856f07fa10c403d857d06ee02322b7c5091e0101d628380748a8f1914832854689af29844cb82ad136501d603a8a60886b)) (q (ReplayFast.packedGroup 6 0x2b40aa85b30e161c24015841b01d22cfc37d82a5008209f423880fb1e72125c361852f0b4a141c6ce81a510be2e1c1118b23061a25a207dc0ad099e1c241ca829101f611aa13ec15500560c2c056870b0e120a34188827d092e043450d431181d2276c4b4810d061b17544eb430b8b6602b437d80410e1203a420d841708de2b4a146c0e90b66106c4b289a90baa04344d2427d815a05542d9870b0df6010459f82a50e1203a419b827d07a2175479c896f0d861b141b285071e462c2c1b781a5015e122c4748ab084fb02b40aa870b0e1200ac146810d04fa25aa146c70901d2409c23789f084fb055438480e904e216cc05686fb00820cdc59f82a50e1600ac08686c30d8a221c28389fb13e61ba45858863035a1cfc186881f06d20c2c343410d8bf20a42015c1550dae16cc01780ad07821c24385827d0e5628ec4c9802b0fc625d443284cb0b7e1bec35f8a4900821c341528bff1ca60a3406e88a1021a3e9450e410d866e1b5c395889b0a5e1d6c1b78b2310ba216c43180bd017e06a40d6867f0fb21cfc1d98ce1061a0db41b484730616159c3628a2d021a1b0c525428d8e1200ac3868bff0df6010413e89930e1628ec4aa86c5145a2104089c6c7047d00ae05685b30e1609f451d86d70e5602ac7b2828d13ee16f42278a491e560f3c4aa8045005626bc3868a3b13c21d340b6804102261b2c60a428d815a1c2c2658fd71f5a1bec4d789550e1a1d34020427d815a1c2c38486a7133226442e385c91312258c2658fd71f5a02ac37d8d831306250c7b280411a62261a0eec1dd0b9222c20eec97b0b72295a0aace6903ba05546db4247878630820aac1dd02aa0ddc0568dd50d4616cc4c3894304fa1c544c8816d00d6123426584b713122634568827313061c0c7f682470ada15c427c83d3131e11cc33f885d15c61914367906518cd09ce698871f133e13e4365898e848f1fec3fb867f15d636ec57189950c8a4192035c0ad1baa1a8c4a189870e2a26440b6867b10ee076435f907f0e060a944c1903b1fda34c44c6806b0f3e37240578ab10a4a1cec43088630ffe1cfc1b6836b048a0c4418986d902da2d0c2b68403084612b4174845080d71ee442e836d06d623dc3748ac1048e0c44035879304e509f605681551baa0774351894306ee261c2d9802f133209f438284c700821afc83f82a5130640ec23f898d09b614642ba8485015e34941468d010f3e262442e85bd0dd22654216807489b7131c4cc8dd50b6632844e68baf008a26242de899506ca04d45e081c71d5104d624281351a4911fe01789330f3e217412586e9131e1b3c03a427d815a37543518943130e2644340899f0d96263c27c827d131a1264269427d8d4602b42d98681133e26646ea84b7162e41fc23f8989072a33dc16481f304f911fe35189910d96263c27c8943130e11fc401873f0d9a3a52269c0ad1baa250c0b6898d15a23fc42b689830ff637b433f89891bae11cc445899486ef02b46ea86a30b660b6c38b8719130221d458b8707091a01044c48999128616f44ca8377130612a64c8898d13322b442278b0f0cfe1fec42e840d15c6263c36780ca86ef0b6c3be415583ba1a8c05683770996055438b8416894b27c42ea8a2282ab02b41bb84cb03ba1a8c0aa80410e06105a0aac37703ba1a8c2528987015a1a8c24684cb098e12dc26789630b6626444c4898d1286001456885c302da2e644ca823f0b4a1b4c1cd81cf131e0e44231815509f20e742b68b6517d912963728f5b01590fa64eb85d513cd0dde0ee86a3015a0ddc38a84a512c626642df83e8894b0ddc38a81dd084f1a8c20b437783ba1a8c1bb8427082d125e4fa89730baa2902213c1dd06ee1a8c05685b30e063fb438b842707220e5c35f8963132226244c385c3132a03bc1aa906d0b56307c1bf806308f3069415280ad08d2144c095898f0306260c0e783b68307366c58f8b2681df1c5c4c389891322258c05687031fda0e441cb86bf054a0a2463a82b30c8a19a4077818303361694031835901521fcc41f40ef813e02b40528ebf128605b4256803d01de1d8c57586e70a4a121456844278b66105c4b18989049e170c4ca441792c626242ea899887d3050c4ca43778b66105a0eec5b3005e29b40ee8a5b1cd20ddc1f4897f0b86280420bcd8b01590fa62d98a5b1cd202b46ea907f130204e453485bd1b16280213ec27d0d96148a0f9c395083e105c0f98ca286ef00bc53681dd14b602b424684cb098e12dc2678a011e26170c2de897f14d21c5c134870306f909a638b8a27148a0b5c3818a711cb61cdc74d86d10952298a0eece69005e29b42d980ad133a09a46ea83e91d72260406f81398e2a1c0c09c40df815a0fc40178a6d133a0fa470a8a01130227ac67282a51d7226e46ea895f03ba29c4391902501be289c05c849d16ee23041b7839d146e14946108ebb0d9e1b4c09e837681bf02b40178a6d133a0fa44c08dd519ca0a9470a81dd0e46275475c902514e201144dc895f03b215fc2ca8f6b0f3a28dc3a987a901be1b4403a8fbd161632140d28425846e15ea06fc9eb133a00bc53680ad13a6034482282fd05de1d1426f836f1646037c0bf828283bb27ac0178a6d1d7226e436587050d9228dc8118a6307ee0fcc36689d305fa07743a243e9815a37544af848d0996131c25b8a2707d2) (ReplayFast.packedGroup 6 0x3e0c25682170bb6158c81c4217895a113c25b8097071631dc3e787d10ffa20946ba8bbd1ded085605684b720fe100a075c0ad1aa60e2c5d7809f02ea0e3c25b86f920fe00ac2018ee31b1e3e3c10a8ab1015e42342278fe7007a12b407542158dea0e3c3918175871e02b425b86f920fe0fc438287150a161c644648041080e2ebc6a98af3011a0e5c78b857d0a4a152c2a2803b042a08fc36a817504ba09641308b910b2618520bacee3080600ec01580ad088e017405381750396085c131818909de062c42e80e509121a8c7bb898716622622244c48912bd085625b813380760d3465f8447014e04cc10a82f8888f147c69284470791101e37c838f015a1c5425b87190e0a0104285907f005613cc6de85190aea14245588015080e1b542018ee31b1e3494235839101a6066c45b8211034a073c14b829905f20bec7c186d91402257c52d803d152620441dd8b1113d51b6601586a3198e1b745c68994880f02b425b907f0c6e1b440568d25064611ac1c880d30336023a1c7c70b0d820104363823f0e121b0c28380ad096e1c3436286d70df241fc023857f02f209ac1b5894112d61b644b9436b805602b422e836b110625244eb89e513ba277c01e84ad0a520fcc2278b0310ba216c3e887d90c620e3c608886d00a21f1a1b5c02b005e02b422e8b7f04e2217c4318b870e7e2c243458ce10eae1d3c1b58c43147d0dae2038b7f10b618c43d4833104e221b430482ef0602014445488970e7a224a135c7090d820104363823f0d8a1b0c36b802f015a11744539067010a25ec4f38a5f14821cf41f9816d058e0cc4420826b06d61c7e02887568df302b473486d70e121b0c36386c101561c3422b8507047e1acc02046d99e4625e44b88969095a2c0c590850e8d670ecc8038fdb1b6a32dc1e743cb904a208458c8aeb15c903ce28386a3080626244c689951dc60ea40798719079503ce3518989132e26344ca80f3130d1abe4af8a5b1402289c3b78d5c8d273e3c02086930d46257c52d8a01144e29e472d8d5c8d2726245688cec84d302b483f84c7091a296c5008f1304d1134e35184f909a6261a348c39115491a0635189970a0e26541e58dc70e0a3d42335cee51a55199e5d78d53013e3c7469542738d46261c4a1898d15a209ca332c7331329196e72f8f471d0e3eec59a4005815a39a417080050bda21d458b86a3125d19064ca8997166e3f2c76f46298d46331a2fcc6f90081173e83e8a5a8b9b261c4b3898c8b731a8c27c8cc717a6261a2dacfd30f0e1a9c39345ad847e3a7419886ec84ab12b412a43bf877e2064314452b889e2ca46f98a1f1442223c282852a8b53419c4fe84ad1c9916067688a1a8af7156c6fa457381561c243858291021a010a2aacc7d0d0d14ae0b581650b6906ce1f983f70056042408581070d0e196c0d942c990523552146c5f705190b0e2fb8cf9059218fc161436b8602041c65e836a8a1f113c58e44eb8362060a272c3311de230b226dc6ed18c91146351814887d30fa4056443180fa01e481843559cd20d4c1aa415f815a050c023855f0d4613e438b8989130e2b444c6849508e611dc1ce80af1846191433380410dce21843ff856d02be05b44a184cf01de03f2035c06b027110b63818040884702b46ea855f0d462d6c4a18989130626043838717095a12dc2548040880714044bf43e9828616921efc52907a71b9c02043cf93321a9c39543b3981e25d21bbcf65200e3f4c37d870d00820524353874d12a90c4e0558781162d09564a789db15f227c20aac9931332261c4a189631312263c2948580829305244c340fb93d2299c53088ab14de01d45bf8f8710b6042c318886c8057055436381550d8600bc0158a61005e00ac4e8899b1156055436286c101c228d453787110e1e27a452187e106620bf457b885b0f521f642188116805700ac0aa85b3015a03ec12a84cb19420a3637182c284ab055401580fb0e1a02b46ea80ab0e161c24146831300820f3c11f83df0c66141c3628b7f180e2174431879f0e7e3e2412a848d20fe281c24a83b284ab02b40aa85b30e160c4c02083cf047e00ac07d870d1baa0a3438483df0c66141c5bf88630e7e3e2443087ff10b61ea442e867f0f3e02ac3628c07008a0ddc1e982d704aa15ca1efc3cf047e02b40aa85b30e1600ac07d870d062601041468dd501561c2436186c50dc216342c58507180e06740cc839707221b9c031885d10b6218443180a70f3e19fc3d487ff0e7e11a47c4848d0d760ddc1e9877d0ae50f4e2de8b1514450f3e36381548293260c0a4898c8767254c50d89ad017242121bbcc07008208fc59e8a07150e3e6c1ef83111f123a0c46c84dd1abd0c4e37d8154862326647608692861b2f942b8428d8e1a02b46ea80ab0b661c2c384894913be279c4ed80b113ae12b42de89e3051a1bec020428d815a37544a488851ab6268c05c8b0f0fd219fc3d2885d051e1b9c0d28cde81f7055438680ad02aa16cc3858709005603ec02182911e72125c20b86c30a0e1b1413e828d162e1bec0208c070dce218c39f86c7061708fc1988ccd12b50a3638486c30a0e02b438580430522363c170828d096e16941cd81cf052e0e4423186c70d82027411f8041020a3e1a146c0ad0df6010436386df0dc208fc2c684690316027c5bf82fd0ea109f61f4896881f7))) (q (q (ReplayFast.packedGroup 6 0x1c2436186c50a0e1c3445a885f170e216c3d4885d16321e7c02787090dca038c035870d0d8e08fc361850701d2052c09f81a904b702b426785db03d31b840e3c25b08d106a602786c7047e1b0c38485070dae038c7ca86b2829701ac027870901d21b0c002802b015a03ae6ea8f2b1cde1a9c1f140e38e16013e0278fe480d701ac00280e3143626a4385804e81c7038c0358005009e03ac385895281d71b1c11f833d0e121b0c28386c50e161b944c88c071cf9038e03580b5935a024e3858fe480d701ac0498945134a12647f2887b0a5e1c2436186c50d8e26d44d98507135608fc5bd83f307ee36fc008885b10c21ea43ec86310ffe304443687db1651024e035852f0abe0014049894b09322c3c33f885d009e1c24361900c812701ac002804f092a14bc01587090d861b143638507047e0cf4378885d10b6217c430867f0c622e1c3ff8b0f0a7e14c4766886f20ce25441f9844f10da3324187857080d7157c37280051352013c36286c7180e1c34503404f80d63f9c734804f0bb64234372800501262674513849d080a1c5446e871901be0b82049c06b1fce423400286a3131a12740498f8f09521c5c13940938dca1c5438c903b08fe261a035ce69009e176c372800507e202b42678db306862cfc2d282a5034a0e6c1c880930d46263481d898716160a2c322879f184621745a386bd0eb6092c8108f8f00d64222049ce69015a013c2ed84cf1b6600142d2839b072206941a18b3f054a1b941f89025144e27ac585828b0c8a1e7c611885d168e1af43ad8dd920422914035c6d30295013e8468e690dca001405680930e2a17b47c7804f099e36cc1a18b3f08060a9403586a3204a284c52d406b8dca40ec0358986809f39a438a8f8f211a00140158fe7009e1a4c25684030d9e1c5c84484d306f9024e8468e690dca001405680931baa3f9c05a823f067a322435182ab14b640dc51340b5815a39a46ea86e50da61b442c18e350d461c6481d8c8881271b94002802b0bf21c6471a86d103d1013e33286a30d36296a002c0ad096e03ac002804f038e038c2018fe71cd242344e08353012e34ac335838b072202bc06b8093016a3f94201803d1dc600ac0f480410e0a1b247c78507095a113c1ee87cd15662cd47ab40b59fca100c01586cd0da61b4402090891f060fd41fb80b50f4220345ae8c451dc102d605a8d33051e10fc0d881a9113e11d21a9cfe508063f9c01e89c11cd23b8c05684b70056176c673836505c2354438c8707073a3e3c02084ad089e0f6c3e68aeb151a085c11f86d30da2422428383de81c7071c027800501d602b425b802b0dae1b0c36286c70d820c4c283823f00820d4c2ed83b308ae401c7ed8fd3079e1fb430989c1089e0cf41f983f716c62c2c3ce86190c3e18240d487a91136038a1a9c04f01d602b425b8561012d0ace5c3880d1799097628d8d2a846f1f24208421791ca318461541c7815a02ac0278045000a03ac25b8e690bea260410b87051ed62754029825d0daa3ef4642819d047608cc11b81f90722001c695866b1132388c17c400786ca070c0e3800700760a265d28ab084bb17d44ea8bf70b2618dc3088fe10386385a10bc005015a02ac25b8e69130217d4846804f1fce3b8c075802b1f1e3d7c256844f0d961b2436686f52112141c69c839d07aa1eec3fe84230a1e27aa027c0ad009e02ac6ea8e68809f0014074850b009e39a41d990071fb61b0c36386c10e1a141c11f8041196e36d2027c0ad01d60014074850b0056013c386870705ba42347c7804119ce07a436986d121123e0c2948f6d125907a6201823f0ef2260c64d8da91329013e05680eb000a03a4285804f0d861b1c3608507047e2cf402086e910ba216c42f879f16321ea45c3813f0bb61b8412d8bae827f2cf40158b59153a3cec7518ae11dee18245808f9c809f04fc2fc804f0d9a39e209fc0ad096e0fc4123872301fb1bcc0268171027e2e42027c99d00aa1b34696400581d602b40158709000a3fbc0238e6908061c542f687031f1e3e141a18041054a013c4dc89eb133a03f452d817589d633fc84481318d9e298a07ec0ad0e1239a42f683430e2a3fbc25b80c70f2e0d4c8408baf01fa04c4783404f800a1c2405680eb1fde39a42f68f85054a12dc381804106861c547c78403008e0fc43518983130e40ec0358247049e031c3cb80ef2102013c72b8f0680d726540d884eb161642243678f42800b1c2407580ad096e1c5c00285fb00d639a2002c7091cd203ac3848717015a12dc41f800481d702b425b86f920fe011c1c78175042e03ac38b85ed162e100c6c78f8f211a3f9c01e84ad04ba0e2c1448d2b015e07a4076903883d300f405684b70e0601042f6802b0ed21d8c59587cf15d61ddc1ee839d0886120c29286e70c8a07a42c98f7d14f107a634a858d04ca062c0f44289815a17b458b825d07220e5c25b907f01fe1e5c06a83590fe635442428bc70b4e055c04e82890565097605685ed096e41fc12786da842f02b40bc82d906e503ae0ba838f015a12dc37c907f005603ac38382d30082339c58b8f8f080642347f3809707163c648448215089e3b8a10ac4ad18ee1f343e78aeb0ffa10342c440eb82ea0e3c7c7838f042a03ac771421582ea0e3c73940eb8df20e3c0ba80eb09e6085405684b720fe00ac283908d1fce) (ReplayFast.packedGroup 6 0x52c3628a3507e60fdc24680ad01e6145c36389d11a221b04071804f0cf6180c70d8af31a5206cc05240fb98221f040b440f3800a373c0278005005e290c07183e7144a22ac01586c50d8e1b0451a89d114de0fd41fb83f30c92223442d885f0f521f64318826d170e3044436860903ce12443f386830aca2302071c04f000a00ac017813f13fe038c521814b0d8a1b043f080f314de2c0c302814e81c700146e780ad096604f4071802f000a04fc4ff804f0d8a1b1c36082b70a2e28d44e88a6f12ba119c5798649072e089c031863f0b1a1c4c0c5819d13d2251c4be40f38d8229bc3248a430fc22bf2071c005005e0f04002811b005e00140798a590bbe25f409f89ff08e2013c01580ad14de1924071848d096612e4521895d089e056453686c50fc203ea0acc03d089e186c7b68c5f146a209441086d30fa22bac4e88159076a0d0419f823681c70014017908f000a373c26c804f000a00bc5378649027e27fc01580e314861f8422780fb9606216c42f826d170e182434140e3805e001436389d10dae0fcc027864901e629642ef897d015a0fc4123857f115611741138c85043a1c4c4f4833116fe216c43187a90e7e038c67083010e3d03ce2bf802f000a04fc4ff804f0cf600ac05685950c020fe451a814b02b612cc28b846715e60e5c2c28587044e321410e8005005e1b0453786c713a21b5c1f983f7009e19ec30188ab015a11740d480f30402082412d89e901f60cc435580e306020f5a12dc31f1c81089e0568901005e001436389d10d820fcc1fb804f0cf6180c05381b39336057e389817d01f503ce1f983f501e6057a0d4c04f00561eac3d48b1910b63b0a079c595009e180c26f84dd01e6346a0afc02f000a22ac056845d05ea0bcc2a68491060e1d620adc6c114de28d43238a431aaa0b240a7c85b0c1209b20a5c0051b9d04fe0278005005e02b425a813d1c2a0fe452c8dcf0d8207dc53787e102b504f6002802f078103ce01780051156217442d8b190fb206cc271404f800a373c0178005009e32d2075c3a9105d013e0178005009e27440028e08809f00bc002804f066229bc002811a809f00bc0028387000a0fe402786e505ce00bc0028a670c061c3c36a40e3805e001445582f105de037e0838109019f081c1028686809f00bc0028a43009e28d42948af710b61ea43ec80cf05fa266a067c02f000a22ac39c404f87f2001605680052016013c36186c70d82010411f870d0e12141c36b80ad1b6a0f3c2d68b7f10ba218c3cf873f01be0ecc6f680ce81bf33846d140cf9fa602b426580ab1ed2033a027c0ad000a402c7344005809e0104383804f00821b0406f84030d923e0c84687051f1e1b2c84486cd047e001401580e31dc6141c2dc88af144e26744f582bb065a28142498823105a13ec318873f10da1552071c04f0859037e02780410e06013c02086c11cd21c1c3828f8f211a02b46ea8fe7095a17d436590890d92001428384d31cd200ac06f86ae81070e2c647406b811a053c0a6829c809f013c04186c7047e1c2436185070d8a01ac372800500561c2c3868c0701f23bb442e885f10c2218c58c8b870ffe1cfc2c08e891f1216a42958ccd1f0e13744a8404f81061b1c11f86c500d6013c38581a101c6252c4fa89f31312210438689d681c7020c36286c70e1608fc03580e31282258c4b9897110821c344b440e381061b0c36286c70e1608fc38485070dae01ac00280e30afe1c341b5826a81c71b946038507005600bc80383cf1eca1fb430984950dce113c22c83f5002221843b58619044e006c3ff82670c462552041c06b009e001401583f1015a3f9c8468e6901c6176c81784030b4a06941cd838b01061914611839d0d7a01ec81080f30d46263424e87770f9a154c2398bed0a5e42240758f8e81e71b9401583f1015a289c24e87770f9a154c23989ed1cb603ae3698509098e3982041c38b1cd2176c81784031fce00ac0758a27133a127407987190e2a27ac5348c3f0f76217c67086e7047e1b4c04140f3944e12743728e5b01e61c5c6ac877507a503ce160803d20461b9c42e876701ca1fd414081e481d70e2c73485db205e100c7f3802b0d46263424e80eb1f1e2b8c42e88630fa219fc39f8c77089e3b8c38b815f130e422465887a281d73f9c24e8e690bb640bc201803d0e321c544c38d8f1332205442f8b7f16f208fc369908881c7038c846806b1fce1b94002802b07e202b40758a2714b6173c6ae90890a4a396c75d8509197e13c2075c0e31cd242340358fe7000a00ac1f880ad0d4626344ca8dcb0f8635747c790890a4a131c38a86d3027a15ba071d08d00d63f9c02786e5000a0fc407586a31e861b3c071908881d7191473486e5093e29e43168c2f04d21432071c6451cd21b94351898d19363d0c24e87150c5a30bc38b86151f1e134c0c2406b809e1b94002802b015a106c035908d1cd217b42ed80e30d9e42240758c9b0d46127a075c5cf0d46378c3e1899481c702b4027841b00d639a42ed85ed099e41fc84682d9000a00ac283844101e6173c844406b8dca001401586d70e121b0c36286c70e1a1c2c0748507180e08fc373885d10be218c58c8b870e7e01ac359825b07c616047448ef719c22b6a035c0ad0d861c2428380050dca1c2c3628c070dce217458c80e9005603aa027c005009e)) (q (ReplayFast.packedGroup 6 0x30e10e81ff0a162c5c25b81bf156234e406b807b029a27147d98dbd018608ea0dfcb170aea152c2a7813f007640740df82e0843b07fc2858b17008a12dc10e85750a96153c5d78af31bd600ec75780a70792407c4e4844705c2067400381f8843b2c5c558821d05ae35ac069421d9a722ac40578a69162e0a944f584b700d229c44dc9025043a35f45d28ebf1bfa352480e85150a32089c42e879f1fa22672113cd4d0dd2298c3228bf70cdd08760348a71093e2dbc37441ff9f8617cc4ce8d8b1c9107b60738b8283cf1c6438b872e81fb13546c5406980d2397407e88670159078612b906881fb01a42f98e6880d31c0c03440ed807a03b2034ca69140201a407e8a510b8e1c14522895f095a356436580850e0e27ac3648a630a0e3a1c3418823105618c43ff850f1ac101a60f08a0114d201a452d85bd0e0a291436586c90a0e079c3b78a271e26192a0f3c06914b61b242838a0114d216f41b087051ab229140f681e701ea25fc6a089b883db141c5348e870d06208c3188005209101a605680691cd103f653481e712fe28043828a450d96257c256870713d6408c07e85db00d213f42b140fd858e1c145228a01095a29a42ea8d590d96021452d859710e213cc27e8a270cce354c3b4838b1db101a60f3897f140229a42ea87051ab226742ed8a4501fa289c2d28495034a0e6c1c5806912be00f41608c770fae0eec58881e18e0e27aa034c5db01fa079c2d2839b072210c40d28705148a280451384950d9602143b7897f14d217546ac899d115e1c1c59f841b13d60a944dc891f04e2163430b8adf00d210ac412882b0742016c07287ff017a07846648c510bc503f64ce85db03ce1c1425b83650e0e35444f5839d07861b3411f82fd01fa25fc5008a690baa29144af84ad03fd079e05687070bea1c1410e81ed0e061b24200902b14d213047de81e683db1b2c0f68a270e0a1dbc5228a010bea04f44af84ad0e0e089a10ec6cb03da289c382876f148a28042fa813d12be12b43838391044e07b42fa813d043907b63828a45140217d409e895f095a1c1c81184b70e06356411885711aea14942798ab11aa611a469286c91f7a07b2118c7050bea2c5c4ce82d713721c1c09e902313d6200c39f87450d9a274a0f6c5f5027a257c1cb83910e0e27ac382858d133a06640ce82bd00c6029c1188b17096e2ebc16b870303da13cc4dc8d2b1aea02bc3fd879f0d9a2b6411f42318e0a2914500895f095a1c1c365876f144e0874113cead0cfe1fec3828a450d960214381816714d108763658a270e0e17d43828703184e29a40e484d083db06642fa86bf03da309c5c88e030dee0a2422d41e78e0a2914500844f0d9604f4022895f204612b40f3876f144e0c341328b0709a1079e38286cb096e3f6469286f51561044e1ca84cb022506e6351808683671b5c1398f8e835328f40b48a1e834f25cc0b4896e82df001421441698a5e149c02086cb010905966e28bca82bf28f45208973100e094a0add01115c225aa0acc6ad0d3a08c20a7cf4b169d052e0d282d31b09051647b8c33103d00fe2278495075215c40a283db02ca00fc3a18410810b02144c7413f9aa609745d74085810a207209ec2df167d049625b8d5311a2148a090cc1d10ae0cfa042c08513ba1c3484441138476162c1f781131572190a089c58b07de0fac31a8cd8810b02144c740f580da130c83f804702f21182042c08500821bec83840e3a01602b2015c5ed028631d40c2802b0daa038c01781cf06ca03fc78887f281c731d40c2819f047208d4071834f0cf1038e2f68c9701fe2aaa042c98f20e21c2c51586ad010a263c0718d1912e203d408d89f3140a20b439f8ce10225046e2b980ac81eb1c2407a40e38e12038c07ac6c30a0d038e0718a2f0dca1c2c6038a19131e28ac07a811b1b66123444283611356347c1538d991e4a21741ce879f0eca380a08dc5db0e1628ac4a88d31205e26aa07ac0e3145e1b943858c0714561c24356808512e21b9c42f8b87140a27cc056829108de010a071c70b1432263c51587090d5a021432680e312e209c443485bf151626ac4f980ad00da03d2071c6ad010a193450c86e50e16301c07189ab20fe2d2c0798bab0d5103ce58c8f9881c71ab4042864d0b2a1b943858c07143228ac6988d9912a221746d98f6f0cfe12343a340b7889e40d46dd404f88221dfc0dc402fa0ea1632015c5d907f500160178005212603cc056802b0992013c33d8603000a00bc6e783c113361b1436386c10a2e24145798a3513a202941fb83f302bd00ae08d8005005e038c512804f0cf6180c015895d02961b1436386c1146a274453785390c9202dc4be812113fe03ac52c83c11336177c09289b720ca0d9c53e843d02dd0496155813c824300bc00280ad01e604fc0a540b7800a00bc0a580ad01e602dc09f89fe817736e423640b7805e00144ae899b058200f4027814b0d8229bc32480e3144a1b1451a853907e60fdc1fa86c713a2046c455802b111a004442e885b016e1d9c07287a90fb218c4436814f09c602ec0928120829f0fcc1fb81070216069c343411b800a00bc74f802f000a046c52c848d01e6038c512804f015a052c360851714de119c1e0839513fe1c4c1d489e906622e7209fc1f70781046e002802f02360f0209ec33d1ce22bba08dc02f000a) (q (ReplayFast.packedGroup 6 0x7fe2628dbd194104b62fa812d13a907be0b0833b0f7d06b62a590168323087c2ab40298ce219cc01d80291c0905d638389d682cf01b44eb41638dce1b44633415f947a29044b985bf147e141c30d815e82971c2c02a413589761c140208b81090e14940578b6f0de104c632a81ad161503662ba8468814714ec5cf85791689023e1a58c2a80d3132c5ea405b98ae29fc292839d1e4e1b9a02cc47d0ae10156734806914e207fc02a8a2700b627ac02c808f0bb602b438a84c714d2339415280a318f637544ce85a5137240944bf81a504e21e3c4238a3705fa1b4c4e940a3811e016402d871514d2176c4f58055144e07fc500806914e2257c24e80a312fe30fc3dd885f133a33844e986d30da202142838b788147015451381ff1402257c24e808f00b202b42638ce500b61c54534806914e20b5c4dc90251d2202e43cf88c110ba28dc6a68130811f07fc02a8a5b1e26016402d806914e228040478e9b0e2a2e74534408f94b6016402a8a2703fe01a453886d3010a1c545348e510da20dd2041c67f16290166041805b00b201a402a895f1cb627ac53886d3047e3a6c66e88630e7e3cba041c05b00b2408c02a8a2703fe2804522849500d2396c538808501062d9c2b6813914b5020e2798069010a39fc02d8059204601541be895f144e07fc5008a45092a03644f58a71133a0af442089d30106023c09c902f0b4a059c4bf81cf073629a401e846307221e0c01580af01ce01cc04e408f80d202145388055144e016c4f58a4500b2257c4ce884113a607fc50084951cb6296c756867f10ba3e2c422408380d202145388055144e016c4f58a4500b2257c4ce884113a639fc1be81ff1402125406c907f0e4625fc0418a5b0da2170c0758a6281072bcc83f85a5005611a40e780a701cd016606c80591372106c056405981b201644bf813d0159016602d89eb055e076414280d9148a01540ff806914e2020c52d85a50e46093c0d28059030610c451b89bf123e133c72b8aae8107016c4f582af03b201a45388337050a291402a81ff0b2a13ac0a580a280b701540ff806900b6296c38c813480b71c6438b8055144e07fc5008a45092a058c4bf805b1372176c0348083010a29c453485d50272023c1a1895f03de02e43f280110f9e19146028e1282c7016c4dc85db00d2020c0428a7100aa289c0ff8a010e2e260438c8a69091a291409c808f0686257c4ce81ef055602e43f480110f4a19144de828e82731fec3fb867f15d62fb45628b7880b7176c0348083010a01545138a7105a61c5c35f8719091a016c1c9875f039219140b182a080b7176c35f80851f5e29a40ff8a0112fe175452285db0d7e12346ac806914e20154513895f007a04e41c583dd0f9a2bac2a9824b06a2016a09cc5db1095020e02a8a2703fe28040348a71015a1c6452280d90686257c09c8a5b0e2e35640ba902f12fe1b3c53485d5092a298c6df845910ba020c8154175937204e452d80ad0e3203641a1895f00d2015451381ff1402291424a8405133904e638c805503fe01a409ac7170e6a29a206cc05503fe01a42f685db1c1a29a202ac0550e2e015406c8175133a17b409a8e49096e04e40c880fe826b2674724805501b205d42f68797026a01a425b81391aa203fc1e180d506b200ac5e382a301ce029c21a417580aa03640ff81350bda1c54522806914e2130c4658f850e2e26e415289eb004a02140c181a506aa32b2012c8cb0872130c38b85ed0f2e011c38a80251aa221cc1a486630731036609a897f00aa17b438a8a4503fe28040348a7114b6170c06c8f850e2e267415282d913d605d44dc414b8d9e28da06cc0550e2e257c52d813512fe015438a806914e227ac81180d9058e052c4ce86cf0da6298c11f8e9b05fa1efa0a5c0550bda1c5452281ff140212b409a897f14b6170c0348a71010a39fc3cd8d2b133a02bc42080ed13a61da43b186d1101a2bac5728a62826b01542f68fef0e2e036416b854281b304e425b8e7e811f291450a84fd1cea2cca02ac0ad00aa1c6453481ff140212dc02a898112fe1754023806914e229146ac8135011e052c10e895f012e0e2c2c280d9042a021210ec06914e20b741b986b6829701a436886d31cea24b40a58e3c811f04d40348a4514d207fc50084b700aa26044bf85d5162e0d0c169808f0da21b4c73a892c826b07fc5008d5900d2291453484b700aa26044bf85d514e2176c67383651aa20d0c169839d12be023c36884ad0da6141c73a80c387aa3c3a047ca4512be12b44dc8b17054a01a4534897f0baa12dc538823f09d20d946a8839d1c2601ae3e68aeb151a085a02ac0690e4601a406185db0bea015406185db03fe142c03589cb066901ae09a84b71192030c2fa897f00d207fc28589eb14d229c44ce8335072e161c78b808f175e01ac2be85250a96343c1bc89d2811f030c0ff850b066a161c2c289eb12be17d44bf82c7140200f47df85db0b6601a42ba8dbd1a720e7410e8323011e1b5210ec97f14b627ac53486d1116e32a40d283bc826b1ae4061c1ff0a1627ac25b8a6900d229c458b821d002e030c46482d712fe267409a85250aea152c5d781331a1e08fa09acb17096e23242858ab11a720a5c09a86db15e20e5c21981bf1b7a018c6488088837f066c82a8233031104d633085ab026a19b45ed819b0111) (ReplayFast.packedGroup 6 0x4a62948113185100362f480ad1e56003438682db0e2e1c1c58b887d00821b4c36880550a0e02146f1848d004e0534034400d83d204a43668fa5015a12dc2f48f2b0da2009c022800d0e2a115c0c9800713aa05dc0e1c4250c85003605685e9096e1c8c0f8863b0f2e1b4c2f288d5001a0e446b48111038606647078e168223029c08841878ad615b422785ca825307a40568f2b004e356c2f486d100d207ec38284c70e2a010428386d3116a21743cf812900be27540228fbd190a10940d28186825307a409441fb815a3cac013806903d206cc02a41e9815a3cac0138d5b0bd21b4403487090d8a1c2c05585070df6010445a885d0f3e061c0d281e900be385c7019003008a1af40fd86bb0ad107a6013837683bb1bec02a41d58e1a01520e7c6fb046907363518054830f2c9c1478ffd13b505360a6801082ef107c20e414d81723dda099c987131228144b1412b931a05ec4c440278da6009a094cddb00a9009e3668026819704dc1934027804e02de363805480a7015438481dd0e5629242df8974804f02b40998053016e0b4c1a38d850ee2376c38b88750da2032c0c380271bfe12dc06a8097072e0c6417c8013022b04a40958bae804f1b5c0138e34819702dc16980ad1bb621d4029871702661dc40578d850da2032c0a68f39034a0d1c36b811503aa01f403c8177099e009c06283cd07222bcc1c4841311a905de020808502ee12dc2bd809682ef02bc0dc886b1712344c17c80111d7e0c5c10a414d90ea1b5c04280411baa2fd424684b717e600440dc8a1b143e288c6d8874b13e1045612b82f70432075402e82771baa05340bb41138fb213e411840b79bb61b5c0998723026602b408980b71d65044e2f68866816f010404285290bda014c056811305ae2c5c05b4113815a17b420d80530226210c69580af022a21740b1c7670d46261c4b18943131203b625680ec822b0104042852900a61a8c0b1411380a601040428529016f1a8c05685ed083626540b18acb0689014e09986d7010a01040568ddb00be176c20d902f0da2083c7e38053037216940e7839b072200ac30b863d01ce029c0398eb3076e027427c8d09015e02dc246811305f61b7442788530cfe1ffc3f58b3880a702b42ed86d10c76073481781e901fe091c3f9802b039e18f402981150225083e056805f0bb61b44817804105a61c5c3b8820f19ce3394057848d0022286c511896f144227c42528f6c83d317840568b17069e0d3414a81e9001904ce042869f04b6353c05687190dae1c542638eb90082017c368850702663b8c0d6c427035906fe0c28f0d05f106b628086d7035a186c7c141ad8d461732099c0ad098e176c02f841b119206b46be8d7b1bf604cc5e18089054606fc069425b815a1c642638041010a1a8c6ed907f0e2a038c79c8987132a326c4cc89630da209c466389970d0a0f2c2e6402193b225b45088a0913de165c4a6401f803e0084141423b90be2e1c0ad9006846f08fc4e84235808229ba115c4b519d505ae2dd8b54821f1894313816b021e17ac17a81810891088e23d80490ae107a61e285ae810b02144c741978bee362a042c0850d3a28d20a1c68b0d0a08ac20582e880bf17741438d8b099620c402f411382860be202fc0bb0bba0a1c1ca901b0226373403f819703d2017c7de80a70d8a07341dc41e98bba362c1ca901b099609d46e741138bba044a0e6c43707fd02ee2ee8d8b09960a1c05d86391b9d050e80e82188177177414386df0bba362c26683952036163c1438445189a050c6e68fbd0175050e2ee82870c2216aa089c2870c72050c6e740b7853224fa049c069136e1a744c140699fa63f9479981e900d2010c05b86c1012502de36b814b0e120a42049c6d7029626b40f48945134a12b438489b513763ccc04989b1016e04fc4d48f4916f902de36b814b135a1c244da89bb01263ccc4d881e9128a13cc28882790e9502d63c08894812708dc049814b016a176c75a40b583d2052c35089a7098e01a45d040939fa608d405680b513721b0c28389b50286268c0f48945135a01a44b28093134902d64d6806903d223844d189b5008625944a286d70d42269c75a85db0226269401e84ad089e07343228093831e088a034c0b50126269405680691306132c70a8b6c8127024c1338f4903d225144d689a90932113c7f189b90e1a268c0b685710fee2bac37d89bb1b7e1b0c4d940b5846a26d2034c0b51e6626c412d80b705b61c5c11d8069136a26a44d28cd109f23f3c12e8084816f096c79980b7130613cc66a8b6c816f07a44a28267135212642af8f49134605b44d889a51fca1c2405b89b484cf3ccc0558fe484b7096c7f2425d8d9626ea11dc2db1e6608ec58b425b8e1a260c0f489451e6602ac4d484990abe3d244d1816d0ada1fec33f848f063a2db211dc5f50e1a3eaa0f4c98303d2268c11bc70d1fc907a60f486b9015a133c11b85f50bf601a443e89af136a26944d88227135a1a7c4dc86fb015626ec41a89a8846f0d840f486b9015a133c5b688750bda33944da89b1044e26b411b86fb13761934111882115d623140428f191c3908de35189b883d302b47f28fd3099e07a211ac7091fc908ce2fd813c8463001427042278d46052a10fc9950df63d5210ec0050c1508562468b2c833b17bc1ca84c508a607fc1f7819d0085))))) (q (q (q (ReplayFast.packedGroup 6 0x183406f82f0804f1c1c37d87030a0e1c143658085050a003411f80552066009c51f889712e6290402e84f3027e3754081405d8c3616f4181832b02ca2f2c225884f10a2212458c8b870f4e2f645aa8cbb05e20e8c085402780aa13e402a8507001a08fc0308bcb00ba21542de873f004d0186314805480bb003411f8bcb10a221545c3873f15c2009e5a79066802b27c4381870514362884365800d047e141c51185bd089e1c1c4ed86fb00aa36c430d816480271c1c36480130a4a06c40ec8705050a003411f80150df634e402a839d0e06141c79c859f10222c643d288251e7a3dec7518bbd1e7500560ec8285001a08fc4ed81b906560abc02a870906ad004e36481dd0e0a3acc006823f1bc600540a780130b8605d200ac0150d96021438190670226202410d84ae802b003411f8303109a1c0c8334013801a08fc06e82b5029e05d401e80130e06141a009c7050dae1b2c142813f0362166c40883bb0f4a0794147818b015e005469581250e0e107c1168fa6801b003404d8054801b1c340308099004e01ec02e8013001a1b444ed89e513c61a8c4ef80550e12279c7ce880d10be1bec6df804080c302b403d81cd00c2132c267809900ba004c00686d10e121c344ed80b113ca278c4f389491236275a030c09900ba003400986d101360154384870d13b602c44f289e313ce02d416f89491236275c0308db4816b01743868bf51b69026e351807a8133089c03dc05d130e1c6403d871700ba261a03dc05d130e1c3438380550d42004c00686d118ba262c32e80f880bb0034356805d046a087c356805d046a1c0c05686ad00ba08d438286cb010a004c00686d1004e141c37d80550372376c03d8a211436288c0898809104619f45de809913e101ee356805d046a1b2c38280ad0df601546ed86d10a0e0034013807b1baa026477183611ff216f47a640998bea132c66a8875072a07cc46a407b8d5a017411a86cb010a1c1405686fb00aa376c00981b9001a1b44013806902be13e47f8906702f601ec13885bf004e01a4356805d046a1bec02a800d0da21a8c320407b92d625042f980fc80e71a840ee405d80ba02da030c28d19a901760138069066e0d84030885d0f3e017405686a30da2376c0138069066e0d84009800d132a331c38a89910e5205246ea896280c3003401380130da23c547f48715037101760138069066e003436886a3000a1b947a18429132d004e009810100c20264376809900e6004c368850700ba018403d8055200e1b14042800d00a602b40138069013601042948d730f0e367c6cd8a5506de186449b823a813701ec0ee409980261b4402e806100f6015400680270df60e1203dc0610da2141c02e8013001a009c03486d70d3e27845268975149216fc32d407380c2017400686d10026009c382874080c31c340098e6880bb004c0f880ac804302ac0e64013802602b200bc4a700aa13f435080211419004e25b8013002e0e4457988d100ba375462685f30bda03dc03086c700e501860308177152d01ce6ea800d0da2015429186cb0082110416e807a80bb12dc3488012802b12dc6794013802a402c25b800d004e004c04b8d2b0cd6035a009c01500ba066c45b82110da6402c3668013096e00340138dd503ae3a5c03e807905f20f2411e84830b1a156c2f680f680bb017436980850d8e015400686cd008212dc3688c8500e501ee00680270d461e1a02ec0150da602143638055001a009c366900b096e01744688d2b0cd6035c0548089001a010436880738d463d0c0948990802b004c25b800d0da2009c00a8ebf174a08ac235846900e60174289851d026e146404280550d9a15ec03e821905f20ca41ae898100f60dc458b407b801a009c02086d10b6617b428386e910ba2c64094825280e7005475f86d3096e3cb401380730d8e01547ec8719066501ce25b800d0da2009c03480ab130201547ec86a30e0a1c544cb8f431ea20104663816e802b12dc0068ab1090e10ec80583c8802712dc00680130132026c1158d468027045436980150026055c558400d804e02b4006807b0c2e02d4063805f0bb610042c683970722061401784b700e20be403990550cea37e42344073816a003403d8617018e02b42ed858d030a009c02f8401072200bc03882f90d8e1b4c03980d880e30d941ac807081b312dc00a8099156203647ec402f805e169421881d28197216c3ec8230816b02d4063cddb016d02d603d8617001a02b402f85db080216341cb8391122e08e40cf8319063600bc0658bae80f71b440a686d3010a01ec28386c70d9a015402081291f1d01ee3818709001a02b405a805f008e176c0a680270e2e01ec25b8365107e35441a480c71392156c0a881571d9e06fc557407b815a02d42ed800d004e1c5c12783910e120154381805f008e05342d2843103c2074c48f802f155e1a3c61183c700f60eac06d81ad1d9e049c09782f8835b009c0d98068816b040473486fb0da239a436281ad0a0e053400680ad004e01a40208c070dce217c5c381e9016a179c1a180e91ec2416419b816f0fd907a63f18fdb1ece2b8480341ad835a1b4c04241ad89da39a47d286d700821b44283814d001a1f8c38690070a521b9c11d83ce829b1b4c04280270e0a010436880ad0e2a141c0a584c7001a115c02f871919ca0b8407b81ad01d1) (ReplayFast.packedGroup 6 0x3b8c0dc84f9030e044c3fc40158e0600542f0870900aa003411f8029000e01040688e69015a0014351840300be261c198802b00d2000c15784cf167e093c1c880ef005e00943ce8cf5010a1f64073c4f30a521382017c05f0b4a00bc23c80e680571c2402a8007001a08fc06886a3130e100c0568e69008200542f080290056106c0dc8b991fcd00ae25b85e10e12003412780ff00e20e4403c80d515622f1c2a88111005618bc36a40d18e1201543508be1002a068400a8f2b00820034384805501a200a200ac00d0e12015401480ad0e06010400a823301be03460348d5b01ee03443518b5a81ef114401440df800e01040068055047e00a468a8ded096e1a8c4c38995131226341988736802b037c0038703015a1c2402a8e690d46100c4ca80f70372108400a40f7930e0104014800d047e3ba45cc885d12861e7c59f8bbb1171037e3848cc081af3cfc01640cf895a27c2063c6cb010902de24c894a81071934277885d10c203cc3ff8255129d01de01484f902f637044f3816d20cd01963f1815b045e113c3458e530c3240a2016c60d019e182a014c007005202dc520806512e6277c006823f1322037c0208f8f1a1e1b146034029800e3e3c0148065000e02dc52089df12e61ab4006823f01ae2642014c02d00ca01dc06e82e1050a001c4c8897313be02dc5208271058e225c006823f0b2a00a4020833119c21ee43db87bb01ca1ea43518b870d4e3bcc7418055147615cc36289f5092e1b0c042803d0f1628fc2838107162206340a1832d037900a6016806500ee03741708007032200a435d8485200e0a5c5c8402d81ee037c020800701f2286c006823f13be0cc403b806512e60b1c44b857f018e28f40418a4118da396413885bf10ba217c4318b19170e1cfc800868b06d20db46b1822908160c0c0b083bf076200b2041c007018e28f406f804101f2286c4ef800d047e1c242f680550d7e1a840dc848d141233747c0885d010627d2063c00701fa031c52040fd99ca12342ed80df0082001c07c800d047e277c198806512e601dc33d87231f861b0c4fa8ef9187e217a07cc0f70a5a001c032897301be01044ef800d047e28f407c8a4100c2264207cc0070e12005425f879081ef001c80340d9800e02ac25b822480cb036403240c78e12036a032c065016f1c2405b4065800e01940038723018e038e3628084818f031c020800701c6290451e8a1b00ee1f144fa8ded1de5038e0638007143601dc06e800d209e377c3cf885d01be396402040c7818e037e37d80b6818f001c06380db9d660152063c00714360104006823f13be0cc403b80dd0e12290436186c51df2021442e879f1bbe0b5c75c848d118202bc5894077800e254c0638077000e036c50d80b712a6031c7d689f50e12419c4ef800d047e28f437d85bd07520104198835f0d8628fa06dc0c701b3346405b40c7815a001c4b980b70e12419c4ef800d047e1ab44c880c701af28f40e7806180c23382063c00d047e001c4ef899105fa254c4b980b70e12419c06380690d861bec20c8c331101031e26782d919ca401a05bc055000e3aca025c00700ca087c02586fb1ff5012e05b80c70096419c4a187090399012e365808502da012c0ee40c793fa1c2484640b78d96021429386fb00aa13e40bd908c816b026c238805d002601a400a8fa9002f1b2c042805d008e001c00b81790df601540e68963132226244a184f90a79005e3658015000e118437d80168137261c04cc6a303b901ee18181dc80bb00540238a5700ba01ec4ca800712ee28f44f1800d047e0bf415d8c471b1a1fc44ab407b800e005452b8a3d1e721eec5c38ef70a0e265435186c300a90176356805d043e08d202ec97713c601a4157800d047e005452b8007147a00d46708994806b00343da80d115d63a2c6cd8084802b1c2402a8ee10e12001c01a80151f1d00d63848027a066015200ac1010e1201540568703008217b458b82a5001a08fc0038331004e106c03480150d46100c7a18034804f1c2402a85010e12015405688431a5602bc38180411fce003411f8cb102c61ee2003c0ad0e2a131c006823f02961c14020802700ba115c83f85f51baa01a46ad807b01a21a8c4c38c0104ca065c022809903262754003842503f236f44e64099804e01740a5800d0e0a0104263845720fe2cf40348dd51ab601ec35181971312266464d8995108604b409a85bd1a560e74057868080f7378c0a5405d88ae009c26387050082052c006907f1baa01a459e8d5b00ba0214125885d0f3e1a8c54d894280bb131c83f80691baa17d40a586d70e0a01047a78d0b072e01143678507161606940e189d4804f131c0a586d70e0a0104006823f00ba115c41e80270d463b8c2808417150a265c36782710e0a0104238800d047e052c1818331010a092c431873f06d20a946728c88804f052c02e86a3131a142c6c7802680c31934778405d81c6115a013c71508ae142c006823f0e0a01040a586a30612258c4c489871eee266420b803d04e20cc41b487b90f6a03945758b1116fe06943228b91193500563848015054a330458b40158e12015402086a312c6261c4c884eb0d9e0212009c6c90026003411f86cb010a1c1400a87030a0e009c4b589fb110e27d44fe80ab00aa13e430d870713ae0cac1818bcb10a2212440b87a711e6)) (q (ReplayFast.packedGroup 6 0xcac0148fd512c609c434f8055004a207c6b186c5010a1b0c006823f002a266443b80290a0e265c7b180d7140900960048069001a08fc35687b90f6a1e7c5758024805700ac0f883b28057005480c800900d20a9c006823f06561ab461687b90f6a1e7c3518aeb00aa009610b81ce802f02b400b80ab0bfa10847344017815a005c0048015000e009458b86fb05c204347344025802e17cc2764017801200540208017004a179c2f98ddb0b6a0f3a012c0070012010400b80ad002a2c5c39182e1023603a47d285b4802f02b400a80070bfa1522004c5c5001200540148007001a08fc00b80250056262c4ec8a0d05fa232c0d08fa5129a1284763896d13de415c3dc87bb01ca1f445c38081176100ae004802b00a6064469c8ab1078a0f0c06a80d317e22f0c03386b91c61014e0158017043d00ae012801700120054003802b0086106c07a82d900f603642ff4043932a005400386a300aa02ac021805d05223bf2015c007002a1c8c00480151196068402180a3000e010425b82850052003411f86c50d86141c02985db19ca0d9412f839d00b600ac4c3405b805201040428529002a016c4a489d704fa309425680c280b7010400a8029001a08fc1858c330649014e042852902aa01944108aeb064a4162012c0150052003411f89e720ce266401280411dc621040714025802a3ea200bc01700a600944c54053801212dc055907f1cd1009604c801705ae002400a8029000e003411f804101b228444c589d91d1619340428841129a03d4261805b1415005e004802507a2165400a8029000e003411f8f39008e005c02080ad096e05e404b838b1a5602bc029864d089e020c4c389490d4625a42568c7700aa1b0c3e686c513ca2bac6aa808481070cc40158b7f1866332a029c0150052003411f89e720ce26644bd8ccd0f6603b200bc02507a2165400480150136005c05a8a10804b02b401280531cd101ee0048007083605e41f087dc80a7005400484b7000e41fc07a804305224232012c59500120054006823f015600942b980b51312275c4fe896b00c20102012c00901561b5c25b86fb00120054014800d047e01041e78db5076616b432680610dd2264c431805b1f41002605680150052001c0048ded034200940298987131a26640438989092a16f422780770082326c68e4077805200544c68495000e021c365808500ee0772029c0150052003411f86ad00a6279c833837b144601ec7d4823480f70cc461a4053801a08fc0128009034237b400a8029000e01ec09e8dd50b66014c02087230d8a02146048eed10ba217c33f8b19170e2aec0418dd71fb5020e32689db13e228747c3850518e60424083865080a701ec01286cb010a1bec029407b8132009400481a11bda037c071800d047e010400a80290a52020c4a5884113ad009600481a1002a295c4ca80091bda1ab400581a1004a01b604c8234804b003411f802913c6287c4ab8edb1ee1002e00a8029000e003411f8f2b1baa278c44f81a9143e27e4524844f092a0264020872306623bb422f86c510be21840428b870ffe1cc427b84fb0a6a0e943284009804a002400586cb010a1bec10f80538052015427c8007037200540748e690d4601b4095400b804a0024005801501d2106c2678029000e003411f80410e460cc472c88630e7e014c0368c89185a25dc4b5896f034e1482029c00d047e005400383311cb2217c5c3885b0fb2217458c80050b6600a47b283b31dfa05a41388d0f0c9a1a1443b899318e63ed468286170c4e012c80280848097042c273400b802a03a4014800713c6261c4ed80b10d46015437d80410c9a15640b38db48013009405b8009130e1a8c02a86fb002a279c4f1802902d20104067864d201615644eb4009804a0054006823f00a6002402080cf0662402c6444009816e00a40298943093205b400a899912c600944ca85bf10ee05a46c7800d047e1b2c042804b01f6402c4c9807b0f721ef4072867f16321ffc29b800b100211dc20483af01661684128800880f709c4014800d047e01ec42c4053805202dc0b480250176012c029900b076502ee00a8029001a08fc0208eed18660c2a029c0b71b1e009400a86cb010a012c8058fc5203200a4006823f05fa05a40b68499188e006457a80fb0f721ef4072867f0d461ffc77e85371002014c20483af08ee02cc2f18251157d02de0128015001a08fc3568a1f131a276c4b78a2300c208d4025900b1bcd009600a8029001a009402080bb01a2176c20d85a507360e2c05b898d129e27c44ed896f144614cc18540b7805202dc0068041000e005407789871292275c4b4827d13ce1a8c2278c7700aa1f3436186c515d63aac446808481df00a40b48015000e003411f8cdd10ba218c3e8873f06163e244b184171286335c4cc40d18176003411f80250082001c2ca8015005239a43f186d7019e106c0748f6502d20ecc2d686b309b63f6c68782710dd6194c227849510ee264c42f8861170e1ffc3468cc90a6a189432840cf819e39a205dc025002a001c28180bb0e46033e36b8f65001a08fc0208015005205a41d985ad079e36d468786eb1caa250a012c025017613b2012c0250bb613b205bc02f019e253a012c02908361bec0128ffb005f125405b402b92c626244a18999031e04ca012c0150d960214014800700aa) (ReplayFast.packedGroup 6 0x96001899a803f000c4ae401d8006296200dc003149d005e0018f30802b000c17240138006373a007c003062a27a2006c1990189002e34e8f35130d002673182348007000c05640079e7e182a001c00303aa376c003800907a2000c006823f0bb61c641a1870d0e2e1c1c02a80410016339c25b854906ca0a941698ee31aa201a41ce86a31f1e3ddc4b18417089e12b401e806b07b5002e001870d0e323e3c001870d00aa378c00380030bb6002438c83430e1a01543838041001601a41698ce5091a1c5c0d085010d463b8c19c844f132e1b3c04281390819002e0dc80070012003411f88e510ba1e7c33f86a3131a26444a1849504fe2fea003c0030e2e001c367800b0026000c003870d00aa1b2c00483d10abe37fc0038e8b00120f4400184b7001e391c2208f1905ba025a007c0070d960104001870d0abe3a2c0068343162e152416984e8800f000c38680551dc2021400780030e1a015427c8717000e01042948009002a3f9c3a58ee2802b0104001870d00aa1c5c04280e90c9a04a2009c0030e1a3e3a007c0030e1a1c6406d40098012001c007800303ce39a2007c70d0005002e38c80028013000c3868e0700a9001e3838003801a08fc3568007001201a40018017130e276c058800b129202e44b0806c8017000c00b89db002a279c4c380130052006c02086a300aa3eb44eb8495003a2764362800b001e021200ec00900d200a4001801713b6003411f8007003601043b088610ffe00544f38013130e216c7d689d7089e02c424a857119921ea442e867f167a0374441844d0a622dec024847d060a080c177401b8df6009c00bc6ad002e08d404c801c802f00743538017001201a40148015003a0a9c006823f05fa0cac00981d90006001c50e8a4d1c7e226c3a68761011e2c8c4aa885d10b6218c05f80bd0cfe1ea439f82ef048606047d689f7092a06ec32680f2802f005c00186e5000e06e460386c500a9005e004800d002e004c0018007115a281a00bc00900d200a400e82a7001a08fc17e832b0026076400180070d5a05a43b0808f10ba216c431801b017e02f459187a90d461cfc12182ef00aa0604456801f002e12340178021851a328200bc67f002d007e3b088630e7e0a9c17e824310ba19fc04780bd017e0cac71c8016803b004c001800900d200540148007001a08fc4c68999010e007c7ba801d1f5a264c4c48dd5089e12544c586a100aa1bec02086c508be13d4042401f801201a4001898d000e021c006823f0656004c014801f132600840208ee902922c8c42e8dd51f5a069433f898b1872382c23983ed13290086001898d0026002401486cb0cbe3754039898a803b00240348003131a001c04380151332004c0ec8029001a3dd47d68989089e171c24a802100823ba441a885d10be21844ca87d1170e1ffc79585711316361c1c6890f0c4e0072010c0131f5a26240018020803f000c4c6800900d2003411f832b002600a4356801f046a1b2c32f8fad13120086352898b1e5601dc4ca401f801201a4001898d000e021c00a899910ee003411f832b002600a40a48ee71646023c7d6885d10b6217c43080bd131219fc3d48b870ffe113c41a8b290b8e125467d8cc90ae22654795898b09ea0464487810f0b6d004e001800d001201a400a8029047e004c0208b3d003e033c7b283b31b6a03a40b48761055e09c40988d0f10be218c0a2887713262e1c39f85c91102358c17f847b1b5613fa00fc00d047e004c020800900062cf403480150052007c4c389db12d21d84154885d11661e7c2ed8057034a0fa200fc013008202b4001800900d200540038fd5003e021c3c38b2300be176c105401f8006002400a8007001a08fc35180550d8a0214188800d047e0bf400480691faa004c002804100062cf401486ad0a522bdc0c1836f1a1e1eb442e885b10c6006c04a896f021219fc3d487d90e7e0bbc2708745048606042b380178b6206ea009c0ad0006002400a8029000e003411f86cb010a0c4400984ed00be1bec02a8309037213e408987b70ff23f346af8de28027087c00a800d0012165437d8b5f00a9000e0568003130e00840018987039a1bec00480690006261c4b482a90026003425b802900822cf4351879d00aa00146da84db0fb200ac18981c701ce0212009c0170006275c00a89e7130e11c400480690052003411f85950b7a004c351804100aa320c63580ab10be25a40d882b28007005c238800900d2005400380030b2a004c00f80ab0e45007e006823f001201a4001801708e216540098041065612dc00a80291faa1e1c01a879d05fa0c2c3a987a901d2007c6358e6b208e21745ce879f074e0e8c0a04003896e005c012800300ba36cc02140038006009425b80170012001c2ed83651aa20f0c351805501560c4c2b481c7008e11940fa851d0dc64154484402b802a001c36586c50e45000e0128017002a001c4cc8989132a176c0158963009a1c8c00180c6809b0054014800d047e1b0c37d8507196e0102001c5db0056258c0048003096e0d946a883c300e200544cc800700d200a4006823f00aa1c8c27c804d02e221e403c901f1e5a098c663402b802e262400a8999001201a4006823f065600a400380ab1a76152402a89430d96021418484f90561009601581f11326005c4c4801513320024034800d047e))) (q (q (ReplayFast.packedGroup 6 0x17c0158013106e185c0fb807d001a1c0434e8f43132a265c4cf898d00f2264203ec05f0056008400988370c2e07dc023801d007a009400f802700ae191c15e80530e0208d403ccf8b007f216c318821c806f1a740688033807e26544cb899f131a26440db86b480570b0c009401b8d3a08c42948990802f185c0238017003600cc06a80d3007a00ac30f861d0b8a06d437f8235007a1b1c071823700f202dc0138539012a01f401b80bf00b5025605b81f7012a016c37f8235007a02fe38980531a1e009205bc6ff046a01d401e80c30e26014c012808309ca016a041d065201e00e203cc1f700521b1c11b80e30dfe08d403a80470a2e00f402a801d0b7a01e46888af30e26014c198835f01060e741d18eaf02fa042c7c3802480f312342598078812b29f42ef86bd0b1500de01b85df00c5020e01480270a721bc442e867f163236541b1807b0b660ada019c033002501e6075802680d30aac00f401b803602b2019c70f002d006e00b801b0e1e00ca00dc06900f2034c0158017008e1bfc11a803d00ee353442e87990082014c3cf808310c61cfc42d87a9163215fc00d802900aa009404c8daf1fa2344404f86c701c6020411b82fd1d06338417782430506033c04a820902d605fa041c4b30992009c00f8677004901e600b807901a61c4c01540798e36005a034c069002d006e00b801b00d301e438780d48037005c05b80d303ee00aa00bc01b046a01a400d8017046901c61bf869503d61112034c0d30d8200aa01bc5df176e41940e48a7d0b1619c41c1845b027600dc15140638392122a00dc0ad003600ce038802a805f0e442c5401b8d8e00bc0238057046e1c4401e807501c614a400d8c290c3a187c0418609017d006e06d801b0c2e011c017803300d200743888075007a187c30e80c9072e0e2c11b80e30102015c294805f005201541fb80cb00b6168c02e8ed500c6217442d811d07021f6404180df073e139c103810907b1032e02b805f005201541fb8529089e1b9c090885d10b60e043ec839f09ce304408483d901bd032600d871100ae038c2948237010200f402f8029089e0d8402a858b0b2211b423385df0316027c246805b004a1b9c090800510ba216c43087990fb2020c3ff84e718220bac08482830582088a05fc0550fb202fc0414069808e08dc36b80db00ae015407180518096216c6aa404b8a52001432b87d90c6208c42738c110c1e103c084820704420824176805105d211ec02586f1087e21841d6842e806700bc019804680bb177c7e4403380ae021429484f30e2200f40658b02805f036c00d804700ae014c017802b01c2007c019801d000601a442e885b0f3e19fc58c87a90fb2017407186c7046e03242798230819303246578028819301546eb80270972071c2d980250b322b74064839d074605043ee80408067038400f802f0056036c00d80470d8e0094029805700aa08dc17e803309e6021429480d88067014c11b802505fa0cc402f80290dca015c02a805d01c603a4019802700da092c398885b10c20e843d487d90ffe0bbc6288609044202fe104804a806712e467a87dd18b2033457980a5078a2f1c01980be81d3038c02e8053046e009417e833100be015c020809911f6060c42e885b10c2218c0d2867f0f521ffc39f82ef00e608a4100820901ce12e467a8af308ce071c40280a481cf00a402b8055004e01b467d8c5102150386012802f00560384072c6c7046d0386023802f0056014c02b8ccd06620bf43db87b50f522bac177860700ba1bba017c6e5005d01a65618bd7066e01a2017c6d7005d037e30f861d05250146028881b0c55036e2bf808e81b30cc4407885b15ed035e826897b0bae27f206ac047007a186400d40d3808e186c01e40d1804a1a5c09140cf865e042417840c98cb22b9a05bc0c9016e07b2064c19d03fe18f440540b19322009425184ab0161031638080128187152c33040bf89b2156a042c5110109020e3628082817b191c16440919e2e024205dc5f11ad100060008320816f13343c240b5858a08da051c147005101be7338234807f29ec012400d8d3a30344c382cb128600340598988801b01bc4c680b5010e05644c382cb1286264460681d9013202b471680130d6200344cf80c9057e16746188dbb049a19fc3fd86fd1332193c01f400d930e0b2c4a18c0d01320a94051864520ca0afc64d8c670e6e17c41948ccf1f1a0a841c8800c8147248c373899510ba29f433f8b8a80df303404c80a3130e0b2c4a18dd1181a02640e289870596250c05b81e302ba10ec03740b7816e0262051c099181a261c16580a3128502de3ee80ac816b11c40438159181a02640d281c9057e02d44c485c10b3902d660689870596250c059c0ad1c5a008600984cd004102c64c580ab97062622051c0cd05aa0a7a001c003194d026e00184d68133000c0d1409780061d52047c0030ab9022e00183e68107000c13640818006038203dc0031a5101e6001862080ef000c74240738006045a038c0031b6d01b60018a7680d7000c0e0406980063292033c00311790196001808a80bb000c3f0405b800625f202bc0031485015600188aa80a7000c4f4404d80061c92023c00314c1010e00182e28083000c4db403d8006299a01ac0030e3900be00187208057000c5364029800627fa013c0031449) (ReplayFast.packedGroup 6 0x20e45758020801f005429486c3001e023c2bf800d00061b5c00c8547008a1b9c42e885b169218c401286c7016a007c34e809310ee265c0288994803f0b3c2ef81fd00c5003e72180ad003e2fe4047800d00061b0c015815900020244576800e8003056402f80010065003e01586c3001d00ae07186c3003e2fe4047800d0042217442d8b490fb2009467c84f3003500960338090803f02b4361800d003e0564003808f0032024441c8aeb001f1b1c007401f815a023c00a86c3000e00341618067012220e4575801e80431a74005401f8d8e3b5429480e2802b0034765400f801a3b540078f491da60cf4015400f8832271a006c7130007000c056400b932e15044c840098bbe419401c826100c5000e360808f00120034001863317060132001c00b011e003402f823500a6005c02380030d8e0192006c6c3001608d40298017008e1b1c11b833100ba002c3638237046a014c0478009001a0cc40238017001e01bc31d8cc30bb21e5c22a816f0c8a01c4656400f8662011c00b863900d10036005823500a61b1c11b8331004a0bf4023800900ae009c045872d10ba216c430867f0f521ffc03982ef040a082407380e28017002c34e80d08017003c34e808f001618e400a8009001a267c4c8899501621b1c4c280e315ee21745a486b50b8202aa00ac69d011e017c00585d90c7200bc31d8009001a267c4c4899101621b1c4c2833101c614a4586885d10b61e7c5a487d916e600144b184e7176e02ec08280a7002a22245d68668802b176431c8bb7005e18ec05d80a7130a267c4c18c2b015e0272005c04d00131bfc38780090a2e008448084b31192119c0058a7f097a0e0c01d80a503963a9c12c808f005a066c0c4400b8042240428b84b308ce00244648285011a023c0fb8af3011215f436185250062152c12086c7002a0f24757817d001600740408053046a00f4012801f046e005c02380611bd20af417e83fd03de013a005ce6309de21745a4869d001626242588942802b07440418015053e0a6c2408054804301dc0108025046a014c00485170d8e08dc17e8331011e010c2649087120a071c23380a5015201ac2c38c850312080410982ef01c61ebc0434043846e0cc40138025007a00a403d801f01c614e43e287311a1e00741ce8a7d00b5008604780090a2e1b1c01084c9210e24140e38467014a02a42c3839700d632140c4820d1d4e0d6c0b9882680431b1c0718e6300f6002c41c8aeb0d86021a005c00b0121002637f870f0086002403e8053008208d401e8025011e017c010801d10d2016a03ece6300860024047805f00421a743c340438e1e010c3618e630012132428b86c7167a01f46298cf5000e023c843802d072e02940cd809510ba216c3cf8631000a1a7400789970aee260c593811f0c1d025626488ef1e2a1494061827b01e2121203ec6c31cc6001c071807d10ba2d24048869d17d50026004807783ee023a004c70f0012010e03b82350d8601ba004c6c30a2e038c04780090966119c480804500861b1c0448c37011a370c2be84870a4a00c42a58af1012e3bac04a40978b66035c49d9040812b001c34e8989171e250a049c0050d3a265c2bb860a8013001c03d809110722bac03e800881231a7435a87ef133101fe5bc86e70a52286a03ec07f00fa276a044c4150121021e04389e513b622344f34087810e28845118d911385021e29c824b19ba3a6444689ce80ff14e46ce407d944226a451183371a990196032823680df011c00b806980ea05ba032c33102dd0176001816e80ab403c714404b8b7a02f201bc701046900d662c8c4902a61f72015cb0d01c5001e04c8055011e025c03283e5000e02640098037005601bc00380130d8e08dc01e8029089e024c361809b002e02043ef4007811e012c04b8093055a03444cf80070be2177c64d4007815a012c04982ad012e03444cf800700ca00bc5db80a500d215dc64d86c300ba00d2034c09900ab1c44009404b8d6202b400980990e22024c156800700ca025c04c874900aa028c03486c30136034434c808f0e262644227807d132a1c4c4c886d710ee267c363898518de1f7c42d804b01c501f625c805d0bbe07d40e3406980aa028c04982ad01a2267c3a4887700ca037404c8361131a126c3898991010e113c373885d10be2184361867f170e1ffc04d85311d9215c46648cc50091019604982b900d20092003c007011d00de3898056806b01941248990800f001c015c0c50131001e01b802b0abe001c3198034800f00dc003809300de026c03a807c80b3157c013806d0a62016203ec617002601e60b7833d01c9001e01b802b0c2e024c156874900aa028c2e8844f00ca18cc04d85770d06001400340658abe00d202ac2b90166025a015c09301320154156802b1321015602b802b013100de31c8012805b3214054808880031a7402f801900aa011c00b801d007a007c013805b046a191c2df80130e26019402b808b07fa3e2c6f48b4d10ba06ac0d781db0ece2c647da8001014100ae38980128033017c1ca85f70056008400981f7051a01fc04f88370b1e185c31f818b023a01e401b8047003a00f4012801f004e022c32380190e0208d401f8c9880330154029804d018e0064366823680330bf400c8283005a204c3ca403780f2004c02f802b004207dc032803680f3)) (q (ReplayFast.packedGroup 4 0x1e00082350d86011c00b807500ae00f401f8dbe800b000c3888003000200dc056808f00120004013800306c21b0c0028017008e01d4014800b001a010400380e30e26009c29c8029007a015c0368dbf089e00445bd885d10be218405c879f0cfe2e1c3ff86891992091402c400d800200742ef8a730005002e000803d1216360400680568013000c38880030e26000c380800b015a000404786c30012007411a8047002e015c01e80050052012c071400b800201043618235000201d4023801700f1000600187010001001636180188003398c07180ad1c86000406e800d0006003c14282d10d863b2c29480050d3a21dc4cb85770016217442d867f0fb218c400d84e7012613ec06f80350d8e1d740ac898d130a004464f81090181003e0078001011e003436180150d3a260c4b185770016174c42e8b1916922cd473d899502b212ac0ca8988801f000406e808f001a000c1b086c30032003c2a3801f10b621843ec86310ffe3b2c29486c7000a1a7400d809309ce21dc4cb8989130a13ec27b861f02120124011401f8dce077c03f400f800e023c3618019001a005434e800b131221742558b490121000672180ad01c61b0c047800d0006005400782cd003e017c1ca800119ee09bc279885b0fb2006a00fc00f059a1b0c00680670122) (q (ReplayFast.packedGroup 1 0x23c0008057007a08d43618075002e011c0038027000a14a401f8b02800b000411a8047002e01d4002805b007a02b410e80850c6233e44118c5f0051) (ReplayFast.packedGroup 0 0x980030e26000c38880030e02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h90 h105 h123 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1004,Z4111,Z1004,Z1004⟩,(R Z1903 u69 69),Z2698⟩,⟨⟨Z315,Z3912,Z315,Z315⟩,(R u58 Z1289 58),Z2214,Z2878⟩,⟨⟨Z578,Z3982,Z578,Z578⟩,Z1484,Z2341,(R u128 Z3294 128)⟩,⟨⟨(R u1 Z804 1),Z4047,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1661 u41 41) u49 49),Z2560,Z3505⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3826,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1958,Z2758⟩,⟨⟨Z424,Z3928,Z424,Z424⟩,(R Z1373 u123 123),Z2234,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u6 Z648 6),Z3999,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1523,Z2378,(R u128 Z3313 128)⟩,⟨⟨(R Z896 u90 90),Z4063,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1748,(R (R Z2620 u49 49) u59 59),Z3577⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨Z1110,Z4143,Z1110,Z1110⟩,Z2005,Z2797⟩,⟨⟨Z495,Z3946,Z495,Z495⟩,Z1389,Z2258,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u7 Z697 7),Z4015,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1550,Z2401,Z3341⟩,⟨⟨Z926,Z4079,Z926,Z926⟩,Z1783,Z2655,Z3620⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1156 71),Z4159,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2154,Z2823⟩,⟨⟨Z532,Z3964,Z532,Z532⟩,(R Z1422 u90 90),(R (R Z2297 u41 41) u61 61),(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨Z745,Z4031,Z745,Z745⟩,Z1587,Z2436,Z3425⟩,⟨⟨Z973,Z4095,Z973,Z973⟩,Z1835,Z2678,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,Z4115,Z1022,Z1022⟩,(R u6 Z1920 6),Z2710⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3916,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1339,(R Z2221 u123 123),(R Z2883 u64 64)⟩,⟨⟨Z596,Z3987,Z596,Z596⟩,Z1488,Z2356,(R u128 Z3301 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4051 u90 90),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1687 u105 105) u113 113),Z2586,Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1074 6),Z4131,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u7 Z1976 7),Z2778⟩,⟨⟨Z460,Z3932,Z460,Z460⟩,Z1377,Z2239,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u70 Z664 70),Z4003,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,Z2385,Z3318⟩,⟨⟨Z900,Z4067,Z900,Z900⟩,Z1754,(R (R Z2641 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3873,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1122 7),Z4147,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2022,Z2808⟩,⟨⟨Z506,Z3951,Z506,Z506⟩,Z1393,Z2262,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z709,Z4019,Z709,Z709⟩,Z1565,Z2412,Z3375⟩,⟨⟨Z933,Z4083,Z933,Z933⟩,Z1795,Z2660,Z3645⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3899,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1172,Z4163,Z1172,Z1172⟩,(R (R Z2166 u105 105) u122 122),Z2838⟩,⟨⟨Z550,Z3968,Z550,Z550⟩,Z1431,(R u125 Z2305 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z752,Z4035,Z752,Z752⟩,(R Z1609 u64 64),Z2453,Z3436⟩,⟨⟨Z977,Z4099,Z977,Z977⟩,Z1848,Z2682,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,Z4119,Z1035,Z1035⟩,(R u70 Z1938 70),(R u125 Z2728 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3920,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1347 u59 59),Z2225,(R u128 Z2894 128)⟩,⟨⟨Z607,Z3991,Z607,Z607⟩,Z1496,Z2361,(R u128 Z3305 128)⟩,⟨⟨Z858,(R Z4055 u90 90),Z858,Z858⟩,Z1727,(R (R Z2592 u113 113) u122 122),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3847,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u71 Z1988 71),Z2783⟩,⟨⟨Z477,Z3936,Z477,Z477⟩,Z1381,Z2243,(R u58 Z3067 58)⟩,⟨⟨(R u70 Z674 70),Z4007,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1538,Z2389,Z3322⟩,⟨⟨Z907,Z4071,Z907,Z907⟩,Z1763,(R (R Z2646 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3877,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2034,Z2813⟩,⟨⟨Z513,Z3956,Z513,Z513⟩,Z1407,Z2266,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1573,Z2419,Z3382⟩,⟨⟨Z942,Z4087,Z942,Z942⟩,Z1799,Z2664,Z3654⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3904,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1181,Z4167,Z1181,Z1181⟩,Z2170,Z2849⟩,⟨⟨Z554,Z3973,Z554,Z554⟩,(R (R Z1451 u25 25) u61 61),(R Z2324 u105 105),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z771,Z4039,Z771,Z771⟩,(R u128 Z1620 128),(R Z2460 u64 64),Z3443⟩,⟨⟨Z987,Z4103,Z987,Z987⟩,Z1852,Z2686,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1053 u69 69),Z4123,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u70 Z1947 70),Z2754⟩,⟨⟨(R u65 Z399 65),Z3924,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1365,Z2230,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z628 u69 69),Z3995,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1510,Z2368,(R u128 Z3309 128)⟩,⟨⟨Z875,(R Z4059 u90 90),Z875,Z875⟩,Z1741,(R (R Z2615 u49 49) u59 59),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1100 70),Z4139,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u71 Z2000 71),Z2790⟩,⟨⟨Z484,Z3942,Z484,Z484⟩,Z1385,Z2253,(R u128 Z3096 128)⟩,⟨⟨Z686,Z4011,Z686,Z686⟩,Z1543,Z2394,Z3333⟩,⟨⟨Z919,Z4075,Z919,Z919⟩,Z1775,Z2651,Z3616⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3881,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1150 71),Z4155,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2061,Z2818⟩,⟨⟨Z522,Z3960,Z522,Z522⟩,Z1411,Z2276,(R u58 Z3177 58)⟩,⟨⟨(R u71 Z729 71),Z4027,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1583,Z2427,Z3388⟩,⟨⟨Z951,Z4091,Z951,Z951⟩,Z1823,Z2674,Z3686⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3908 u90 90),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1213,(R (R Z2194 u41 41) u59 59),Z2856⟩,⟨⟨Z562,Z3977,Z562,Z562⟩,(R Z1475 u89 89),Z2332,(R u128 Z3247 128)⟩,⟨⟨Z789,Z4043,Z789,Z789⟩,(R u128 Z1633 128),(R u128 Z2469 128),Z3488⟩,⟨⟨Z1000,Z4107,Z1000,Z1000⟩,Z1880,Z2690,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1006,Z4112,Z1006,Z1006⟩,(R u6 Z1909 6),Z2700⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3913,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1290 u25 25),(R (R Z2217 u105 105) u123 123),(R Z2880 u64 64)⟩,⟨⟨Z579,(R Z3983 u90 90),Z579,Z579⟩,Z1485,Z2343,(R u128 Z3295 128)⟩,⟨⟨(R u65 Z821 65),(R Z4048 u90 90),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),(R Z2564 u49 49),Z3508⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3827,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1069 6),Z4128,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1962 7),Z2764⟩,⟨⟨Z437,Z3929,Z437,Z437⟩,(R (R Z1374 u89 89) u123 123),Z2235,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u6 Z650 6),Z4000,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1529 u90 90),Z2379,(R u128 Z3314 128)⟩,⟨⟨(R Z897 u90 90),Z4064,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1749,Z2626,Z3578⟩⟩,⟨⟨⟨Z188,Z3864,Z188,Z188⟩,⟨(R u7 Z1116 7),Z4144,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2011,Z2803⟩,⟨⟨Z500,(R Z3947 u90 90),Z500,Z500⟩,Z1390,Z2259,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 Z700 7),(R Z4016 u90 90),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1552,Z2404,Z3353⟩,⟨⟨Z928,Z4080,Z928,Z928⟩,Z1786,Z2657,Z3625⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3886,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1158,Z4160,Z1158,Z1158⟩,Z2158,Z2829⟩,⟨⟨Z533,Z3965,Z533,Z533⟩,(R Z1424 u90 90),(R (R Z2299 u41 41) u61 61),(R u128 Z3198 128)⟩,⟨⟨Z746,(R Z4032 u90 90),Z746,Z746⟩,Z1589,Z2439,Z3432⟩,⟨⟨Z974,Z4096,Z974,Z974⟩,Z1837,Z2679,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1025 u5 5),Z4116,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u6 Z1921 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3917,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2222 u105 105) u123 123),(R Z2884 u64 64)⟩,⟨⟨Z599,Z3988,Z599,Z599⟩,Z1492,Z2357,(R u128 Z3302 128)⟩,⟨⟨Z845,(R Z4052 u90 90),Z845,Z845⟩,Z1693,(R (R Z2588 u113 113) u122 122),Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3831,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1076 6),Z4132,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u7 Z1977 7),Z2779⟩,⟨⟨(R Z468 u90 90),Z3933,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1378,Z2240,(R u58 Z2972 58)⟩,⟨⟨(R u70 Z668 70),Z4004,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1535,Z2386,Z3319⟩,⟨⟨Z902,Z4068,Z902,Z902⟩,Z1757,(R (R Z2642 u113 113) u123 123),Z3593⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3874,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2023,Z2810⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,Z1394,Z2263,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1566,Z2413,Z3376⟩,⟨⟨Z935,Z4084,Z935,Z935⟩,Z1796,Z2661,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3900,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1174,Z4164,Z1174,Z1174⟩,(R (R Z2167 u105 105) u122 122),Z2839⟩,⟨⟨Z551,Z3969,Z551,Z551⟩,Z1436,(R u125 Z2312 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z755,Z4036,Z755,Z755⟩,(R Z1610 u64 64),(R Z2456 u64 64),Z3437⟩,⟨⟨Z978,Z4100,Z978,Z978⟩,Z1849,Z2683,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z4120,Z1037,Z1037⟩,(R u70 Z1940 70),(R u125 Z2735 125)⟩,⟨⟨Z368,Z3921,Z368,Z368⟩,(R (R Z1348 u25 25) u59 59),Z2227,(R u128 Z2896 128)⟩,⟨⟨Z612,Z3992,Z612,Z612⟩,Z1497,Z2362,(R u128 Z3306 128)⟩,⟨⟨Z860,(R Z4056 u90 90),Z860,Z860⟩,Z1731,(R Z2593 u122 122),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3848,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1093 70),Z4136,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u71 Z1991 71),Z2784⟩,⟨⟨Z478,Z3937,Z478,Z478⟩,Z1382,Z2250,(R u58 Z3068 58)⟩,⟨⟨(R u70 Z676 70),Z4008,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1539,Z2390,Z3327⟩,⟨⟨Z911,Z4072,Z911,Z911⟩,Z1769,Z2647,Z3613⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3878,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1144 71),Z4152,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2054,Z2814⟩,⟨⟨Z516,Z3957,Z516,Z516⟩,Z1408,Z2268,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1578,Z2420,Z3384⟩,⟨⟨Z945,Z4088,Z945,Z945⟩,Z1805,Z2665,Z3656⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3905,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1186,(R (R Z2191 u41 41) u59 59),Z2850⟩,⟨⟨Z555,Z3974,Z555,Z555⟩,(R (R Z1453 u25 25) u61 61),Z2329,(R u128 (R u125 Z3239 125) 128)⟩,⟨⟨Z772,Z4040,Z772,Z772⟩,(R u128 Z1623 128),(R Z2461 u64 64),Z3462⟩,⟨⟨Z991,Z4104,Z991,Z991⟩,Z1860,Z2687,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨(R Z1054 u69 69),Z4124,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u70 Z1949 70),Z2755⟩,⟨⟨(R u65 Z405 65),Z3925,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1370 u89 89) u123 123),Z2231,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R Z630 u69 69),Z3996,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1516,Z2372,(R u128 Z3310 128)⟩,⟨⟨Z878,(R Z4060 u90 90),Z878,Z878⟩,Z1742,(R (R Z2616 u49 49) u59 59),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1102 70),Z4140,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z2002 71),Z2791⟩,⟨⟨Z487,Z3943,Z487,Z487⟩,Z1386,Z2255,(R u128 Z3097 128)⟩,⟨⟨(R u7 Z691 7),Z4012,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1544,Z2395,Z3335⟩,⟨⟨Z921,Z4076,Z921,Z921⟩,Z1777,Z2652,Z3617⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3882,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1152 71),Z4156,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2063,Z2819⟩,⟨⟨Z526,Z3961,Z526,Z526⟩,Z1419,Z2278,Z3178⟩,⟨⟨(R u71 Z730 71),Z4028,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1584,Z2432,Z3390⟩,⟨⟨Z957,Z4092,Z957,Z957⟩,Z1824,Z2675,Z3690⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3909,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1214,(R Z2195 u59 59),Z2859⟩,⟨⟨Z567,Z3978,Z567,Z567⟩,Z1481,Z2333,(R u128 Z3291 128)⟩,⟨⟨Z790,Z4044,Z790,Z790⟩,Z1634,(R u128 Z2471 128),Z3498⟩,⟨⟨Z1001,Z4108,Z1001,Z1001⟩,(R Z1900 u69 69),Z2691,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,Z4113,Z1013,Z1013⟩,(R u6 Z1914 6),Z2703⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3914,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1322,(R (R Z2219 u105 105) u123 123),(R Z2881 u64 64)⟩,⟨⟨Z580,(R Z3984 u90 90),Z580,Z580⟩,Z1486,Z2345,(R u128 Z3296 128)⟩,⟨⟨(R u65 Z824 65),(R Z4049 u90 90),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),Z2579,Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3828,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1071 6),Z4129,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u7 Z1967 7),Z2765⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,Z1375,Z2236,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u6 Z651 6),Z4001,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1530 u90 90),Z2382,(R u128 Z3315 128)⟩,⟨⟨Z898,Z4065,Z898,Z898⟩,Z1751,Z2627,Z3579⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R u7 Z1118 7),Z4145,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2016,Z2806⟩,⟨⟨Z503,(R Z3948 u90 90),Z503,Z503⟩,Z1391,Z2260,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 Z703 7),Z4017,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1553,Z2409,Z3372⟩,⟨⟨Z929,Z4081,Z929,Z929⟩,Z1789,Z2658,Z3632⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3895,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1163,Z4161,Z1163,Z1163⟩,Z2161,Z2833⟩,⟨⟨Z534,Z3966,Z534,Z534⟩,(R Z1427 u90 90),(R (R Z2301 u41 41) u61 61),Z3211⟩,⟨⟨Z749,Z4033,Z749,Z749⟩,Z1595,Z2446,Z3433⟩,⟨⟨Z975,Z4097,Z975,Z975⟩,Z1839,Z2680,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z4117,Z1031,Z1031⟩,(R u6 Z1924 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3918,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1345 u25 25) u59 59),Z2223,(R Z2885 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3989,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1493,Z2359,(R u128 Z3303 128)⟩,⟨⟨Z847,(R Z4053 u90 90),Z847,Z847⟩,Z1707,(R (R Z2589 u113 113) u122 122),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1978 7),Z2780⟩,⟨⟨(R Z472 u90 90),Z3934,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1379,Z2241,Z3052⟩,⟨⟨(R u70 Z670 70),Z4005,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1536,Z2387,Z3320⟩,⟨⟨Z903,Z4069,Z903,Z903⟩,Z1758,(R (R Z2644 u113 113) u123 123),Z3595⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3875,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1129 7),Z4149,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2025,Z2811⟩,⟨⟨Z510,Z3953,Z510,Z510⟩,Z1395,Z2264,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1571,Z2414,Z3378⟩,⟨⟨Z937,Z4085,Z937,Z937⟩,Z1797,Z2662,Z3652⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3902,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1176,Z4165,Z1176,Z1176⟩,(R (R Z2168 u105 105) u122 122),Z2844⟩,⟨⟨Z552,Z3971,Z552,Z552⟩,Z1442,(R u125 Z2316 125),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,(R Z1612 u64 64),(R Z2458 u64 64),Z3439⟩,⟨⟨Z979,Z4101,Z979,Z979⟩,Z1850,Z2684,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,Z4121,Z1041,Z1041⟩,(R u70 Z1944 70),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z379 1),Z3922,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1353,Z2228,Z2908⟩,⟨⟨Z618,Z3993,Z618,Z618⟩,Z1506,Z2366,(R u128 Z3307 128)⟩,⟨⟨Z868,(R Z4057 u90 90),Z868,Z868⟩,Z1733,Z2594,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3849,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1095 70),Z4137,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u71 Z1993 71),Z2785⟩,⟨⟨Z480,Z3938,Z480,Z480⟩,Z1383,Z2251,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4009,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1540,Z2392,Z3328⟩,⟨⟨Z913,Z4073,Z913,Z913⟩,Z1772,Z2648,Z3614⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3879,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1146 71),Z4153,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2059,Z2815⟩,⟨⟨Z519,Z3958,Z519,Z519⟩,Z1409,Z2269,(R u125 Z3155 125)⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1579,Z2421,Z3385⟩,⟨⟨Z947,Z4089,Z947,Z947⟩,Z1820,Z2666,Z3658⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3906,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1194,(R Z2192 u41 41),Z2853⟩,⟨⟨Z556,Z3975,Z556,Z556⟩,(R (R Z1454 u25 25) u61 61),Z2330,(R u128 (R u125 Z3240 125) 128)⟩,⟨⟨Z786,Z4041,Z786,Z786⟩,(R u128 Z1629 128),(R u128 Z2464 128),Z3470⟩,⟨⟨Z992,Z4105,Z992,Z992⟩,Z1866,Z2688,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3823,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1057,Z4125,Z1057,Z1057⟩,(R u70 Z1950 70),Z2756⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3926,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1371 u89 89) u123 123),Z2232,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z633,Z3997,Z633,Z633⟩,Z1517,Z2374,(R u128 Z3311 128)⟩,⟨⟨Z884,(R Z4061 u90 90),Z884,Z884⟩,Z1746,(R (R Z2618 u49 49) u59 59),Z3574⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R u70 Z1103 70),Z4141,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z2003 71),Z2792⟩,⟨⟨Z490,Z3944,Z490,Z490⟩,Z1387,Z2256,Z3098⟩,⟨⟨(R u7 Z694 7),Z4013,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1547,Z2396,Z3337⟩,⟨⟨Z924,Z4077,Z924,Z924⟩,Z1778,Z2653,Z3618⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1153 71),Z4157,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2117,Z2820⟩,⟨⟨Z527,Z3962,Z527,Z527⟩,Z1420,Z2285,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4029,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1585,Z2433,Z3422⟩,⟨⟨Z960,Z4093,Z960,Z960⟩,Z1825,Z2676,Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3910,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1215,(R (R Z2196 u41 41) u59 59),Z2860⟩,⟨⟨Z575,Z3979,Z575,Z575⟩,Z1482,Z2335,(R u128 Z3292 128)⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,(R u1 Z1644 1),Z2483,Z3500⟩,⟨⟨Z1002,Z4109,Z1002,Z1002⟩,(R Z1901 u69 69),Z2693,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z4114,Z1019,Z1019⟩,(R u6 Z1915 6),Z2704⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3915,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1330,(R (R Z2220 u105 105) u123 123),Z2882⟩,⟨⟨Z590,Z3985,Z590,Z590⟩,Z1487,Z2354,(R u128 Z3297 128)⟩,⟨⟨(R u65 Z830 65),(R Z4050 u90 90),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),Z2583,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3829,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1073 6),Z4130,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u7 Z1971 7),Z2766⟩,⟨⟨Z454,Z3931,Z454,Z454⟩,Z1376,Z2238,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u70 Z661 70),Z4002,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1533 u90 90),Z2383,Z3317⟩,⟨⟨Z899,Z4066,Z899,Z899⟩,Z1752,Z2639,Z3589⟩⟩,⟨⟨⟨Z190,Z3868,Z190,Z190⟩,⟨(R u7 Z1120 7),Z4146,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2019,Z2807⟩,⟨⟨Z504,Z3949,Z504,Z504⟩,Z1392,Z2261,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z704 7),Z4018,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1561,Z2410,Z3373⟩,⟨⟨Z931,Z4082,Z931,Z931⟩,Z1794,Z2659,Z3641⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3896,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1170,Z4162,Z1170,Z1170⟩,(R (R Z2164 u105 105) u122 122),Z2837⟩,⟨⟨Z537,Z3967,Z537,Z537⟩,Z1428,(R (R Z2302 u41 41) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z751,Z4034,Z751,Z751⟩,Z1604,Z2448,Z3434⟩,⟨⟨Z976,Z4098,Z976,Z976⟩,Z1847,Z2681,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z4118,Z1034,Z1034⟩,(R u6 Z1925 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3919,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1346 u25 25) u59 59),Z2224,(R u128 Z2887 128)⟩,⟨⟨(R Z602 u5 5),Z3990,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1494,Z2360,(R u128 Z3304 128)⟩,⟨⟨Z856,(R Z4054 u90 90),Z856,Z856⟩,Z1718,(R (R Z2591 u113 113) u122 122),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3843,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1979,Z2782⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,Z1380,Z2242,(R u58 Z3066 58)⟩,⟨⟨(R u70 Z673 70),Z4006,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1537,Z2388,Z3321⟩,⟨⟨Z905,Z4070,Z905,Z905⟩,Z1760,(R Z2645 u123 123),Z3596⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3876,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2028,Z2812⟩,⟨⟨Z512,Z3955,Z512,Z512⟩,Z1406,Z2265,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 Z720 71),Z4022,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1572,Z2415,Z3380⟩,⟨⟨Z939,Z4086,Z939,Z939⟩,Z1798,Z2663,Z3653⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3903,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1178,Z4166,Z1178,Z1178⟩,(R Z2169 u122 122),Z2845⟩,⟨⟨Z553,Z3972,Z553,Z553⟩,(R (R Z1450 u25 25) u61 61),(R u125 Z2318 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z760,Z4038,Z760,Z760⟩,(R Z1613 u64 64),(R Z2459 u64 64),Z3441⟩,⟨⟨Z985,Z4102,Z985,Z985⟩,Z1851,Z2685,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1043,Z4122,Z1043,Z1043⟩,(R u70 Z1946 70),Z2753⟩,⟨⟨(R u65 Z396 65),Z3923,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1356,Z2229,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z627 u69 69),Z3994,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1509,Z2367,(R u128 Z3308 128)⟩,⟨⟨Z872,(R Z4058 u90 90),Z872,Z872⟩,Z1736,Z2613,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1099 70),Z4138,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u71 Z1997 71),Z2786⟩,⟨⟨Z481,Z3940,Z481,Z481⟩,Z1384,Z2252,(R u128 Z3095 128)⟩,⟨⟨(R u70 Z679 70),Z4010,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1541,Z2393,Z3331⟩,⟨⟨Z916,Z4074,Z916,Z916⟩,Z1774,Z2649,Z3615⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3880,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1148 71),Z4154,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2060,Z2817⟩,⟨⟨Z521,Z3959,Z521,Z521⟩,Z1410,Z2275,Z3158⟩,⟨⟨(R u71 Z727 71),Z4026,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1582,Z2425,Z3386⟩,⟨⟨Z949,Z4090,Z949,Z949⟩,Z1821,Z2667,Z3660⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3907 u90 90),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1200,(R (R Z2193 u41 41) u59 59),Z2854⟩,⟨⟨Z559,Z3976,Z559,Z559⟩,(R u125 Z1463 125),Z2331,(R u128 Z3245 128)⟩,⟨⟨Z787,Z4042,Z787,Z787⟩,(R u128 Z1632 128),(R u128 Z2467 128),Z3472⟩,⟨⟨Z998,Z4106,Z998,Z998⟩,Z1869,Z2689,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3824,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1951 70),Z2757⟩,⟨⟨Z421,Z3927,Z421,Z421⟩,(R (R Z1372 u89 89) u123 123),Z2233,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u6 Z647 6),Z3998,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1522,Z2376,(R u128 Z3312 128)⟩,⟨⟨(R Z892 u90 90),(R Z4062 u90 90),(R Z892 u90 90),(R Z892 u90 90)⟩,Z1747,(R Z2619 u59 59),Z3575⟩⟩,⟨⟨⟨Z162,Z3862,Z162,Z162⟩,⟨Z1105,Z4142,Z1105,Z1105⟩,(R u71 Z2004 71),Z2796⟩,⟨⟨Z493,Z3945,Z493,Z493⟩,Z1388,Z2257,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4014,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1549,Z2399,Z3339⟩,⟨⟨Z925,Z4078,Z925,Z925⟩,Z1780,Z2654,Z3619⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1155 71),Z4158,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z2139 u41 41),Z2821⟩,⟨⟨Z528,Z3963,Z528,Z528⟩,Z1421,Z2291,(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z739,Z4030,Z739,Z739⟩,Z1586,Z2435,Z3424⟩,⟨⟨Z972,Z4094,Z972,Z972⟩,Z1828,Z2677,Z3710⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3911,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1286,Z2203,Z2866⟩,⟨⟨Z577,Z3981,Z577,Z577⟩,Z1483,Z2340,(R u128 Z3293 128)⟩,⟨⟨(R u1 Z795 1),Z4046,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1653 1),Z2541,Z3501⟩,⟨⟨Z1003,Z4110,Z1003,Z1003⟩,(R Z1902 u69 69),Z2696,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
