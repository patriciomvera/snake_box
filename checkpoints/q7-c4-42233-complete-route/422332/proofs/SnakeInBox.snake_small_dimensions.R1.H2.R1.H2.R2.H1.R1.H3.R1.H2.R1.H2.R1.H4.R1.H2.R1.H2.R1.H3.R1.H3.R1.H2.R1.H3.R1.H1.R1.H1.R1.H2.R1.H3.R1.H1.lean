import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1538237 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 11437260579666835849238) (lf 53332555816989) (lf 3424553)) (node (lf 10330428900450345598984) (lf 864795044384964764) (lf 1062977070778040516) (lf 3375481)) (node (lf 15235080355) (lf 13758931139) (lf 130307430383788) (lf 126457259802696)) (node (lf 15906218149) (lf 1712209) (lf 141304358756543) (lf 15906218149))) (node (node (lf 1433759) (lf 35737953542185) (lf 69825498701855) (lf 3408193)) (node (lf 120409073901723) (lf 106115691372719) (lf 1071984270166999238) (lf 3539327)) (node (lf 56627600613411) (lf 127007083520195) (lf 141303419363565) (lf 1785946)) (node (lf 1450033) (lf 14430134467) (lf 70926084087873) (lf 1450033))) (node (node (lf 29138736029715) (lf 106115288703129) (lf 140202699612319) (lf 3211601)) (node (lf 4228128799) (lf 1581121) (lf 57731139051561) (lf 123156577386536)) (node (lf 1035923583082487970) (lf 12101532530700077006856) (lf 2056403) (lf 2031736)) (node (lf 132504104607913) (lf 1540282755446259734) (lf 3195139) (lf 132504104607913))) (node (node (lf 47832447000599) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 3424613)) (node (lf 53328528793625) (lf 9445602264933327044768) (lf 136904835899593) (lf 139650191573046)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 141303956185273) (lf 8560118009301034123428)) (node (lf 3557072917) (lf 1117015867253129368) (lf 3260687) (lf 3557072917)))) (node (node (node (lf 13020446866) (lf 855785096552530070) (lf 14832853197) (lf 3178801)) (node (lf 10805780629) (lf 35738356244511) (lf 1062977070777794724) (lf 3473785)) (node (lf 99517413499043) (lf 15369576645) (lf 132507192058031) (lf 139651399532616)) (node (lf 401455) (lf 12396716473473078771788) (lf 1153061709118423230) (lf 401455))) (node (node (lf 1204243) (lf 66524816023593) (lf 69825364418639) (lf 3547567)) (node (lf 2214830101) (lf 140200686117023) (lf 1071983720075411622) (lf 117657945423896)) (node (lf 56628540137507) (lf 127008023044291) (lf 141303419363505) (lf 136354475212896)) (node (lf 62125695672361) (lf 1810643) (lf 141304358904033) (lf 62125695672361))) (node (node (lf 99516339626131) (lf 136901614280857) (lf 9371954918370892693662) (lf 3424599)) (node (lf 6375858207) (lf 96718788228421268019740704) (lf 66527500509225) (lf 136350717116456)) (node (lf 57727112241161) (lf 14027399365) (lf 1728691) (lf 57727112241161)) (node (lf 1080969475564880040) (lf 999917328870719638) (lf 3449251) (lf 1080969475564880040))) (node (node (lf 100615985504407) (lf 35738222026805) (lf 15504007363) (lf 3457383)) (node (lf 106113677910173) (lf 581699) (lf 136905372803241) (lf 1523770)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 17114816731) (lf 8560118009301034107016)) (node (lf 101716973625493) (lf 6376087579) (lf 3195157) (lf 101716973625493)))) (node (node (node (lf 13423018121) (lf 1515577) (lf 1008927827197264028) (lf 3473719)) (node (lf 50031738740763) (lf 34638576148527) (lf 1612345848116068390) (lf 3219847)) (node (lf 125905692598437) (lf 47833655337027) (lf 140203773452463) (lf 126458199326806)) (node (lf 4228243495) (lf 1080978823360118984) (lf 70927023808625) (lf 4228243495))) (node (node (lf 10134659219) (lf 101717107974313) (lf 140202833862875) (lf 3342663)) (node (lf 14832345243) (lf 140200551866527) (lf 66528037642343) (lf 136349643374616)) (node (lf 100617059377319) (lf 1035945575462789314) (lf 132506789224625) (lf 131956697071716)) (node (lf 11216124835161333678124) (lf 1810581) (lf 141303956250817) (lf 11216124835161333678124))) (node (node (lf 12147957909) (lf 9150449853405433495704) (lf 12987084341976450695200) (lf 3391835)) (node (lf 14966595743) (lf 141300197744825) (lf 128108608659625) (lf 102266795671606)) (node (lf 97318121824421) (lf 745549) (lf 827445) (lf 97318121824421)) (node (lf 12148170899) (lf 1761433) (lf 3383707) (lf 12148170899))) (node (node (lf 118209782210711) (lf 103916399665325) (lf 130307766132963) (lf 3375473)) (node (lf 1008894837821505688) (lf 15235342531) (lf 9150634525732254580904) (lf 123158187999296)) (node (lf 1342104577880981538) (lf 778319) (lf 2089087) (lf 1342104577880981538)) (node (lf 828761849185206420) (lf 1126021967399051474) (lf 3375385) (lf 828761849185206420)))) (node (node (node (lf 1679517) (lf 66524816023607) (lf 53332690034719) (lf 3522875)) (node (lf 102814874558611) (lf 69823216705567) (lf 131407277777095) (lf 3408255)) (node (lf 1026915284316102818) (lf 56630687899719) (lf 1657395039200673872) (lf 139652339056726)) (node (lf 12819226791) (lf 1794259) (lf 70927023611969) (lf 12819226791))) (node (node (lf 12013756563) (lf 106115288719513) (lf 122610245099727) (lf 3490121)) (node (lf 12684861589) (lf 9371810785588751548590) (lf 66527500754985) (lf 105564391079976)) (node (lf 127005338427555) (lf 44535120453641) (lf 9445818464107209818288) (lf 136354877866086)) (node (lf 132504104607919) (lf 1761367) (lf 1157564758855778496) (lf 132504104607919))) (node (node (lf 30238247673875) (lf 105016045559963) (lf 15101321425) (lf 3473761)) (node (lf 12819095703) (lf 7121298999747529801888) (lf 136904835915945) (lf 123157516910646)) (node (lf 128105521160359) (lf 1679437) (lf 8658034745) (lf 128105521160359)) (node (lf 12550824099) (lf 2040009) (lf 3326221) (lf 12550824099))) (node (node (lf 963870386419859607) (lf 864795044787683500) (lf 125909316706469) (lf 3506545)) (node (lf 11208532131) (lf 1459221259950268482) (lf 132507057823917) (lf 117661166649416)) (node (lf 11879686309) (lf 14966972615) (lf 1720445434923302974) (lf 11879686309)) (node (lf 34638307581975) (lf 1126020867820241050) (lf 3522841) (lf 34638307581975))))) (node (node (node (node (lf 1335443) (lf 105015777091735) (lf 15101305051) (lf 3457321)) (node (lf 10330428900450345582600) (lf 1564735) (lf 1062977070778040484) (lf 3408249)) (node (lf 1017911383462019235) (lf 15369543875) (lf 1080994217999302828) (lf 131954818023496)) (node (lf 15906349229) (lf 53331750412361) (lf 140203773386943) (lf 15906349229))) (node (node (lf 1695903) (lf 35737953542169) (lf 52232909938767) (lf 3440961)) (node (lf 120409073868947) (lf 106115691372703) (lf 1071984270166999206) (lf 92369177608216)) (node (lf 30239724216359) (lf 127007486189767) (lf 132507192107185) (lf 139652607492186)) (node (lf 62125695688745) (lf 14430134419) (lf 141304358969585) (lf 62125695688745))) (node (node (lf 1243022086335799314) (lf 136902151184565) (lf 140202699579599) (lf 3342673)) (node (lf 4228112411) (lf 35738356162593) (lf 66528037642313) (lf 125355600674856)) (node (lf 1035927981531660455) (lf 13490512069) (lf 2056371) (lf 139654620758136)) (node (lf 864788446912544936) (lf 14967038151) (lf 3219847) (lf 864788446912544936))) (node (node (lf 10256632915856673923090) (lf 1126003273486450842) (lf 15504023779) (lf 3359079)) (node (lf 53330676293663) (lf 9445602263833815416992) (lf 136904835899561) (lf 105565599039546)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 17249018041) (lf 8560081976655523119240)) (node (lf 101716973740197) (lf 1794139) (lf 3326223) (lf 101716973740197)))) (node (node (node (lf 1122313) (lf 828762948696850582) (lf 14832853149) (lf 3359031)) (node (lf 6789122479188201341064) (lf 69823350956091) (lf 1892455) (lf 3506553)) (node (lf 125905692565667) (lf 15369609413) (lf 140203907735759) (lf 119861129461846)) (node (lf 3288719399) (lf 132506252353743) (lf 1153061708313116862) (lf 3288719399))) (node (node (lf 1543675923) (lf 66524816023577) (lf 69825364418591) (lf 3178821)) (node (lf 10805813403) (lf 105015911309471) (lf 1908841) (lf 119856968712216)) (node (lf 56628540203047) (lf 127008023109831) (lf 141303419347177) (lf 1835104)) (node (lf 62126769446957) (lf 1728709) (lf 141304358904001) (lf 62126769446957))) (node (node (lf 10537312403) (lf 106115288604825) (lf 1843297) (lf 3473751)) (node (lf 86441664369572614550798358) (lf 106115691421873) (lf 132506789404901) (lf 1376296)) (node (lf 89464347826474012186542088) (lf 128107132035269) (lf 137454121795762) (lf 89464347826474012186542088)) (node (lf 12282405043) (lf 1843415) (lf 3482023) (lf 12282405043))) (node (node (lf 100615985488019) (lf 106115557187765) (lf 15504007331) (lf 3506535)) (node (lf 123708011454623) (lf 13356277955) (lf 136904835670185) (lf 139650460008506)) (node (lf 483373) (lf 1062970472298815684) (lf 17114816699) (lf 483373)) (node (lf 103915996881045) (lf 1558297154291458074) (lf 3227925) (lf 103915996881045)))) (node (node (node (lf 13423149193) (lf 31339772813337) (lf 1826911) (lf 3506487)) (node (lf 50031738707987) (lf 34638576148511) (lf 1612345848116068390) (lf 3416479)) (node (lf 125906229469349) (lf 56629748359235) (lf 1080995317645164718) (lf 131955757547606)) (node (lf 11879702695) (lf 1080987069898670280) (lf 70927023808609) (lf 11879702695))) (node (node (lf 10403094675) (lf 101717107974297) (lf 123710025195679) (lf 3375433)) (node (lf 10805813397) (lf 140200551833775) (lf 62129454243913) (lf 1245208)) (node (lf 127005338443943) (lf 1035945575865450695) (lf 9445818464107210014928) (lf 1867876)) (node (lf 132503030849709) (lf 1613973) (lf 141303419248833) (lf 132503030849709))) (node (node (lf 12147990677) (lf 9150449853405299277976) (lf 12987084341976450596896) (lf 3375457)) (node (lf 10671579287) (lf 141300197744817) (lf 136905372803303) (lf 105565330604086)) (node (lf 101716168335525) (lf 745551) (lf 204517216649268) (lf 101716168335525)) (node (lf 12550856883) (lf 1843401) (lf 3178765) (lf 12550856883))) (node (node (lf 819742003801809042) (lf 103916399665309) (lf 128108474425541) (lf 3441009)) (node (lf 1008911880453062808) (lf 1017928977795809475) (lf 9150666052579047833768) (lf 136352327729216)) (node (lf 401453) (lf 14027448519) (lf 70927023595583) (lf 401453)) (node (lf 846776247694688404) (lf 999920078253867162) (lf 3408153) (lf 846776247694688404)))) (node (node (node (lf 1679533) (lf 31339772715033) (lf 69825498701911) (lf 3277119)) (node (lf 120407060603027) (lf 96111964126363120197550110) (lf 131407277777063) (lf 3441023)) (node (lf 1026919682362613922) (lf 56630687883331) (lf 1657395039200673840) (lf 123159932829786)) (node (lf 16040452263) (lf 1728707) (lf 70926621089889) (lf 16040452263))) (node (node (lf 14161240211) (lf 136902151184567) (lf 140202699612375) (lf 3162443)) (node (lf 14832607389) (lf 9371810785588751548574) (lf 57731273269289) (lf 109962437656616)) (node (lf 127005875298467) (lf 12101532530700077023300) (lf 9445818464106941382832) (lf 1884262)) (node (lf 106114751766697) (lf 188022797295686) (lf 1157564758318907584) (lf 106114751766697))) (node (node (lf 47830433718291) (lf 103916399648923) (lf 17248821471) (lf 3490145)) (node (lf 14966579351) (lf 9445602264933595545776) (lf 136905372803301) (lf 125356540198966)) (node (lf 128104984289445) (lf 663629) (lf 8121032761) (lf 128104984289445)) (node (lf 12550824083) (lf 1646745) (lf 3162383) (lf 12550824083))) (node (node (lf 963870386419851410) (lf 864795044787683484) (lf 130307766132933) (lf 3539313)) (node (lf 12013838499) (lf 112713432342723) (lf 131957302001868) (lf 119860189937736)) (node (lf 12685025453) (lf 16040714439) (lf 210015244501054) (lf 12685025453)) (node (lf 1396149973103861798) (lf 1126021967331868826) (lf 3359007) (lf 1396149973103861798))))) (node (node (node (node (lf 1597587) (lf 105015642841255) (lf 123709890977997) (lf 3522857)) (node (lf 12416393367) (lf 35738356244535) (lf 1044961022799544484) (lf 3424633)) (node (lf 1351717) (lf 13758963909) (lf 140203907735783) (lf 136352864600136)) (node (lf 1062952877965025444) (lf 53331750395977) (lf 1153061709118554334) (lf 1062952877965025444))) (node (node (lf 1695919) (lf 31339638497305) (lf 69825364451415) (lf 3506497)) (node (lf 837756402579759250) (lf 140200686117047) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 56628003282983) (lf 118211393151171) (lf 141303419363561) (lf 125359358771296)) (node (lf 62126769446959) (lf 14698569923) (lf 141304358969569) (lf 62126769446959))) (node (node (lf 99516071190675) (lf 101716973658265) (lf 140202699579551) (lf 3359063)) (node (lf 4228112407) (lf 96718788228421268288241712) (lf 66528037642281) (lf 126455112319016)) (node (lf 1035927981531652258) (lf 128106595147973) (lf 1859795) (lf 2080894)) (node (lf 1080961229026328744) (lf 14967038103) (lf 3227907) (lf 1080961229026328744))) (node (node (lf 10256777044239291965458) (lf 1126004372998078618) (lf 15369789635) (lf 3408231)) (node (lf 53328528777241) (lf 4765294659) (lf 128108474212521) (lf 125356808634426)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 16712016057) (lf 8560118005452542083208)) (node (lf 99517816152213) (lf 6376104027) (lf 3391763) (lf 99517816152213)))) (node (node (node (lf 40134926082057) (lf 855785096552431766) (lf 15101305037) (lf 3408183)) (node (lf 1269787) (lf 35738356211743) (lf 196819561537606) (lf 3539321)) (node (lf 125906229436579) (lf 1026932878649893058) (lf 140203907735727) (lf 123159664394326)) (node (lf 4228259887) (lf 132506252353741) (lf 1148555359906676926) (lf 4228259887))) (node (node (lf 1812111379) (lf 66524279021593) (lf 123710025195735) (lf 3195205)) (node (lf 10537361557) (lf 140200551866551) (lf 62129454243941) (lf 123155503644696)) (node (lf 100616656707747) (lf 963883583378350274) (lf 141303419314385) (lf 139653010145376)) (node (lf 62126769446953) (lf 1728661) (lf 141304358772929) (lf 62126769446953))) (node (node (lf 12147925139) (lf 136902151184553) (lf 70925010313249) (lf 3490135)) (node (lf 10805829787) (lf 141300197744829) (lf 136904835916005) (lf 139649252048936)) (node (lf 89464347826477860678582280) (lf 15638012101) (lf 991333) (lf 89464347826477860678582280)) (node (lf 12550840499) (lf 1761481) (lf 3514795) (lf 12550840499))) (node (node (lf 118208171532435) (lf 106115557187757) (lf 1035953273856082082) (lf 3539303)) (node (lf 106113677893785) (lf 15235326147) (lf 9150666052579048063176) (lf 117660629778496)) (node (lf 483375) (lf 663631) (lf 16846119099) (lf 483375)) (node (lf 846777897163571364) (lf 122610379350171) (lf 3162391) (lf 846777897163571364)))) (node (node (node (lf 147339658756124) (lf 35737953558569) (lf 53332690034775) (lf 3522871)) (node (lf 87421711769747) (lf 69823216705591) (lf 196819494158374) (lf 3359103)) (node (lf 125906229502117) (lf 47834058006599) (lf 1144046262788145326) (lf 136353804124246)) (node (lf 12819243183) (lf 1080987069898653896) (lf 70927023808577) (lf 12819243183))) (node (node (lf 12013707411) (lf 136901614297269) (lf 140202833862863) (lf 3424585)) (node (lf 12684894365) (lf 140200551833759) (lf 62129454243881) (lf 139648178307096)) (node (lf 127005875314855) (lf 1035945575865442498) (lf 9445818464107210014896) (lf 139653278580836)) (node (lf 106114751783081) (lf 14832672917) (lf 1157564758855909600) (lf 106114751783081))) (node (node (lf 810733705035423890) (lf 1531963) (lf 12987084341976316379168) (lf 3408225)) (node (lf 12819095707) (lf 106115557105825) (lf 132506789404841) (lf 117659958689846)) (node (lf 128104447402149) (lf 745539) (lf 2039929) (lf 128104447402149)) (node (lf 12282388643) (lf 2040033) (lf 3195149) (lf 12282388643))) (node (node (lf 963857191877664914) (lf 106115557138605) (lf 128108474425509) (lf 3457393)) (node (lf 1335331) (lf 1613893) (lf 9150666052578913616040) (lf 1572928)) (node (lf 3288703013) (lf 14966989007) (lf 210015311880286) (lf 3288703013)) (node (lf 846777897163456660) (lf 9224371956933029675162) (lf 3424537) (lf 846777897163456660)))) (node (node (node (lf 13691617436) (lf 66524279136297) (lf 53332690001951) (lf 3350935)) (node (lf 120409073885339) (lf 106115691405471) (lf 128108608413863) (lf 3473791)) (node (lf 1368103) (lf 56630687948871) (lf 13577380161131920359472) (lf 126458467762266)) (node (lf 16040583343) (lf 1728659) (lf 70926621089857) (lf 16040583343))) (node (node (lf 7748434236364146507923) (lf 136901614297257) (lf 122610245099679) (lf 3342667)) (node (lf 8117414157133615939732) (lf 9371810785588751483038) (lf 62129454227529) (lf 117659019165736)) (node (lf 127005875364007) (lf 12101532526851584983048) (lf 9445818463007429755056) (lf 136355548954736)) (node (lf 132503030833321) (lf 188022797295638) (lf 1157561459784024256) (lf 132503030833321))) (node (node (lf 30238650343447) (lf 105015911276699) (lf 15101321377) (lf 3514795)) (node (lf 14966841503) (lf 9445602264933595545760) (lf 132506789388489) (lf 136351656640566)) (node (lf 128105521225897) (lf 630853) (lf 1693423836756508728) (lf 128105521225897)) (node (lf 6863008549520194945170) (lf 2039961) (lf 3211535) (lf 6863008549520194945170))) (node (node (lf 10330428900450345598996) (lf 864795044787617948) (lf 128108474179749) (lf 3277173)) (node (lf 15235063971) (lf 13490495683) (lf 131957302001836) (lf 123158724870216)) (node (lf 15906250925) (lf 16040845519) (lf 141304358887647) (lf 15906250925)) (node (lf 1396149973103861782) (lf 1810525) (lf 3440927) (lf 1396149973103861782))))) (node (node (node (node (lf 1597603) (lf 855785096552530086) (lf 123709890977949) (lf 3326251)) (node (lf 88520954912905) (lf 35738356244527) (lf 1062975421309026468) (lf 3449251)) (node (lf 99517145063587) (lf 125907840344261) (lf 132507192058063) (lf 1638472)) (node (lf 1433647) (lf 62128917192777) (lf 1153061709118554302) (lf 1433647))) (node (node (lf 13825851550) (lf 35737953443865) (lf 52232909938719) (lf 3522881)) (node (lf 1286173) (lf 140200686117039) (lf 1071984270166769830) (lf 105563317338136)) (node (lf 56628540153895) (lf 127007486173379) (lf 132507192074449) (lf 126458870415456)) (node (lf 35737416605737) (lf 14698569875) (lf 141304358969537) (lf 35737416605737))) (node (node (lf 10268876947) (lf 136901614280873) (lf 8265145767599913156766) (lf 3408215)) (node (lf 6375596055) (lf 96718788228421268288241696) (lf 62129453998121) (lf 131952670539816)) (node (lf 1384489) (lf 15638012103) (lf 1859763) (lf 1384489)) (node (lf 1080969475564880044) (lf 14430036119) (lf 3350935) (lf 1080969475564880044))) (node (node (lf 100615582834835) (lf 1548349) (lf 15369789603) (lf 3424615)) (node (lf 53330676293657) (lf 565315) (lf 136905372803273) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 140754200363192) (lf 8560118009301034123400)) (node (lf 103916265447589) (lf 6241869851) (lf 3178773) (lf 103916265447589)))) (node (node (node (lf 11275534473) (lf 855784546461073558) (lf 15101304989) (lf 3424567)) (node (lf 50031738724379) (lf 69823350956087) (lf 196819561537574) (lf 3187075)) (node (lf 99517413531813) (lf 1630279) (lf 140203773452495) (lf 125358687682646)) (node (lf 516143) (lf 1008921229322191048) (lf 2105473) (lf 516143))) (node (node (lf 1234000593027235859) (lf 106115288719541) (lf 123710025195727) (lf 3260741)) (node (lf 12684861595) (lf 140200551866543) (lf 57731273498697) (lf 131951596797976)) (node (lf 127004935774371) (lf 1035941177416278210) (lf 141303419314353) (lf 126459138850916)) (node (lf 11216124826914795126824) (lf 1810629) (lf 141303956250849) (lf 11216124826914795126824))) (node (node (lf 99516339658901) (lf 7084382990303170461848) (lf 12987084341976450695248) (lf 3539287)) (node (lf 10805829783) (lf 106115691389105) (lf 128108608659657) (lf 1474612)) (node (lf 89464347826477860678565896) (lf 8560226109437932765320) (lf 991285) (lf 89464347826477860678565896)) (node (lf 12148170915) (lf 2040023) (lf 3547567) (lf 12148170915))) (node (node (lf 118209782145171) (lf 106115557187741) (lf 1603338648727093284) (lf 3285391)) (node (lf 123708011454617) (lf 14161600707) (lf 8855486620552901755048) (lf 119859653066816)) (node (lf 483363) (lf 647239) (lf 139654822838458) (lf 483363)) (node (lf 846777897163571348) (lf 138003676356763) (lf 3277079) (lf 846777897163571348)))) (node (node (node (lf 1417373) (lf 35737953558553) (lf 69825498701915) (lf 3391803)) (node (lf 120407194837147) (lf 69823216705583) (lf 131407277777123) (lf 3383707)) (node (lf 810742502202319010) (lf 56630151028807) (lf 1974385) (lf 1753174)) (node (lf 16040468655) (lf 1761491) (lf 70927023743073) (lf 16040468655))) (node (node (lf 10403111059) (lf 106115288719529) (lf 140202833862815) (lf 3457353)) (node (lf 14832378013) (lf 7084410014100092207262) (lf 66527500755017) (lf 100066832859176)) (node (lf 100617059360931) (lf 1646665) (lf 8892402629997261095088) (lf 131956831289446)) (node (lf 132503030849705) (lf 120960373522580) (lf 1157564758855909568) (lf 132503030849705))) (node (node (lf 1237015) (lf 1414164371881811994) (lf 15101321437) (lf 3440993)) (node (lf 14966579355) (lf 141300197728433) (lf 136904835915977) (lf 119858981978166)) (node (lf 101716705222823) (lf 1486237360290627650) (lf 8658034793) (lf 101716705222823)) (node (lf 12282388627) (lf 1843353) (lf 3244301) (lf 12282388627))) (node (node (lf 963870386017198226) (lf 106115557138589) (lf 130307497681093) (lf 3482023)) (node (lf 319523) (lf 1459208065542299714) (lf 132507057823949) (lf 139650862661696)) (node (lf 4094009381) (lf 16040730831) (lf 210015311880254) (lf 4094009381)) (node (lf 1499191) (lf 1126021967399051418) (lf 3490073) (lf 1499191)))) (node (node (node (lf 148439304618014) (lf 66524279136281) (lf 69825498701903) (lf 3375425)) (node (lf 120407194820755) (lf 140200686117051) (lf 131407143297191) (lf 3506559)) (node (lf 30239321546787) (lf 12027736550504854511682) (lf 13577380161131920359472) (lf 136354072559706)) (node (lf 1071961176731410598) (lf 14698602707) (lf 70926620958785) (lf 1071961176731410598))) (node (node (lf 1220629) (lf 106115288703145) (lf 140202699612367) (lf 3178833)) (node (lf 2214846487) (lf 9371806279240076607646) (lf 62129454227497) (lf 119858042454056)) (node (lf 819750800968704162) (lf 12101532530700077023240) (lf 2056419) (lf 1966192)) (node (lf 132504104607917) (lf 188022327394326) (lf 3162371) (lf 132504104607917))) (node (node (lf 47830836387863) (lf 1126004373065261234) (lf 15101206689) (lf 3375461)) (node (lf 8191210140627843104918) (lf 9445602264933595480224) (lf 132506789388457) (lf 1490998)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 17249018089) (lf 6789194545579406164104)) (node (lf 1482805) (lf 16711753881) (lf 3244303) (lf 1482805))) (node (node (lf 10330428896601853558792) (lf 851282596235411612) (lf 130307497435301) (lf 3252619)) (node (lf 12013854883) (lf 125907571876035) (lf 131957301805228) (lf 125357748158536)) (node (lf 12684992677) (lf 1071978771065200838) (lf 141304358887615) (lf 12684992677)) (node (lf 1396146674501730326) (lf 53332555817037) (lf 3375401) (lf 1396146674501730326))))))
set_option maxRecDepth 524288 in
private def p1538237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85409381fb0c3e0b1230cc4690ff1005630e80148c2f19bc31740018cfe00022f5c67f0bd517a634885e88bdb1a3c2f6402f8d2600ba2fec6930ca117ee349861681971a5c06545f98c5218622f2c6290bf1176632e864c8aa719f42a940cb8bf6032a2ebc5fd019500be2f2802e802b176400a45c58bae0052000c5c5000112c625884ab09721b1c08984b70e060c24242854508ca119c004804d076e151c0f980bb0912060c1b4801c906b11a441a403b807200ea3e7c3a70f9d1ea62ca87a88fff075442347d988d61ffa3aec46b0eb91f2612187d88bbb08fc3e441738ad617720b8c17302e1223e0738223058d0dde29a83770a79223612688568bb702ac16e401f8bb6007a445c4350b15222619f834105ca0be2210c4210af119de0d081688ceb19d433b86588427018410981ff0c260f02443c18d031607ea316c6910c59221607f825e8d2b1a5428d488388761632440c5f1010121fe06680ab01e121f6274856690af138c2b346718a32198e33886629053215c24747c982261f6227ec4f90f9113ee27d801b09f900ee01d882890f704d410344bf897e207243cc74d0aee21de14586d2908f04ec10742bb80c2211c30342b98576008415c483190621d32334c6690aed21d60d6828b05891bf603f807d01ce1b0400686fc90e70cb41b9837b0a6d0d8e1b1838e90e30854437c28503f521b6274881690d7143438fc2af0b0d1bee06a83fa8bb71a3c2ed45ef8e3e0f6437d45e18b1a161414f85bc80c7007c03185e10cde17ba28fc1ad0a3d1a1e0e9854a8cc31a1c33048698aea0c3c3ee45f58d0e17d2334c6690d3918d6343863490cf01340f746158c521852432c30f00ae0f22431c11302bd218601c80a490bf118c42ec1cb0a95216e3a9864a90b31e1c2ba48578cf215d242ac7ad0ab92086410855c90a719dc33a485189661f0219dc319070e0cea427c83307752136231811309a21212425c28b0aed212618c87dd0ae9211e30981fc8bbf177c00f484586320efa421c4cb090121061c387b7089d20fe18c883d8776192c334c6770cd2123241dc4c90ab920e6326865d0d3e15d241bc0e70b3e11442e4c5c90ab9196e32e865a906b0c0c240849905e51926073881f1066114230dc3870c361922419c6450ca520c628c86958d2a19c634b8670905f166c41145cd8b9a196a416c04d03e520ae0e6825e90531a142a545cb8cd2172c30881fa904f039c2284825824e123a411c387089d183e343860e8cf31a6c333c6870ccd173640885cd0cf1184e326865d0c251a16001800508d917262e4868490431914340481f80c20ef240ec1ad0a35206e07e854a903308f44014817848e159a313c53f027612a22e7c5cf0c4d2056073800d044e020a409c3870a3120462d0880f870e147a406c061050a07f2305c60b0d2e17c22e1c5c3003d181e03083be8b8f181c1ab85c70c79202e33480610b9618440ff4809823a123a403c2a505c109ee0b5816f07d6023c049835506a216fa13cc27b002e09e2402c39907e9200e09a816690030d8c1af84808fff142409c84a28ffb08dc10347fb8b0a162415487608fd30cac3f44097812e0fca3fcc00706521fde25087f5894a142409f47f38a1214ea39ac70909821cd23f8c46309091fbe112800d01050c8e19184a08fdb141425042ff85fe12123f5c1bb02d118de33b86368fd3141c25047e78492159a3bbc77709191f9608e820a8fc7106c3f0c28f0af11f7e20d87bb0fbb1dd41dd47db8d0e19223acc7590295191634b86448c371724227429b803e0a6c2f0866f0c351f3608984df090517462f885d10f991e8e11f87a28f2708fc3c947d9839a09ac0f647d7847e070416c45e3803e171c2f147d5870e114a3e9c6630d2e18ca3e8c41b0ae91f3e05183fa8f9b1a542ba47cb814609923e4c4f700391f1e34686058296173c30246018d0e18023e2c30909011f0e15287968eef1ddc33547c1863212323dfc31907751ef609a84a28f77106c2bc47b98a1e16123dbc5750f6b1e1432947b38332009a2e4c5c90cad1ec6187848c8bff1d442ff47af8d1617de32e85f68c3f182c34b861e8f5b172434247ab8d0a1a1c31147a9851e15da3d3c46507360c0c17947a58ba21a542bc47a383820b823d0c1cb046a0822301c5cb0c051e7e26c824d0acd1e7623184cd09411e6e2d382430acd09862b5829f04c11e662c984170af11e5e0e5822f04111e5621e83c88f27070417147918732100c1fa478f839608c4105478d8f0a18ca3c5c5d10d2a15da3c4c55d0aee1e1e34087858d2e1a523c1c55d0f0312343b686808eff1a1434386728efb10ec1e4477b8d1215723bcc23b0acd1dde19e86398b9a18e23bac6490d0e1a6a3b9c2430b62159a3b8c1cb046a082a3b7c31d09191db634b86628ed70c2c1d9876983e61d9e13b876584ea00720b8c18902e118ee31d868f0c551d8e242848306ce13e400e476186f61d6a3afc51106f6009a3aec12f09b212923adc19d004d1d6633186970bfd1d5e233854a8eab18443a9c6770cd104a6094812b0b83170400045dd856211142c645d580c207f22e9c12703f5170e2ee80150b8617522dfc001002a16fc34785d28ea31a5c305474f8ba20c64331848c84c3073413582608e9b0a542bb45c1803e170434885dc8e97177400f4749825e12923a3c1350949) (ReplayFast.packedGroup 6 0x9bc136801c920b0d442e1417782ee2412488c72112221d124e9c40b081200724e8c4150f7d1d9611980510ec9273e2328467001127360c081f293970de41be8626939310fc4e3c441004d27162c38983041d270e08988e9090a27061b389408cd312cc334476591d607c43b289bf82fe26f605d827c9377060c0c081f4937311a44dbc46b0011261610584a5130a128a4dac22b0ab91df61cf83fb0efa0fc44d9c0b1131926c614782950dea1f2437449af8a8e129433f89ad833604fa4d5c3b707a60c32207c40d081e00724d4c40907f116562ca8740934f19ac2ec841b0f7d124e0938492934b0c6442889a390b60f024d0c4d90945267e0028074933b14442c6498d81a626324cdc4cb0945266604e8262932f142c2c2406d80da00223fec1310ff926560978164932704f425149918476081a4c7c3fb07e202c4052498d806e02924c5c11d034205824c4c131040d261e0ce8512930b03643b049838336009a4aac21712a926062cb87d085870854161497f896e20fa463c599118d20de1158836908713dc42148e78b3a239a44cc4c9113120d61cd8834827311ac09c486b8ad621aa17bc2e705ed24ce23b893291c700dc47143238646009a48fc037123d25f611782a5040d25ee2fa860101021f940a5497983b2152a3c6c78d115d25de1cb854a92eb0e642a5441f883e25224b9c4c71025091612281f08e930cb43a44971847e07b24b7c56b0a9525b607f813e8efb0e7c3be496b825a081a4b4c3d909dd259e2b485848a3f18d4339851e92cb0a943fe45ff83fe17fc0a545cd8982039c0d683870b9a114a4b1c06f007925860e588e492bf03e408c495d8ada20aa46ec599082e1f8235bc41b0baa184c35b41ab91ba1a6a0d2c1a50355256e152858892b313342b3442b80be10ac1de4957846e21ea4aac28f0ba91d1e268874692a70e641f842f185e20cba4a8c20f02b20822023c04707c1253e05183f892670bb4499494d845e07ba4a5c4e9047a159a4a4c5910ae9251e105890d041125060f881ed017225024a2c1cd03da09ce13882730039250e0e7846703e207b4241848501720d9c4a0c183003924fe1b480bb003902ae1f883f30ada033405580a4927b0aa42c4493b8a220a9c2c3479f8b4e1e7a2cac6f50b2a1d12437c6f50dd221bc36f493987320fe249bc5890d22083a30ec1ad0b42187249ac5d30e2106ae0d585c292670d9c1864931896620fa497c0af014924b62a181ee816702cc16f4863847e218a495c21103e924a60f781f3048e0462493c38710612496092848e924708dc106492180c201f248fc0d300e924762128574923710541dd491980be109c1de491780e2083a297c2dd05b214bc2da47e580ae1f9248ac4250779244e02b8283041124462128578921f10541de48e189b22382292c58d0a4a1622486c19902811476331851c92170c6446a49098b560a942c342018d3601843078200920f06b4407490582ea0b12481c4d5094524063d582c6885310a418a83ba91ff01fc30581fe91fb04fc25448fb87320eda47cc2e706ad23de08e868e916f107445b48f58422057a458c1970389108614488b085330a6421048f388621622411c415104523c606c808a91df07040b446258c721892476c29f0b4e1622411c5a1104523ae02881ee8a03006400b850091ab0efc42d84908587049c030831909760034303864b0c9e180c2f28615029a02041618200863b235419f431b86360c742e048e98226120a473c1ad098a147217bc35d05ed239611a820691c7034c039419183fa06440ff431186220efa470c135047a059245fc5b1117d1d9644d876490870c2c42148df8102179432748dd8cce1f0246dc26705b90b2611380e705910486090848e91b317a402148d791960eda463c28b118d231626788c4831b06340a641a98352146a46ac6450c65233646683f091a70e9c0eb854a911f09a444748d1801a0cf2467c8cb07f1233606b83f8919702b401980549193095c2fd862085cb003419f82e506810a5e14c82970e950e0e1c18315067d231e07382c6918b118c3e248c3818a030404048c18bf6095a45fc4db0ef122f61e783dd0d5122ee2a384a291730c2424448b781821142249c4bb092522d637b82850dc10cae1cf832b079222ce21c802686570cac01348b184d2038c16348af801a0d022fcc4630996120a18fc2570bf21a82172c2e5063d0ffe09281210b810e161ff8385089d22b624284810302045a400c801071d22ae0d682c48c37186c1dd48a9852a07f2453c37b065922961b9838e8347068c28e48a38a8e0822450c4d30acd227e04985be913b18540fd471b913a227c38d84250e19227e20b841b0e1522763968719082a1c8a222c443088a009a44dc05304ee07ba35bc06107811a8e35186b7045a1a92351c21f043a1a8a44cc22d001a053a44bc0d101e1225627e801d0616121a09cc1390951224e06d8078908f0dd41c9433586f20cd23fcc7f9108d21de14582950da51fe62bc87f910ed224606b80a4908f1b8c3f086d08ff30a542bc4697870e003419f4693839e152a348c0db00e91a3e30981fe8cff11a4250467d839e152c07e81ec8cdf07bc0fa81cf0231197632e86b7042e1a8a32ec227042a1a92328c6ab00c21b5a326c1d1073a152a317c00303a20134314c1f103de05fc08c461d850a)) (q (ReplayFast.packedGroup 6 0xe52165ca1b05950b4611786288597291c2c180dd05960afc012819d032a0d2c29c85b114450b2e523858301ba096448683b3116611241be837505a2288c27485b10a7206fc1658a4b8cde1542524c1ab0af522ce15088b2921b03741cc8a2309d2134c48683f107e6150c4d54a478b06037415e82e30872286e1ea8a22868b0d145014439804a10e4224445b879e13b221cc3cf14450fde22c845b0a710b8e2c1839904b20094010819d033206541f883f30a7e150c1a683f708720b8c1ea83cb09da280c25442e387320fcc1f8834d0a7e286c1e783dd0abe159443f82e3015e0294002832d095228b250dc34d09da13d450d874088730d3415c89ab0871280e175832c93570f3c1ee85650416117e01b8074887313b427a84a905d6002401b8a0310350fde0108033069a150c29f819503320674012843913560f541fb85b306be117c186800505d6029425480af09e21e4c40d49ab869614e4168855f059a07bc40d4439832a06640ce80250b06096415c85b907aa206c01083d707960f541a6853f08720014175807509521e3c2784439804200cc1cc80091356026c00d8305087116e61a585390abe16e22c1c2590ad224e406a8a41082610fc2c18581086210ec3d9834b004e03540198195056614e452382eb05fa0bb425484ed07ba2692523c0090072288c01d856509b2290e314855086970d2c1af838e948315a44a94a1f885e009a08dc11b030923f626c88fc815b10fc33e83f0806700cc05649dd8e7e1bd42d0872a8cfb0e941d380088b2f1d1439f85970e5510e62a180a5131a00cc3c7811903e50c1600c801b04f9096621c80dd004e287c12c846708fa290212cca1f08720374013856d127209641cc809d03b206540ce8a230aa228a4003867d148627742778305003a04240c24a4389ce14e41af830c8cfb158433e4a1f88720374013819d0f660e640038a4308ce11f41848103143e07541f884130db604e452384db07ba0f3c4d2c7070e761c5c39f86b3134a1b7a523c7b308ce040c522c1cf1035269603089a494870d345214a1f8a7e287a521c439148600840038003061a006405283f314461b961e783d508911b6e1e1832c8cbf197c23786e50e621b6c39289270dfd197e3d2865e948715a40108007000624e40528019069a0c32520c1d90332040a51fc2af0562009a51dc54307e10fde2d9853881bb037406a83f387e615041fb4a1f8a86040a21cc34d08711f260ea8a3900a6042400e40ad815a029221cc0230f92009451d82bf03aa0af421c847d061628e450f4a3d89b628b250fc023004a0afc233872f147e28f450f83d5145928fe0118025057e119c51e83cf143d28f626d881a939728dc3a2481b8d9e153c3a0472f83aa206a21cc0230f92009451d82bf03aa0af41cc800700060a0c186801906be029449c83f3082610e4217837d13961cbc51682d10b6214e416583b303de1542397c4ab0e8a28dc2bc87410d36199c2a6872e94770e642b4843f07e127ce15289f294731d9c510c22f03d9287e0ea89d50205206e09d81028f9315b40ec83990eae15b41cc8a1f03b2001c51184e7061a006c1af8a21103615b41cc83f108720df42098a390f92154251cc4d309d2139c01282830956070c29c858f0e8a15e434d86670e0e1c5c3e0873a8e5f1c3c39787c10dfd0b4616882cf0a7128de3a085938b261caa51ac24111d528ce383897f0e2d288621f8952943f15b40ec83991452288450f8439085e28c61a68a2c93bb091c4ee4a2d8e0e28b439f45518e6615443674a2f8e8a1c5c20d872a945b1d1438b872b0e76269e4d3885094571c4c39b883d0e6e0c643814a2988d6152a513c46b12f1289639f87410b361caa511ca1d0e81288621f8a1f8ada254a50ec54d0e65232e0e688ca933309cc4cc4a1b8ad21d1439f87070b22286c34d87ad098616442a1853f0aba15342a782110e661b3c26889c2943715b437485690e8a150c2bb874d10960a0c36f89570de91fb629f84d30fd9286626e87c4942f044c11f81f4818f038422880c701010bee17d82f293cf00743b389e6932b041c4ca49f58a8e07c2039c46300e627d400184a10952134409f48e7821e07d244fc46309a2128a047c08f113d22ae2ce82291155094e03382528eff0e1c2ae877f11cd285636586978d661cfc34b872a94270acc508c2b5004d0e8601383250741240e282890286530ca4004474788c61d1a3adc23713c905de1be80dd0eb5053e0bb81a7029d0e8e03783a30791283e15182a1004d28362838a0b8a12009a504c53b0a6605f40e14a078a0a16ac2c54a05839608c443d4a03839608c44f2488b827a009c287888a940309dc07848838ad2220a3d5c4c50f560b220e3c16702ca05e40e34989839608c44c449ff845a00342ae87af00fd1f1e116800d0f8e15724fec179038927ee1b9832c93f304340f849f7827a0acc10349f58a1e144401349f38b7a16124a0c1151282121a1d0c44507420f223d5c7ab0ab927c6156856b0b1927be0e889ed839e00224f5c193038927a6154858693cf013c0f749e5826a082a4f1c3670039278611881cb12811a964f086a704321a924f0c22b043e1b4a4efc2b3027a26742a18206859316840d682c893bb041c0f648a78946229c25249db821a121a4ecc3970e2d275e288858693ab04ec09684f284df) (ReplayFast.packedGroup 6 0x94e184834b0656094a1f7c76712e1094e129847d09561d041a5874510360fbc20985750f0e245a1f7c399072b28ec3b5432f84ce00fc0f9425386120d2c2558253065713443a2828b8e7e1cec38b870714a610e2129c74106961d140d5c6e90dea1b2c425822910aa1a6a04bc097144611cc1018253061206ac279839f051601bc00481d5065e152a145c72512a106ae23e8473040606ac037872f001106ae0d5832a84a7288c101847d012e094c145832f94ae206a145c93900662852129ca2308fa0c2c3128a23040611cc23e809702860c2c2798253072a0a2c397800900ce0f82145c3990ffe06ac0e480270e4a0024107854b0b06127424d803d07de0dfa129c2931446080c239847d012e050c279828b04a610bc3978009006e0fca129c4f3069612ac013813d07660f5c22f807507e6000c0eb841304a6081c0f9821104ce1d142ba869b0d421eb42e7855d0dce1b2439e88750de50a2e1018293012e050c279834b05ea12ac0d58027085e1c94104820f0422127424d83d706fe0e04145855d0e0a1b2439e86f30d62147c457428b8d12214c31b85190e061b1c45786ae83571ffc09e800903ae083a0a1c3091445025e1498a2308fa11cc25580230042036c04b84dd0996137c197828b0356050c21e89cb0e8a189c52a443d873210cc5394391916a1baa0d5c30b08fa189426580db04060e644668543041e0824108811d09ba0bd4255859507221d1421e80d38dce034c0d5443d8aba1a043c287d08723132c26f84dd0b2a12ac1eb85910aba1a243a9848f0e750a2e1cf879481a70a2c37940978046036c1498a2308fa0e641858309119a0e442a1809709a20cbc3ca80d30b6e29bc51640db81b629d204bca23012e11f421e4627922e1cac38b8a530d02106c3d2443d873223342a180d38ed6206a04bca2304060a4c18484f300460e64466830b0722008428a847d095616dc0e48a6f0c4e29dc21e83f3012e027c069801d00120f2424e8a5f103529de517834b0e8a1fe434d87ad0e82245e2ae86cb043a1b7a313c5430046189c196849d122d189e2a183990c4e027c0358583007929563738a55035529d606983f294df10cc53783f294e723342a183f3013e29c608180088fa31f4442586e894df0334230452f87a221fa0aec52f02ba0b7a536c1cb046207b2535c983041929a62b483f88f030c643c0429394460e642b48293127129161f082451035176e05785da852715a4239854b0072291400442918ea6124a0b7c25705220a4c0b785c0826f152409b820e816702e40594a67804e04e40044a6580620022531c23f03e1298608781ec94af295c2a18231040e05540968009006226aa52fc5430a7e042408146278c4e002252ec6e3051e1b42129c20f040e094c00447d18dee1bb43e886f081af0fc406b83f894b71c5c39d87bf0e0d035e06b803294b326341fc4a578a86254252ac2950db9294e37482950dbd175637487070e761d0436f87170d660a543e0821f0eaa1752528c6e90e9a1b7a527c30d06ca0fc2526c3f3131a2542523c6e905161bd229cc1b90a7128f612181ee9473136c273830c946306540c24a1f8a160dfa2cfc72b0e82167c37a42bf839a0afa50dc1cd0a95101e203801c942b206c4d5c23108b525ce416854a929f1c1c38b873b10a21cfa49ac767142d24360ce8584916725dc416c86107f51eae3a988248f1f08ac3d5459d8dea1d042ce873e8f1708cc22d42d183960b4230ec0d901aa00240eb803c84d309a430e4203875e080a3bbc76703dd1d6e39585990de91cc64c683fa8c3b1ba439586df0dea1cec39f861d0d951c960ea81d700110afe13981f284070afc101856d08e60e6449c825d0a950e9e2b683f0868b15b41d3894e84070afc1a2830904b2080a37fc3d51479096626683d5079e28f2101c2bf06160c0c101847d04b2002440d86c38ece19a60e8882c8c4b206c2dcc1cb1471164638287390d921c543588319001a1dda1fbc6df0e762094365434b8e8a1d042c8873e868b0e6406e8203054e15a41f8843f004d0ae636a89350d79080e1a280dd06960af401282590cfa06540cc819d05720afc23e847306060c2418580090b061b6c0eb854b07de00f410183c500ce12a4224801107ee057c1ea84f28b0701340258279030a007221cc3190cd10dd6024803c868b03741a582bd004a096433e81950332067415c82bf08fa11cc14184ab07e20fcc2a1830306120c2c4d580090b2a00dc04d820b003a08440c282790f1e08cc1ba8345095206ac2ae86810f161d120d5c7430e0a1c5439c81ab0aed0dd62ca82f509560f2c1e485b9061e0dd42ae86890c6e285438343758de61c1439486c90e7a1ac400682c90c4a0cf21a5c2bf08e609642b48303073224e42a5803900110b2e01282b6857f0e6415f856d04b224e4051825d05950b8e05680268597152c1768008857f03742c18a4705960d2c15f82e3143603741a58439057d0d2e06e82a10696287c1a5841301ba0a0c17a84ab11660d341d98a2304760dd427ac4d914590dd62cb87450af21a6c34e866110a60dd4082855108b7072c0f8437588de1bfc361872512e61cc21a5c0dd07320d2c1ea83cb069a0f5c27a83f107e6150c22f875b09d90d2e1a58a31069a116a1a5c2a101ba0e6451184d707e20fcc2a189ab004e127424d837f06be))) (q (q (ReplayFast.packedGroup 6 0x1d0438382530d5e1a5438b87c10ea628cc3448a2f07ae1892357c211045e291c3c4469583960e7c42e846508ce11d421c89f48cdf0e7c1d1885c88f711ec01d465f8aea1d120b8c81b039a05c423889748a5b274c40243a588ce11942a387cb00110b8e1d281710076121c40d810d0a5a0abc15882e28a5b00ec243881b021a07341d2882b04e6197c296836a8cbf05c413280a1015a189e4358026833f14340dc819e8b8f10fc4cb45918e0e0c6438b451f8a16162a1d2c03b090e206c08a89d285db0dac00e41718e8a00ec40d817108ea119c23285450012013415f8409076d0ba6233846504db1f3c004417190360e941a58255007612ac1f18487022609b420985750d361a7433387ad10a6147c39c86c90e7a0bb409084970a3205c41b6835b05d2171a28fc399074a00ec2438113022a0d2c25589d3076e10ce028862484db206c01d826d090d10be4e983b684db0e6408a89d307e109661368258880f09044f34405880a101a1d2c7450a3e104c26e84ab074a206c31387390e0a1c543e087530d3a15d42bd858f13961654141842f086609ac22e8591004d189e2098a330e750e9628f841309be00ec255839f085a272c40d81cd0c4e1ce43648829024e1b741d280a3009a258a313c3d108262164312c55d0d9608b435945db876e01441f0451f90360e6427ac3f1039a10244e98273022a0ec40f943a38746273a0d8c01f0c1206c2277c40307e10e964e7854b090e0e94086800885db123439c4293848618a2134c3a5004e02841fd420390ee0e420adc6eb0dc61ea436840db8d7a1c4441286d481a7008c010851281571f0418c89a280770ebc101803b02b6034c05583a507e215a400383a7000a0bb4175830305fa0f3c1ea84f501b5083e0528033125e005c49440db89de083c011802101b6145431388fc841f0fcc0528033125e005c2b28a4a8157134c27483a507e215a42a18007074e0fcc00280ab09560c041ea82690e8a0a4c01080db0282083c28f429389b6150c1f980a5006624bc00b89290aa109a62d885650bb60b74170817b0039034e134803b02b6080c312843f0882009c17e843b052615a417a84ab0abe275c069462584d200ec0ad82030c4a008401286e48c4b189417682eb000e001418182fd079e13d41be84ef11fa0f7434886278f4215421bec37d0a2918962178433004d1756135825e8b2306e416f4269840600ec0028007074a056c13485d509a6139c20984ab079e157c2c88569087e11042c3850d004d16462c887448bab13a426d85b10aca0ecc2ea83f90a86290a2eac5db112116de3ad8744812f073404b45918e0e1cec38b8a47149109a601d815b074a15b426d82ed0a9607342a8425b8a861ff20adc03b0606288a01dc03b0b2215b41cc83f904b6056c13485508b2300ec101856d0b22076412f4591868a00222c1c34b0862289229cc50d0b5614e224bc6950ae9034e069845f8fa6253a12cc8850205056e01d856d040607340ad8399007607342b68259076615940f8854b068a03f400442598406096401d432b88d6041c097810284b3288c0e6856d0616025a0adc365012f09cc12f403b84b200ec04b820308be056c2a884d7061a00641b2832b0036134c2cb84d907320bd425583b30abe15940f8862f092e04144af88e50e8a160c2098a530cbd160e1f980ab014a0b8401081c48a5f1ba4383873f0dbe249c395439581b601d20adc45f012e096401d820302b615442738a3900320d94195801b09d214bc12183b307ba0f3c0f8895f11ca1d1439d87070d961b7c52987170d661cac18c83948a5f006c18283b30aca19ba28fc75b04a5056e22f809704b2080c1a68551061a00641b2832b09de091c24b83b30abe0f74531815b05c2225c43f83f2892f00641b2832b060a0ecc0f7432b8a860caa22fc3d5012d10f609e8206887329944a34259812e00ec12c43ef8732035a12cc4e104b10e5610d86b684d311cc2a5403b812e080c2b4803b099a135c186801906ca0e64195854b092e0e5201dc269069a0e642b4830d149e00644d4803b11210e562af85868677072c11a845b0a9603f43144269812e0e64101856908e6152c13485a70ad20ebc2b2832b0bb60fe2134c0970ad20e64239854b09c6136c101829306761ba4367872504d10cee32689ec84d309a437a432b8a920fe44668860852715a42d288f2812f0ebc04b429182ba0a44308415d824e21c2069c73b0e2e1cfc395833b0e0d025e1498a230956025c26e84cb09be034c0ae83cb13961d14129c3f70cf229420aec74502ba28dc1298a5482bb1d141eb85d481a7206c3a084ab0526288c04b84df01a611f41e5830b0b721d144e5815d0aba1bd411486ca82bb132c34486810ea61e1439d847308fa072c255848d091e15d4187811d08260e8c53840d38526288c04b84cb09ba11f4255830b02ba18944e5832b01a61d0a195c74504a71cac39d87170e0e106c4bf415d895611f426e84cb0616206c2dc85950e8a034c1eb86f50e761c5c38386b30f0226d204bc2931446080c04b830904a6206c1e585b506560c2c23e8767072a05741f7852f0a8624e21cac3cb06560d2c23e84ab0e8a10f41cf83d10d46157434087850aea104c1ca432b869612ac3a283cb065610e421ec6e70e0a1cf436e89270e5110e61e886a50ab90cae340878514a1) (ReplayFast.packedGroup 6 0x11ec066859f10360e642ed838b0812274c27e81bf0b9503362b482190a4e03322e5c767022a061210cc5690432162a276c2e905e2137c50e42e98016163c05c856909561ce4178852f0e2a13b436482e909e20f4c2cf895b0b950ba605c800b0b1e15a423d89670a1a149c2858027019a0ba42cf44ed89be288a178c00b144a002c2c780b90ad20f4c276847b04320bc4069858a806700cc4c3400b80161d022ebc3f113660fea2e5c6dd024e2094336861507b61ac4030821b03fd14ae08a84868a27044c4d542cb80460b2a18dc023000a02941fd400b9446002c23d815d017215a418d80d305e113ce1bd841d85e60022202c5ad12b50c6e511800b08f602e42b482190b190bc620185b28433100c33741218b5a24f2019c56906f61df2005c21902ba04842898021001613cc511847b017215a42d9852b006504860ae800b09e6086451180b90ad2008c1bd877d006711ec25583990b660fec1fe840b011a029401483db0c4a1a2434587ad0ea6196c39d872b0d961c5c359848d124a048418d841d116e017c07085d6801708640ae80330a26065c0cd80211446139423d80b90ad212ac2d989d302220bc439f873b0e561c1c38b894f070e0c6433587530c721a2419f855d001623d2178c0b90ad211ec2d9840b073213944b9856905e21df2019c21906f602e42b4877d0046288c272847b073216cc1fd840b13a600cc430811114890866511815d017215a425585cb0dbe1cec10c84e50d9620943a9868907b6189210cc15d0e0e13cc39d80b90ad2172c36f8a2308f612ac1cc84050e2e253c18c866b0ea6206c2ec86890bb6181c2ae84090d66086402889350de910161cc847b02ba02e42b48585110616f416982cd080a19bc20589d30222061423888b28b9727cc2c645a98b120674508452d847e1dda295c40b073215a439886e28a4b0a9c1548026874b124433585d90f7d0ba6154852485c71434153858a85230c64148415d8e82288c0ae82e90172110421f82e30c4e02e2171c0b90ad214ac2c083a505c50ba651182e902b909b62b4826c85d302e42b4852d05d20b8a296c4f909fa027429642e9817215a4174415d8172057451184dd09be12ac21d8441087e15a439d86cb0e0e009c38b83190a1a16a448486df092608743a9877a8b531cec36587070e2e1bd418c82290f0510be37d802682bb02e42b4815d0a490336201879111f611840668032865f04544e985da82bb02e40ae852f0506288c26e84df0e761b2c383871706320cbc36f8127043a172c249432f8ad210ba0aec0b90b5616a41418a2309ba137c23d8569095619bc4e984090e761bd437486cb0e0e1cac114855d0d021a2c34687510bee173c0ae86df065e1acc40d81cb0ec90cbe44780e7001a1b3c1638083022a072c197466f900a23ec06a80328b67201401988fa8a6310c4277410991f618a40f8810913a50d3637a872b0dbe1c5c1a686b28a5f15a41cf843b05da171c292850d080a009a217c5c7085d10ce1598586885f1614292850d1421101621d83f78ad21bea1a6c0e7124103b605c82ed016623ec1a683e109e203b412582e08717005c217419f854e067a176c569087616120bfc69b0c1e25520afc17f02f6057a14ac1d512d50a2e138810f039a07b2129c5b301d61e4a0d5c1cd133200720b8c227118d02e651180b90e89056e02b8080817305c42b685430a7e11ec25580b913960d2c2ca84df103606ac0ad82948357137c23d84ab07ee056e117838b0ae6101444d84fd05d902e63a081710ada150c29f847b0956056c0d5825309ca206c11f81130ae6121c0f881ed127e02e414584330d361a7433388530e7e1c1c4a7851907960e1c39544338ada150c2bb85750506104c526428b85160f2c2974253835612ac27983d307b60f343128a2f10b106ae0ad81710ada150c29f847b0956137c40d8253045e06ac2b989d3086623ea1c5c5b3045e0e34298838b0ece283c16d4665941e08222b9c01b128106ae2b68253045e1a2434087530f0a15dc14181ab0e750c164e983f28357150c404820682b705c42b6853f08f612ac40d81ab0ae6044c243830502b61a6c3d686f50dbe08642ae430593c20c1453645738ada13cc39f83d307b6291c37a86cb0e561e3c35941ab82e212ac26f856d035510b602688fa87470e64368415b90f2056a0b8c7450e8205c42b9834b0956206c37283990cde139408989ab00a21acc1d1855d04561bd42dc840901ad0e8e39d86890d5e19943a9842d074519be2b986e510360d2c25584f307a60f6c31286658e761a2434087530f0a12342ba830f082619bc517406780ce002221cc1cb090e07c4232846708710e8e33287b107451b962b9834b02e212ac39d86e90dbe1d3434d86670f5a123c09386cb09ca0a2c1e886b3043e1572371c34707911abe39d87070f021c5a34ac52d13a6235a332c39f10b910be1cc8053085d063602083fe824b04940c6457382e2206c35789cb0b2a1d142c784dd09be11ec255873b0e821ba438383f7045e1a5438b87c10cca19ac2fd85d914b60e6420184130ae60fd41db808d0066095c06a80cd11b50fde365873b07ee1b7c529866d043a049c44e46d181ae0eda14ac6e70d921ce436e8825024e0a54336861503f6086c1eb86b08d5f1abc3a246b780be27fa357c81b02e2137426f84ab0e76)) (q (ReplayFast.packedGroup 6 0x4de39d89dd0e7e12fc39940fd815610fc01985c70ad20e641f8840313ba0f3c07e800b0ace0f6411e8561035902ae05583990ad2009c22086fb0b1102ae019813701560f6443585690dba14341768473032a13a41b144ed86c60e6401dc03b0da113a6274824d8cc61cea0cec933007504de1cc85690a6102ae2b480ab0b0a161c17683dd056613b2055c3dd07b215a428e8021033a260c055858908761a4412681370f420834004823d0aa21a161818565115909362b4824d0b1114761ec8569004206744c180ab0b1210ec2a38937049b10ec20989a4815715a42c4843b082602ac46987dc81b70e6453440ab8ad2162421d84130d0a0f640558765134902ae1ec85470ad2162421d84130ac226944e280570e761c1c05587168067169c01980db047715a421f87b881b715a42d3803312761f4401340338db60f742d38569047610fc476895b0b1200cc00582830a3a084412683d901b61cec36587070dbe1f4c359423b8476151c36d87d107ba169c2b48027054e16242c384130876260c1ec8991134913b620987dc84770e6411d85690a9600e446986db07ba1f7c1fd423b8fa20e642b4823b087e23b44c7423b87ba1f8c3e885a70ad213b4152823b0876161c3488a6a8fc715a436d87d107ba169c01382a70b121f7e209843b0fbb0f644d246db8fa2169c2b485c70db6009a3e9c3190926049c10d880a8fa3169c2b4844112791f2e196878e8f8f04d411e898510f5173637a86cb0e0e1cac2e686b28273001c013832d0a2204e23dfc2af13391ec600487b101e6267401347b18a1e0c9c25047a98b621de23cac1970326128a079c78f0f661d84251407780ee03cc06f4793864e0bca3c8c41b0fba1f8a3c7c4a5130612823aec32d0eba0022138c4a306f6129212ec3fb014609744e7854a84c709c41314789923e09923c1c00711591df600881688ef712140c0848085871c5c39d87070d661b2c16186de8eef04540f942a1853e16220b9c0d302e503c60dc82a101e11cde12685b110f906de0db813102cd1c06233897882cb138c12381648d8b1dc43d987a08ac3158439b86c5098e1c023b2c23d10ad056e0ad83c88c23214c308475b91c60fea3aac19702cd0a060c1828081e30b8416d80b501e11b96013856d0dc91d0e2d1886c897f1bd436f84bf0d951cc6155806b0f411c4e00c87128e5f1cfc33887068e27005c27f4703802e04543b14201840215da37fc4e3048e270a379c4870076120a373c4b3101d1b9622082b10b1112d625a881c81cb03942284671870e2144259867082cb044c297816902ca064c0a2460b81ce085c10c860b12411b8e40f861304311b7615984728cc7033438b44bf895a12fc331882486c714ec1b185348db70a9c239c5a30a1a161a09bc02703aa284c09b854a887311cc21c46c789921f1a357c5690d5d0cbe1cc832e8bc315ac2f045cd8b42173221cc46308711ade26486b684b3076412c46bb899227fa134c56d04d10fbe00d8096876b0ed41f746b1800e26ba357c43b0ef9048621b8120835715b40d545c78ad2171a056c569015909561b484fe8407095410142e38b560b8a12dc2a104b51a4e1bc86da8cdf073c4fc463986ba23e230fc4631085172e0c1893e825704ac24740a58a7a0ddc1c740338b4e00cc2b485850b12171c28680a48ac3158425d84b30d8d158638184b50d7514be08689428a3b169c2b340db8e221c4c35e84b501b5140e39d873f0e0e12cc39583870ce2253a165c2cb0b19138637d858c88bf152c07d848282070434081439f8c3e086215cc2350acd086610b880c814b15a41cf842e80171cec10c800b0956029427084e30a0614bc1ea87070d961c5c18c83dd08be1a5a0d6c73f0e0e1b2c39586f5070e06b428e894e81b7036c3aa82b88a07002c1e7800b014a138437f446d89f600ea052c0a50aa10c6e0cc8144814b002c236847b0a0615a42e585030ad2029400582190636158412180fc8637274c236847b001613842818569079e0e6423a838b0635140e005846d07aa138410c8626863711c4026800906360ccc3d3447588ce1a4a238c11513ea26ec243446d8016086423684eb048e11d42b484710a06172e337855f0b11140e10c80a508da11d400582470ad210244e9810f0a06157c07e45038ece0ec40fa4471873211c223ac00b08da13ac10c863888e3293c01d83f10602140c1da89ba88db002c10c896881fb16242c282cb130d02960058235039603f423d84e3071610e42b989d3079e10b41ee80a504fa07b40868395128d02960e582350ae6274c1ee842d079e0e2c236810d014911b60e58235128e1abc03a443988ea11c421c40fd8396002c11a839904321ac42b485cb0a9613ec342803b07161b24236810101fa1dc4472845b056a014403a46c98ad20c6c50985d70f411ac61ec86388d5f072c01082a30282239231cc3d50c4f0f3c516452f8a5e002a2e5c00b043214be2af80328a4f299431444ed8b4e256a273c105007e116a178c0f900110a4618c87de84331cec14882190016139c2558707079e0ba6517883f0e2d02961ee85b908120fcc1ca80a501aa1e82148c3d50015086600585a30ad216242e385850a1a0e6421740cd8dd21c1c36586f505221b7a019c5690b0a00cc2c4400b85d20bc400584dd1439002e05c800b05e213b42c7852f09e2) (q (ReplayFast.packedGroup 6 0xe3c04b858f0b3e27240df8047054e14e42e584fd05b613c40ac819e812f00dc01d803302ba10c421f805508120e3c4e9840b139214340d98537011313f45114055939200dc218803300aa167c2c78097087e10ec01d85690a1a011c0dc82a709da022423d84fd016623ea044c39909e203b41f0824b05c20b6c044818313c60eda02ac0330e8200dc01d803302ba025c21d8431088210fc20983990ad200d41d183b512720c0c185838f1036296c39d8707004e176425b80550d1613f423f855d015e24aa02ac50d0ad214dc0d9801d0136273c22f8008808f14342d581b906c500de019843b086200ec209803707fa160c02a80398e761c5c3838319008d00de01980350732025c2b480ab076a24e4185830308f6036c01c854b08f200dc3b4881a806f15a41cc803b087610c401a8097006602ac23d83031272036c1da83e10616110421f85bd006d036e44880090e26119c22f40378ad200e404d8037004e152c00e847908ee03cc51882b301b503ce0138587138a065c0c280db84f209141264097806a10fc2b480ab08f60c0c1858939068a027400e800903b2042c51f846704b2120c12f8097050102ae019843b08620e642ed881a80ab1c1438a87290e7a19c439c403b807610ec1cc803508c6015428284cb11061fa413680f280ab00d4231803b087615a44a989d300aa0ebc3bd4055807600d402a850f0a2202ac24c86ae815715a423183990a9610ec38081db04d2002202ac569006a118c1cc854b007610ec0558055081604e2055c3cb087600cc2f04055873215a421d83f0807702ac1cc85690076015401a84630a96046c27780da823715a428285850b1a09b425185ab040a065206dc569006a118c1cc854b00aa00ec055803301b60fc41fd840b13a600e4430877b00460c0c5018725023625b425241958b1a06540ce846901e506762c682b7032a066419684a6823726e43a4800880ab00ec0558033073215a401a84630a9611ec02a840b023604e424c840308120e6440d832f08ea1b0c20e41398ad20e642c683f71059046e0198055080600d426585690076036c1cc85bd047610bc2c440fb8e7e1b2c40e86f481b714444ce8585054e16f202aca41007700ec01a84cb00a900ee01d803500ab10fc220813908c6015418180fa807700cc209843100760ff42c18a2308c610fc22081390ad20e642a580db0012074440d40db94461e9c18780470e0a1c54394861b0e79011e39f872b0e2e1c1c427882e8077272421f8441027210c4019803b08d20674004804711f500ee288843f088202ac1cc85690076152c08d832d01b6299a08dc39906061b4201dc0ab073215a427d803a81b700e406d40ab8ad200d423183990a96073403bc033103501562188441087e00cc231877b090a1e3c197811713921d7c099889e806b288c019c3d9079e046c0558033073215a403b81c908c613342a58055006a0c0c07d819507f6280c3e58039094a00843ae896c81f710fc22087ca806b0e643bd848513a6078c07d83b7006a077202ac569073202ac231854b099a289c50d81db00120c0c3bd8485090222b44e9815307ba0edc481871300a9072608d80ab0066083412e85a309a614140e4425d841a0f5408d803307ba277414541c9847615a42c2858708820adc0cc81c901e5083610680ab0ad21efc03b856304761b92106c077088210fc2b480ab0ac6083428889c8841b1c7c01340ff839a098a03bc0ab073215a403b820d08c61334181854b075e24e401c800901fe09c450184a4841b01dc05580ad073215a41d783b3119a0fc421f8a03041a11b42b3420d841a04e42af878f0a8e290a03bc0ab073215a403b825d08c613343bd82b193a61b4212ec077015602b41ea811b00660f7412e84d90ace163c145c73f0dea1cac36f87170e0e1ccc37486b3070e12f410c86110a3109b62b484e084bb01dc05580ad0066046c1ee81d787aa1bd439f872b0dbe1c5c36586e90d660a141cf82c8832b143c16540ad8b46228203bc0ab073215a4513807708c6133450d877b0ace0f7445689d303ae15f444f80ad088204cc013407780ee02ac21f8441041a15a41cc8194841b13642b3857d004e04cc4d081c9894e11a4349407782360f7400880770ad20e6405581958aa2286c09bc62f137101de05585690f7e0f54019839909b2159c2d181c7025e04dc03b840b074d04de002826c80ef15a400484690f620ac405080768237046c2b480ab0ac608ec0e489c70ad202ac0e4825c823715a41cc80ab08e60f74008811b08c6133442f88d30012159c18188ad032a083208dc569073202ac1ee847302360ebc49c83f1119a02b448f828b1406159c3c785811145046e2b480ab07ba04dc008811b087e110414585670b0215f4013813d117610f2145c441087e15a42af802703930acc4eb411b8ad20e6405584730066277c14585670b4613ec17681c902360e2c31786c90011046e13c811b03ad11ce0ea8a2885db04d40e3428b815615a42af825d847628442c44137855a074c3c4820881570f3c1ec80ab0b4a04da106c1d7022205a40be848883af0e6434a41ad83aa1d5a0cac43f088216040138131041a081c0eb8690826f1cac2d1873b0e2e163c39740fd804e260c3aa40ab80660e642b480ab087e171c2c483f113a6100c07e82ad04ba04dc2a882470515) (ReplayFast.packedGroup 6 0x2b41ec821104920f3c0eec6b30d961cac37a86df0e421c1c38b80e7034a003403088de8233134c3b983d507ba0f3c1ec811903b316dc35986cb0e561bd436f8745145e1c5c38389b101ce085c00680610f4a220208cc3cf07b2134c3b983d50b6e026408c800708d21fdc187872b0dea1b7c3a287910e2d04661fe81d90a8a11ac08c801b061a0edc0edc04d00110766453895f01f205e40c088730fed072635a860b0dd5027e39186d70d561bbc04f82170bde1c8c38586ab0dde1afc328800d0b321e940738880836b18d445740c1865a27ec01280c082e30e441018a5c815f1944385409f8dae0a3c377409987aa02bc059850509a60264297823508c604342fc83cf09ee09240e784850dfe1dcc2db81c907661d140f982bf04ce06d435085cf013d02be057846309a602640868485039e1bfc3ec80070ee60d0c1e789fb065a03062838a08815f026426985630a5d026605785af0b46163c04c846309a61c0c3b9861f06060e6c00e848100a60e2c3a28521079e158c1ee83b70e361e741fe85cb061e03040f781cb03b21fe2057c09908c6134c3b982b9102e159c3f38619015e0c3c175832105de0c9c3f8848103d213f41ea83b7071620041fe8171141214142db87450e3615d40ecc69b0d3e1f6c32d83bb03331aa438688270dd9026623184d30012074437f83cf01320ae405783d913f60cb40b8813f04e105c63ca87f2815f118c3fa80b28133118c00480990c99027e35986cb0dea05c43744099879e118c269800903a21bfc2a080990046008404f81d900d604fc25283d90659027e04c8021004615042d183cf08c6134c00481d10dfe1c0c27e801d09020c1c19684a5027e1cc404f856e81330f3c23184d30012074437f87030ee601dc057809909fa00742408307140621cc01281c2815f128c1388a0a80ef02cc28380768133002402485410b460f3c0e880af046a092403c803d0132026c2b740af893e012400c85410b46118c0e884d30e061dcc0f78273015e26f401e81db07be0c8c03c81990879076e34983f30add07660e8809506e90726059850708c6134c25289830e1a072436c82b9027614842408835001201ac3d083ab0766187204fc1cb00d6027c3d0803d01ba01241b2801c839302cc282872d09a6118c0e486c10ee61bc4252811d0a1207dc1478215027e14bc12486ad0b6e08020e4c86d0a4223a2098c13112c906fe2b68804836b21e452e85768367298400e41a580c2243a0cfc1150039067629f800701f2229a0cbc313062e1702072c40101c906562cb8574830b118c3de874705461d820b9c5470a920bca0aec4470016112205cc00b017104ce09981b502cd05160cd814480f71d9c473801c800b001403d415b8a8614fc43d81351309046e0a18481004a065c08d8532828712041bb853d02370d2440040c1839a07bc4a280530302007205fc0c1017e07f206ac4d111d102d626c88168167118c26584a080d30474481403b839601a401d40a188c6266a03bc4cd08c61e3a023c2db05c209bc3b38183016a09fa01bc235039627da01ac387062a20440238452801700dc06a80a1001600dc01a84dd00ee0744216804d13a600cc05940a1806e028406ac309006902ce08a8488814301dc1c5800b006e00d44e784fd143100ce2e589cc801700cc1cc85690016160c2778a2480170e642b48531006600dc0a180770236028401a8037073215a40ad800b073215a423a80d513a604543bd848908ca172c05940d5873215a41fa80d50b65056e231847501120566326800881ab034c06a858c823702841cc856900ee13d401a40a180661d0401b80350612110421f843b08260e642b480a113a60fb403b83db022a046c2a389cf009a009c334803d0b96015c44984890566262425586250d02191409cc3bd0e2d046e42e877b0956139431286810c8a03ca085c3470f4d028601b803506120e642b488fb0142035a079c7170d66207c36f40a1814215a40e680f3053e1752079c399006a02840e680f3087600dc1ed8309085a1a4447d803f088210fc01985690b7a009c0e682af138a1a9439d86b30dea0d3425887af136903ce231896e814300d401b830911f60e641ed8569119d025e17b863b0c71022619082f2807708cc1044037806e0e642b484ef006e02842c780330b3e289401d80f30016025c20589d3081206fc04480a481e7163c019859f0ad20a82050c037073215a4277803301421d02055c00d067a1d3c31940a1806e00ec01983990ad2025c4e9840900ee028400583af0156288c08a84750ef611943618008815702ac01d803707a2025c1fe83990e761cac38386b30dea12dc115855d01ce1a2434587530bee196c22a80ed891a038e187833902b5028603b809713a615a4050829f07dd02860558077039a025c204827313a600dc01d803301c602841e883b1057e07bc087825081430ab405040e380660e642b485bd0bc205cc2c482ad0ec20f241e8875a81b706f40878168816719a400440ab8076025c4e980ab006e002c03b8503081615a439d87170e0e12dc50e84fd0e0604542a38489076a07c410887810ab902862b481d313e20994286850b0142009a055c033006e0e642b4881b039a1f3c2a589cf1445025e01b8a4080ab119c0858482808f038c0d24037807600cc21f8431006e015420589d30812))))) (q (q (q (ReplayFast.packedGroup 6 0x34c4c184f3006207c20ddc20705b6064c0f6815113f904ce1b482dd05b602dc0be801c821f151c1058101128d035e18082f2812f01443c5408992261eea03dc3d50016165c03d87450e661cfc39d84ad011204142a88247079e28b451784eb1052262c24b408980f6002c1f183cf0e7e1ccc39d84ad0e8a1cac5168717066e260434d86610cce11bc3b7809680f7002c26c83dd07b20f5400885510406205c123899509f6165c2dd8133055a01ec0b4808904d61d14399873f0e561c1c36f86e9070e12f44184089811207444334089855e043c4e983990016002406b88fb125a0bac1f8837d0111035e4e9839900a60ecc00e879307260daa03dc399001606ec16b89d3055e01ec0a881ed03ea150c06b42af8a8e219c4dc42ad90060b4c50241678db2059c36a41578946055c29d40d181a20b72150c1cf05410aae2298833103d0a8e39f86f50d661cac0e387068543072c0e8832902fd0a7e1a9890483370c641d2403d807a0022035c06b0011050e0cd81930a69046e0a1811b090503c601080f08517256c090828a853b072c510417f82fe1282147c8230cea09c2145c435004d0a06030821b103e184c454427f8c961d4c4a741c380c21a3c0d2411b823605e40e1427987fa0faa024c049001109b621a826c84e3131c483426f82da17020c6c05704190386112808100fe03840c6426d886e009a134c7c10cf224720dac1b50cad001e003846b114d098e04080830056010a12fc271094a229c501878284a7001c00182f10936120a0e3c5a1070e08ca025c04b001106ce0e58235128e008406c814112c1055629781cb08b605544a3803114ca273c181848482ab118c3f889c1090503f60e3802101f9041e2418481022a0c2c00e408989420554254407b894609c428a404d80f6036c1b38369009a0cac044404d809a0e741db4089820e01ec06d8367109a08fc00484690736022412f805103d6004427d84d511dd041e03d80db06ce213411f81ef03da0134083800904d208fc03d81ed020e07bc02688eb01b60d9c4268469073602241798011064e0ca4099802709f608fc011825307c1036e11f889b0ece06ca03dc23f039e0744136800901b60c0c1b3850100f601440f2826281b709b40e881cf0a8e00242a4823f109a13ec0e080db06d202241db805103ca1df206dc26d109a13ec28081d1039e151c0048549047e01ec00e805101b60224008426d89a209a626a84fa84c70d9c17e801d00221faa12fc23f03de14b42e58367076d0976137829d05bd09662d3877881af035c46583f8849b1e1c41d424b81f204fa124c23503dd08ee45382ef094908ce0738454842f049c34487530972123a10ac4b710422112107c59b0fa9083648a84251071081620a86488407091c01141098e2e16dc08441d986be0d9423041c98396270a0cec4630f3a05fe4d684a482e30e6c18183b70b96121a0b3c41b082a1b8400586d682331094424409f8e8a105c3904023879e02b41ea8a2f00460f3c1ee84d30ace163c056811907aa1dcc04f810982fe1aca04fc7190dda1b540cc87b50fc1008e01183dd07b200441e784d30ace163c05683d5039628143e3813502b62794141854508d2059c02b891f0a52129c187869307f61c6c101402387aa1cac2aa84d30ee602641ea8119015a159c2c783dd07b20f3c011809f03961c6c0b8870f0dda1af445e86f90332089c00680e7098204220b8c4d30ee61bd42aa84d30ee602641ea8119015a159c2c783dd07b20f3c011809f0e3605c40ce8451036f039c359419d8396195c32985f50fb61e142bc828312c21e8409d80570c52245401f821482e3072c36687350d6a1c2411380e7001a1144084c6570bea25ec2738082813f1d14395871b013e042437686d503321ed446e41098e36042432e81dc82131a9c36980dd9072207a011c3cf07ba134c2b3858f015a0f5404c87730046141c2848109000e11a401380dd039a072c3588171061e1d142bb869b0c1e1f6c38b819d0de21b644aa86ac833b106c1dd417f8dea05fc36f40dd873218bc1e783d90c52152c01f83b10ada03740b8872b036e15dc34d85f5042d042631789b707b20f3c1cc862f0012229c0e78a29027606740ec4023873218bc1e783d9021226dc25184a100120bc4349832d039e28a40f6802303e215b449783b107e504261cc83cf000e11a433f84a305d60c9c1c581c902ba04242a181cd105904261cc862f0212152c1d8856d041e0fca0e4c62f079e008409f81cb01ba0ec408441b78dee1b840e48718823302641fe8119046a0f741e781b70c5e081406e820c842f1acc365872b0dea205438340dd872a03743d0420d823208d404c81b70c5e08144dc84d3079e0f641ee80ad03960f543b9871b0e8a08344c282ab027600241cd856f0a95083615c858f039608d44b087a10276015c314803f0ba21acc365820d0de9085635586ef0d7e083611386fc840b046411a8099036e18bc26983cf07ba072c03a86c50416141c09d8009064e19fa0dbc119046a0f741ec801109a60f3c15c858f015a072c1fe83d50ee628143e3813513ca06dc14180d91372015c15e8a0d068a129c38d830f04071c5c48887750781080606c896082330f3c1ee86df09a61dcc1ea81190e8621b42c787170d661bd40bfc745145e05fc3f0411987aa134c3b981190016) (ReplayFast.packedGroup 6 0x1534399881b0aee1a6c34e86a10fb61eb442985cf014613f427c84f700a60e2c0d58309060611fc374870713de07c40f987690422099c37a883b118e1b2c12286b28147155400587450b261cac1cc854d0e66206c39f81690e0e0c241e68337076e1c5c51782ab07760ddc19c830f05f6076a04dc54d0e66155400587451036100c1b4840b13a61cac2c984fd0e7e15dc34e8853013605a43838309066e0ce204dc547055600ca042c54d0e66155440d808513a6045407f80b9075e1222042c085013a1554005874507321534399881b07e20fcc29f86f30226043404d8481076e12ac1a18051069615dc3c38624813711ec1784085813a153439985551036104c09981390146044c36580850136014c15581808137155400587450a9a1ccc40d88fb06120c2c1818707003a27bc44d85950dea15e4114824c810b04340f181e903ce23ec184830b0606007404d82ff017a0f14042845d07c1028e1cc881b01fe1bcc05180b90a7e151c2328467055612241fc81f30ed6026c13e4139813a104c099855500161d141cc854d0e66206c00b8115030214fc2a382ab01460fe40f986e90af60234133831e8267155400587450a9a1ccc40d840313a6164c08a857901fe1bcc34d873b01720aac3d688b903ea1c1c10884b70ab902762aa800b0e8a1534399881b050604e404e81330146291c529822f1136063c20489d3022a16e20c7c399030214fc52c88a283031bcc083811508f60d0c19b801d06d61164423413385060e64099856d07e20fbc4e9413382720a0c5238a53045e226c099853f0de61e5c08a898d060904ce1cc83f10bae274c45181c0813b155440d800b0e8a04e404e8132827307340e58a528267155440d8283073204cc4ae80a30ada172c1f841338aaa002c3a2854d0e66206c0c784fd0e7e252434d87db0506291c52982df0302006c15881330f2e015c1e28138830313fc0c085b885bf0d9c23f85b8831f0064029838b060611fc4f782bf05bd02762aa800b0e8a1534399881b0826063c00c840b00a60e2c04e847f05bf1da4523418f88260a0c2aa800b0e8a0e642a68733103613f409983f107f6100c2e589d30b6a28bc1e8817d10fe257416f8a4682670a0c005856d148e294c1178797131a0fcc20185cb0b6a04ca064c57506e215dc064818f0bc618f41ab891d06371c5c1e5872a85f30d7417c40ff88c61bca051c31b0ada03fc49c80a307321c0451140ff8ada274c1f680fe86ef043419b848486eb0e4c27d836a863707342b68a23073211942a540098a86150400443078f660252178c3030136041a15ac4bb0f8109de09386ca8417082c1788206846f1dc44b082b5000507b6093873a838304541d7848682a327bc0a841698986204a0b0c405054a150c11b858a810f110c28f4049890a12242a3846708ca13f402481f2808b044c11f81c109be14bc0b48161008a285c53681ed0636004404387d6808b08fc26f8113038205a4297876704ee13dc3b1848908ca27d4183804500210bfe33e809b0079059e3a681670ae906fe20a8212813b02740df423b8a8a08ea0f6c4e5022607b42a382ff13dd0d9611884e50391092e2d682a50262092a1b1c1cb12f90d7e0e5894c869327bc06d43478632191430342a78b0e1614153826c8097012c1db434586060eac19741f593ea07d42e586f28687132c05c433989021dec27f4337899e02e2197c7250a9500260368008844f039c11380808657041430242fd80be016c2e042dd80161d1214ac72b0e0e1b7c15986b3036e0a52157c2af14350b5624280f9115908e602b87c2838b15ac50d417b85fa0cea077c2a5047203bc16a82dd02f627ac0e288b1040e150c21942cb8b5a24ec165417183e205c40fa43298846109c2ef43238ada25d2124c1cb049106d61c381b504e905c62a3817113dd0b6e35d87e50d8d0aae23382da852b0e1c155425b8b0a10cc136415388c6133428289030f3a054c50187f0846f126c103407189b21ef2037c1cb01b6096c2a0853f046e1e5c14a807100de009c19280d6864308d4011404f84821d9c02788f105b90c5e2d888a0862b072c332424b84da162a0a1c505099617e42d580a10286092a189c5ad100d0c3626880b881b308d40e582070ee203644cf42f7846a072c09d82f685fb072c239854b08d2076a17bc2070ee20bc606c800285df0c64175c5750d361f6c33383c10fca12520e4c1c90a2614bc16dc46503b50b5e2d1894a85ab03bc11c82e085a707042d582a50f860b4c3d180cf14010b4e152823705b50616268818512ad0b2e1368588859301ac004c00900790b0e1ea83cf02b9077639583870e7d07460e881dc8327064c3a2428f8b420a3a158c39905610a064f7852684e30a0451241038b4209c204ac1cf020501d61cd807480130254004406f80de0022022c0450011028e051800880eb0e74004402980520022001c00300e90af636586c70e0d0ade35986cb0d761c1a159c7210e56105438b42818b1e22344ee4275882a0e1c0db845282331d1439d87210e0e046438b426984d21c5a0dbc72b036e1bd20ecc2c30de9074632e86a70d72086c36941bb8e8a1ba436f87170d960a0435941938e561c5c4d387068137026c00441518a5e01240f7403183761d9c13a82070f860b540c989eb04da0a2c502829502a2162c0ec853f0a82)) (q (ReplayFast.packedGroup 6 0x1bd41eb86b30456157434186810ea2191401783cb0e2d00be2aa881b06921bd4359822b001e00442a68733022601e401f805303b6007407a800114da08c4096815e80030ee400787070d66021436f80f300c20fa40c88311005e000419440798226144c15f86df04321ba2024c555103615343998015005a1cfc426873b001e1c1c089844b010a0f8c18d88510cd61d4c2ec86890aba084403c87070e76211402b83190772155440d86b30232181c4da86df0f861bd2016c11309be025424480a30092172c1db40158896003c383854d0e66155440d80850d9600b400a80950636029c27c840f076e0d541a983d700ea028c359862501ea132c11686890e761d4c10a892505f9029e225831b0aaa206c365854d0e6603fc1db840f07ae045431285f90d121cec3a982b4808713dc2068042812b014c15584fd090e0454207801d00870e341b54015876600b42aa881b0a9a1ccc18189ef06160bd428b800f0d96112c383808507ae1acc312800d045a1a24340868d0c0618dc32285cf115e23441ad836d071218fc32086430bd2010c15f87690dd21bd400a84f90bf21cec1e58590802b0f2c00e8717014e246400a801f050e053a021c54d0e660c0c18586cb0e0e155440d854f020a045408682bd11320f2c00e802903161c5c05380430d6e007a03cc05102e100b639f86cb0896003c2a687330aaa206c042835506a60d440168105022a0434207807507ae1acc15e86250d12214c28d81a9031203dc03c83b7063600fc17e82b680f30c2c181801d0052029c2df402d8e7e1b2c225800f0a9a1ccc2aa881b010a01e41e583d70636189434488530ea603ec28d81a9129e0624231802d090e1b7c0e5876a80f31534399855510361c4c03c830b060600744f78183076607ca03cc08506a20d5439f86cb0896003c2a687330aaa206c1e583d706361894344868110a61d4c3c280fb0a3606a44a780c9031206843f88745005a16b436f822f062611740b0402d8d961c1c359800d043a20ec34585f70d02191448c8061053e0adc0548080801f0f4c395809500f2153439983090aaa206c04283e3079a0f6c38b82b3005a02f41b286cb018606dc00784ab098a028c39f83b700a613f2007c00f0612189434486810d16214c322865b1236114c1878381069e137407d40c38d96155440d81cb0a9a1ccc117889b09fa1cfc26286250d021e143228981121e08e43a240bd8d661c5c2a687330aaa206c36f80f3043e018432785d90bca185434581ff0aba12ac05183b7007e0aac03f8485029202e608986ca8147151403a810d090900b604283e3079a0acc38b83db0e56025403c854d0e66155440d83fd06d20ec41d485cb0822029c05880a3142e0d7c351802c81471acc395854d0e66155440d86f5036e081422886df0cae072c3ed81f31236243c086830f00ae02e2016c6b30e2e15343998555103602142a78a170d960d7c36f80f300c2191c32787db0bb217f42f286150cae1a2c1f581fd032207fc227855d018605241b6807f0e9600b446c409580f2153439983090aaa206c04283e30ab2025405183b707fa0da42e583cd07a60f6c4e5859f0566104450b80b10d9609841aa83530dd20d7c048c6b30e2e1b7c07980610c8e193c2fe861507d607fc0488093023e09ba051c3091036151403a810d090a137405e40959036014c27e80bc80f3153439983090aaa206c04283e3012a028c07f807900a60aac295801c81ff15144ed807480f3028c2c7830910360edc1e683d307b628944e5859f082228643b380b10a7e151c232846703de00f41178893127a01e2051c58f1036028c462830901fe14fc2a2846505560f341db840d06c20f6c51289cb0b3e003c26e834f066a1fea07fca19017b0f4c51240958a9a1ccc2aa881b010a0f8c04a80ff021a02f415581db02161f1205ec5551036153439980a306120f8c07f810d079a1c5c03a88c50e761b2c25c83b707fa10341ed872b0566189434186810bfa19141f5891b121e03cc04680bc81ff153439988c50e76155440d80a30d9612e418484870a8a0aac4fa83cd076e08441e983db07fa157439582b30d66085c41b86df045e1bd204ac54d0e660c242aa881b010a025407f84870a8e0aac0f940ff8a9a1ccc462873b0aaa206c05186cb09720c241f18115021a007403a83cd00a61c5c1db83d307b602c439582b30c4a1a04322891b121e03cc05ec30f00ae072c05cc7a7007902562aa881b0a9a1ccc05186cb061209cc3b3809509ba286445c8545055626fc1db40a38226139445c40958aaa206c2a68733118a1cfc3b386f504e61ba41338085012a0a2404888c911550256042835306aa155440d854d0e661cec25880a30ce6199c246848f061e04741ff87a70052119c04a40a38e7e12d439d409d8b361724417409b81ce08ac480855c810b15342aa881b0e661c84005808501360d2c2ca84fd07160c0c23f89ef0ed5026e2aa881b01360f5c2a68733013a02141e987070022002c3a285770d361a7435087db0f5a214c2e780a30e7e130c312855d0a36044c18682110ced028e2aa881b07ae1acc2a6873307a61c1c225800b0e8a145c27e84f909ee014c1c581ab060611fc18d86e913de07c4214842b02da05ac0f987690422007c13386f5107618240d782c481370274042855500161d142c9872b0136) (ReplayFast.packedGroup 6 0x1a24340868b0d1a180c31b86450bee196c2e7801700320ee41cb83d10d6606dc0068227010600fc015802d11a20d041b780e306b6104c222801501ca061c2f385eb0b8a007c461814e805b0bd417382f9076e18ac1fe85ed018e019200cc72b07c61c5c1598a5b1236141418780b2802f003c000872b000a021400486f50aaa206c2a6873300261b2c114855d0d021e141f18745013e15d200ac72b0d6606dc00680e504c5004e26f8231039100262aa881b03961cac2a68733045e226c00a80090a2605c408280170c3e004c3a280190d66189415e8681023a1e1410382830f310066383873b07a209a200bc5551036153439981cb045e226c00a8009061619bc03a83b706d20ff41af826b0dd205c408285130d9607dc383872b07c61cfc0ee80170e8a027c04e882f045a195c32a86590ca61acc3ed85fd10a61e141e883eb0346107c14c87170126018c4874017839608bc44d87c306c6047415e86b307a2019c15984650f4e00e424e8106802b067c2dc40098a9a1ccc2aa881b0556014401f81cb0e561c1c1ac830b0012077400a87c306c60a9402b82b7022629b4096848700ea172c2ed806f0a95005639f854d0e66155440d82ab0582072c0fb83e30e8a00542ee81850ade25dc08c40158aaa206c02886b3007e1c1c2a686cb056e189400686890d02214c31b87850346222420f87990c5a031414b829a8013006c2aa881b00a21acc2a68733055600fc0e5822f113613f444a87cd020a0b6c36540058002153439985551036163c51289cb0b3e00140e5822f06c6226c27e801300a20aac07882d3020e132c0a0810d00121f22009c1cb045e226c27e83630a260d7c337802f0ece01d41db861f06c214e40a04005800215542cf8a250ab2003c2a68733103602141f18015000a119c08681cf0ed20064004c01b1129001636f859f139628942c78707103601d400487170566001401783b70822187c39d804504ee066a002c7170dbe167c4e58a250b1e1c1c40d8019002e24d43658013000a0c0c4f78769080e11fc35981430fa61cea002c01700320edc05b83e1080e090402789ef000a022a004c0750dbe1c1c0168019126a1b2c00483b707a202c405b86b3001a00c43d38325078e0f0c29282e301be0e82018c9350d9601d436f89ef007a1da402b83c500da0f1c08285ff05c601cc0f6400980320c0c4f78769113611fc23e8479014a25dc0dc82cf0012021c013402d805a00be18583030ece00744f78776805b13f403a83b707a21044359861f06c21cec02285390d961114006802d0f4e0f240368a1f004d00b6093830f0ff6124c29f866d0656121a00ac6df000215542cf89cb144a156400787070a9a1ccc40d805100a60aac35984fd0f9a050c365873b001a049c00a81db0f4e0c0c1878487092604143ac4015821a073c3b584868003003c2a687330aaa00542ac802d005e00041d9881b060627bc18586df0d961c1c1e5871700621da43b3810508fa11e451a86b3001a1f4c030873b0bfe0474453403187960c0c2c7881b0b3a0f5c12881d90cde118c26580c102fd000601685590b1e112c018831b010a155440d835306aa1b7c365800f0e0e00cc01f805100021aca019c3b90aaa206c2a68733081e045420683fd0d9611c415f83d708ae1ba412880910ed210942a189ef0e8a1fec3d340318dbe00b436585590896003c2a687330aaa206c18d80330a8201d407f80a3021a00c42a484f70996025439d82bf0ed20332018c58f10360d2c2ce803108c60b2c15381210a1e0c1a019c44b06361b7c007870707ae0edc359803f00030034030807f11fe17cc2f8811f0ea2191400040318d961c1c39d87d307ae1aca017c0150b1e112c00787070aaa206c0e5802f0696167411787c306c60a9402b811d00620b84075888b0636242c39d402f8aaa206c0e58015005a1b2c007854d0e6600cc017822f113600741858042805f15542a68733001e005401686cb0066103c017858f103602142ca835506a6015428685050a1609b439d8a13004e16a401d85410d66016c17a804880ab103c12d854100aa016e04a83b680ab0f5c35986cb08960bd41e5831b00aa1cec26580c101650156383859111a218cc3b6864509220efc48c805b07fd00ce40d858f0036045427c80970b7217e42ca873b00660bd435980498796011e38387170b2202aa019c095090e03fc1db853f08ae096c28585a8805f206c0e5839b08ca0c0c0178095076e103c019852a805f0c0c232881b0396163c1a5859d01de08bc3e18363054a15cc4f582e1079603ac4cf402d8b1e003c2a687330aaa206c089802d039608c404b89ab0392134426f834b0b3a1f0c4b2813104960a944ea828b01a6076c037899e805b155440d854d0e66044c225800f0e0e021436f802f008e27bc1eb86b3009200b4185801d0692014c37a81f307960afc13387170dd201e437182850c1a0fa446040498a9a1ccc2aa881b0e7e167406d830b109a0c6c39d806110a2216c42240478aaa206c2a6873308961e9c18183d7061e2134016831b0d660f2c13f8606805f206c089858f003600bc23287a70606121c016817d0696167406d823f0a86011c3fd8177054d00be00b801b1036044c2c7834907ae167400884df09fa06f42fc805502c6051429a40158a9a1ccc2aa881b002a012418583030692))) (q (q (ReplayFast.packedGroup 6 0x3c0198463013200c4012854b13de0c0c3bd848503ca0022012c3ab014500862318038801f15442318033007600f401c803d006600ec2a8846307b20b541818021001e25b4012813e801f003c1974025875628a2010c02500421f2a01ec3cf006500ee00c855080730f6412f4035832a1d12019c0010e8100c62418481021a0c0c0ac402f8ece0c2c24281eb076d00b62a2846508ce11dc025402b82ba009c4868588803f018447b881e801f01d41cb813b0475002612a83b6800b00043a080050e7600241ec83d5079e0f7438380110e561c5c2c886b3097612cc365873f0e6e1bd400786cf0446004c36f8109068e0aec00585f1051a1c841a681bf00820d541a9812880271cdc38b872b047a0b5c3a285b7145e0a4452381d305d5003e009816480131ccc2578008800b00043a080050aa21ccc1ec8707098212f436582030e7d001600087410956003c00240198002003c3a0401587720a52007c3dd0d660f641ea83cf0e2e003c39f8271002a1b7c00b800b0f3e0a5200bc7170e8a28bc06e401587aa0f741ec83cf001e09c400380750e2e0044231823d00e2056c09a874711c20dec343834501fa044450782590562248c3a2818d0e41003e00884630e6e003c084881900e214a44a5400f88c602b42d1850502a602cc1b98156800f04bc0034005800a1b3c23184ab0d960f641ea83cf07ba1c1c12f84c705aa1cfc185830307660eac007879d00ee14145178015027603e4129810903761d8c290852301d2097200ac07708c6067430e872500d622fc164820909fa158c08d400f8d960f6438383dd0d6600341e7871707aa1cac187832d004a003c09f8725117e1bd4060858f0ac6168c3a28a2f0776193c3ed85e50d360224113400f823a1c5c395813b0dbe084c20d82dd0565001604c873f000a1b2c263800987b21c1a002c113048e21341d98170800315542a6808510361ccc0078707000212ac2ab855b0992130c25b86cb0e7e1cec08980130c3e17e442686df09fa013418180530dea0d541a9835113de091415f81f30d6600443748267050a001416282c7034206dc0b183cb023a04bc38b886f00521b8c30683e90bf605ba002c6df0dea1ba414286230c42183c2fd886f04ae05ac07b808e8003003c383854d0e66155440d80850002001400b801500a60aac00c86cb0012035427e804d003e1cfa004c0190d96005401f8001002e1acc00486df001e1c1c002821f0aba1a0434585f70ea21a2442980110a9a1ccc2aa881b0e7600b402e802a805b1cec359872b03fe01f408e81b7008a218c39f81a10dcd00ae00486df002e1acc10f80050aba1a243a9812b00121b7c00b86b300b200540078707000a087c2ae86890ea61534399855510361234187802a8033005401f800f0e0e0004395800500121b7c00b86b3043e157434585f70d021d4434487530c6e180c2a687330aaa206c042800d0d7600c4041805d00b2039c00c873b0926174c187812500571e9c0cb80f503b5006602e872b0e0e087c2ae86810c8a06943c286890c6e1534399848b005600640fc87990e8900ae383800d028e087c2ae86810ea21a2431b8603057a053444381750bc606c4318838705c9005604280010e56005c35980090dbe003c3838005043e15743408645034a2764345865b0bee1d443c286890c6e180c2a68015005603941c2802f0d960034016873b006200d401982bd029a221c0ba85c2806b1d4406388c3017e01741f380ca80671ccc00c865e80630dbc1b6833e805f153439985551036044c11f86f5106e0ff41db830b06060afc4f786e903e60a14133809a805b001400486df002e1acc10f855d0f561a22015c015010a000439580170d66002436f800f0e0e001410f855d0d0219140d2871713b21a2c32d85f70ea21a243a986370a9a1ccc2aa881b07c6104c1b883e50832027c015873b005a1b2c093849310ca07fa016c6b30e561c1c11f86f5036e03b4119402b8e0e206c23181c500561b2c11f82a300d221ba015c7170d661b7c0a38251003207fc0fd805705060f24503830f0d2d0066245811d0246006200ac08500021cac00b86b300121b7c0078707000a087c2ae86810c8a069438b89d90d16196c2fb86890c6e180c2a687330aaa206c1f1854f02e2041408982bd0d960474093812311321cec00a83710832027c00cc5e30c620b940ee8505014100560b881130d961acc39583e301ca0e1400c86f5002a069c2f585c4803305c40898019076e0c2c181802f08fa1d9c0a8401988c61cac1fe844f03ba187c26584110542226a00bc0090dbe153439985551036014400b8211043a02e40b84017800202141f183d105661c5c2aa881b00a20014395854d0e66157434186810bfa1914487891b002e015c18786f50f4e09044f7889b0cde00bc03a803d076e023413c4017801e000439580050aba1a043228785010a0f4400486df0a9a1ccc46e87450032000404283e30e7e005c1e882b2802f00043958085001e1c1c002855d0d021a2c32d86450d12214c04e838508020f4438b803512350026002800f0e0e0004395854d0e66155440d808500121bd400b873f003e014428986cb04521dfa00fc6f50e561acc0db822b0aba1a2c32d81c707ca083a00bc085001e000400280090dea07dc383872b0a9a1ccc2aa881b0a9e004c36582290aba) (ReplayFast.packedGroup 6 0xf7400682f7046a001c3a280030a8214fc3cd87c306c6006c266849d0ece035c14040018e56001400085cd036a154c30b82f8801b1c1c36f80370022090c1ee8003000e1d142b586e907aa002c1e780050e561b2c359821b001a01843e9873b062e1cfc1598721103e191c325864f0bfa214c2f288130102113413d401187ba001c3a283d500160f3c0e84007800e005c0088013079e0f742668003002a08d42a185410a7e0bdc31481db01b212741d982f2802f000c0088007002a004c19082350ae20f3c2a185410a7e0f7415c82f707aa16ec44d801b059a082402b891f002e0a4c08385cb005d005e00185410a7e00141d883b303b6005c17987170e0e1acc365830f077a0774006831c80370bdc0018015064208d42a185410a7e28f414e83b303b60bcc06c8327027a0c54507802713fa033c16c401788260fcc38d4015847a13640ad401387ba00441e780030a8614fc3838551000e13343e3825f023a0b5417a80030a8614fc2a884cd0f8e1b2c35980050d9e0f542b88a2f002622fc0ee878d0069004e112800d0ae206dc2db85750d3617d430087ef03c2052a008c3dd07aa1cac36f80370836004400980dd0d65004e1ea858f0ae2165c2db886d0ee61b2c2698038802315c41e780030a7e154400384cd07ba1acc008858f12b20f5410885970b6e1cdc38b8a2f003e097a008c3dd0d6615c41e783d5002d001e2b883d5079e001400a4003800a001c01980310056004400986df005200b41e787070e56154411a873b0e2e000c3a28a2f033604744b0877101b2006c14182810522163c43640038aa2002c16b801d0006047411b8074805b0044383803100521cac009855100561b7c01980070e76001439f862700161c8401e8717003a274408e87db06c6195c004827480530f5401940138056004c36f401b83aa082a009c033002606b41cb83990022001c00283d50081005639d82e90e0d004e0198031002600542328029000e00441e7823d046a1b2c00283d50aca158c021802d00360bd435980470e7500b6003803307aa00445168465005213f4016840b007d010e365800b007f1c8401983d50e5600440188007000a1acc39d8717007e00741a9835500be0ffa00dc489022e006c0bc80a5008628b200ac23d046a01d4342832e8027001c0198011079e001400a83d5008a28b41ea873b0e0e1644009404587aa010e00580418e761c1c38b82b3107d007639d87070e2e0acc0cd4015800e00cc00883cf00ea0f5400a84650f4e0c0c42e8333115a0dec1bc84db0abe161451640158066001c1e780750e4a0cbc4a3805714ca005423c845b008100560188007006600441e78725128e247c532805700ea0cbc19883d5000a00041db8041087205541248471057202ec4e9801d0b1e0d8400a87450e360114021870d107e1c9a021c001000e00440198031079e01d41978725128e015c53283b707fa010423889d308720ae42c78331123e055412480bb003a0d8400a8745008a00140218711041a1c72022c6f9041a17ba021c2b90b1e0f540218044802b169c00a8265137d01161ea87450e36210451540438572163c3d485a30e8a1c6c17787b70331010601983d50d961cac01fc0110062001c00286b30e761c1c38b85910d9e00341df88d50c96193c31b85e5067a0e0c17380e08007072c11a854b0676043c001803b83b606cc4cf400380060404100402b805600cc00383d50e7e1cec1ec803b079e064a01dc70700561cfc003873b0066002c1e78717056624c2015c02b006600ec39b86ca807707dc0188033000e001401e83d50e761c5c08483d900161644159883c80730014359873b0436049c412866d0c2a00e2015c005006600ac412866d0c2a049c01886b3043600e60ff8061006f0f3c38b402b800e1cea00aca130afe16041bf401187b200ca007c421053d001e007881b001e001c2668550801f001c0188033099a135c2b2855f09b2134c1ea83cf001e005401b81cd002227bc2b284cd09b204dc1e783d50abe24ec4b6802b095227a42c28327058500ae4f784990a1e05cc015830105521d9c0688588806f0f3c007813707aa152c1d583a9075a07bc3b3826b002213ec1b58375108e1ee200ac033000e133426c8031079e003c2b2813707aa134c01b81cd0646277400a873e806f0f3c0eb403180020f743a04011945e06ea007c17b05ee01d2004c3d513b9001e007803307b20f3c01880070a9201d411d83ad01f207c2003c033001e002401885670b1e008c1ec83dd00220f3c38b83d5000e0ecc01b85bb00721acc36f8a2f103e1f6c34d8034807311cc15682d0806f00c4011873f07b20f74008800b0f36005401b82ed02f500c61ee83cf07aa0f641218235048e042400581d0800f00cc1ec83dd0022003c2b380230b1e1cfc018800700161e6c00a803705d900561e7871707ba0f541ec8014800f003c01980230ace0f542dd800704d60aba003c03307aa0f3c007800900620f6400383dd0022159c01185bb00721c6c15687450b1e1c5c374803b08d2076c2ba83b70d361a641fe87db0bfa0ef413d80ae80771d142a589ef10d205ca01cc02300f500c6004800f0066008c39f85670b1e0f3c38b83d502f604dc2a58a1b039e1ba40bf830f004a1d140b3869b0fb628bc1dd4025879e1c5c1ee83d507b2002c3cd80148013)) (q (ReplayFast.packedGroup 3 0x4439f80090e2e1b3c37a822102da040c147867b0802173c0b5800e8023000c0038745001a00042a884db07ba168c2b3824f0a7e0f5408d84f70022002c1e780050081004628285a307aa14fc3f68993114a2822006c0070e8a00042a883d509c6002c1e78551000a006402040018006001c3a283d500160f3c00280010e861cfc020801509b202d42c7802480030f3c38b800d046a0f7400180070e8a0f5400583cf0a86001400080230b460ae426d801d023a1dc411b803b0c510006003874507aa002c1e782b307ba1b2c3598005000e1d1400583d507ba1c1c41f81df0e761cfc3908355002200240004011879e) (q (ReplayFast.packedGroup 1 0x1b3c11283cf0e2e15441ea872b00161c840028041099a008412c811d03861b7a001c003000e1d14000800d0d961c1c1ea872b00161c842b586e9079e) (ReplayFast.packedGroup 0 0x3307b2001c3a28001001a1b2c00183dd0d66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1538237 : (runProg 6 (evenMask 217) (s1538237,get4 s1538237 0) p1538237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h54 h55 h58 h62 h106 h108 h123 h126 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1538237 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1347 u59 59),Z2333,Z3510⟩,⟨(R Z552 u44 44),(R Z1533 u126 126),(R Z2588 u122 122),Z3858⟩,⟨(R u65 Z834 65),(R u106 Z1724 106),(R (R Z2804 u117 117) u126 126),Z4107⟩,⟨(R u70 Z1102 70),Z2011,Z3247,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1386,Z2392,Z3615⟩,⟨Z622,Z1565,(R Z2641 u123 123),Z3886⟩,⟨Z902,Z1775,Z2887,(R (R Z4138 u62 62) u126 126)⟩,⟨Z1163,(R u121 Z2104 121),Z3284,Z1163⟩⟩,⟨⟨Z424,Z1413,Z2424,Z3690⟩,⟨(R u7 Z694 7),Z1587,Z2663,Z4040⟩,⟨(R Z947 u67 67),(R Z1825 u44 44),(R u121 Z2940 121),(R (R Z4165 u62 62) u126 126)⟩,⟨Z1207,(R (R Z2195 u44 44) u59 59),Z3319,Z1207⟩⟩,⟨⟨Z484,Z1477,Z2485,Z3778⟩,⟨Z746,Z1638,Z2687,Z4076⟩,⟨Z999,(R u70 Z1946 70),Z3096,Z999⟩,⟨(R u58 Z1289 58),(R u108 Z2274 108),Z3386,(R u58 Z1289 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1371 u123 123),(R u106 Z2360 106),Z3545⟩,⟨(R u108 Z566 108),Z1537,(R Z2593 u122 122),Z3862⟩,⟨Z876,(R u106 Z1733 106),Z2839,Z4112⟩,⟨(R u21 (R u7 Z1113 7) 21),(R Z2035 u8 8),(R Z3260 u123 123),(R u21 (R u7 Z1113 7) 21)⟩⟩,⟨⟨Z368,Z1393,Z2399,Z3620⟩,⟨(R u6 Z644 6),Z1570,(R Z2646 u123 123),Z4022⟩,⟨Z913,Z1786,Z2894,Z4144⟩,⟨Z1176,(R u108 (R u106 Z2144 106) 108),Z3298,Z1176⟩⟩,⟨⟨Z453,Z1417,Z2433,Z3719⟩,⟨(R u7 Z706 7),Z1612,Z2667,Z4045⟩,⟨Z961,(R u108 Z1836 108),(R u121 Z2944 121),Z961⟩,⟨(R Z1214 u72 72),(R Z2222 u123 123),Z3333,(R Z1214 u72 72)⟩⟩,⟨⟨Z506,Z1482,(R u121 Z2528 121),Z3789⟩,⟨Z768,(R u37 (R u1 Z1653 1) 37),Z2691,(R (R Z4088 u62 62) u126 126)⟩,⟨Z1003,(R u70 Z1951 70),(R u121 Z3143 121),Z1003⟩,⟨Z1309,(R u37 Z2291 37),Z3413,Z1309⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1375,(R Z2379 u126 126),Z3577⟩,⟨Z596,Z1545,(R (R Z2618 u49 49) u59 59),Z3868⟩,⟨Z884,Z1748,Z2850,Z4126⟩,⟨(R u7 Z1127 7),(R Z2060 u72 72),Z3269,(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z396 65),Z1403,Z2411,Z3651⟩,⟨(R u70 Z668 70),Z1576,Z2652,Z4029⟩,⟨Z929,(R Z1796 u67 67),Z2904,Z4149⟩,⟨(R Z1187 u8 8),(R u108 (R u106 Z2156 106) 108),Z3308,(R Z1187 u8 8)⟩⟩,⟨⟨(R u106 Z463 106),Z1426,(R Z2458 u44 44),Z3735⟩,⟨(R u71 Z721 71),Z1620,Z2677,Z4063⟩,⟨Z978,(R u53 (R u37 Z1860 37) 53),(R u58 (R u57 Z2955 57) 58),Z978⟩,⟨(R u121 Z1252 121),(R u108 (R u106 Z2253 106) 108),Z3341,(R u121 Z1252 121)⟩⟩,⟨⟨Z519,Z1512,Z2568,Z3826⟩,⟨(R Z787 u72 72),(R u65 Z1682 65),Z2697,Z4094⟩,⟨(R u21 (R Z1025 u5 5) 21),(R u37 (R u7 Z1973 7) 37),Z3211,(R u21 (R Z1025 u5 5) 21)⟩,⟨(R Z1319 u122 122),(R Z2323 u101 101),Z3432,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1382,Z2386,Z3596⟩,⟨Z612,Z1550,Z2626,Z3882⟩,⟨(R Z894 u66 66),Z1754,(R (R Z2880 u54 54) u55 55),Z4131⟩,⟨(R u71 Z1153 71),(R u121 (R u106 Z2096 106) 121),Z3274,(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z411 65),Z1407,Z2419,Z3658⟩,⟨(R u70 Z676 70),Z1582,Z2656,Z4035⟩,⟨Z937,Z1806,Z2909,Z4155⟩,⟨Z1198,Z2170,(R Z3313 u126 126),Z1198⟩⟩,⟨⟨Z477,Z1457,(R u108 Z2466 108),Z3761⟩,⟨(R u71 Z729 71),Z1634,Z2682,Z4069⟩,⟨Z986,Z1905,(R u58 Z3065 58),Z986⟩,⟨(R u121 Z1260 121),(R u108 (R u106 Z2263 106) 108),Z3380,(R u121 Z1260 121)⟩⟩,⟨⟨(R Z525 u67 67),(R Z1529 u126 126),Z2577,Z3831⟩,⟨(R u65 Z821 65),(R (R Z1718 u2 2) u42 42),Z2792,Z4103⟩,⟨(R u70 Z1095 70),(R u71 Z2002 71),(R (R Z3234 u59 59) u61 61),(R u70 Z1095 70)⟩,⟨Z1339,(R Z2327 u101 101),Z3439,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1354,(R u106 Z2356 106),Z3512⟩,⟨(R Z553 u44 44),Z1534,(R Z2589 u122 122),Z3859⟩,⟨(R Z840 u85 85),(R u106 Z1727 106),(R Z2805 u126 126),Z4109⟩,⟨(R u70 Z1103 70),Z2016,Z3257,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1387,Z2393,Z3616⟩,⟨Z625,Z1566,(R Z2642 u123 123),Z4015⟩,⟨Z903,Z1778,Z2889,Z4139⟩,⟨Z1170,(R u121 Z2106 121),Z3295,Z1170⟩⟩,⟨⟨(R (R Z446 u2 2) u42 42),Z1414,Z2425,Z3696⟩,⟨(R u7 Z700 7),Z1595,Z2664,Z4041⟩,⟨(R Z949 u67 67),(R u108 Z1827 108),(R u121 Z2941 121),Z4166⟩,⟨(R Z1210 u72 72),(R u108 Z2201 108),Z3320,(R Z1210 u72 72)⟩⟩,⟨⟨(R Z495 u3 3),(R Z1479 u85 85),(R u121 Z2516 121),Z3784⟩,⟨Z749,Z1639,Z2688,Z4077⟩,⟨Z1000,(R u70 Z1947 70),(R u108 Z3097 108),Z1000⟩,⟨Z1297,Z2276,Z3390,Z1297⟩⟩⟩,⟨⟨⟨Z141,(R Z1372 u123 123),(R u106 Z2362 106),Z3572⟩,⟨Z574,Z1538,Z2594,Z3863⟩,⟨Z878,(R u106 Z1736 106),Z2840,Z4123⟩,⟨(R u7 Z1116 7),Z2045,(R Z3262 u123 123),(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z370 1),Z1394,Z2401,Z3632⟩,⟨(R u70 Z661 70),Z1572,Z2647,Z4023⟩,⟨Z916,Z1789,Z2896,(R (R Z4145 u62 62) u126 126)⟩,⟨Z1178,(R u108 (R u106 Z2145 106) 108),Z3299,Z1178⟩⟩,⟨⟨(R u106 Z454 106),Z1418,Z2435,Z3721⟩,⟨Z709,Z1615,Z2674,(R (R Z4046 u62 62) u126 126)⟩,⟨Z975,Z1837,(R (R (R u121 Z2945 121) u122 122) u123 123),Z975⟩,⟨(R u121 Z1246 121),(R u108 (R u106 Z2250 106) 108),Z3335,(R u121 Z1246 121)⟩⟩,⟨⟨Z512,Z1508,(R u121 Z2529 121),Z3791⟩,⟨Z775,(R u65 Z1670 65),Z2693,Z4089⟩,⟨(R u53 (R u21 Z1013 21) 53),(R Z1952 u101 101),(R u121 Z3144 121),(R u53 (R u21 Z1013 21) 53)⟩,⟨Z1312,(R (R Z2299 u41 41) u61 61),Z3415,Z1312⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1378,Z2382,Z3578⟩,⟨Z599,Z1546,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z886,Z1749,(R Z2855 u117 117),Z4128⟩,⟨(R u71 Z1142 71),(R Z2062 u72 72),Z3270,(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1404,Z2412,Z3652⟩,⟨(R u70 Z670 70),Z1578,Z2653,(R (R Z4030 u62 62) u126 126)⟩,⟨Z931,(R Z1797 u67 67),Z2906,(R (R Z4151 u62 62) u126 126)⟩,⟨Z1193,(R u108 (R u106 Z2158 106) 108),Z3310,Z1193⟩⟩,⟨⟨(R u106 Z466 106),Z1427,(R Z2460 u44 44),Z3758⟩,⟨(R u71 Z723 71),Z1622,Z2678,Z4064⟩,⟨Z979,(R u53 (R u37 Z1866 37) 53),(R (R u58 (R Z2972 u42 42) 58) u62 62),Z979⟩,⟨(R u121 Z1255 121),(R u108 (R u106 Z2260 106) 108),Z3372,(R u121 Z1255 121)⟩⟩,⟨⟨(R Z521 u67 67),Z1513,Z2570,Z3828⟩,⟨(R Z791 u72 72),(R Z1687 u101 101),Z2698,Z4099⟩,⟨(R u21 (R u6 Z1060 6) 21),(R u71 Z1991 71),Z3221,(R u21 (R u6 Z1060 6) 21)⟩,⟨(R Z1320 u122 122),(R Z2324 u101 101),Z3433,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1383,Z2388,Z3610⟩,⟨Z613,Z1555,Z2627,Z3883⟩,⟨(R Z895 u66 66),Z1760,(R (R Z2881 u54 54) u55 55),Z4132⟩,⟨(R u71 Z1155 71),(R u121 (R u106 Z2098 106) 121),Z3281,(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z412 65),Z1408,Z2420,Z3661⟩,⟨(R u70 Z679 70),Z1583,Z2657,Z4036⟩,⟨Z939,(R Z1820 u44 44),Z2910,(R (R Z4156 u62 62) u126 126)⟩,⟨Z1200,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3314 u126 126),Z1200⟩⟩,⟨⟨Z478,Z1460,(R u108 Z2467 108),Z3762⟩,⟨(R u71 Z730 71),Z1635,Z2684,Z4070⟩,⟨Z990,(R u37 (R u6 Z1909 6) 37),(R u58 Z3067 58),Z990⟩,⟨(R u121 Z1261 121),(R u108 (R u106 Z2264 106) 108),Z3382,(R u121 Z1261 121)⟩⟩,⟨⟨(R Z526 u67 67),(R Z1530 u126 126),Z2579,Z3832⟩,⟨(R u65 Z826 65),Z1720,(R (R Z2800 u117 117) u126 126),Z4104⟩,⟨(R u70 Z1097 70),(R u71 Z2003 71),(R (R (R Z3237 u55 55) u59 59) u61 61),(R u70 Z1097 70)⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z2328 u101 101),Z3460,(R (R Z1344 u25 25) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1359,Z2357,Z3515⟩,⟨(R u108 Z563 108),Z1535,(R Z2591 u122 122),Z3860⟩,⟨Z845,(R u106 Z1730 106),Z2837,Z4110⟩,⟨(R Z1105 u85 85),Z2022,(R Z3258 u123 123),(R Z1105 u85 85)⟩⟩,⟨⟨(R u71 Z313 71),Z1389,Z2394,Z3618⟩,⟨(R Z627 u69 69),Z1567,(R Z2644 u123 123),Z4017⟩,⟨Z905,Z1783,Z2890,Z4140⟩,⟨Z1172,(R u121 Z2107 121),Z3296,Z1172⟩⟩,⟨⟨Z450,Z1415,Z2427,Z3716⟩,⟨(R u7 Z703 7),Z1609,Z2665,Z4042⟩,⟨(R Z950 u67 67),Z1828,(R u121 Z2942 121),(R (R Z4167 u62 62) u126 126)⟩,⟨(R Z1212 u72 72),(R u108 Z2203 108),Z3321,(R Z1212 u72 72)⟩⟩,⟨⟨(R Z500 u3 3),(R Z1480 u85 85),(R u121 Z2522 121),Z3786⟩,⟨Z752,(R u1 Z1644 1),Z2689,Z4083⟩,⟨Z1001,(R u70 Z1949 70),(R u108 Z3098 108),Z1001⟩,⟨Z1303,(R u37 Z2278 37),Z3403,Z1303⟩⟩⟩,⟨⟨⟨Z161,(R Z1373 u123 123),(R u106 Z2366 106),Z3574⟩,⟨Z580,Z1540,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3864⟩,⟨Z880,(R Z1742 u66 66),Z2841,Z4124⟩,⟨(R u7 Z1118 7),Z2051,(R Z3263 u123 123),(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z373 1),Z1395,Z2409,Z3633⟩,⟨(R u70 Z664 70),Z1573,Z2648,Z4024⟩,⟨Z926,(R Z1794 u67 67),Z2902,Z4146⟩,⟨Z1181,(R u108 (R u106 Z2147 106) 108),Z3300,Z1181⟩⟩,⟨⟨(R u106 Z457 106),Z1419,Z2451,Z3722⟩,⟨(R u71 Z714 71),Z1617,Z2675,Z4047⟩,⟨Z976,(R u108 Z1839 108),(R u58 (R u57 Z2948 57) 58),Z976⟩,⟨(R u121 Z1249 121),(R u108 (R u106 Z2251 106) 108),Z3337,(R u121 Z1249 121)⟩⟩,⟨⟨Z513,Z1509,(R Z2537 u117 117),Z3792⟩,⟨Z777,(R u65 Z1676 65),Z2694,Z4092⟩,⟨(R u53 (R u21 Z1019 21) 53),(R u37 (R u7 Z1962 7) 37),(R u121 Z3150 121),(R u53 (R u21 Z1019 21) 53)⟩,⟨(R Z1317 u122 122),Z2306,Z3422,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1380,Z2383,Z3579⟩,⟨Z607,Z1547,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3880⟩,⟨Z889,Z1751,(R Z2856 u117 117),Z4129⟩,⟨(R u71 Z1144 71),(R Z2063 u72 72),Z3271,(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z402 65),Z1405,Z2416,Z3654⟩,⟨(R u70 Z673 70),Z1579,Z2654,Z4031⟩,⟨Z933,(R Z1798 u67 67),Z2907,Z4152⟩,⟨Z1194,(R u106 Z2161 106),(R Z3311 u126 126),Z1194⟩⟩,⟨⟨(R Z468 u66 66),Z1428,(R Z2461 u44 44),Z3759⟩,⟨(R u71 Z726 71),Z1627,Z2680,Z4067⟩,⟨Z981,(R u53 (R u37 Z1869 37) 53),Z3052,Z981⟩,⟨(R u121 Z1257 121),(R u108 (R u106 Z2261 106) 108),Z3373,(R u121 Z1257 121)⟩⟩,⟨⟨(R Z522 u67 67),Z1518,Z2571,Z3829⟩,⟨Z792,Z1693,Z2699,(R (R Z4100 u62 62) u126 126)⟩,⟨(R u6 Z1069 6),(R u71 Z1993 71),(R (R (R Z3232 u55 55) u59 59) u61 61),(R u6 Z1069 6)⟩,⟨(R Z1321 u122 122),Z2325,Z3434,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1384,Z2389,Z3613⟩,⟨Z616,Z1563,Z2630,Z3884⟩,⟨Z898,Z1763,(R Z2884 u55 55),Z4134⟩,⟨(R u71 Z1156 71),(R u121 (R u106 Z2100 106) 121),Z3282,(R u71 Z1156 71)⟩⟩,⟨⟨Z417,Z1410,Z2421,Z3670⟩,⟨Z682,Z1584,Z2659,Z4038⟩,⟨Z942,(R Z1823 u44 44),Z2911,Z4162⟩,⟨Z1202,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3316 u126 126),Z1202⟩⟩,⟨⟨Z480,Z1466,(R u108 Z2468 108),Z3763⟩,⟨(R u71 Z732 71),Z1636,Z2685,Z4074⟩,⟨Z995,(R u37 (R u6 Z1912 6) 37),(R (R Z3077 u44 44) u59 59),Z995⟩,⟨Z1263,(R u108 (R u106 Z2265 106) 108),Z3384,Z1263⟩⟩,⟨⟨(R Z550 u44 44),(R Z1531 u126 126),Z2583,Z3847⟩,⟨(R u65 Z828 65),(R u106 Z1721 106),(R (R Z2801 u117 117) u126 126),Z4105⟩,⟨(R u70 Z1099 70),(R u71 Z2004 71),Z3245,(R u70 Z1099 70)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2329,Z3463,(R (R Z1345 u25 25) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1370 u123 123),Z2359,Z3525⟩,⟨Z564,Z1536,(R Z2592 u122 122),Z3861⟩,⟨Z873,Z1731,Z2838,(R (R Z4111 u62 62) u126 126)⟩,⟨Z1110,Z2028,(R Z3259 u123 123),Z1110⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1392,Z2395,Z3619⟩,⟨Z633,Z1569,(R Z2645 u123 123),Z4019⟩,⟨Z907,Z1784,Z2891,Z4141⟩,⟨Z1174,(R u121 Z2109 121),Z3297,Z1174⟩⟩,⟨⟨(R u106 Z451 106),Z1416,Z2430,Z3718⟩,⟨(R u7 Z704 7),Z1610,Z2666,Z4044⟩,⟨Z951,(R u108 Z1833 108),(R u121 Z2943 121),Z951⟩,⟨(R Z1213 u72 72),(R u108 Z2205 108),Z3328,(R Z1213 u72 72)⟩⟩,⟨⟨Z503,Z1481,(R u121 Z2523 121),Z3787⟩,⟨Z758,(R u37 (R u1 Z1647 1) 37),Z2690,Z4087⟩,⟨Z1002,(R u70 Z1950 70),(R (R Z3100 u122 122) u123 123),Z1002⟩,⟨Z1306,(R u37 Z2285 37),Z3412,Z1306⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1374 u123 123),(R u106 Z2368 106),Z3575⟩,⟨Z590,Z1541,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3866⟩,⟨Z882,Z1746,Z2849,Z4125⟩,⟨(R u21 (R u7 Z1124 7) 21),(R Z2059 u72 72),Z3264,(R u21 (R u7 Z1124 7) 21)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1402,Z2410,Z3637⟩,⟨(R u70 Z667 70),Z1575,Z2650,Z4028⟩,⟨Z928,(R Z1795 u67 67),Z2903,Z4147⟩,⟨(R Z1186 u8 8),(R u108 (R u106 Z2154 106) 108),Z3307,(R Z1186 u8 8)⟩⟩,⟨⟨Z459,Z1422,(R Z2456 u44 44),Z3724⟩,⟨(R u71 Z717 71),Z1618,Z2676,(R (R Z4061 u62 62) u126 126)⟩,⟨Z977,Z1848,(R u58 (R u57 Z2950 57) 58),Z977⟩,⟨(R u121 Z1251 121),(R u108 (R u106 Z2252 106) 108),Z3339,(R u121 Z1251 121)⟩⟩,⟨⟨Z516,Z1510,(R (R Z2564 u49 49) u54 54),Z3823⟩,⟨Z784,(R u65 Z1681 65),Z2696,Z4093⟩,⟨(R u53 (R u21 Z1022 21) 53),(R u37 (R u7 Z1971 7) 37),(R (R Z3155 u117 117) u126 126),(R u53 (R u21 Z1022 21) 53)⟩,⟨(R Z1318 u122 122),Z2318,Z3427,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1381,Z2385,Z3591⟩,⟨Z610,Z1549,Z2621,Z3881⟩,⟨(R Z892 u66 66),Z1752,Z2859,(R (R Z4130 u62 62) u126 126)⟩,⟨(R u71 Z1146 71),(R u121 (R u106 Z2093 106) 121),Z3272,(R u71 Z1146 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1406,Z2418,Z3656⟩,⟨(R u70 Z674 70),Z1581,Z2655,Z4033⟩,⟨Z935,Z1799,Z2908,Z4154⟩,⟨Z1196,(R (R u106 Z2168 106) u122 122),(R Z3312 u126 126),Z1196⟩⟩,⟨⟨Z474,(R (R Z1451 u25 25) u61 61),(R u108 Z2462 108),Z3760⟩,⟨(R u71 Z727 71),Z1628,Z2681,Z4068⟩,⟨Z982,(R u37 (R Z1874 u5 5) 37),(R u58 Z3063 58),Z982⟩,⟨(R u121 Z1258 121),(R u108 (R u106 Z2262 106) 108),Z3375,(R u121 Z1258 121)⟩⟩,⟨⟨(R Z524 u67 67),Z1519,Z2573,Z3830⟩,⟨(R u21 (R u1 Z804 1) 21),(R (R Z1715 u2 2) u42 42),Z2791,Z4101⟩,⟨(R u6 Z1074 6),(R u71 Z1994 71),(R (R (R Z3233 u55 55) u59 59) u61 61),(R u6 Z1074 6)⟩,⟨Z1322,(R Z2326 u101 101),Z3437,Z1322⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1385,Z2390,Z3614⟩,⟨Z619,Z1564,Z2639,Z3885⟩,⟨Z900,(R Z1772 u3 3),(R Z2885 u54 54),Z4137⟩,⟨(R Z1158 u85 85),(R u121 Z2102 121),Z3283,(R Z1158 u85 85)⟩⟩,⟨⟨Z421,Z1412,Z2422,Z3689⟩,⟨(R u7 Z691 7),Z1586,Z2660,Z4039⟩,⟨(R Z945 u67 67),(R Z1824 u44 44),(R u121 Z2939 121),(R (R Z4163 u62 62) u126 126)⟩,⟨Z1204,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3317,Z1204⟩⟩,⟨⟨Z481,(R Z1476 u85 85),(R u108 Z2479 108),Z3775⟩,⟨Z735,Z1637,Z2686,(R (R Z4075 u62 62) u126 126)⟩,⟨Z998,(R u70 Z1944 70),(R u108 Z3095 108),Z998⟩,⟨Z1269,(R u108 Z2269 108),Z3385,Z1269⟩⟩,⟨⟨(R Z551 u44 44),(R Z1532 u126 126),Z2586,Z3854⟩,⟨(R u65 Z832 65),Z1722,(R (R Z2803 u117 117) u126 126),Z4106⟩,⟨(R u70 Z1100 70),(R Z2005 u101 101),Z3246,(R u70 Z1100 70)⟩,⟨(R (R Z1346 u25 25) u59 59),Z2331,Z3508,(R (R Z1346 u25 25) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1538237 ok1538237)
