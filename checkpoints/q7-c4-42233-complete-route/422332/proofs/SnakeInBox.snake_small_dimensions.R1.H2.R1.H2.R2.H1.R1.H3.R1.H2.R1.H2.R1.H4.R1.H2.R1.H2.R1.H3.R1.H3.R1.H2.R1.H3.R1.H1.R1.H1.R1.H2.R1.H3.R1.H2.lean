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
private def s1543322 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14630821978) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 8486466157489704943750) (lf 1080995317645164718)) (node (node (lf 1187977) (lf 1867921) (lf 1187977) (lf 1187977)) (lf 12550840499) (lf 14698569923) (lf 1153061709118423230)) (node (node (lf 1269787) (lf 15302344762) (lf 1269787) (lf 1269787)) (lf 9150449853405299277976) (lf 14832853149) (lf 3277083)) (node (lf 1335331) (lf 9371810785588483047582) (lf 1044961022799544484) (lf 3440987))) (node (node (node (lf 1122437) (lf 11274616839) (lf 1122437) (lf 1122437)) (lf 401453) (lf 6107553859) (lf 141303419347177)) (node (node (lf 15944596496403) (lf 119856968712216) (lf 15944596496403) (lf 15944596496403)) (lf 101716973625493) (lf 188022327394326) (lf 141304358969537)) (node (node (lf 981871590655615122) (lf 123158724870216) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124077) (lf 105785658223678075989245982) (lf 3211569)) (node (lf 125906229436579) (lf 7121298999747529801888) (lf 1071984270166999238) (lf 3506535))) (node (node (node (lf 237585) (lf 15033491552) (lf 237585) (lf 237585)) (lf 4228243495) (lf 1062970472298815684) (lf 1859795)) (node (node (lf 47830433718291) (lf 126455112319016) (lf 47830433718291) (lf 47830433718291)) (lf 105015642841255) (lf 1843353) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 131956025983066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 9371954918371161194654) (lf 3375425)) (node (lf 56628540203047) (lf 1459208065340948484) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 1474705) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91880723694654925561987088) (lf 62127843418185) (lf 208915799965756)) (node (node (lf 7896026202252887867526) (lf 102266795671606) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719529) (lf 1126021967399051474) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 15369789603) (lf 3490121)) (node (lf 8486322024707295297670) (lf 56630687899719) (lf 9150666052579047833768) (lf 10200743941)))) (node (node (node (node (lf 1204359) (lf 1867909) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 12101424440460528091144) (lf 1657395039200673872)) (node (node (lf 1204243) (lf 16107315312) (lf 1204243) (lf 1204243)) (lf 12282388643) (lf 1728661) (lf 8658083953)) (node (node (lf 50031738707987) (lf 139650460008506) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648923) (lf 1826911) (lf 3277089)) (node (lf 11208532131) (lf 96716463925156082222497824) (lf 196819561537606) (lf 3342687))) (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 11879686309) (lf 1679437) (lf 141303419314385)) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (lf 828761849185206420) (lf 14967038103) (lf 141303956250849)) (node (node (lf 4093878299) (lf 16644636744) (lf 4093878299) (lf 4093878299)) (lf 11658630518499585654812) (lf 123710025195679) (lf 3473719)) (node (lf 125906229502117) (lf 9445602264933327044768) (lf 1071983720075411622) (lf 3408241))) (node (node (node (lf 1286289) (lf 15436144742) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 6375989319) (lf 17249018089)) (node (node (lf 47830836371475) (lf 12215287862) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 16711950537) (lf 3482023)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 69823350956087) (lf 12987084341976450695248) (lf 3506497)) (node (lf 127004935774371) (lf 13758931139) (lf 132506789388489) (lf 3539325))) (node (node (node (lf 1302663) (lf 12483436602) (lf 1302663) (lf 1302663)) (lf 106114751783081) (lf 132506252353743) (lf 1720445434923302974)) (node (node (lf 18143619768329) (lf 119858981978166) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297241) (lf 1126020867820241050) (lf 3178773)) (node (lf 53330676293663) (lf 140200686117023) (lf 130307766132963) (lf 3244363)) (node (lf 57728185999399) (lf 98531217821735768159698950) (lf 131957302001868) (lf 1474565)))) (node (node (node (node (lf 1597587) (lf 16107217008) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 13490512069) (lf 13577380161131920359472)) (node (node (lf 10134659219) (lf 17046839422) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 1613973) (lf 70927023743041)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029082) (lf 69825498701911) (lf 3375401)) (node (lf 15235080355) (lf 96718788228421268019740704) (lf 196819494158374) (lf 3473761))) (node (node (node (lf 1122439) (lf 12886007872) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 5436448837) (lf 9445818464107210014896)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973103861798) (lf 1843415) (lf 1157564758855909568)) (node (node (lf 12684861595) (lf 15302574166) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 140202699612375) (lf 3391803)) (node (lf 8412526040113556504708) (lf 565315) (lf 57731273269289) (lf 3506545))) (node (node (node (lf 1417373) (lf 2031751) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 14966972615) (lf 140754200363192)) (node (node (lf 100615582834835) (lf 14362771542) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 1794139) (lf 3178765)) (node (node (lf 10805829783) (lf 15436906598) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 15101321425) (lf 3195205)) (node (lf 100617059360931) (lf 15369576645) (lf 128108474212521) (lf 3441023))) (node (node (node (lf 1695903) (lf 13422960712) (lf 1695903) (lf 1695903)) (lf 132503030833321) (lf 8855446076609906933904) (lf 141304358985967)) (node (node (lf 10330428900450345598996) (lf 131953610063926) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973658265) (lf 53332555816989) (lf 3326231)) (node (lf 53330676293657) (lf 140200551866543) (lf 130307497681061) (lf 3359063)) (node (lf 89464347826474012186542088) (lf 118211393151171) (lf 1080994217999302828) (lf 12482723845)))) (node (node (node (node (lf 73733) (lf 17046741118) (lf 73733) (lf 73733)) (lf 483375) (lf 128107132035269) (lf 141303419363561)) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (lf 103915996995733) (lf 52232641372183) (lf 8657838145)) (node (node (lf 120407194820755) (lf 16644571200) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 69825364451415) (lf 3506473)) (node (lf 95119098552483) (lf 106115691389105) (lf 131407277777095) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 14362402902) (lf 40134926082057) (lf 40134926082057)) (lf 401455) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 6641530511650192507012) (lf 117659019165736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036613654) (lf 16711950551) (lf 3162371)) (node (node (lf 14832378013) (lf 139652339056726) (lf 14832378013) (lf 14832378013)) (lf 864795044787683500) (lf 140202699579599) (lf 3522875)) (node (lf 30239724216359) (lf 14161600707) (lf 128108608659657) (lf 3187075))) (node (node (node (lf 253969) (lf 10201735192) (lf 253969) (lf 253969)) (lf 35737416605737) (lf 1712209) (lf 139654822838458)) (node (node (lf 118209782145171) (lf 15436513382) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 1558297154291458074) (lf 3326221)) (node (node (lf 14966579355) (lf 131956831289446) (lf 14966579355) (lf 14966579355)) (lf 96114251527134608588390430) (lf 15101206689) (lf 3342663)) (node (lf 6715398561535624495238) (lf 47833655337027) (lf 9150666052579048063176) (lf 1105925))) (node (node (node (lf 139273) (lf 14630920282) (lf 139273) (lf 139273)) (lf 8855234388183685070992) (lf 1728707) (lf 141304358756543)) (node (node (lf 12416393367) (lf 109963645616186) (lf 12416393367) (lf 12416393367)) (lf 136902151184553) (lf 15101305051) (lf 3473689)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 128108474179749) (lf 3490135)) (node (lf 101716168335525) (lf 7896134315035445444742) (lf 140203907735759) (lf 13422362629))))) (node (node (node (node (node (lf 1204357) (lf 15033171973) (lf 1204357) (lf 1204357)) (lf 128105521225897) (lf 1646665) (lf 1144046262788145326)) (node (node (lf 1319057) (lf 15435874321) (lf 1319057) (lf 1319057)) (lf 12148170915) (lf 14698569875) (lf 1153061708313116862)) (node (node (lf 32437673631771) (lf 126456320278586) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 15101305037) (lf 3440927)) (node (lf 2617548835) (lf 9371806279240076607646) (lf 1062975421309026468) (lf 3490139))) (node (node (node (lf 1220741) (lf 11275395112) (lf 1220741) (lf 1220741)) (lf 3288703013) (lf 745551) (lf 132507057856721)) (node (node (lf 1243008891726479364) (lf 123155503644696) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 103915996881045) (lf 1540282755446259734) (lf 141304358904033)) (node (node (lf 981886983952629915) (lf 15302459464) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124061) (lf 123710025195735) (lf 3359031)) (node (lf 99517413531813) (lf 9445602264933595545776) (lf 1071984270166999206) (lf 3539303))) (node (node (node (lf 368657) (lf 1867783) (lf 368657) (lf 368657)) (lf 11879702695) (lf 1695823) (lf 1859763)) (node (node (lf 30238650343447) (lf 131952670539816) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 2040009) (lf 3326211)) (node (node (lf 1302559) (lf 16644784218) (lf 1302559) (lf 1302559)) (lf 35738356244527) (lf 9371954918370892693662) (lf 3408193)) (node (lf 88859811084653856798556166) (lf 112713432342723) (lf 136904835915977) (lf 3441021))) (node (node (node (lf 1302673) (lf 12214255633) (lf 1302673) (lf 1302673)) (lf 91882494582086001678942224) (lf 62128917192781) (lf 2089087)) (node (node (lf 7896026205551489900678) (lf 105565330604086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719513) (lf 999920078253867162) (lf 3326223)) (node (node (lf 1318945) (lf 17047683198) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 15504007363) (lf 3539273)) (node (lf 1384489) (lf 56630687883331) (lf 9150666052578913616040) (lf 10201636888)))) (node (node (node (node (lf 1335431) (lf 15435874309) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 12101532526851584983048) (lf 1657395039200673840)) (node (node (lf 1543675923) (lf 2031633) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 14161584277) (lf 8658083937)) (node (node (lf 10404368998033204142098) (lf 109964048269376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911276699) (lf 53332690034775) (lf 3178789)) (node (lf 12013838499) (lf 96718788228421268288241712) (lf 196819561537574) (lf 3375457))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 12685025453) (lf 663629) (lf 141303419314353)) (node (node (lf 99516339626131) (lf 16644243480) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 14430036119) (lf 141303956250817)) (node (node (lf 2214830101) (lf 139651399532616) (lf 2214830101) (lf 2214830101)) (lf 106115557187765) (lf 140202833862863) (lf 3506487)) (node (lf 6641602578041397330052) (lf 9445602263833815416992) (lf 1908841) (lf 3441009))) (node (node (node (lf 1417361) (lf 16107044871) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 14027448519) (lf 141303956185273)) (node (node (lf 47832446984211) (lf 12483723322) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 16711950489) (lf 3514795)) (node (node (lf 6375858207) (lf 131956428636256) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 12987084341976450695200) (lf 3522881)) (node (lf 100617059377319) (lf 15369543875) (lf 132506789388457) (lf 3359103))) (node (node (node (lf 1433735) (lf 12885426193) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 132506252353741) (lf 1720445434923302974)) (node (node (lf 31338296188951) (lf 123157516910646) (lf 31338296188951) (lf 31338296188951)) (lf 106115288703145) (lf 1126021967331868826) (lf 3227925)) (node (lf 35736342732825) (lf 105015911309487) (lf 128108474425541) (lf 3342667)) (node (lf 57727112241161) (lf 118210990497987) (lf 131957302001836) (lf 1474693)))) (node (node (node (node (lf 1597603) (lf 2031621) (lf 1597603) (lf 1597603)) (lf 385069) (lf 128106595147973) (lf 13577380161131920359472)) (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 103916265447603) (lf 14832672917) (lf 70927023611969)) (node (node (lf 120407060603027) (lf 15302393920) (lf 120407060603027) (lf 120407060603027)) (lf 1126004373065261210) (lf 53332690001951) (lf 3408169)) (node (lf 1017911383462019235) (lf 96718788228420168508112928) (lf 131407277777123) (lf 3490145))) (node (node (node (lf 1237127) (lf 13422362631) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 6241755205) (lf 8892402629997261095088)) (node (node (lf 10537345173) (lf 102265856147496) (lf 10537345173) (lf 10537345173)) (lf 1396149973103861782) (lf 1761481) (lf 1157564758855778496)) (node (node (lf 14832345243) (lf 126458199326806) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 122610245099679) (lf 3440955)) (node (lf 1368103) (lf 581699) (lf 62129453998121) (lf 3539313))) (node (node (node (lf 1679517) (lf 17046683655) (lf 1679517) (lf 1679517)) (lf 35737416622121) (lf 16040714439) (lf 17114816731)) (node (node (lf 118209782161559) (lf 14631207002) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558553) (lf 6376104027) (lf 3195149)) (node (node (lf 14966595743) (lf 16107995248) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 17248821471) (lf 3227973)) (node (lf 127005338427555) (lf 15369609413) (lf 136905372803273) (lf 3473791))) (node (node (node (lf 1695919) (lf 14362001425) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 8855446076609772716176) (lf 141304358985919)) (node (node (lf 10330428896601853558792) (lf 16644489270) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614280873) (lf 6241869853) (lf 3375385)) (node (lf 87045020344130017658339344) (lf 140200551866527) (lf 125909316706469) (lf 3408215)) (node (lf 89464347826477860678582280) (lf 127007486173379) (lf 140203907735783) (lf 12483338298)))) (node (node (node (node (lf 172037) (lf 1187975) (lf 172037) (lf 172037)) (lf 483363) (lf 15638012101) (lf 132507192074449)) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (lf 99517816152213) (lf 188022797295686) (lf 70926084087873)) (node (node (lf 120409073901723) (lf 139650862661696) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026797) (lf 52232909938719) (lf 3522857)) (node (lf 99517145063587) (lf 141300197744825) (lf 131407277777063) (lf 3408231))) (node (node (node (lf 6198790635083801870468) (lf 14630469639) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 14832738501) (lf 2056419)) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 16711868617) (lf 3187075)) (node (node (lf 12684861589) (lf 123159932829786) (lf 12684861589) (lf 12684861589)) (lf 864795044787683484) (lf 140202699579551) (lf 3277117)) (node (lf 56628003282983) (lf 15235342531) (lf 128108608659625) (lf 3219847))) (node (node (node (lf 385041) (lf 11274616849) (lf 385041) (lf 385041)) (lf 62125695672361) (lf 62127843434569) (lf 1056861)) (node (node (lf 118209782210711) (lf 16107602032) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 138003676373211) (lf 3162383)) (node (node (lf 12819095703) (lf 16644882534) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 9445746397716005126304) (lf 3375433)) (node (lf 8486285992611741450374) (lf 56629748359235) (lf 9150666052579048063144) (lf 1106053))) (node (node (node (lf 270353) (lf 15033171985) (lf 270353) (lf 270353)) (lf 8855301943827497320592) (lf 1728659) (lf 140203773386943)) (node (node (lf 88520954912905) (lf 117660227125306) (lf 88520954912905) (lf 88520954912905)) (lf 7084382990303170461848) (lf 123709890977997) (lf 3490073)) (node (lf 123708011454621) (lf 9371810785588751548590) (lf 130307497435301) (lf 3539287)) (node (lf 128104447402149) (lf 8486430125394151096454) (lf 140203907735727) (lf 13422862408))))) (node (node (node (node (node (lf 1335429) (lf 15033475168) (lf 1335429) (lf 1335429)) (lf 128104984289417) (lf 57729796874311) (lf 1144045712428351662)) (node (node (lf 1450129) (lf 15436226662) (lf 1450129) (lf 1450129)) (lf 12148170899) (lf 1810643) (lf 1148555359906676926)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371881811994) (lf 15101304989) (lf 3522847)) (node (lf 303139) (lf 1581121) (lf 1062977070777794724) (lf 3539291))) (node (node (node (lf 1351813) (lf 1474567) (lf 1351813) (lf 1351813)) (lf 4094042157) (lf 745539) (lf 132507057856689)) (node (node (lf 1243008891927830532) (lf 15302066200) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 846777897163571364) (lf 1540282755446259734) (lf 141304358904001)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (lf 4362575917) (lf 123710025195727) (lf 3408183)) (node (lf 125905692598437) (lf 9445602264933595545760) (lf 1044962122311188646) (lf 3285391))) (node (node (node (lf 630801) (lf 1867911) (lf 630801) (lf 630801)) (lf 12819243183) (lf 663631) (lf 1728691)) (node (node (lf 47830836387863) (lf 16644374568) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552530086) (lf 1646745) (lf 3350935)) (node (node (lf 4228128799) (lf 139652607492186) (lf 4228128799) (lf 4228128799)) (lf 35738356244511) (lf 9371950412022486253726) (lf 3440961)) (node (lf 88859811120685952352403462) (lf 13490495683) (lf 136904835915945) (lf 3473789))) (node (node (node (lf 1433745) (lf 12215001142) (lf 1433745) (lf 1433745)) (lf 91882494649641645491191824) (lf 62128917192777) (lf 210015311880286)) (node (node (lf 7896026205551422750854) (lf 109963377180726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184567) (lf 9224371956933029675162) (lf 3358995)) (node (lf 35736342749209) (lf 140200686117047) (lf 15504007331) (lf 3162443)) (node (lf 31339370061863) (lf 56630687948871) (lf 132507057823949) (lf 11274616837)))) (node (node (node (node (lf 1597575) (lf 15436128358) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 12101532530700077023240) (lf 1657386792259289136)) (node (node (lf 1812127763) (lf 2031761) (lf 1812127763) (lf 1812127763)) (lf 12550824099) (lf 1810629) (lf 8658083905)) (node (node (lf 87421711769747) (lf 117660629778496) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844221082) (lf 69825498701915) (lf 3162407)) (node (lf 15235063971) (lf 96718788228421268288241696) (lf 1612345848116068390) (lf 3408225))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (lf 15906250925) (lf 630853) (lf 132506789224625)) (node (node (lf 10537312403) (lf 139648178307096) (lf 10537312403) (lf 10537312403)) (lf 846777897163456660) (lf 122609976533143) (lf 141303956119745)) (node (node (lf 10805813403) (lf 119861129461846) (lf 10805813403) (lf 10805813403)) (lf 106115557187757) (lf 140202833862815) (lf 3522871)) (node (lf 8412490009117514285188) (lf 1597507) (lf 62129454243913) (lf 3457393))) (node (node (node (lf 1679505) (lf 16107233392) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 14966989007) (lf 17249018041)) (node (node (lf 47832447049751) (lf 12886376512) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 16711753881) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 16644833376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148527) (lf 12987084341976450596896) (lf 3547567)) (node (lf 127005338443943) (lf 13758963909) (lf 136904835899593) (lf 3383707))) (node (node (node (lf 1695879) (lf 12886089792) (lf 1695879) (lf 1695879)) (lf 132504104607919) (lf 8265082710607389065360) (lf 1720445434923302974)) (node (node (lf 84626873552489231146975240) (lf 15302311990) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288703129) (lf 1810525) (lf 3277077)) (node (lf 53328528777241) (lf 105015911309471) (lf 128108474425509) (lf 3178833)) (node (lf 57727649128457) (lf 127007083520195) (lf 131957301805228) (lf 12214255621)))) (node (node (node (node (lf 873787397950718084) (lf 2031749) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959791651) (lf 15638012103) (lf 132507192107241)) (node (node (lf 12013707411) (lf 12080840728) (lf 12013707411) (lf 12013707411)) (lf 101716973740197) (lf 120960373522580) (lf 8657969249)) (node (node (lf 120409073885339) (lf 126456722931776) (lf 120409073885339) (lf 120409073885339)) (lf 1126003273486450842) (lf 69825498701855) (lf 3424553)) (node (lf 1351717) (lf 106115691421873) (lf 128108608643271) (lf 3514795))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 1062952877965025444) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 12147957909) (lf 105564391079976) (lf 12147957909) (lf 12147957909)) (lf 1396146674501730326) (lf 2040023) (lf 1157564758318907584)) (node (node (lf 10805813397) (lf 131955757547606) (lf 10805813397) (lf 10805813397)) (lf 106115557138605) (lf 140202699612367) (lf 3473723)) (node (lf 30239321546787) (lf 13356277955) (lf 132506789404901) (lf 3252619))) (node (node (node (lf 1679533) (lf 17046757502) (lf 1679533) (lf 1679533)) (lf 62125695688745) (lf 16040845519) (lf 17114816699)) (node (node (lf 100615985488019) (lf 15033860192) (lf 100615985488019) (lf 100615985488019)) (lf 31339772715033) (lf 6241869851) (lf 3244301)) (node (node (lf 10671579287) (lf 2031844) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 15101321377) (lf 3162439)) (node (lf 127005875298467) (lf 8412634141899923931268) (lf 136905372803241) (lf 3506559))) (node (node (node (lf 927837191354318982) (lf 14362484822) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607913) (lf 1761491) (lf 141304358887647)) (node (node (lf 10330428900450345598984) (lf 139650191573046) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614280857) (lf 6510321741) (lf 3408153)) (node (lf 87046201075363972919820304) (lf 140200551833775) (lf 130307766132933) (lf 3424599)) (node (lf 89464347826477860678565896) (lf 127008023044291) (lf 132507192058063) (lf 12885426181)))) (node (node (node (node (lf 303109) (lf 10200743943) (lf 303109) (lf 303109)) (lf 1342104577880981538) (lf 8560226109437932765320) (lf 132507192074417)) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 1540282755446259734) (lf 141304358969585)) (node (node (lf 120409073868947) (lf 117661166649416) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026781) (lf 69825364418639) (lf 3326251)) (node (lf 125905424130211) (lf 141300197744817) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 7379382255801213173892) (lf 14630838362) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 15906480325) (lf 2056403)) (node (node (lf 17044108140563) (lf 123156577386536) (lf 17044108140563) (lf 17044108140563)) (lf 105015777091735) (lf 1843401) (lf 3195139)) (node (node (lf 14832345237) (lf 15302606938) (lf 14832345237) (lf 14832345237)) (lf 864795044787617948) (lf 9371954918371161194702) (lf 3309887)) (node (lf 56628540153895) (lf 1017928977795809475) (lf 136905372803303) (lf 3375485))) (node (node (node (lf 647185) (lf 11275477032) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 62128917192783) (lf 1056829)) (node (node (lf 6715326495144419672198) (lf 2031796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 122610379350171) (lf 3211535)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 15504023779) (lf 3424585)) (node (lf 8486322021408760414342) (lf 47834058006599) (lf 8855486620552901755048) (lf 1187845))) (node (node (node (lf 401425) (lf 15033573472) (lf 401425) (lf 401425)) (lf 8855301943827497287824) (lf 14698602707) (lf 1153061709118554334)) (node (node (lf 10805780629) (lf 119859250413626) (lf 10805780629) (lf 10805780629)) (lf 9150449853405433594024) (lf 123709890977949) (lf 3522841)) (node (lf 8264866511433774596240) (lf 9371810785588751548574) (lf 1062977070778040516) (lf 3359067)) (node (lf 101716705222823) (lf 8486466154191170060422) (lf 140203773452495) (lf 14362001413))))) (node (node (node (node (node (lf 1597573) (lf 1867781) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 12101532530700077023300) (lf 1974385)) (node (node (lf 1712273) (lf 16107044881) (lf 1712273) (lf 1712273)) (lf 12550856883) (lf 1728709) (lf 2105473)) (node (node (lf 50031738740763) (lf 16644522042) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 1008927827197264028) (lf 3178785)) (node (lf 319523) (lf 35738356162593) (lf 1892455) (lf 3318163))) (node (node (node (lf 1613957) (lf 1474695) (lf 1613957) (lf 1613957)) (lf 4094009381) (lf 1486237360290627650) (lf 141303419347121)) (node (node (lf 99516071190675) (lf 126454038577176) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571348) (lf 14967038151) (lf 141304358772929)) (node (node (lf 2214830107) (lf 131954818023496) (lf 2214830107) (lf 2214830107)) (lf 4362575901) (lf 140202833862875) (lf 3424567)) (node (lf 125906229469349) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 3375473))) (node (node (node (lf 9887797121271134814212) (lf 15435874311) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 647239) (lf 137454121795762)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530070) (lf 2039961) (lf 3449251)) (node (node (lf 4228112407) (lf 15302656096) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 1843297) (lf 3473729)) (node (lf 100616656707747) (lf 125907571876035) (lf 136905372803301) (lf 3506557))) (node (node (node (lf 1695889) (lf 12482723857) (lf 1695889) (lf 1695889)) (lf 132503030849709) (lf 101553901350691461298487312) (lf 210015311880254)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 1126021967399051418) (lf 3424531)) (node (lf 53328528793625) (lf 140200686117039) (lf 1035953273856082082) (lf 3195211)) (node (lf 26940786663433) (lf 98531217785703672605851654) (lf 132507057823917) (lf 11275378728)))) (node (node (node (node (lf 1335443) (lf 16107044869) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 12101532530700077006856) (lf 1657395039200477232)) (node (node (lf 1234000593027235859) (lf 17046683665) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550824083) (lf 1810581) (lf 70927023743073)) (node (node (lf 120407194837147) (lf 119859653066816) (lf 120407194837147) (lf 120407194837147)) (lf 1126004373065261234) (lf 53332690034719) (lf 3227943)) (node (lf 12013854883) (lf 96718788228421268288176160) (lf 1612345848116068390) (lf 3440993))) (node (node (node (lf 581639) (lf 12885426183) (lf 581639) (lf 581639)) (lf 12684992677) (lf 761933) (lf 9445818464107210014928)) (node (node (lf 12147925139) (lf 12080971816) (lf 12147925139) (lf 12147925139)) (lf 1499191) (lf 999917328870719638) (lf 141303419248833)) (node (node (lf 10537361557) (lf 123159664394326) (lf 10537361557) (lf 10537361557)) (lf 106115557187741) (lf 122610245099727) (lf 3359035)) (node (lf 8412526037914533249156) (lf 4765294659) (lf 62129454243881) (lf 3482023))) (node (node (node (lf 1286277) (lf 2031623) (lf 1286277) (lf 1286277)) (lf 1071961176731410598) (lf 16040730831) (lf 16712016057)) (node (node (lf 84023517546408279781031942) (lf 13423247432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1515577) (lf 1117015867253129368) (lf 3383707)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 12987084341976316379168) (lf 3178821)) (node (lf 127005875314855) (lf 125907840344261) (lf 136904835899561) (lf 3408255))) (node (node (node (lf 1433759) (lf 13422362641) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 8855378520966094717072) (lf 210015244501054)) (node (node (lf 10330320810210796666888) (lf 126456051843126) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184565) (lf 6510321755) (lf 3227927)) (node (lf 53330676293661) (lf 140200551866551) (lf 130307497681093) (lf 3244369)) (node (lf 89464347790445215167578120) (lf 127007486189767) (lf 130307430383788) (lf 12214902838)))) (node (node (node (node (lf 1089541) (lf 17046683653) (lf 1089541) (lf 1089541)) (lf 483373) (lf 14027399365) (lf 141303419363565)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 103915996995749) (lf 1761367) (lf 8657969217)) (node (node (lf 102815008776339) (lf 131954281152576) (lf 102815008776339) (lf 102815008776339)) (lf 1126004372998078618) (lf 52232909938767) (lf 3457321)) (node (lf 1315075282931302404) (lf 141300197744829) (lf 128108608643239) (lf 3539297))) (node (node (node (lf 1630343) (lf 14362001415) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 12147990677) (lf 109962437656616) (lf 12147990677) (lf 12147990677)) (lf 11437260579666835849238) (lf 1761433) (lf 1157561459784024256)) (node (node (lf 12684894365) (lf 16644751446) (lf 12684894365) (lf 12684894365)) (lf 106115557138589) (lf 140202699612319) (lf 3506491)) (node (lf 56627600613411) (lf 15235326147) (lf 136904835916005) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 10200743953) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446959) (lf 1071978771065200838) (lf 16846119099)) (node (node (lf 118208171532435) (lf 1867956) (lf 118208171532435) (lf 118208171532435)) (lf 35737953443865) (lf 6376087579) (lf 3260685)) (node (node (lf 12819095707) (lf 17047519358) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 17248821469) (lf 3227975)) (node (lf 127005875364007) (lf 1630279) (lf 136904835670185) (lf 3539327))) (node (node (node (lf 1187857) (lf 14630469649) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 1794259) (lf 141304358887615)) (node (node (lf 10330428900450345582600) (lf 105565599039546) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115288604825) (lf 6510321693) (lf 3424537)) (node (lf 123708011454623) (lf 140200551833759) (lf 130307766132901) (lf 3473751)) (node (lf 97318121824421) (lf 127008023109831) (lf 132507192058031) (lf 12885991488)))) (node (node (node (node (lf 565253) (lf 10201653272) (lf 565253) (lf 565253)) (lf 1417261) (lf 745549) (lf 141303419363505)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 188022797295638) (lf 141304358969569)) (node (node (lf 837756402579759250) (lf 119860189937736) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362575931) (lf 69825364418591) (lf 3178801)) (node (lf 99517413499043) (lf 141300197728433) (lf 131407143297191) (lf 3457383))) (node (node (node (lf 7379454313395251101828) (lf 15033171975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 516143) (lf 15906611405) (lf 2056371)) (node (node (lf 30238247673875) (lf 15302197288) (lf 30238247673875) (lf 30238247673875)) (lf 101717107859607) (lf 2040033) (lf 3219847)) (node (node (lf 14832607389) (lf 126458467762266) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 8265145767599913156766) (lf 3350935)) (node (lf 56628540137507) (lf 1613893) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 385055) (lf 1474577) (lf 385055) (lf 385055)) (lf 62126769446953) (lf 53331750395977) (lf 761917)) (node (node (lf 7895918115861830975622) (lf 17047126142) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 138003676356763) (lf 3244303)) (node (node (lf 14966841503) (lf 16644964464) (lf 14966841503) (lf 14966841503)) (lf 140200686117051) (lf 15369789635) (lf 3457353)) (node (lf 8486322024707362447494) (lf 56630151028807) (lf 9150634525732254580904) (lf 1187973))) (node (node (node (lf 663569) (lf 1867793) (lf 663569) (lf 663569)) (lf 12282405043) (lf 14430134419) (lf 1153061709118554302)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433495704) (lf 14832853197) (lf 3244315)) (node (lf 8265006124671490523280) (lf 9371810785588751483038) (lf 1062977070778040484) (lf 3391835)) (node (lf 128105521160359) (lf 8486466157489772093574) (lf 140203773452463) (lf 14362386518))))))
set_option maxRecDepth 524288 in
private def p1543322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c1b283a905ca2232544c88d0d0e2a2c32884bf10fa1a545444a8b897e21f434c886d05de2182544ca7d1111151653f806700c6150c27c8544950f12fc4464a8588ca1994541c6090f971f2c540c7cd0f4d29fe25a888c94fb171c44046cb8d961e4a4dcc25f037a26e436787a70c1529ee05782aa94f30a041874a7785fa02d417f4a7594c6191a364c58d0f3e1b2439482b094e716f431b4a7182e2152a537c1bd0b1529b6232854894d71f44534c7b70e4d299e3e88a418f6e1e72365ca410d961ec2532c7790f2a1caa531c00f0022159a530c25f03e5297e16f886494bb219452dc0c7093d29660638a578d9e1dc424f4a5584be182a529c18d0c8d29461738a28936b1a4c4da4a4f85e61942526ca0d1109292e31d81d50b5129260ea85a4937b0d1c4de474b8fae0e34366c6cd0e95291e32a867e948b0b7c13f82a4948711943044a418d3628fe2328612947b031c1a082b2947713b41df84948e471c8c3e686f2947312d443a49a993521bda36ec6dd00c11c7606384a08d8b1c7421386c50ed528de1138223072528d638b840694670f842328609146325bc3d34a2f85e60842368c79f018e1b2439482b48d771b4402346b98d761ae2516c217043613640828109084a107c4ba47658d2219ae1a3866a86771ee43b243398676014419c4a2b88ee1392514c1cf041d289e21c84350af928962fb81d30b45288e33e868106d226224fcc3f713f1288608784e2943f004c1fa85a10b4a17dc0ec4a1992a6248c2d988be941f17dc31b4a0b8096013404385ef0c71281e2ae8580940b12d449c43ef87de1682501c5f30b4127fe1e3858093f709bc108475f8f5e1d7a4fcc5f50b4127b61a889fc93b30bd432849a1934216224e7c1b3059126d62888999869219a240bc51113fa203e4ce849a90071edc3ba47fd8f9a1dc23fac9ed0a911fc612f81f48fdb1bcc3678a188fcb02bc08e809c8fb30bac4da476185020cac15246e385d609d41d04017802e204a363c0610d8a1b8a00bc7e901761ff406387ed0d8e03ac00b8a0b0fea281c36787cb13fe27341b28817067e1a2c4fe40178fd21a1c4e68997067e005c3fa86ad0d421aac4018a03102d005e124827f0c920b3c073838505ae1f943ee87d9002e201c26181a7007a0aa41528211092202dc115858500ae179413d47178f321f343ad46c78fd21ff406387ed01761b1c38b87f505ca19442d58019003a26ec4cb8a05067e0d940d986cf102e1e6450787e503e21c6436587611332202c2de85c3101e1fe434487f08e2f1c5c0b889fe8e2f006c00c80f70df21b2438b875f139e1fa23f8c01f00321c4438c86cf0d961f2c3b086690932102a363c9ff0d0e1fb43f881710fea1a8440b87e913760cfc4fe87d10d8e1dd44ec47f18d0e006c00c80f70de61b3c3e587f10fea1a8440b89fb13f91fc600c801b01ee1bdc36387450de61b3c3e589f90d0e0cfc1c689fd102e0dbc3f84a1d8a22199250dc11d09d528663e58664942f047418b4a158bca015a38dc6cd0e351c563db871494270f442be4a1186ca26ea505c2cf003e006416b87e90fca265c0e78651101616ac2eb87f914160f844d0c9a10f41283e32889c90b56175c40587f9141b0f842c44a0b8b5606cc0e785d710161fe4504c3e10b19281e1678a058eb619442d58999101616dc4034999803e00644cc4a03901e144433487cb0d9e1e2c2a6846509861fe2500c3e10935274e1ad89d293a3073c2d149cf803e007400c899705be06cc32885ab13a207c44e787f88fe30c7c3f849ff897e200a4fec5110cd127ee19f89f9939a1fa24fbc4530c6d27d62fe867c93e719944f8c9ab0f1527be124807493db1b1c3c749eb87ae16224e8c01d003216ac2eb89d093d325cc38846fb8f2a1bea4f3c9930f15279633387d113c71b1c39382b093c31c8c4efc7cd0e8127761a482b093b70d2433349d985ca0d9440b85110fba1f641b08017072e126c3f4880707ae09fc4cb82a7054a06840d381a9015e02dc0ed8057002a158c1e484790779275e2af847907960ef24eac6cf0f9619a24e9c287058d27460f887e4939f102c3f283e1039e202a4e6c27f05be0b1a4e5c6c90e2d27262e282f90ca1271e3438664938b17cc33f47bf8f821efa4e1c55d0b6e16824e0c6a1137f0bbc32849bd8a1a19a24ddc27f05b20b1a4dcc7990b1526de29984ae936b09d41d549b388ee13e427249b185f209d410749af84fe0b6c16449ad8d9e1f2c33349ab8f9a1f2a4b7c6cf12dd26a63db87aa934f14c425749a585160a2400a470f8f6a1c3a4d1c2e50ca11cbe367872e9343102c4cfc6cb0ec126763ba87b70fa1266e17786ab0ca11d5e3da87569333130c3fc83e108151ff625a87fc932f09fc16f82c8932b0f942c449938f9a1e624c8c3d309220aac19b8239866a015a10ec2390439263e2c0857f087a179c02b498988a626224c6c5ff08a601d24c5c1c90b8a16924c4c24d00e9261e34e867c930b158432349838562162c4c0c72912ff1ebc3cf46bd8d7a00024bec7ab0c1125ee1b9853b0d0925e606382b292ef06f415846dd8dba1b4e02386bf8d7e1b4a35cc6b9000125d600080470d721ee436849738f9a1c8a4b8c6cf07c225be3cc858892db0a04195831092d70d4433346bd80c21af43dd86dc92d31b740304967839216924b2c1cf0b49) (q (ReplayFast.packedGroup 6 0x1c32047c7b7011d1cc63e0877e8e0b1f0439846d78f9a1b5a381c7cd0ef905363a6814c8dfb1d3439c46e78e9a1bf2372c7950f051b863ca8778829b1c140a646d98e060532047c6e7011d1b5e372808e80c31b8403040478db2011a36ac6d5008d1b0e36b804680031b0c00046c18d82000256bc68b15f12646013899094af158c52b4a1f801a287a569c03715ad026e04c809a944b120c50d4a23806e288a4efc69515a5263614489de87d315945124265806e2632131c07d04c9065e03e826282e701ec0b9417580f605d2051c01b0145007600e8196819f00ac06741c3805a070a0e2c02d03890f9e01783e8878300bc1f3401f803e0f024c5c5651315029600d80a488cf01fc233476185de1d82238c2eb15c510e604384388803021c23843ff806e10021fcc03707f10ff601b83fc87f700dc1ff403f806e0fea018c031007d25ee32a897a88e7021c239446d810e11b2237c08708dd02e601180b884f3021413c4277810a09da13ec08504f900ee018803a82ff020c0bf403d806200f210ec221043905f6041817c931300dc4c440dd8066037206fc03301bd038e01980e281c300cc07041df806a077a0ecc03503b1039601980e484f7021413d41dd806a07720f0c03503c1076e01a81da87ab009c1ea41b1804a06c20d6c025035906be01281ae835700940d54ad181062ba2567cad1159d2c361438ae0889f18c42278638961717cc5234b0983660f5c2d24b0785f22b92582c12d07490c460ac83108db71b6c0304b038a561a0a580c40d081e0ebc1e045158a2a19a257fc51909352a0e2ac86388f5f1a2454147ad8f5a1ebc3c84a8388ca2a0c50e4afd8f5e1eb4304475d8f7e1dca35fc7b70eba1032130c261008e1afc39047538f6a1d4a11ec23d04760ac23a8c7bb0ea12bee1eb85a095f3287457bc7cb0c152bd64ce8a5a95e706cc15a41bf837e162a578c1b3041d2bbe298868495db11f43234aeb8de603d2574c14f025a05f2573c5d50ca12b962e786508eeb1edc3ba849e950318243ccca810f312ad655a858a95c7069c3b04a758f7e1ea250ac3cf0af917ae2f38a148bd317a402a85ea8137026c53a47558f721d52570c1cf05892b7e4b5866715430d1c47149df83aa0b321bec0c715421c721bdc37d00de0dea3b8c9df0ee12b76541896a949315945244a95952a199a3cec79d0f6e1f443334adb84be0d1c1c54ad981e603c40b888bd0072248256bc3f90896114c3194ad582be0dfa569c4650b5a1822568c6530cae2422567c9450caa23f221cc43908d92b261688ac586820ac253ec5d5149d1b260de86c893df00d44f74a5d8bf629361b8867e9417055c275480f90a201d236dc7b90db51e7e4a184c3123d1c9e01180270929155e342867d06be1ada2a2c36f0599012602484f910fa1e7c44485450d0e1a64436888110c2171c4df45458f3e222402484f910fa11dc5648557110a1514276848f098e130c42c887114fa0f84393880f11211c9e043808500ca018c329869d130e1a043288639067e282c39387b70f86198418c886105de0b7c1bc82810c8e15c41554727859e1c9c3ce8a4d0b622174173897910c9203e288880f1439271e12f86128f3f155c44284c310e216b456483e1009213e443e8465098e216434a84ed155a1e643cf87cd0f5e1e2c3ad8777081a1284074854e8f270a1c32345578aae157444045578aae16dc4404557959213b452e86870aae21f42638859158a1a74355889110da14440b8854b0f261e543ea89c694bb2974562c04d009617b4246857d110129763288049010e021431b85f311222b1456485110d16199426387d110b221843db82df0eea2972566c66507ae203a565c7d10def1edc37b4a95952a1f4a564ca3911192b1e3db875c958b13e443e4ac394d20aca560c0af054d1cb63a6872c957f026408f49a58fbe206c4d24abd8aba2aee13f8646957325fc3bb4ab7955e1d1a55aca670cc92ace1a482b315631cb43a687d70ccd2abe3d787ac955b16b45064aab8aba069c2dd858095530d1c3334049950e0122553c3e1154b203c3324aa3818e0b4c52d83491543299415946df8dbe0182526c5f314992a7e2da857c809301240268506953b193c1d44a9b88ca27cc2a44a9987c22a5e24d8777152b1ebc3cf8588952714343324a898ef21e543ea866494ff1e543c94a57879615f42cc83bc8d9f295c3c5454595122194430827f111a0b7c367854514fe019c031804b009212fc247853f054e194c26e833d06de0c5a548c4c310e12a2653f88750d9e21b44468a890a1213b426384bf10b221f4547c17114b62a36545854a8d9f151444686cf11122a2453f88750a1213b44f38865098e130c25f885910e221f4504ca5b0feb11943fa877493cf1a84042808306ca0b941d446cf8a8a1b3c34e888c8d9f2a242a28a7f10ea142427686cf10da2824432888d14fa021c04286510c6e131c26184bf05ce17cc42c887110fa2174442817107c216c42a589e70b1128262768a7f10ea151454486cf10da14244468a090be6221426384c3097e2164438887d018e05c41f0854b09462a2e3fe878a9413021c042804d009618dc31a85c70bdd1b3e043808501062a2c4328861151a0ea41d5867b063218dc2d586610f7a1b3c3cc888d0b7a17542e9888510ba21c40de8a08951b0bbc4464a8b810a) (ReplayFast.packedGroup 6 0xc00380050fde2f7c3fb83410e9a0d2440c86550d3e013a5f5c25f147d2c860ac83168a3b17042d1404f97be1fdc3f78027009e001c0028003067e0d04340874d0a4e2c821eec51d07ba126a393c007000a000c393881e96432c8418b4be981e61c8c15a4be783b216a21abc35701860aca5f2c47709291c9e23b872697c70ec42134be18e5a0ad239dc0cd093d0ca6361873b0651260e0de898310a3009c16788510fd52f7e0138023004a20543f582ef05512f76270881e8a2b091c13c435586aa14525edc50b14d92a9628e8aa497b3149c3404bd78a162ef25eaca690fa219a2393c4ed0e4d009e00380050006009c3d24bd382b603fa5e8c275042101d62fd85f900e92f3e4cf8748979b16845e5c5a50bee0762013c4b5097e009a5e4c25f0fcd2bf62a4880995fa1e42013c8050ffe001c00280030986131c3fd877f004e20225e3c35f0d421a02013c643004e001c0028003004a16042db85cf0b56171c3be8767002a2f161f08bc380721a54232840d17832b1c4be4bbf896a1eea5cdcb9b07192ef634d8a6c977702d415345ef80a601442f749cb89422ae42c647178e2e10321c3c1bd018e0f842d880390e3a1ddc3bd89cb0dce1cb40f980f5070e0ada5c7cb8f08192ee61f183e50d792ede06388ac976b0c7c59a4bb3834e15fa193c32702d60e4a5d8c87d001600243da444985be0b120a5c02f0da6052a06ec15501b9052e224814b12d12ebe159824105690f661ec84a0975b073c173820c80371aac00d4239964a08e22bbc5770af211025d5c00b001a00ca54fc3d3153d2e5e1df8b96954b0f745524ba981ea2e9e373877a974b2904506461180fe01f4308435386a6199a5d1c2d716fd2e8616b817107212e7e0db858a973b2e0c24a4b7b868e2dea5bbc5b916ed2e6e3668796880f2e3c2034b9987b2126a5cbc09f09292e562ae85e09727119445b4b9188ea11dc597425b84b6182a593c07f164d2e3e3fe875a8e071c0c3c54b87970e13825c6c4830516191a5c5c4f1020a13625c4c03908152e1e0ac84e8970b075c2d44b83825e024c05c43af807210341d7840e967300bc0148b3910652e061aa835312d12dfe1a38b7d863e2dee0b8838c96f32184004800d00161e0a5bbc55d142505160a3814501e92dd6005876696e7002c3d24b718e0a0c125b7c7c716db29fc2a5445f89ea117a00dc5c71345006625a84c7113d005e00d8019002e03ca5b5c6430b452da61e88584811b023424f4b678a3a19925b2c5b10b1d2d8e48d834111e92d8623e8b6103aa12bc2978b5a96c307541fb8b5a96bf01e403e81f496bb182c3048255164d2d6e006800900692d6601c840e96af15742da857e96ab0fd426743af875e0f9a441c883108e1b725a9c1bb036e1af222fc45f0a912d462c0857d046206aa513ca2708d9060e0fa81f3030607125a7c7550e9d1f8e12f87e2969b16dc2e38b4708ca25625a5c78114591fd63fa849a96931b343eb4b478b6e17344924b4586a20aca5a1c45307f12d062ae857c967f112c2364b3d8c860b1a59dc5bd0ca125d60848974967311942064b3780fe01ec2a64879928e24c4285893c8e7f21e4006800900161cfa59ac25f0fbd2cce39682b08eb31c0c51647098512076a0b9c1730d861c221e0c02f088e0f0400087588ed31b043b44b3191a6142c4684b2f965e2cc449d8519125d2cc6286851112592cbe4a789390a162512596c94d09de250a595c5390a760032594c341063e0e2a593c46308ba1b72592c0b7066e0a9a591c0c709452c860ac8120963f253c2778944963b054c0be4b1b8bd6015c1e985829633092c0c94b1783a616a258ac45107792c4e45488a713be2272588c15d01c52ba6226840087ff11441ff4aa195422ba2587c34706a2238a550c66915c62a8257cc159023d2ba647b899911c12b8e1a88668943f119401c840c90ab01bc2a14851804a008c15445418506191a29ec54100e214f2426c06d00d2150a424c15d01bd211653282b49083158c2d0483d8506191c0c682a490730a9c1568283035900860408020906b20c445882d3112520c616b82d1112d20b64a3882b89de24f2413c8a1018e23a2411c28508f6191a40fc73f09de1ed2400c00f050a200240dc291006600d41654811806e00d42d4480d912a0ba44644801815e1fce15482a7045e06b23f3c34105a20e2a3f1c17105ae0e4a3efc34105a206f415889e107151f6e2b18a1e8f9b195c51247c18d16287200ac81100291eee3ff87c08f731fdc3dd47b78fde1ee23dac8050f6d1e9640a87b48f2b20643d247878ff61e523c1c7eb0f0d1dfe3f187828efb20343bf477990121df23b3c7e70ef11d363f987668e7f20043a640758fbe01d2018c7df0e7d008601080308077008401d403d804200f203ac7db00e9003600680748017002c03a4009801201d200ac84d00291f0641c80148f7720c400a47b9905600523dbc84100291ed642880148f4b215400a4795906a00523c3c82700291e0e40f80148eff212400a477d908a00523bcc82300291d9e41680148e9b20f400a473f90360052035c06b002901a60348014806f00dc00a4035806a0052036c06d002900ce0198014808f1cfc02340018e7e0002378c73f0de101863c380608d871e9436146c18f6a1b02377c7b50ddd1bae3da86ea8e731eec3b3470d8f72))) (q (q (ReplayFast.packedGroup 6 0x220442e814b110a16dc04181f507ae169425a8065009601342be8581031207642c785ec83eb21740a58885096a21d4543887d098621c42638859007207d4444808711221444219840b077e163c4328b230d7f200c3e887c08b1f020c44085b70afa131c42c806500c6019c00d886d0b1e185c32882df16f1163e16b8a8710fa05c404188810b6e16040ca84c310e200e402480671386168c1fc81b308f207c424a8719013e1bec07b4433950e21f43ad832793561f020fac85d150e21f42618871098e2f0c42c414b896a21d4543887d098621c4263885900720f840fa888908ca1afc0a541f59102130c43884b510ea0f8426388590b8e07d443686ab0036194443282cf037a031c2c7822797c21e8a0fac8810b8e130c43883e1098e216401c8049150e21f40b882d703ea224434e86510b121e8437d8c4b14be21820faca8710fa1a6416b817107c200e4288896f0f161bcc3ad854b01ee102c6208b9682972a1c43e84650d2a25f203bca8710fa119434a803900ee1f740b8825f138e1eac3d887b30e2a2b1c53f86cd03e607d45ac840d0a9e15341c98391064e0904113843302953136543887d098621c43d78a38989703d40638a38934f11f44d34c41950e21f4032806300ce13bc6204c4989861772623c6530cf91bb6543887d00ee1f7427a84f70d861bb405140878d3a021a622cac70f56271a4f4c2b513d207c2621c0d90139310623b873e987f09fc2244c3d831206b261dc7a318731cb44ee47758eea1f425d2c6930a1a266212bcba50fa108e612b82388e130b1c38482ca94e70d943404087810e02142f98a72986f16dc3284c358176273228fc0c50a3e127a619c483023a195c27247f18b6600e416b87f0864b0c941c54c3185020aaa617c34912f125962dd8964985b11dc27043bb877600fa611c2cd03fe0b1a041c0831119181605484ce81072a443028889010621f4440855d110a16b44ef87ab1482283451c4083910215744428605111216b403380490c8218ec0328063097221d404183e1152e154c34f84e118462242302c8810aba171c302856f0ac2157c018804900ca018c0338b790c8202bc24a4605810e021403280670c6618e434e86048107012404380830972156c43a8c2b8a122a62614c11d09d1309e1db83d4984b0edc5f74c238a321cfa610c33f0cd1307e1ad8c1d025e0c3260ec2d9054d306e2ea82e70ca1306653788e0982f0b2401282c6981f0aa4152813b181d305614082a518270cc4199805698230a0c2b082a9054a15fc2c0813b087a303e1198056981b0a3414787b6981710fc09f8056981313842718657029e04b408f4c07848618ca602c5c1039a168a601c3690d0130062ff83670cfd2ffe35089c897fb21940058009001a1eda5fdc55f0ac21eda5fcc47709d12fde42c800b001a00243bf4bf5827602e25f9c68110920b325f8c25d05620acc0de80c7114d1f7e45788d91192236c46688cb11aa097c34d87de84bb25dc499423984ba1b72001c00304712eae0018baa96b7000c5ad4b6180062d8258dc003163501ae001806a909b000c4264069800601a2019c0030065206e001881a80db000c0364035800600d201bc003006d204600188108bd7000c2f5498f8006263a02bc00300ad2fbe21e83d497bf16b454c4a3587c228d42c44afd88ca2bf25dfc131023d2eb631f82a6826b04d41d34b6d827205f2590c2a705560bcc0d64b0d88ca2b721a5c51f069619b2561c5110a91291e0dd858a939f0b841ad8b0c935b0b841654983818e03c2428c15501bd206628c8664902b142c24d4805807e12ba3ffc0c50ffd0536083834502991ffe28d849e8ff7036c16647f782a20ea23f7c0bb139d1fae28c849e8e83146433447278a16127a38bc5c517590e26122827a809f1a1430c8680804f0f842c48ab90941009612481da8047130c3c340078e2e1622002c3e11395000e0028003000e20543c1804f004e008c01282df05510e1e3df874283db076c16640758d4a0d9433f404f800e001400187a510a21fac5ef87f70fde009c0118007000a000c01282a905560bcc17a864d06321d9c3bf8075002a097c0f6833f06820d24027874d1032201432a81710d361a041c987270a122db43a441ed800e00140018bbf17be1fdc003800500061fac0138023004a0aa4179876700ea005412f82f50efe0aac18c88510fde031c1598a690e8a0e240b88bee80eb01d40f68818856f26b43a041ed800e000c0028bbf03da14445f741ed97be1fdc34687ef0692001c00180050fd6009c011802505520bd43bf82ab063221444cc87d10fae200c366838d02e2201425c8a5b0ffd01d60138023004a1fac154864d17be1fdc3f78007000a000c0f6833f06821d3432a8a470d022c8403a41ed800e000c0028bbf000e000c0028ac30efa1fac0138023004a0aa417a877f05e61d9c4288bdf0fee1fbc0f6880509920e1c3fd41ed800e000c0028ac30efa1fbc3f580270046009415482f30ece06f442882f50efe031c15b8a690e8a1cac37d82ab06322f7c3fb8171071203d40f6898295872b0c5f7c4bf10092b0e3f78851004e008c01287eb055212d43ff80070006001417a877f018e19345f78ac30e8a0aac18c8bdf0fee05c434c838c97df2f7c3fb87ef000e0014001833f06822c2c3a64bed8fa2031c53482b6809f) (ReplayFast.packedGroup 6 0x8d41018c1511ad337e2b2864699bb17642f185650392064c66dc19b11ad3366288894699af15940694cd58d2e1a544884cd391ca23c447789df11d533461408b829597304c5654ccf82aa025c0724a038c7616f45014ccd8b92284a665c28f062d33260d382eb055905260b3854b029203d2656c00b1959331e1b083a8998b1dcc52d4cc392321a344b143c387860ef2641c05718fa320a52ec19b14b9330632182a8997f0efc555473d850a0a0c658435983460ab2030c0610e7a0d6265ec5a90b4e15742f14cbb8aba16ec2d14975820a25d265cc5650ac61eda180c0d1060132de01a82cc996b0a240344cb386ea0ddc006451d8be61472658c3f5006d25962ae896485c30b846404caf848a18d2656c009001a1e5223fc0d908fe12ba655c3630e3209fc16c836113ce0b22654c5f50bee279a653c6370c5e08b413b4ca584fe0b6c57043f787ea0fdc004803699470034004800b0f75328613f82db19012c0e0eb86ed0bfa2c0a64fc08b019d1c0e2a5870309b12bbe3298aee84f7083c106822904f532762b285630065326e11482789933112c1fc4c9784ee2b4a64ac1a10551324e0eb83750589324609f8494991f1adc33e4c8d8352303c2c14c8b86de1954342420b831e062c1054c89850a0a0c3ca4c878c7e191427484e102b2150a642c3690cfd320e05882a69903073c1644c7f8c56188411a4c7d866e0cd402b4c7b887a015a63cc9d9099a177263bc2db04fe303a63ac37503ae2c5c31f82c498db1a6c6364c73833a1602638c58b126531be3df866098db097c5d04c6b83360a925a1c5a316861692634c4ef0cc1319e0d0858298cb0b645924b1980e62c642d485a30b720fe2631c5ff0cfd0cbe0ea81c70bc10cb6197832d00ad318620f86dc94ef0a9453b82aa9817146454c49dd85a206d44ee40318062302a607c031181d30560188c14982300c46084b6180622d8258dc0311635002e018800a801300c4004400d806200322f5c0310bd5288e0188a22932300c44c84265806209924c7c031131d00ee018803a807b00c401e49898062262202bc03100ad317e01886ed0012003400580370b4d3176018850109fe015a62dc50b1401000e16e80b50005316611781b098af157c2b087a498ab08c41554b73806200345b94c5388a21154525480f806214d429b880e98a319fc4b382cc989f190421e843f0929313601881a71766160421e8c0e989723ac0de8948988316b454a4c138062304a001c03117760aa40018c2f845e309609f833c980b08cc11882ac97c3158c2b2876696eb00c40068b7492df00c416485a512de168a4d3c47d09d6269c2708bc9826628da5e1c94d0d2a257a188c15f06212ee632185a51082128612581d8880f101c2504bab892a12f41ea4ba38062140c2828056972f13fc2744b7f8062002c004800d0e992df63d086e10a2228025b2c1bd16c92dee1f08aad16b72ae42514b538b8a168a0e1c1e50476070a595c01101bd2c5e2ff8684946f055451b4acb822a0c5254fc9f113f92a461bb837516f12a1e2fc867c81af035c0344a5f86a20ae252ec1c90419295e0eb85a294932ae42c547df919a232c18f87de947313ac2708133023d28de04b811e945f23344648895119627be169834110e9279e018800917552696126860092fb0914107496f82b626224b3c24b0ddb00c43764891806214ec595800b00122ff401a8033059922361698c2e91131a3c50e4885805e2ee2441c02d16a522063498ba290fb1a4c5bd48758d322df2405c80b1105012e34b804a90e3179454f43c187660f02436c47914ad21a62fb8c0490cb159458b48618caa29722b7c56f1849037604b80dc90bb00c40058009001a1df242cc0310016002400687b887df0fbc3ee4851812e21423eec0310012003400588108e3300c44f746ed80162d6a219c3d1092907d616c83650589052e37b871501ea1fbc0f840d3851a191a043c4750c8d021628684ef0a91020e23b86468103128c4ce89fc80cf09fc06982dd059101962e3899a80c716cc521404b863e2f22018c88d0062019c032806316f222042e780850102012a03bc3f912cd012e0d38a2e809319543234031911a2174025814b110a16ac44084c310e216cc4448087112207d4432801b10da2a1c43e868b10ba020c032806300ce131c25a885910ea0b5c0b885110866075402489a5006211ec32386650faa1f5c53f86cd0a962dfc03b404990ba2204261887110b200e443a8049150e21f4041806300220f2c23c80df16a212544e6809f067e03dc56589fc886712d426388810986020c03180670b4a0fe400880130796037c4cb8b5083eb012c42e814b110a130c43885b31112021c44881f5150e21f42888a3883eb2174025814b110a130c43885b31112021c4488a8710fa1a2c33287d11006131c25a885914b621d20a5c5b115222232025c04b111901de27788690cae1cfa026c18f03b1012e42e8881150e21f40418065009601342638859096a21d40a588850b6e07d41eb85a508660f2c03b886503b206242bf85ed010e2244288858f95ea1f0203bc8810b6e020c2d281b3150e21f42618871098e216401c8a490062022403b88910d16313428887c111121f443ea87d700361bdc38a8a7f0d9a21b40b882d701ee152c0f88a370dd901de04389e7111221b416b80768867)) (q (ReplayFast.packedGroup 6 0x2f3c205435d89ce00942b581990ca60f2c23b8bf906ba14d4323809900d60de455d8a9086bb194c27042e180e60de2012c19908ee139c012865717f2047418584e105c20d741af83810ab233bc42643818a5e154a170c477004a195c0cc8bf9023a138418584e705c232f41c0806b19df0edc3234cbd8cae0dc4683855285c3195c1b5836f05c215662928553801a1de2170c47712aa191c1db84b5109900962738d1f0aa6009417083830ab234ac27382e1070601cc2a184b512a90b86273836105c232f425f8d1a997b0b8428484e7067e16ac65e841b12aa34b42e28cef12ad34b666e89570cd21f4c5578d2c9a5f09fc1544d2d924622fc4a3806312a50b8627384771a5a12fc258841b0982178c27084e30c7e336c17085d89a5b139c23b8d2d12aa0b9420d84910bba1384271863f19fe07ec15488d69a5b0d84273847712aa170c27084e30c7e33fc376859d0b36115c21a8472804b0094695c4bf12a90e5616c87f2804b154c68f84e7004a0e0c039824d048a106431a86ab12a900962a98d1f09ce06640128491197a150c22a844d073225542ea86ab0c6a09cc1ca8d119072235a65ec3610a5e12d468b402589ce11dc4aa85d50b7a009427084e30c7e33fa2a9cd1f09ce06641bf837b049a09242ac8553197a148c25f80730826344420d85d89a2316a431d856311ae2fe403580971942106c2f144138826349a65ec0730a8632f425984b50bb132f625a841b094e12a465e8ca111ad154e2738d1f06fe1564122824d00e634942a8c5510aa618d25d5cd110cd5156668f847703320cfc039806f049a092412284e109c618ec31f841b0ab22eac69584bf0962176469385a89a5711dc27184e1083618ec2d58cdd12aa12d426386490c9e2b441d58131023e00441fc85a912ae199c694cced0fa12eae20d837b19fe2eaa693c3b507f133fe25a84c70c9e0b2466dc09701bd2eae2ec85e30b520ed401b8097194223722acc06f0126106c31f863b048a092412680731756336c25f8cff0d5e10d42ac83d500220ed408f85a90262177c3ec88dc99b7106431a83990c920e5c15388dc97570914124824d00e6347c0cc837b1a4a12fc46e806f098212c425f841b0c762eac00883b501be16a44d785de975701bc049847700d62eac0898055079a336a692c4190c6a19243594d1f8332194c5fc81571a3a142429a867b0cf2149c29887190832347c00680090ef1347e0ab8093048a0dd41b386351a3e0ed41e283b70b5217642638d2299ab335448b86991295348e4a9892311da25444988d091149347e03580991a3e026c32785c51a431fcc46b4d1f8132235c411809b0b2a106c2678cbd07aa0f3417882a68833106421a846c9a3b194c6164d1b8a4a345a68cc1af04692f9e2e28be69a2f00245b94d078a6a1384240848300d90cbe4b1868912bd024e049832e99eb1204241806a99b718fc08f8a37012626bc0d682aa879b014c02a833c83330664273800b19b60f342b085791a0d0f3666d819909ce002c32b8bf9060e11dc08a828d048a09344aa88d719be004c67a8d1718d617741e68057033e08d268bc5d30c6a10d41ea4cf58c9620f266dc19909ce002c122824d0e3211dc0098cdb0ac215e41e8819319f60a0c1448bf909c233d4098812d1a1a219468b85c70b9e192432784bf07561f7a68bc7190ac2064c68ac28311b9343e4af895b125223cc49b88ab1a13031c5bd4cdb8836336a67dc63b19f5336e68781991a1201bc009800f07aa014c08f8bf909c618ec67a8cdb1a2712d425f85429a232d244404cdb99b6177a687c24d1a1e104c4324d0f833209340378013001e0f54029811f09c62194686c4a707f1342e480895311da251c58689229a13194c0378013001e2fe408f805308360f52683c28d0492064a682c37106e6002a681c8bf12a223b4680c66714ce29ba67fc6af0c6933d667a84e782be055c271c4e30c7a139a67ac71919ea33ee31f819299eb003c38c811f09d219140c94c5386ee0dd4005419988360662197c12f023d0666038819900e633d41c1828906fe314c2bc83d319e20cba67cc5c719f90cbe0388073070615843b08cfb19f20cbc25f8cfd91b2234446a88df11b6233c5be8cf299f701c403983830ac233e425a832e99f3171c46e4cf799d2258a3b0c2890ec1314e038819900e633d41c1828906fe11dc009800f07aa014c21a811f17f2138c31d845518a6255467b85dd11ae071c0cd819299ef0e643558635072a124415388d699eb11dc329853509c11e663cc89de99e723644688aad119d323e1b28c8e99e331f4529c2d905490cbe144832f03251d860ea81928333195c1468477130a195c23b8199051a004c4aa85d307aa015421a8a530ec133be6778ced94820e6a3b0c65708ee138422a8bf9060e0a34676876111ad33be3e8866e99db175403982770c6a192c15288d6873724c44a88a0d12450e661cd83990c6933ae1768bba99d31a2c4a64199851a195c23b89850cae0a340cc847719be2fe4183841b0bba235c635c2f318d5336666c893099cf258449a85111295339649a895919c22a5a671cb13114533864ac83e1124d337666e89610d16252a66ec6890d2a253a0ccc28d0cae06642b080828bb7166c0c94203926e14444a641998cae2fe4183811508ee0a3466e83cd00ae0a3466f85db0332) (ReplayFast.packedGroup 6 0x258c25889071252257c4798b0d12990c0624882a8838f0f4c0e3857911ba2f3c3d282831321071e1e8832f0b56071c2dd8d50838f0cbc48388c512c6257c48c88f315522d2402540d1920e353c680403f807e04b44aa856b004a03441e883010bc211f41cc80d900660a240e386468733308c144828b0f490c062bc856b004a0c0406c876100650c062378b61073230a416640d192aa00942bc803f01a20c040e3c1c711b90c065fc80931a7103464aa857907a615644aa80250ad615e4096803f03be0f4c2f0830108e6137c2cd876100da0344267459b8a860e6464384e303ae2c6404bc0970065137e23b898d08de09f41cc8c2900da0b3432380ad0b3a166c04e84df08ad0c060968955004a15ac2bc803f03be178462283010a4a1d84036809709c50c062f0832f0732075c24884c119b6037c271800f0516142418082c505560b3c18c89630cca1f5c3668907118a257c56d8918988b2554012856b025a00fc0ef85e1065e0efc2d5846f0732149461482cd0b3a166c260845708b224a4462895f123222ac6228b588d63267c3d8446f931a075c035828b0599077e1e88954807f04b44aa85790ad616ac038806f149611bc2e485b50b9600fc35889b703be34f467b8d519ada258a69ec4770a5234f25b1cb63121126de1e985790ab216d42e485ab1986258c12bc9070a66095a3fdc4c10aa11ac623e89b68a670d1c48c446f80e2292c09689550af200942d5847707a60f445c3846f0c7e14cc2dd803f1aa226dc3fd86b11ad20cbc6a98a1d12c5354e3e98aaf19a6241c6a98256949705746b5453392aa14cc2bc8477170e18fc3fdc99111b914ce4aa8025025a0f442f0807108ee2e1c1e9846f00de180c2bc86b104fa35a43fd8a4b0a66138c510811902aa015c03484af0b3a355c46e4a4b949635be101896294970cbc4b18aa10fae1b3448388c512be246402588f28ff718fc0388a4b07f216743fd4a4b8c7e11dc525811901aa02b404e4d6d920e353c12b4d6b82aa138a6b4c5291ad2138a69ecb870c7e138c08c819300d1287650e8aa91a7a23fa6b4c14f0ab5345613f82db0549333e0988abe960b0a2414587829037259c16545db8ca613a228ac949141a248217ec93314b6229a171c8a911e2338438e412d92aa009409682e30a6e01bc03886530af215ac270864509061a1403485db0c010b8e29b8653004a013a096c65308ee04b429384e0825b25541e884770ca600945fc82fd025908160988b04825b024c329856b0c8e138455f80990a6214d40288131025a133c2098d1505c6333c28a85e105ee03fc10283a08a2b16ec3ee85150cea0e9a171cabb05120b8c40d4d158a6a194c35b867f1ad2180468a806a9ad317fc40742fd92aa0f4423b865317f215ac0128d1d0a620bf42674d6592fe2d9217ec5cb0042024c3238abf013204c40968d65199e03fc17e86a5074e187433f42fd85fa359e14187a49acb2aec46e425d91f6239c486834104b907464728a0111dd04ee32281d1059904d609d813490232cdc43d47dd8fba21944084d63812200ca6b0c2eb0551357e480896b11d932d61458cb49abb17fc0e685a89ab7068c1524d5984d20e8a0e3cd510c7e0b6c16281fb038e00d40488d369aaf18fc31d819f0325292e31d8a4b1021355647b834911c10c0616682c5060200ca50ec91b121a2874488415989c205642744d53868224620acc1590125354631f8c229a9f0d444794d4d87aa10ec2704d4b85fe0a9a31ac26d0c693526004811e9a8f0bbc1534d458b8e174c1ea4d4392321a644a64199850206626a0c15b13cd34064b188c512b634044794d3f8502191a69ec7c111f534ee3478693122d13f627e8056827b04f409f82aa9a73237469bc2db1a5d34d669286469a6723ec06388989a6333cc46d4d2d849a19f2695c0871a4b2afc2754d1f92fe29ba68dc95f0d2e246267fc2dd1a5d0e5613f839499f3056c0ab806905160272012c48d004933d663e82a6995f09346574cf18d1a1a2c4884cbd801a0024005877898530a24145806c8333304c1554025804a066432b856b08ee2fe418586469343195c27043838cae0e062418c28857b341c5b94199857a139c012857903320e041e583d107a6268465e838300d62f3c60cc5b7183133be25f8cf8997b16dc2a98c19897e12d467c49a1804a0f4c1e58381057a139c2bc819913420e0c03588dd179f31f453dc28514f5268601283d3057a15e42acc8dd0aa709fc67845519252256c4628937115612a61f08039134110664818c1911650e6630187dc87030094329847707a20f4c5fc84e701260af41b383650ca600942bc856b0332138432385350cf6149c04c87dd08320a4463e82ad19920e6417785e084bb239c12e88b886f725244758a6f11790d7663e82aa857b0e04273835d06fe01cc0cc8cf5048a0924126837b004a15e42b583cb07a20f4c03580ad1a1a0a2c32384df013a0af425480d10b52150c01e8551040e12fc2f040ad815e02b419c823500ad14be055809c8703139c1ae837f00e6066467a8245049209341bd80250af215ac19f85ab09c2138c31f83cb07a20f4c67f806b1986025c08982c900ae08d419c89af05ba0e0420985a904af258c494893712b6095c3334017802e1f821c0c3bf0b5612c42578d2507ae2464494894d118a257c455803918da)))) (q (q (ReplayFast.packedGroup 6 0x172c0ee8b730bf6093c3168576943717ec136824e92db14d45434769804a160c46e81a918b91b1650d806c8cdf30ec53745258882015a10ec9630a4a0cbc2d584d1043a19bc28486650fa21f4c5208aaf1026213c4ad895f18ae2d6c55a80890c12111421583b3084e061c3b4466f8c82286c62b421d91ba14941978303004a16ac2688583034e19bc28486650fa21f4c5208aaf12b623144af8b5b173e2b44304821d088a10ac1d986c48cdf2374012866f0b05201662e84948cdf11dc0d48c5d09c1148e4ad892912be2ab44ef89370a462532240c48109c115561768c8289fb0a1c60644fb89f613f2294c00d13ce2012292c96319da14242e485ab188623744ad8929126e28344bf87d30cca19bc3438cf719860cfc2928529065625b408e8555199e2dca621cced0a12172c01285ab08fa148c67b88dd0502256c4628ab5037a23cc643811d015e310a688c495016a133a676c8dd08ee1c7e270828109fe317460981a9091e0aaa23fc47f19d9098e36d871f04c5342623b8d0189f21382676cbe7095d321e62b86470b0612040d087a497cf157c2b0803296b716244ad4b0f85de1fca4e3c04b156e271a50ec481001a046c2754419961e2d8a1dbc8b9126629bc473432d80e201bc3004301865a0c4a102ca0d07c22d6a012c48d0049043e47c88b7124a239426f890a807f0a3418b4025804a00fc50e8c87040a120427086530c7e004c4d084e300220edc1da83cb078a0f2420c88d705e62c84087805703460c02590c11f01262efc0288b208833177420c807100de292c3018ced17cd1066271811f01262efc028864f1a2108162de85d50b8e120427086530c7e004c4d084e3002230242d584b5079212fc10289571a0201bc52581db059a1062680c5c70c7e138c08f8093177e014459088d6840b1aac3278205074a0ea41158056990f321c01f8a1d0022009468085350a6e00341e583c50a6214dc29a86530a12131c324864f109219fc63189670596348a680cc87007e28740128d0100de01cc6894d019a02337428483b7076a004c00885ab07960f1425a89571a121714685cd290cc9342668185dd17ce131c4248cec9a0711543014d018a4a14a40064cf1928e1a544a94cdb86560c3a667c26d074d321e012803f0022004c2408a1d199e321c66d85bd0baa171c2d584c7096a19244248cf10ca614d429b867f0bf60032678c957083233b64e688d699b717542e386ab0c9e124466d84e90c7e348266dc20515f1334e678894f0d32246a2c9c2810b25333e25f8a1c990f00fc50e84810cae171c1db86470502235a622c63f05b60a9a614c8f3069224625ecc913133223b25bec78f0a95287601f83cb12a90e6e498892312ae0e6c5be894686132df4506403f807e2f6432b847709d20c2450e874d11ad306634e886097b300fc50e80250cae2f64146830e97b30e0c3c14b61865e149c5e146358bf61a9431a4ad195ee199250ec03f0cae00941408a1d08ee00fc140865715a22d84248864f0552191c1c1818d0ef12d86140874c96330a041958cea95a30094568803e95b715940cd81c903252b464aa82810cae0f4c2c94a1d8876164e609830e8403046c18b403f95b6164c01f80251632080446b85c307aa014c21d89b700aa16f466e85c50b56124432782a9187a112468589569073292c06f4201963200fc56d8593004a080441c88d690ab01cc42a48398ba63514029843b136e01542ea85ab10720bbc24884b5055230f42248957143a1a2c4a34a1d99da1f446af483980aa0f34248864f1071106667884191439080658c803f15b6009420d88d707aa014c21d89b70bba0bcc5b084910c92131c6b0820107522c7456884e296c3014c21d89b7079a124415349b78c7e26da58cc4bf007d2c4e0eb82c4960b358c60b44198fa2290420c88ed06a2340a56dc48d15b528c646788db11b2235451889de86f733741bd4adb95b600fc2c98b04961b11dc0ac4b058b9a306256dc03f0af22b6c31f8b0495b711dc2bc8bf9170e056456d8ccf0c9e0ab2582c4910c9e0aa21bdcb05143a1f443e98a6914822abc12e837b0832334c587897916252c16484895d12c2231c48d8bb511e92b6e23b874d8ad6191a2c9c03f004a194c3a685b70b860f54029843b08ee26dc323859315b51d363a6841b08ee194c1ea8d4d00a62e5c04d8af895b7192433f4ac9917e244c5da88ec8fbf09fc16f8d2f0c8e06343f9474d807e11dc01286530ad6191c3ef874c953f23e44818a9f12091f7e3508653091a193c4db820509d11d3601f865308ee15ac32385cf0b8e00944c68cd50e9a2c143ef4a9f91f6226468488e08e9b2aec41182830ece1d3400a87b70f722ed43be49b78c8a13a45c38abe931b194c34f8bd8807f123401f47fb929a24dc54f8ac28ec325344948963126e35bc4fe899d1401166e5e78d6706b9156626f8d650e51137e0de8ac888e709cc11a4399850a1e92096c47d0a46138201fc12d12aa0efc2d5803f0b9216d42e5839908e612c467b846f12c511ce4b187fb19d235b2237c907118a256c4798a6f14ce25aa1ccc8dd025a25541cc8579007e16d42e584b119ee0f4c2d5855312c6241c462895b129a246455487d10fae2904366858b110206cc03388aa873304b44aa89b7007d071e37689e7059500fe0968955007e0f440e3832f0b56) (q (ReplayFast.packedGroup 6 0x231404585e100ce16ac259895b0ca624dc25e824f16eb23cc0de8a6f0f461cb426288ab018e0b5415a4ad186ce0da468b4acb92b2245c47884df118526ce0d38d3685c301c417047d980e2004408f84ea8f131a9c53946f189f22b72315c4f9145518663298453134d148616c82c48887019c329857515ba140423b85d11a6a194c1dd89a6853b11dc2ba808b00ce194c33e8aef0d6e0e741cb87d91456140462e81a5046a15a4695424f991e1a120eec901063e244a067c2eb19e9022e4aa808b03ba25544d9808b92aa1724494895b00ce022c298893707c2203c2fd85090b962314127829d11e6033c5b2429d8ca62b2c33f424f8cf218ac2e489290a6224dc1f0880f0bf614242d5824f036605262c680cf8f421b8450040ad95a2256a045c95b00ce255448385c91252172c46286530116033c47980ad13d624dc1f085591232052468b804f86d2013a0a4c5fb06ce1a0a056c0670ca6022c06788f312b6255448385c91252172c46286a5015a246449b83e10ab1033e067804f06ee345a067c375009d02b648380670d4a246418f86190116256c4aa857508ee172c462865315de28ac3ec84ed1a2e0dd447984df18de1c92045c0670ca625b403385f9088601cc038895b12aa15d448385c91252172c46286a30d4a2464045893707c202b42ac88f2815b1a94351807108ee194c0278a2b0a02317427f8d350c5618842e4856d18ae31fc056833919fe133a045c919129a241c49486530cc6134424b8aef067e28ac1bc84ed055e12dc455817105ae21d401c87450e921bdc53f80f701ea152c0a4808b0a42033c378878883bb019c29b853503ba019c4308d1683bb019c32986210cf20a740ee4b738ca6289403449b380ce194c08a81dd053a26cc512837106e62dca08ac5e70bd6045431449b380ce194c2af8561144a01b20a7ca0b1435024e27c89b317ca156c0a7809296b706a462e8d10800709fc0014a2b94562f940ab809295bb28ac0498be495a3137c4794acb8ca60ddc1ba896d1a2d28de2938d0093d714c451b89ea833f2f943f982a9033e317251bc65308fa1494641896d009e17ec6a04a1b9a9213aa4f5c65308fa14c4292896d009e17ec29487d98a621d2e3298a0a82f705ec2ad441b80ce149409a8be50836133c2ef817905ee0ea22a8c0510aa118b61b38a1a8a4b194c298867c8a4724bc47d8875121913ee3e88a69111912b63a58666840f08bc115820688df0a340c94461801a2ec222dc07f00f6153a192c2f11155080e19881a305020a920f3c6af02ee1f620f2c2811596015a0dfc07b00fa0e420b2c00916e9034612c832480cf25544b181650cae18fc31d85750b56019c67b832f1986172c46e8c3b05b218b461484fb164a17ac292406782ca195c31f863b0aea16ac4ad890700ce257c0df85d1118a034446e825712320b6461484bd098a317445584b317ca080c04f866515a22ad43e881e503ce06cc37b80f301760b2212bcaa904be2bda0dfc16500ce257c32b863f0c7615d42d584d10bc2237429181a70b0606fc16d8d151a6e27ac61483370062138c51b809306c6308a0dfc92912b6241c42788130c7a18ec6b688f312d62b743e8845b08c229045ad858b037e0f5c1ed81b3084e12bc67d83bd0ed600cc044800080cf059432b863f0c7615d42d585cb0b92231423788dd00ce0b646148b2518ba22145f28b1b016a068460b87a5146e275c27184ad1071019e4ad8657120e246412b8aa90fa21f5c52086cd0b1606cc03388ab11023236258894c8c5b1abc16c846b0c5a11a463e8cab0745321e65582c69853015464649eb98ee0f3468a4885815e2f9210ec477188505964b18c2912b605944af821d065e16ac44285d11252148c46e81a704fe0b6c69b82a5063227ac3cd87bf0cc213b458649eb955a27ac49b488582ca257c4ad888b10260cbc2d585e1118a12f4262894d115612cc49b8d6f0f822b5c55a8a970fa209540db88030a3e127c0608884985305944af821d065e16ac61485d11252241c4ad88f312d61f4c5578d6d13be2534096c4f9025930a60b285ab043a0cbc0684b0584fe160c154855f0ac22c124f5c47d185227ac23f4c83882a12ba5cec62918ba2e72614c47d1575154623b80b71009059610e88dd02ca33dc66189630a8e17242e586070b56134461d82d91852320c2608550990724a44ad8937141a1e8437083dc8aa324a44ad8937141a1e844cf83e1118a22ac2a88039081a10c4233876d06762f8a621c159092930ee48388c512b623cc53781bd06a21e8c39682b105aa220e26088aa82cb05944b1416b82d61b720b2c8dd043a17242e585ab08de256c494890702ca24dc506897f0fa619942848d09040505964ad88c51116204c2d5847d18522aec16782d905ba315c48c88ab01122aa418f83470fa21f5c52086cd16b6162c1c683df07b605944414c2984fe11f455d855f0ac215b45828cc08aeb15d4012421d91ba0a0410e85690105148e284832f12c619943e887d314822abc2914c0d955e277a53cc28106291da661489628c533174515429d809e15842af864305390af626e8316853b285c29b853500d62dca0eec769043a00942c188dd034207741b8837307060af20eec0250b0623740d082810ed229e4609829d03ba18a422041dd843a0c5c08e811b1a0e077443081c683bb) (ReplayFast.packedGroup 6 0x34a62e782f3189928fe1408c13182a0a9c0d480b100ad15162d68a3e89fb1bb400689e717fa13f42a243e387c6162250fc3e1143d344e32b88a918321a744b68d0b17ed343632b88db18321a744b68b791a1714dc55bc3730d010e4e3058ab7072534260b6854a9503119455685ad15010f1e017802b005a272a1ccc1a70ba216045d88c4d078e0e62647c6a50ca634244b6880f15a2323a684c6530d4a1a044b68ad09a0f069c5d88211041a090c0f0472382e20b4c3588723130533d645288ed19df296c53286b099db33844f386ed132d33861ba8c948c6306cc61f43ab85f20eaa21cc637087218c2667c367192b1a74647c5fb0cfd2cd64728b35116d320e004800d00161e1a09dc00b0512314c09d8646825b04b44904c7f91461a6444d4c6b925e1a6448645698ad615a2240c6570901269e32989a6983f0ccc60f4b5d8c222d721d5c6af075529d634b8a7496b711dc5ad42578d2e095a5e4c2d9179111262c3844897571a2c5d545578caa155a2b4c55d0ad1098e03e826280c71a3c03148918a72224230cc24d0c310af626d82bc943b195c50e459380aa164a586c49316192ee60098bb8810b1a2c04249a78a62269a0f2c65703c925b6329896c88ff190423f4c598ca6341a624c28318d5311e21f85ec972f11dc5cb4c1f84fe307a20cc303083130ee2288d0c986b0a0c64a4be3885a2f8a438c55d10e100c61198030985301ec03e8392838307042c54c2386ee286a608c51115ea222217ec2fd11dd302631c844f08d9093e12788da88fb1a8423e8092980b29ac5a2447d8ca619f4340896d0bf611f25e4c1a71a2a0e7c1084bc5978a16c42d688c2978b249c2d788b6976b16bc5374bb183423042582c99d13d92b2635086509507044c04e4a7385c21a1251eca0b0d0927ae323818b0afd271e0d08192902f21d4406c9e10d611e6616f86508d630b4c51e4529837a272a1d5c275041e08440c48c5903620eac1188a828977205c4a5447d8ca611f425d8a0b0a5118ae2d888be8907236445788d1119e23545e2880c849f233434d88d4823f120c275404f823e2364315804f023e15d425f8949169a093c4ac86950b9e2304358865308ee240c2d5879911de27ac4e3891493d7194c35082ef0d0228ac27f8c5d035229ca3ccc5cf05be15a455d46b18c56013c08f84bf12922d1c127895d12b216ac3d784b5126518ae08f89508b9b0cfc61a444991b6235446787991a61047e0278449097e093c35885cd0c56047c2d588cf11a20f8451846b1809e12d402784490b9a047c67745f18d6210322bbc5e90049112608f88d6873709240f0411f809e0e6c2ba811f0ca62c1408f86530892013c12785770c960bbc378457798ba0e6c2ba804f0b9a047c32984b508ee15042a885f0821f290408783b686f7241449a88c3124e33844788559122d047e027839b0aea12fc2a885cf0b9a11dc12789eb0c7618fc1bd88850c9e1924614805709c62b2408f833d00e20a94200857695933024271811f00de055c13c83a886f716ac224804f0736173c1278575097e27ac31f863b0b9a317461482cf05de0bd425a837a93d7013c1cd84bf0b9e1734224824f0b5612d44f582cf05de0bd41bd49eb88ee13840278477073615042ba85510b9a12d462e85f18bae02bc41e87d907f6275a2a0c5610a81175e0d48cc1180a160a1cdc04f049e27ac2eb82f30736194c2f88ac9160b28ac32486809593093c22489eb0736013c179865309fe31740d18a730c921bc241ec06900da01ac50d4207850620f43238191040d29ce63e848f055917c623b85f08737013c4f585d7073517c66a6802509c20f242f88493180927ae027824f18911bc6340867d05c226922eccac91201112602782df04fe11242ba85cf0aa215a46148c5d096a221426385d9067a0a940d08839182d176613f82df185231742638885096a154437881a10bb11bc613f82df182e27ac06f45698ada15a4582444984fe013c16f8477049e29cc32986f10c8e17a453180250aa22dd42b38191031a265c2248d2f06ee02d406f4b758ca61f646598bc9139929ce261839a93d709fc037836303b611221cdc4bf0b5612d41cd462b8c56013a40bc8bd11d62ed4488479d932e27340d9833f0f3a162a378c04f049e18ae32480928c37358c3f9422b845208ac155461986ee259c4f389968ba71a845394443831200d214ec3e1102d093e2d5804f0ba6171c127829d08851766263855309fe138c41c811f02ae2732221c957128e1a2c25a8cd91a150a7625f804e849f013c34e86530d0225b433e85fb0c2a009423b8a2b0a02053a087ca691482043a096c6991215043e506810e8127194c33e8c230d01013e096868700ce194c2d5895b049e27ac49b829d118a013c2ef84bd1a8629cc5ba404f80ce04b434386530aea311c2fd861b0bf2345c049804f1a850a762e58954849f04b45e1812d0d0e019c32984bd0bb215d431586f1065a1a0a096c0670ca616ac045895512be093c2e88929176204b414e832d0c32110a611c61913492ec64ad8937141a29043d589df1a122532127c08b12aa15d403386530b561784127832d176211f46418bc989c22f242754bb1918a257c4ad89070ca624dc56e84ed09fe317453a891911ba13140d48553115623cc06382d5037a089c5374a75863e295453a8660849f))) (q (q (ReplayFast.packedGroup 6 0x130c087812d1836194c09d86810a1214dc42e8c83194634c40b2413b86ee33b45bc412d8986181c087812d1a1613f46a28d1310ba320c36881651a823432096c10f040a047c23b8653025a04ec2ea8651059e0914340853710b22fdc2308ca317fa2dfc1a08816848b194c1bc867b141504ee08784c308ee194c09d853714161a0209dc85d17ee320c6518bfd0da20592096c653130e19fc29b8378821f131c08f82050276130c430865319c217ec2928c95048a10e42ea85c70b5601bc23b812d0c8e087441a810f06f617bc55f85da8907251c45288ed12021c8c498437b887211dc146c0251885043e19f84ed021d087648a889b121a242c45a86d111c504b62ea85c70b560cfc321820b11ae08742768c5d09fe11b4657803104620a94167810f821e04b46358c7f049a0f841be88ec849b252434c8914821f07743e18a69021e09720eec1dd0cc1043e3e187c91482043c3668515114e245448189ef11dd082e2b78024840b11dc3298a368277194c09d867d0cfe1494263824506ea0dc423b8653049a191c2618509040a047c105837a849b14241b88375040a130c54e4205823e194c4db8a6309860dec01e84828277131c2618653153e01bc1268967048e0814340853110920fec146813b139a0b2c03582e711ae2cce1e5864f16a10a3632984770c8e1a04298811f051a082c1408448841714c4284803d1a46173c6b3820b05210a36284837b051a348c4eb806a963b2fd41894a9f8986194c037824d12ce081434085310c862fcc54ec5310a1235fc69142058ca61a042988331040a26de41185668bb711dc2ed47b789860dea102c6530d0214c453184c3007a08146ab84839ace1122102c4c30c86047c32986810a6214241bd82af18a230fc16280bb178a120c4ac8927040a24d2241cbc509050dee66a8a9f06f61edc18f883509751ede48a89111a7224321bdc37b12b112ee5e284bb114e23044a4891504be05c41c944bb978a12ec08787ab13be2cd4485411f8d42047c3db881b8ca614d44fa47b78ca61a8408f8c011b2a11f6004800b001a11f401b85b7197911f62ae8cbc823f12fc3db86a10ca6047c29a8bc708fa013c4df85678986112208fc11f097e1edc6ca84c70d42194c00483670d0219fc29882470986159c4df84488acf2a7405784498892236208fcd9508ee194c682811f0f6e365426386a10ca6206c2b383670d02142429889b700d615844c649b7823e1a8432984c71b2a1edc40d856706ce1a0429885090abe26362618d228acf002c350800d0ace2c1c599411f9b2a11dc3298647023e003c146898d001614d451c498d8d42365408f865308ee191c146818b05060a2400787b7098e0d9c4c686810cfe14242988247163a2a742618d230afe160469e848d136d2c7609a80b8823f194c23b8647199e026458e8535023d2c7623b86a11b2a333c3298647013202545c688230f6e131c00484eb06ce142429885270cfe2c741238a9d0986348c5a8848d17f12a7623b8a9d0aea15da54ec49516da2a72667cd9508ee194c6678d058a6a2f1c51c4ccf898e206c6674a1f8b5e287a40dcd950d42194c2e9836505ca14c433f88491035333e3db8d95098e1a843298ccf097e12d42618b1d001a2fdc42e860117fa328c64180150cfa031c2848b7a963b0be435083671ab209a434083a9026e2c72667c6530f6e365426386a116660d9c03586810a1214c426183fb199e26fc69183cb16a1333e4eb85dc966705940068bf710ba18045fe8015176a19fc0de82d50f460cfc59947b79b2a131c350865312da130c6678ae7001605944f3800d0012320c5fb84b50f76341442e87090da21eda384c36505ca1c22368c3e10da134162de8d048da32d940de82d50da1365635086530a6e300a6c9c3f91b0136460e782e712de2b826c7c8f9120a16cc45947d989d6138409987d89a0b17cc62f48658026002c1fc85ff10c9074e2b2828d001634142ff81d29b1b0dc458b4d8b806e36240b08b17001936262fe83f30b41361e35589a29997332c034424388a211542d0417f848e090c2d141619b021c644c485a281c303840bf8160806f00d401b85a49b0b0fcc1de420187da2ee20e9c6570b46074c1008c5e9b0316944b385a0931717141fc898b1b01360e2d184530b4936061fc80350b49285e275811d061635f432343318cae285a18ac331062935fe2af856100d535f62af856100d9285e1478a168c5718ac49143ab8baa0eac265803c8c5718ac4a84d7b90a20c5a6bcc01316a135de32b8383196d356617c8d589aeb00f41084cb781a60a1c3c9855f17ce32da6b9c581046215f26a7c1a9055525ee1af868090ff0cb44bd436184da0d846a746dd900e210c43f86dc9ae300dc01984ae95cf0be43558ae684d709ac0e5820e81a715840694d6d8c7218bc12382769ad706cc4f24d698c3e083a565cacb1209359e2e782f31a0d35964cb87191399357e376827a978b2f144ac88c10b6624926abc2e715c9354e4f9854c81bb03742754d51806600d41644d4f87520e8c09b817c9a8b306434e896d1946342e32b8d0a9a831a7453e4d2b99a619925fdc36d01aa273250ac53716e51df62f28a148ecf15842af8bfb002a1d9c3dc8d2b0ef934f602980510bd934e6540890a9a6b01440d4898e9a6316c454c4d2b8b5e26e25f6cbed0ccd) (ReplayFast.packedGroup 6 0xa540c58495012a0a4205cc65308ee008c2ae86470b6e335c69f828f006e0f2c6b985810afa2d4462e81f9098e125428e8d3d0171063e04d8023023e063c13d818f03ba038404d802308ee194c2bb81cb040a353400880130ac6191c5dc82f30521072e07081dd0aee063c04d8023023e194c29a85371a4e360418a8c2717f2014c3268d490bfe072a224cd8d1a9a158c6c48a1c862b13fc61385e9004a36020eec09b0046047c0c781dd04f71a742de85f3039507760c784bf01c2026c011811f08ee194c263864d0c9e206c66a81af039617fc0ee84ed092a027c13d853714561a0213dcbfd194621642308bf70e462dfa0e5c81b0ca619f433f853706f209240e58160831f063c01186531b1a0384326881b1a1632f20c7c18f01c1091614782bc831f14dc29a865300461934327818f0bfe09ea0c7ca4d18bd05be140831481c3008c23b865301c205bc2ae85b70796191c2468bf9013200dc0c78d831a4e16920b7c0e10046087c08f84770ca6131c2468491170e138429a8d2702de15dc328416f807a091443286491b02190c69040e1804611dc32980e102de15742db8d73067b3174621416f81c2008c10f84bf0136047c23b84c702de17143288687035e077427684950673027c174c483122507760ee87c70f9229fc3668913128e0ba4232854f061705c445242e991ca22744f788f88577194c51e416f8046087c0b784770ca613840708023043e047c04d84c7097e13b448981af19aa28640ee89470f8a2abc3048a55172509f62fe8a72843f1a7459d41af835e245a0b7c11f0046131c01e85350a6e091428480e1097e235c2a8880115f209ec11b809b023e194c23b84e909da317410f891319aa28640d7883503ba251c3e187c70dee2b1c53f80171672152c2a4816902de2c9a070c023023e11dc3298cd701c215742db8d3f1ae619442638b5118ba0c2c34e8675007a32ec62c8537039a357a070c4c701c2047c011803d0a6a14dc122865308ee335c46b8d3f1002158c035827b8a6e14d465e42458b8a194434e86751abe07345a981cb8b4e158c61d40e18046194c07081c78be6261a070c09b098e00f4070865308ee008c66b84bf023e286446b8d3f10020a042b18be11972067c3da80150f0e1eec3bf87b904be0b4404f869b08ca00e40638613135203ca0d2c56300d9038601186531b1a12fc08f84770b8a194434e827b0392069407085011341069623b8011051e04745b980e31866123c04e40e18ca600d42b18d8b06e6046c070413b8aca1de204dc65308ee008c116809b05ce0b7c09d855d0b6e2e3459980368277026c01184770ca604ec0d281c70a6a14dc69381cb00a62e5c6a4864d0489072e1ea8c27040e17fc5c241c78ca608146a685630fb232cc32386810576192c2d241a58ca611dc011822d055e1e4c2b18c271a9a13fc29a8537070601ac27e413b85be0ba432980230276193440d8245034a14dc65e41a58ca6008c122881b08ee0c2c3408051184504ee15780230ca6193440d8d0b048a13f204dc65308ee008c11684c7007a026c2ae85b7157a2e3401b865107962d440e581a48137194c23b8023098e08b404d848d17f213845c38c5910a209f469386511b0219e459e409b8ca6008c263809b007a04ec29a853704fa194433c8675038e075c5b58b1284fb14dc29a86530c9232f4122c37518c504ee3298477004608b408f8c750276194434e85e902ca09f4122827f0aa220045ba8d50848b0ce468c830a845b0a2466f4165839e09ea09dc0230ca6192440d86810cfa32cc62983770c3200243c1409b86de0a1c6bd82c6804712d4261809b023e11dc3298165048a0b2c011827f05be2aec2af8d51015e34bc15381a90ae6154419e40238276008a0d2c30b034a08441168584861711dc5ce42cb85122612122c09b08ee194c1b78287048a1f3415e8d76848b0dbc65b41cb8a6a14dc33c81c703960b2c162828b1091081e29a85370019026e25a809a840b0ed46a6409b89860814011869d0d3e112423b809b0ca6034c011869d0d0e047c14084c70c8e00f42af8d67142a1d9c07187e4840b130c0b2c95100461a7c34e8953128e248c3438a81126104b65458b228137131c25a84c3023e00f404d8913043a359c466409b8046026c096813b8d3a1a7c224412d80461a7c34e803d0d0e047c6b381af02ca20d4096831f0975026e011869f0d3a00f41028687023e11dc329813b040e194c342832d0ca613ac04d8a38840f235c027847705e60914037815704f618a410381e0848b0b841bc871912f908162638204846b1efc66242058986008c34f869d0a62047c2848449131a1edc2618203807a359a0d7c8a911e2252c49a8905031b20344f7413b827617640b2c8a7118224cc48188ef101a012a09dc8a911e2252c4828acb13c227ba096c8fb11c222cc47c810f8da22262011c11f08ee194c01180730a6a25b434084b509c213ac62e84f9021e0dbc50b830b060e191c09688d705e6080a096c5e904fa08d40c681af18f2130c4a88cd5178a24c44918947146622a454088f10da2230a087c0230a6a047c4b6865308ee138427c84b50de2013c3cc85668047194c087812d0c0219f433f85250a1214dc651813b098e13f442e800d0012002c00a8bf7018e2dec011413b823e279c38c8379132e2a42096c4b5098e)) (q (ReplayFast.packedGroup 6 0x2a462b8bcf14f6246418c80b982e22dbc33040a9926e2aec6b988f30ba216e406388c512b62ed40de82d5044d026600183d108ee026201fc0230a6224dc4a6880f000602541e8850908ee194c1b8803f098a02e414088ab17ca221404f8c57157623cc05480dd19b6246206ec17105a6260a054ca590de500fe011880f06e2025405482bd051e00fa054c023101e0dc4001809507a2194c05440b989ba3174329816e807f317400183d106e235fc01f8d73016710544eb40498aba0122054c331015102b60b38b26807f1374329803f023d02a65f284c517062c7204cc6531885024e1f683bc804b158c2b2806a8007026423b86531a02026400186870046350c5e180250126013c054850118ba13fc13980b31811024e34380231a86194c4bd4003813211dc3298d01000501de1f0871c80070264012802308ee194c494894d12b6000c03b8c8f12be16b44ef87ab148225542708c5d09fe23742c4854103520f5c5e789d71ae101de00180230132009403b804f0126347462e848d11ba25540d485e70b0901de06e80038046009403b8c8f004a008c03b808b1252256c49b83e1129a194c48c80b9120e063c054850118ba13fc4aa85eb1a6a06a42c28643077e2c3415480ad0e8a03f447980031a6e22ac46285b10072102c4b8875a81fb15644f780fc815b241c4ad83e114d22b1c05680031a6e22ac46285b1171102b647980ad0d6203f619288c481271adc04940dd831e0a0405484ff1826317404c80250046037407e84b7091e066415381a305fd03f61b780fc81bb008c23b86530d6e155c43f868106de262425784b701b9046e13881a30421045653d883c817302a462e865301720d7c2c9818e817302a424680230132009432980b90116063c4aa811516b6161207ec653055e0a1c64583170bf617e408d84fc8173008c04c802508ee194c35b80b911ba0a0451285570c8e26946be89548173026432986808153347404cc025004614d429380990152140462e84ff08da02e43438d43101e09cc0a783670c6a00c42f583a30bbe07fc31640b98a4e14d405484ff08da317428080990046009429b808b1a2e17ec1338633016717ac4aa40a98046203c04c8527004602a46a18687016614d429880250ca617ec0a7826d06ce0dec05c85750bd604d45f240b988ee177c20d84cf05ee0ea41d180fd046631ec24a40a98166026429385370a6a14c4012802308ee194c0458d1712aa02a45868bf907960f4c23680b90bd615ec08981310f4a237414182aa817317ec329863304ce015c0898d7f13d601aa059c023101e0264059868710c102ce01189550a6e008c29a8d170132009404585270a6211dc32980d301520f2c05c40a997ca133c05980a90bd6315c2be414f8bf61a94136843881370bc46264099804a14c4293802316c201de4948937129a257c540895a804b00942988477012a157403b85f30b6a2bbc4fc82bb02c101de04a855d004a14c43298c2d18ba01dc2468d7280ef009404a80770bfa17fc04c8599134d0266329855d08ee191c29880d3051e28746b840778ca602542ae84770c8e0094298809900ee14040e94099896214c4011855680ef11dc329853109c1009601284770ca6026c0a780950aba191c04c8d0100ed026632985f30cfa1a1415d85a30d4a0b040ee40778ca602542ae84770c8e053c04d8025004606ac27084eb0a02317404c8abf1ae601c41e58d27196a01dc02685a483bb1a1413e81dd0ac605820eec68506f209f412483f90b4d01de0c5807700d1062e2b1856500d1053e04d8025004611dc32980950aba16d432385750316140427c81ab029e074c2fe8599143613e427f847711ba2d6c2a08bcf077a01a20e9c65308ee1a143a58d24829f008c0c584f9012a16d4329809b0356140401284770d6e206c0a78680835717fc58b867d06ce1ada0c5cd1d0137062c04a85b50135062e0d58095013714d429b88650aba026c1e5818a8357008c40780230a12149c0d584ed16c225542ae85350a6e219432984770c8e074c035828511b9074e4aa89d707ae24a449b894d0fea257a0d5c1ab0397008c40741ab8a6a14dc4328527004606ac2b1820b00d618145f241ab8bfe14d429b802508ee194c0e5864703a60fe40d587dc83a711dc1e58c428397009423b86530bd20a320d5c0990bb5047e1b8824500d502e61c1806a804b009405c85b50129009601184770ca600946c680950aba034c323828f1a3a13fc27c85570bfa1e943298023001a342c1b9811b023d009632980250aba11dc3238281031f008c46e40258a6a02e401185e3031e104c012820b17de3574103418f8046203c011852708ee194c1b88c63031e344446b418f89fe137408fc3010d6d02e623b86530172038408f818e81c315741e580d301c2191a0c7c6530891047e05c80230a6a14dc6938d810aba255205cc02308ee194c05c8d8d023e17cc342837318be063c4aa80d30d89063e2b18d88823f02e4329809508ee1574069857d1ae6191c623848101c30a3c01b40b98a6a14dc0e980950137149c29b8535004615746b98581031636045ad81ab040e09940e68cba812b2554011c4c3096a026c011811f08ee194c070818f0aba16dc32380b9012a0f2c0c5827d09d6349c6c980990b4a01bc4c5804c831714d429b8d92812b11dc6b9858118ba) (ReplayFast.packedGroup 6 0x66432c831905ee134451087d10f9e1f5428486f70f7e29fc00b88110cc213d41d98447084e1dac02382130d8d09262de899b033a047c2f9811303422d5c669855d007e17942c08bb105ea0b7c167898f06020a0c0d0813d090e12440ee85410556066417b865906321f443eb8a2110061b34284849b113e243443e88fa833b06742ae85bd022606842c082831a520fa4009899b082212d464c83f9035717d4653419d822616f43268bb082270674354869d0d0e044c2ae85bd1a6a266c43883cb08f2015c2be80b70aa2077430b84b50c9a131c24a8b2f138613b401883d703560a9c13f835f15410676089855d0b7a266c3cc8a4f0ca227643ed819d07ae0ed41f683b907e6281c2be82a10bd6179425f84950aa2289c2768249194e17cc6698291165e19941afc7d10faa200c53f849b06b3227c4978a7112190c96346890c822715742de8037050a34a425a81130f3206742618c9907f209240ec8d82849305fc507419d8aba2f2c08f41138aba16f401b81131045046648d894f11ea067449c4113896a15742de8037050a34a431e811300e201bc08c832501aa07642d284c307f10466089806f00e218f434e84b50aba16f401b82851a5234d42f580570afa0f3c1fc85a503b22fec08c8658822712d42ae85bd006e0a146948d35133600fc12481130bd6015c2be83cf1a4e2b4c03982768493168c6c185f7001100fe08f85f5007d044e2de855d006e02ac31e869d096a0a1412482df05ea038c04e811102261962124c59f0156014c31e869d0aba0a142de8d3513360a9c6098131184a02741ac84cd07de038c1248b1286b330ec271865886630c7c3304325850a04342974301823e17d42ae85bd0b4a259c497830111d61e640ea86170afa21b413f82df1aa203544e68315890e124467c411984fe035408c89cd013a139c055843b00ad0c0608f85f3129e16f42ae8301117a266c48885a5036617dc157834905a207645d882f51146334c5f6430194fa185c5d942f795be355433342c19ab6015a15ec0c70e4d01de401807685771d6c3fe8c5a85230774147c1a900ad0a3631d801303122d0a13ec4c7176e281213dc3db07be1af2139c4f11a11083666e866482d70e2c1c6825302d505760ae82668363083c106826f036109c62ae89d112ca0d8c4c442698c8619141de42678a7e000c2a142658b16256a033c00300cd07360e68269041d09164a0894b0e4e24d2113c93d128e1c9c498420b98fa0d6402b40e580220392103c63d0c760fb41e142058c7e18ec57081cf12dd07fe12983431741077626181dc83cb05fc31941df88f211ec3ca41dd840a07fc48d84c7115a24ac05b8053097e12d44a7817119a6077c47a89b305be231c15381dd05ae00e46098945165e2424277854b0f1e1e5c37b86cd01ea173443a41df83fe12fc6698207098e22b450280c703fe246c16984bf129e05c4495805100a6077417988c7007203d437989730d62079448441dd840a15442ba84bf129e28140ff891b098e22b405b82a90ca215ec35a81df03b9081e25f894f140a07fc48d84c7033b0674456420583fe246c26388ad016e0144322827f191223d41e58551092a2e8c5028cd3033a253a0ffc4c7115a24ac05b805105de019459289610c8a09fc64488f50796154424a84ed174612d45028cdd129e2cbc50441dd8986257402881dd040a131c16f81ff115908163218641016e33041538573192107fe47a80e712ba24ac01e8d670da2231a0efc4971256171c05b855d00ca246c0b881df0afa2ecc2bf83cb118e0684644879505ae00e423d882303fe23d406380f50de625cc3fe86b10e4e2b3a0ffc55d0b8e2ecc032805105be0a9c098809d01aa364c6548073192e270a0efc065123605c424b85470b8e02dc66981df0af615444a28b2f09de06742a588f50f1a0b7c13f87bf054e078618c866083bf02dc0298a0703320f2c4848c89181e0b7c0c688f483bb24ac1f0857d176615fc1df83d30796231c0d0805719121e542d880b708f6131c456817105ae00e4205875b0ec61ff43738c5b01ea251405d8a828397074c2be8073048e072c31741d38afa113c31c81cb882e289a0d5c281054e305405b823100ad06762a38497128a2cbc2778a8e81e3027c0ce80f1174e1c9a0cec945159e11dc0578d3f19ae158c3ca4193800623f20c7c55d0c8d055e2dd8bb2829f07240ce8192826b1714527411f8aba16d42d041158312078207ec5650fe50256289873a81170c6c369403f8b6e15746c0402385be09fc6494003800612f4045803f0046323c6a1408b8006047c07e8c5d0a02063c0118003007e022c04a85eb022903f668e8003023e03f2045c5bf011503f607e803f000602542e4818f050a22140578c5d0152045207ec00301fa047e1e8809481fb03f40e541158352161207ec18f0aa200fc00180951afe17ac66640a98062315204cc5d118e500fe01184770ca600fc5b08d01178500fe23b8653146e008c00181df031e026401f8095000611dc32980fd009e154423b86530a8202a462e81a91ae616142af8031022902a623b865309ca02a456e40fd8b7215742a08093104600da06ec5b90aba35ca054c32d02ae1a1204cc03f08ee194c0c7871f012900fe001802308ee194c2848531012a0f444af894d007e063c26288ab013213b462e84ff0352))))) (q (q (q (ReplayFast.packedGroup 6 0x12d40128081098600f400b811b022604642a580a50fa2200c078c49f114a031c47640a5954227f4052819d08ee3174078865706920e0411840a5814a2e9409d4119822616f44cd878b13562f62040c939121a239c1ac89f11331009600b84c7098600f425a85bd0ca21a1c10f84bf022609fc6528d91039e0814640833f0c82158c10780bb10a2187c2d383d7187613ac597802512ae02044984025929e24bc49d81a50e81005e25f8113128e044c25a89310b7a266c08989130b7a266c08984bf006a087c3288687098e130c25a8025002e2cbc4ab81190616152a08cc27f0f1e1e2c37b8803135619a419f8c3f139a075405d87f30fd6027c14c40178232251c5978291002e2434473835913e22e9200bcb2f014a20d469587cf0faa1cc453f84d90a961524215812702e2005c44b413b82e2225a052c89b11c62a2452d4071922223ac45186b111fd009625a84c70b7a1944343821f097e044c4cd80250bea17dc03880130ac60034052828104fe2ee412483d70276199c3e88a69100624c40c5891111d62234451418b8a22126a09dc249129e246c47a8939115a242441a8816814b11dc40084b50fe6191c04f848f0cae0a5c1744071900204ec26184b508ee200401b8b430506337c0ea828d0552195c19c402588ee200425a84c3014a00942d185a1006e110c61d83f90506337c15280710552195c5df848f09c5029623b84b50026158c42085a3076a0fcc2a880a504ce062c31f82811a49062e23b8801033e191c24786571642138a052c801096a01bc0ec827f052e123c0cf40258aca062c012806d18bd00d608984ed014a0b7c26384b5044e20041158035052f20e427389cc806b029416f8113044e2004115818b0b7a12d426184c7043e09fc25f899b165e2c7c14b896f06da075401a8479053f196432342978f321a1c13f82df187e27340ea80bb0fe6027c3f6829909de244445e829711450a66450890f11760a5e16b8ad884d724bc277892c8457029416f8113044e20042de84b5098e09fc06f8d65059217d40ea803507e62102113c0a505be131c261803d0b7a12d43cc8687043e09fc27684bf0226266c6528d91190209ac19f815b193a02ec1bf8383165e06943348b1e834b1f44401822682ff056c61f40a5896a131c08980a511d903c623b82810cae191c1c18cb8814b16f44cd84bf014a350453e868701e205fc0d282f309da130c01e8a5d052e0a6411584ef121e11dc6198230853313b427788a1090230cc3bf429789da13bc496848118661eea115c4ed09de09f40efc1df134225120d2c5bd133612fc0528d4114fa1a1c07885bd14fa0bcc6a081131336130c01e81a5045624e44568293831a2422115c8a5045623ec13ec4fb136908ae49889b514d61ac20d2c6871136246c48688f70a22031c4f687d114d2200c1158a5e82ff16f44cd84bf014a35041798a7d0d0e1424588817f1136246c48680c7098600f452e81a504922a843e88a6910060ae4115cb2303660f5c6b485a682ff2c442de899b097e02946a082f314fa1a1c078817f127222b416984c3007a29740d28249102e24220bfc50914fa1a1c4cc84bf1a8214f42de8a7d0d0e044c4cd817f1149069629e84770502195c32385630fca21320bfc7d70d9a1f44534834909da0b4c0b8888d071a148c18c82810cae11dc62483110c8e099c1c181a481e3244447588a3125e253c1a48ab1111a253a052c4bf022616f44cd80a5043e1a742f982f5096a03c448888eb114624bc0bf877b0e5a1ac447f865518322c2c4c38ca706e61134133417f8e3a296c1eb85091406071a078c003105502962de899b097e334c089817f0456251c26184c7014a246c47a88c7140a22b4495827d106a05c401c80f50de625cc358890901e230c2052c4ef14f612d426380a51136238c45a890d121e0b54063851108ee08c45508c0511ed08c614086570c8e337c2b187b8814b13bc53d84b5098e20d405288e71162225c4748cb90a2211dc5d588e10cae34fa052c4f509ee130c25a84c71262005e1a489b50a221f443ea87d70dee29a44018a7f0d9a005c59b888d1126207444e89dd01a22e6436a86eb0d820294065808d011d08ae25a84c30b7a266c25f84ed022608ac009856308f22f341da8495013e0a6c32384c7096a0a4a115c4ed045618ec3208565035a01541ea8495015e21345ee422b968630f40c4822904622b4c5e6417f898612d408985bd02fe193411582a3052e08bc3f980fd187a004c5a1422b822605fc32688010456158c09d422b8b7a266c25f84ed098e12d40bf864d02262004115809f053212243238293928e13bc14f8293165d0a7e25a84c705220a4e32b82e88523251447488a1121e0674169829084570aa46608645050612545e683b5006d05fe26184bf022616f44cd8651053e0a4c180817f17de15bc00983b5179905fe0bf805504563022180c5bd0ca20b3c4cd84bf09da044c24a8be51722251c25a84c709de25140ce829082ff35b421a8c09184e05fc13b42918f3e251449688a1121e22ec41380390d2627540b88aea83570fe464c8073035509265b184191aa9084e413892c833b23a41a4890e822712fc0ce811f0be616f40898bb105be15740d08b57096a00fc0a185e5131e049417a82cf050604f42c0899b19a60c04124802f090e12440ee85410556) (q (ReplayFast.packedGroup 6 0x4460888068821b04340344117822e01a206cc0d900d1029e0538068823b0474034428b88f601a2090c28b00d10226044806880230044090400f801e048206fc00f01bd14ae3438b0719a9149e28581d110061e3c17e852589de2f6a291c941128a24fc48f80a51259144e277801486bf131c454400986be2adc004437f948620cc5ae42fd9242247c44e88e5121613bc10a41d185fa074424f8a01018e227212ec4fd14d2200c12e8a0106fd13f641a889b116a0b5447144fb91fe23ac48888a319de24ba27ac51911ce0d2448644f1921223e447f80a511f513ae1a9825515ed0e662d785ad118a0e6449444e7976202ac15344e58926353c62e4439892e151c285843919cd133632182c90322305a257c3c90779055e01b81568873000c4a043b5816a33fa0b0c15f02c10de608d85dc850b000c49584c7007a255c00184c7115a257447a8d67118e1b4450241f78baa0be4355827509860454039843883cf12d449841a3895e258208dc4bf0006046c4a384b51262254c4ab8951014a130c491411b8006171426384b5098612fc01e88d7051a293c1798a5d0bd2337435a81cd073a07dc108811b0656255c4a3893119b2079a08dc11b050a2b0208dc4bb0346317423b800300d20de45f28bad076a1384681811a86f3317423b80b70922015c6c28401088107de23b800304de0e7c62e84bb00d607dc15282ad0c7e0de225dc643158212ea1ceca29073a32920d8c013036104ee475813b11cd07f62d181fd0c6d054e0a983a489030a0c24044bb8ac6159403444af92562a044ae44a18a9a2a2c52d44838a722a1a240c27f050a32c40d2447d88463182230ca9911a105261f08148889f1b444684449858e0b14424800f03b5110e1a88978813b027403440d5801a099c2fd89868067035401941cb83a6072c2bf436180de0d8221ec5c90ef909b61368cc6887709fc52941a5834a168220cc347137a2d245d043a38d960052180c17105a60e8a10ac50b083102b62a580ad0a91042e43c8300811b0c14046810b0dfe1c0436082150d8510d64688b310a22000c46f441b818e0b5452d8a651689106634d8a8e882f1a445544415818e211415e414b82962df20e5c1cb045209da209c98112ed10461eb8558881709dc31943f994de231213dc283050a01a20e0c4df0ab21ca4534897f16960704287821b04f50fbe05882dd054d02ae0558068871b14ac1c643ed8b662faa1f4c3d712c90f7e10c86bc87b722243e5806287ab02ec005432d8d0219fc19683c588aa099a1e1c5c70f310ee600a817109a615321d1cb9b00290e36296800c87172834533881885830fe464c89f68027004c2b28b42841f360c2d28b431a4e35e200ac69b08ca0052105c27f05be305c037815b03b630fa048cbb104fe34bc0fd8c170122358c5f383cb0b0107ee2ae8a070afe10f4607417b8d5e05ea04cc47b08f201a432083d10131066e2bf857d03520f4c02b411b8b4207ec2d440cf92c624dc005894280d7168c6c18602806f00dc036843d087e033c56d806a819f02bc23d849480d701ac01b806d087a2aac17580690ac611e404980cf016a0a8c01e85e90b822f42035c03700da10f455582eb054e0a94057819b00d20e2c08d406980d201aa08dc2eb006e0a940cd82a7015e2eec036843d1556158c23c8093077a00f41f98cb1039a003408d85e883cf03c44768b05120105d6383817482370bac00b81e7099d01b61758b2518fa0b0201bc2eb0c860a0c142838d006e01b41e5843d0bde082c05a829b041d01b61c682850506190c01b864505d62aac2f4827500da10fc0498495016a0a6c6ba406d871a2aac2f485ef050a0a0c32180370c8a0bac1058057016a046c049803c80d701b4035800c871b16ec1c5c5c10bd10e0e4b188ab128623cc48389370a322bd4571420f887a0f1402b803d13f5033e17582a7019e00c421e8494822b17542638c1b007a045410743818bee17d4006437f9206245447786b1114d0dee35089a286f3056466884e886e306240ec436f9236000c487435f8a7614e40064339805600b415a8828863b173c56443138a322a5a186c37700190c06498891319ea2402149c2df054d0a465a183b90b4900560b8854e801b002468b400b8fd61464544400985260c0425a8ca3001600240068291002a11f442e85ad061a0c24656430d801600240068291002a11f442e84b51946000c39f8c5b0eee25fc556429988ca2f02148c4b51946131c5fb830d195a0a6442c829117fa09f4149430d80061cfc004800b001a12d4651829910b20a445fe84bf098e118440f8bf70d320c2e2858a8e8603130c6414299801a002c00482990b8e1de2174c26709c10aee68f87768533266c5bc42978baa26c2149c4bf08c10a464f386ed132e2de2146c2f3002d045608a821084630c4c31f830c845709fc6264081887202046534227867e18c20efc55d1386069625085a4833f11e41e584950062160a0c5c8770006223a09dc5110a1623d400188e8824f0aec50f411984be11940b8854f0f222abc2a240a58b5a0c22045c519154d0206236805504ed009618e808a802f12fc0898947004a131c261803d0b7a005c52e811b096a087c25f81131336020459784d118ba24c42848511123623d445681df0525020610f811312ae16f44cd84bf006a087c3288687098e) (ReplayFast.packedGroup 6 0x68c35a80370a89031606280c10d7908a61148a29048e059225dc29f0e910dce0398d26822f0dcc08b4389897634fa0fdc4c7114622f416b80390b661eac38a87f114c206540d988d50b460b7c13f81fb01f90a7e16b80390b6605c423286fb133e29fc07b8b59002a027c51d42298e2e0a7c0e782e71452190c1628229071115162ae8bb28a5f16040c48b5081fb190c2b2856300d203f2293c9571382235a28bc34106010e1e1c3833089e30a0432a8475031d132605d810101390d2e1a5899d0a3d128632b806a89072ea43f5445581762842227c4ef121d0eae32a8d3e839b07343ef43a98b6e2d021d2c6a7180215121d1c3651a350ab61e5827a833f0aa40cf82ac86df142c288836e86cb12fc66a43638a2e146c36f40838cae020a149c27f0525067e321819f04f50d862b085be866b22c447283ed11c5093e46e82fb066a0bdc46488cd112a130c4678361000612fc10f88d311aa236c127850b02e211942504361912a232446688df04fa0d6e25f88d4866b236426184b505c90bde25a88d085cb23244678895089e22ba171c55d0b6e17cc28e89c303f2349c50342c385c624d213cc89505aa23220bbc177074a0ea419a8278853f17144e8415d94aa1f2c40c40758b7a1aac172836106ca1c2403a863f058a11240ed868301be18743fb40758ba601d422a815c80131a7460c865509060022117c4c9075508561fd80730bf2112c65341ad85be005a058c2ed18fa02c45e983a482ab003c13f8a11099a0a7a09ac6ab1675025e13f8c86801f0cac60f82d906b6274c118809702aa003a04bc09702aa0042096c5e7199901de193878a80d7232c26384bf025a0bbc47b813511c201dc035890502262402035c89911fe01ac2bb827d042a155a096c12d00ee30dc480412d80ee130c47c8017120a12fc47f8465113204d4470806b0d0e04b445984b511f606b44848ac30a2227ca0d6c06b00ee000c5ff88fd042a23da096c077098612fc47f88f9002e241444c806b0b6604b435088f704be0e8a096c13511c2078c3438077098623e400b890511fe11940358909120216dc2ae84b51762069447d83d71586144409641358586124403b82df0986131c01e88990586005c13f806b054e34bc11784bf096a06c40d685c5026a3294514839d071106b647c890511fe11940ca822f077e22cc6c781ad16b20f4c3b1875f18fa1c6c3c8852f11ed0b0e263807705be130c47c8017120a01ac44c84bf096a23fc47d82f70362048424a81cd00d218ec26582c3139a02ec1b18acf0a161a543678a6c86c71a3c2888a9a858701dc16f8017120a01ac19f82c309e20ddc1b1890911ee34ec4fe89f1002913c603b8d851ac9132e16f827f058a265c0ad8b2a83630b7c13f81d503610bde03b82df098623e400b8905097e23fc23284b511f609fc035848f054e34bc18c822f18ba23f428586950a920926637878c839b09fc11686470ac601a20d8c2c5132e043e0ad80de80d712fc035890500ee00d4465406b821e01ac484410f91fe000c27788fc80d7130c47f806b116623e425a83db11f501ae08788f70cc6181c03b82f90b8a272426384b5098600f40e68249073a073c0d8855d00d5092626384b511f623fc4708d330a221dd43e0410f821e15ba0c9cafb0935043e26388ff08ca1a3c44c8171096a23ec288854d0f1626ac44440779202240c03b88b3021e092425f801b11fe130c48284c7113212d40c988f8849312fc47b810f120223fc34c84c311960b7c13f82490b8e1e6434e85da8493130c48189050492000c25a84f08493241447f84c300ee23e4459890311fa13bc26381191131064e47d8567024e064a087c90300ee22cc47084b5098623ec47c84c7021d01de03b82f3119501de2d08903098623e42ee8687096a23ec03b869d0d561aa44848249053a23fa03bc4b511f6177434384c311f2240c2d088e10a4e23fc34f86ad0996242444c82f700ee1f42293c547120a177434389010986168424b85df00060c7447e84c70a4d177e24b89050ace240a2eecae51201168648085cf12060b9c2618d57098e12fc25a88f90d0e00f447f88fb07c2168448485110bb6190c05783cb0afa199454087d1120a29043138af10b21176e25f88ff096a23ec4848511120623e42ecc3e10b9b19943e888031482128c3f78590845708ac4d98bb10b7f157c03445a789de164a2d0c8ff1202355c34389030006165c47e89050a4a167e5458c5a8b2f1a7460d45938a162a3462d4577896a23ea2b7c4c311f1159e2a384f087cb0f9454b4557832624222a2c38d0d01053e31f863b029d150e03484948a7f00dc5d9423384662312103c95f040e24a42d988c50b5a256c4aa85ab11ba08ce31f863b034e2aac5d9849107a60aac11985ec873300cc086c10d0139081e4af85ab0c7a18ec4aa83d1142635cc2c08c47092a23740d080b7054201a402b8399040e256a29ec4c1129914ee2868a848a730fd44eb4537897e12d413345358b2e0754298c1210c8d14be3f88015117907062d881c082d70b5c0b5446188c22362296c6631a55074624b81d088331a4c20c43018d360c0208cc69b02310cf623b833c8a5709ec30d447b8a562f0a1bcc37900cd11e634989bc822f045c66543ed8d360fb21f7c283138d0a2e13f83ee824311e414540af85120482034c0af00d1))) (q (q (ReplayFast.packedGroup 6 0x4402340fb80221b52077c0110da502ae00886ba814f00a40088a2c80ff24441b7890c80fb242c13e889c80f7171c2f5819a80bb16c40de86c913ca0f84192402d859200b4162402f8592043c162402d86ee037a015c8eb0d32238a014c84f00fe00b442984b5106e00a4288805c8053017401784b5106e00b4429802b0946200c3e88889005100b60148403096a20dc015802f000612fc41d883f00fa12743bb875f1672210c03d8824805312d441b802d108e00a4015802f109612fc41f80a710a6000c10f883b098e0b3c03e881d093a1dec37380f502e220bc1778824814f12d441b84bf107e00ac01785110d7e128a03dc02d108e00a40178113109616cc2328821197e102202cc5810b0a190c2b0855f0bd602ac1554045834e0bac13a85cb176208441048045199234540df839b007a03ec371404585d6172c0d3827504222ec463e83370bca263c2c2855f19820f3c053803c805b213c01684b5106d00b6015802f00f620ec0168853109e01f425f84a5107e200c3c780450d0e1a7442584ef14da01fa022c84300f620ec015802f109e01f4252877b0e5a0f1c02c8045104216c403fc4c31065011632882cf1aae0ce2016c07b107600b4015802f008901f6285805c808b146402284a480f7213c25f802d005e01ec022c0450eed01ee0018853107e1444015802f0949017625f883e80b71a3c33240598b560f1a022c97f0b21010e49888a50e3a23b2020c96b02761992008c88b097e01040c581f510e6004403d807f10f603bc6a9404183ea21cc008805900b6010c02e8041008a01f4405888b097e21ec261886f0b3e04ba008c88b0022216c14b856f10d6221c17c85d503ee21ec3458ac9111d01f6445801110b617141188687149e01f414b856f10d6221c0d1822e80fb08c403e868b10f508c603e8663111607d443981f710f60a1407789f283ef12fc44541f5896a222a03ec88f111607d410f807c83eb222c008885b05e6217a03ec8870316222c44784bf10f613bc0fa888b097e21ec03e807f0c1e1ec453f845a83eb222c25f887b0022216c34c8bff10d507be3208290837f17440d382a50c8627fc13d412f90f6142c40840ef8a1614440c5407984fe07d2008c88b098612d44398011110e15bc02c805b00860174020804501de202c03d886f097e21ec05285a70315004642f801110d601942b3401180220b5c26388568023217c14b80ef03c601e461481bf06320c7c19f8867050200444318349111e002425f869d0caa1a0433f8311078900461408a45052630fc4e6818903b6082c6b18073061e08c432b812f002101e602c805b00860174020804501de202c3a280790b6207ba076c2df012101e638a86f710be016402d804300ba010402280ef101601f403c807b16be07cc0ca81b3037a218c13f82df132e0aa405d809f01da07da077c85f0b82159434380ef04fe218c140886700fa01fc445824b110e183c3d384b9135621ac4b586a1111d159644585bf01de078c03e807f0aca21ac25c860d0b5616cc100886e897303bc140886704fe218c1a088570f561ecc53486cd0d6231b443984b910f51596021805d008a016c020805905de15922e0c4c7111503be021804500b2016c02e804101de1b720f7c4c310dd03be077819500fa01e403f855d0b8221bc44585b70b9e221c2d985d316be07bc16781b3186e169434383d70be218422e9c07d00fe1c543d5860c8b9f222c089885e8b83130c44540ef81de217a2b3c043008a016402d805d00821b7214bc6990acd03be44585c101de0aa415582cf05de0c644358c290e8e2abc14b40ef911603bc2e0c5c10ade221a2e0c5bd097e266c43d869910d503be44580ef052f0a5c2dfc24b110d03be05a8857013e222c021805d008a016c020805900f201ec3d586f701ee03bc16782d505ae02ec152886310d626ec1cb8565986e1b7214bc07d00fe183a142c87b111e204428884b510e5092e02e805b00b20114020804302261b720fbc0b510ad077613f8c1c822b09ec0364037897e237c0ee8115051a00da08ac4c3098e00f40ee828505f200dc3558275052e07dc1258114874b173c115428591be00dc0ee85d5050a15944ab42858986131c4a78a051256334c456891b02e225742d3828512890d9e35383a506ce17f4568438d909e204c35e43678cfe19f41b3838c8b4724d434a892e8b430f2c24383a88aef252434a89588adf1a542b3c4bf10f51596173822a8aaf000c0ee82e70456237a2a2c5b500cd150e2e080668a5309ec32342e9970e0ba227ac57d1ae617b21d4c0af0c8d0436332810d0ccd067655c8bb4821b13d40ce40d781ae0432100c27f040209ea0eec4c303b90dae06f852a83bb237c46384b5098e07744ab88ad12560ea44ae85b106d6006c01b41dd91be131c45684bf129e24ac25a8939118e246c0b88cd312ae0ea44ae85b10b4e0dac4a282df08ee077401b85c70bd602440cd81a90ae60d8440243a9822600da1b6c17105ae03d21b5c93911ea031c1f08528861f0c3c1b6836b0019091e02a843f1ad9068e3568b06806f12fc4a78cdd098e22b44ab84c311be00dc4958961118e16cc232803914861eac563840d07ae103c1df82470b6e068a123c2470347068c50242478aba281c1d48d7313ae068462381210a8500de66e894f0b9e12d417989390ca2) (ReplayFast.packedGroup 6 0x1cb45794033897e130c01983a3050e1a6446a88bd02260b8a019c4c7096a12fc2618033006e06ac2048bc5043e064c122837283272f142ae821f0812000c2d588b7118622e445d842d0a4a142c3cc827f03621e3c29888030ce2064a122c55d0006131c25a84bf098616ac150879904fe06c40908531009219cc03589cd063e02ec17e85b3115209140b8803905ae2ea217ec89d0f3e249c48e87270ee21f8a150c2a10b660bf448e42a1915224d44a082a111e106ae00184b5098616ac34e8287089622bc46785b111b2157410785f30a5e047c1e581aa8897131c25a84bf098616ac0898799089622f444988b911760a84458444b88960b8c21885b1113a1e7c15088e48863229c49f88ef054313bc18542879216233414388b48067131c25a84bf09860a84218803312162334143c5b102262452019c4c3097e12d426384310b56116c46a88cf11a2225412784350b6205c45d588d900d615741078287010614bc0ea88d307961244243803309de0f5c2a58a8b15fd116e2d5811308960b8c288833303a2200c3e8852c8667044c16f827f1762082c60b8b2b10a201a419982a685c70b8c490444b923a16c4499433385be09fc0898c170176144424f88030fa227f4335833f00d60ccc03d863b062d10c645a88bd115e22dc44988b90226144413e88c111620f8416f827f0b990a8633184c7096a12fc26185ab0812087c35a8799054222d444988b104fa22e2150c5ab098612d45e2821f097e198c35a879905420dc21b9c90b0b66245a1b8c55d0afa15fc1e581a1168606941b98370854316ac261821f178a0a8426385ab0986087c25f86630d6a1e6427e8bc50aba12d41e983cb092215ec0cc84310b6606ba150c4bf0cc61ad4328855d140e0e6c6b982a1088f311c24a443387de01a2218c89d116e249c472890b04be0d24218819900d235ac2374431921601ac5948745096a29a4358891c885b000c2d98465116a224c45d88b102e213bc2a7830b0f2e22e436684f113de01aa204c921117a16cc4a542e38b62252210fc8af119e16cc46d41fd85b6359a0e4c55d043e1a742f982e3023e112c0fe403f8392004a019c03f0aba077c67c80af0066006c1cc82c70bd619340e542bf815e0afc04e4401834e0bcc5558491033d0ffe223844508190fae2f983d7023d0b6e2e5822b85b608aa147c28f0aa50f8e13f82d9164a17ac03c89b303ba30d41ef8c7d0242125443884370c6a076a058c05100a6125409c84cf0aaa0bb4058827b01ca03fa1efc3d3079631f402b827b1a9d0dd61e38494861b0dd418643cf8e4a135c5b84059834e172c1e38585073601640188494878b179428183c4878f02dc1b085eb0b0606a45d18057078b11ac22043ad8b062e542c2439b8c8204840d0858085230f5c05d836282131dcc3bd87310e5a136415a8107021206d4148437787a223743208121034216042e48376871b1904633812081c70e3434383d111ba125425984bd098a2f0c67b8d430a0e333463e81330c76190c2af8561054e027416c8b111806038a1c6c68711ba0ce45bb83d1071a18ec320855f06c212cc24a8503086e13145e18cf71a8600ec2e4841d07fe288a1c6cccd06ef12f45e1436f8c860d84155436393ae027219cc1a70ba22da211cc7ff0472182a19bc34716e10ca60ea8cfa864b0fac4eb431189ae0c12187c9f90702295c006423b952e08be1eb89d6819302ac10c821b025e03240fa4211860a071626a80a6830f190c1b080a882df12342c2401f885a007a04cc099086504762f2858481a7061c32b816f17f2047423b80d312a905be32b8c5d09ba05ba0e1c4010bd211020c3c2810cae255423b855f0c8d016e4bf87d312be061c4a6810f00b5061e46e897f0fa61e844cf89370cc6161c0c3894300ce0cbc3338b6712d608bc479875105b22ec423b84c109f212f411588ab178a24a446283e100722e2420683bf0862125400f83ad00d1061e331832f1031035e31f863d01ad043e4a689371ade142c00189428207204c067c0ab043204ba023c607129a1a5410386650fa2200c55a81b30cc6250c2598937008e231426288ab057a033c47980bb135e2372023c94d0d2a19943e88a410c0e081c49b83e3132a198c5cf8a47098a24dc40988ab018a033a000c6950c0e081c0d98657008e2abc000860a808f241c31f87d311ba1d94571866d123223cc19f8520800308ec32b890708ca24a423186070d2a081c4098187042e19943e887cf0faa29a452087bf14fe00041d98589098a22ac02384f7042202ac38681c503860d5a023c8ab1026198419180ac8003195c48384d108ca24a4231845d1026109c262876b0e7222ac023810f000208bc05e80a102da040c04786d88593244c13e894680fb01f448e42a591a2233c3688894852f1b44491401180220e320b9c01102e500a6014801106c50316014801101890a46014801107bd0a16008802908f900960088024815b00a4056408d8052004404641c1805200440e0416b805200440b542618022098211cc029002208e213ac0110651098e014826280c300440148060849700a40088974846300a40088758845f00a40088b80842300a4593400180520002104c01100522d2a0fbc0290d8107d601486b8837f00a40088968831700a400886de825f004401486da821f00a400886c6808f)) (q (ReplayFast.packedGroup 6 0x124c1ef409985a224a449b894d021e1fec4da84450fa229a4401809882f731f41e98581054612520b6c4e1128502665cc8098829f086408e409381262d5208fc3450686047610b828481f302f4455404984ce0034696868080770b2447640338b5600cc4aa88d7007623b40248a4f096a131c25f8931114a03745738d410592255a06ec94712aa254c06e8c110a4d037634380d70d6a000c416404992aa01242618a188093235c4aa8049007600d4261862a806b0bd445282ef122623b401a84bf128e1a640f380d7928e244c164830b006e000c49e4049898618ac00b8a188077255446b84b5098624c401d862b035a286201dc5ab0986248c263803d097e1e6434382df096a00ec4a985ad12a20e74114403b84fe0b7c1468d4112a2255c1f08cd90b9900ce2d5803311ba0124115803311ba012413f85ab118a00ec49485b30b62257c4ad88710aba34d402b80b7019a02242588ba3092a0f2c5a181d503ae0e646c9838108d2090c08f817b04ee2b4c2bd819f055604c415f40cd824211d40ea81ee811321c42ae8d3500ae02dc13f8089079603345ab81a107320c3c6c9838100e6047c64c8ad30c5e09dc1cf81dc819b0f2c55e88710aba34d402b80b704fe15ec1da84cf061e0ca41cc408990e2157469a8057016e09fc503857d092a0684018828b099e0c3c29c8398807700cc462804911ba16ac1e8839b098a00ec04480b706c2284c2f5895f040e16bc55e895a811300cc46e85ab098a22ac25e894d0966043c49b83d10736012413f849509da02240d481a118ba250c0548b770afa038c4ad855f0b5e257c065854b0a9205c422c8919083a0b641f183d70b9a258a065c78f0f1a200c398849f09921362054c4ed129a237413f8031087e077428389191a8604cc0b8854b0f1e200c24d8291093d02261e8839b092a2da401882aa809300cc46e8089011a1314024408d816a0bc40d3819e809300cc49488dd011216ac46285b112b6012425b8370809302242d58033125223142d9895f11ba16c44ad855d1a6a02340d08121098221c402b802111e615ec2a884b7128624dc0878425084602a44838281163228fc0248d43059e258c3b48bd5013102a646e84b7021e24dc05a8495027215445968943125216cc4af88f301520d441a0896312321a9405840a991ba02d440980a914d20822054c099059e07a407f80bb0571026615882b3036a06e406580cd0021023649488c50b62256c2d9895f10e216ac46e855d1a6a015c09280b511e6204c5038199033e0f2c48382cf05da09ec48c8a77068204c4260894d1a86026425b80f9126e043c04e808d056202560d983ee811b0c7c1a087250e561efc38286e114fe0cc404a8b9908be13bc0464099902611dc23a81ef12862cb408781b313c60822044c03311e623742d588ab0132231404489290b6616c44af895b10e2157469a8057016e028c503819f0796166c17f40a391ba21c42ae8d3500ae02dc0d0812101460f2c2bd827b015212c41b840a98aba133c4fc818f034a11b406b83f707020792051c12110e2157469a8057016e12542828133099e12043ed81a509560272044c2d5102616ac1e884b3097a0e6c49b894d021e031c52d877b0dce1cb44bc82b5175e06f40da81eb12b6051407a80f30aba0374503809302da027c0d084950112317405189430dd204bc21081f4813300cc46e85ab034e04741e884bd067216043218361013202a46278c5d027a141a08ec03311ba069c45588f30b5600f408e855d155614fc1e983cb123209ec0a789370542080c0d18d35131e06641558c250262241c18c834119de1ac4284872509c61c141888942840700cc1038202854300fc090420391ba09ec0c7414f91ba2aac1e5827b0b5611d40c7820715560f2c13d8475031e15740d381a310d2263c4fc800d029e035a08ec033125223740d388f30b56256c68385ad059e0bac4af8919023a068c0cc8907068206ac49b82030962350a101c8f31252256c46e8d07059e0bac48c81a712be04740d18199120e0d040d5893700ee32320d5c3e106f901de48c895f023a23740d18199120e23cc2a3817100ee0e1c4f741a3816e0d844c7411d87a6047203bc919165a197c00189630ed212b2019c033098e01dc20082f309860e9410140778066068c26388cd112a06ac25f88d50d3205c426184b5119e234421a82871192165c01b80770a9a101435f849a850f1a6413e8a8f11be13bc00188d284f310d446884c7112a23340b886990cbe2a3c138854b1192234c3c583270aad06ae01981a3097e0e8c46688d50356237c00188d309de12d4138c4c7112a05c446884350616152c464878f0986200c4678c5b09360fa446c41ab91aa131c44a88cd0cc612d435a88d11aae09f446441a3898e16ac17c8ae70346130c25a831d08f600dc0d588cf11b622542d688d9043e09be464824591aa234421a858e843f157417c84b50356234418e8037098e130c01e8a51040a073c4e7827104de168419e89ad07aa234a0d5c4c7098600f458384011792359a019c5ab098612fc25a84c70066064c2048bc5043e077c0d588b883bf270401b82ef176226fc28887c10fa2200c24d849f07ae02ec4eb81df00d226ec1cb81dc835724742d989348327266c6c388af11aa234444a88c904f20b9421a80c714b623643bd855d041e) (ReplayFast.packedGroup 6 0xee009895b006612a201ac3e1068206ac2ac88ab011a2312011c01300ce23744aa80230a02317427f80350bd600c40c384f5055a139201ac1a902dd008e4aa88dd0006258c009847712b600cc27484e102021424011890702b212541e883cb125209ec54c893709622bb467485730cca0aac4c887cf06320cdc48c402388ee034c27040138046237401180130b6e235a011c013007e008c2db85c30c9e19242e285bd097e12d401a804b01060a0401d827b0c9e16dc2e280fd096a12fc3248c01009a01242d48c850cfa0fcc29b404984f616642fe826900920f241b48c7d02a61a02041c4b5006a03f425f8647090e121424482a718fa0cac01d85e90882070c57489f48097008c00985b70b8a00fc25a80350c9e03f425f85bd00960a040418cd501ad012e25a84bf19aa00ec00180d68047004c02584750046030413d89d712a903060258475031e255204fc49f093603041e0404b926e00fc455801312aa16e42dd85b51252133c462804b157a23cc04f80dd065e0d9c1d1409f85aa031c01c8033013e123c0798be90df21bcc0da875f0ffa0ffc52d83d90a1203340b640dd92aa012c55e803f002616e426785bb01ba067c0c782ff050209ec1b38383079613e45f240dd835215e45d184948097004c4aa85b50b7600fc2dc84cf0aba191409084770912068461a82ab01ba0bfc1b3832b065e0e0a01fc013098e02d425b84c1098a24dc4a6892912aa16d44af8bc301ce246401f8645024211dc0d08943165a0aac5eb8319049100fe26384b70982131400989550b7623142da895f178600fc479855d01ce246402580b5092a0f2c294404b92aa1574494894d021e13b42428099177a258c3cb83ab0d9a012c48340e7929a24a408780b500660bb461a819f024215e468884ed15f902661a480988047165401140dd8a6a0fba066c2d5018e03cc5f486f303721ff452d87ff09ae1b5c008403f816a2af416e8c35024100ee01b893100d6229445f88ed19b2106a01ac1cd03620482011c73d0c8d004e07380cd0026130c25a80350046191409081ef0912062415440238026033407380350ca21a1c00b84c3098e00f425a8931097e00fc24880230d6a00ec45280dd11d900ee116839d0729008e01a80170986131c01e80031382035c0118165039900d616f803505be0bbc25a8931098e12fc66a80d7000600dc01d88a4807f004c26184c7007a039c0668651002e1a1c086803f0006270406b802302c9035e25a8931098e12fc41688a501ae23b201fc0cd0026005c32884bf0d6a00fc1958388807f004c25f84b5019a039c08684c3007e131c01e8651002e1ad408d8b2f073a00dc343893100d605842b180690cca12543e887cf09da200c3988807093e029c1094161806e191c13d8acd04d1046e00b811a821b039c06680130ca21a1c25a84c7097e073407e86471a7e0a0c03581a507ae043401b80410fa2200c021410d896a131c25f80031382042a073c0cd0026157408981e501c2191c13d83cb1ae6160414d844681c3121c1cd40cd80260d6c00984b511ae157407088d308ee191c00185470026039c01b80cd098e073c1378894819b130c2ae852f07960584066804c81cf235c2ae85a51b0603842a3801311a611dc17484c318ba349c6b940e191ae157400980e1021a039c086801301c2235c2ae84c30a5e0f2c0b080cd009a05cc0ec40cd819a0ea20b9c48719bd0586039806f1b25043625a801281ff130c2a384ef02f2233421a88d10d32126c1eb89c30be600dc33287d514fe152c0b884c71129038607088030a8e235c00984c7021a130c57384b50392334c27780ff1129043646b84c70a8e11ec2778895096a03fe46882bd04e2232410f88cc81c3235c2ae80130f1e1f0c07f84c3021a12d40b082a101c216040fc8c370d0e05cc573827918d105ce46d84ef119e2f6c468416191ae1574297848701c1043646b801301fe130c3e8878f0e8a151c2ae806b021a14bc0b988db02f2233423c80370d3a27140e385a105c205820bcc4c7096a064a0b9c4c3119e13bc34a8bdb05ed043646b81cf098e151c517889511922c1c35084b5048a00da07fc01302e603fc457806b0fa2235c2ae87c30f56151c019810d08f6236c27787e90662198420f82170c160c8c10c8260821b151c573851d19a62a4c01b40ff91ae004c2ae87d109a2151c18184b501fe05e42618ae70a3a0a8466980370f2604320bcc8d7098e1f0c3d5878f0a8e00cc23d88db09de1fa444a84350cc209cc20f860b044a09c413a417383c6235c00980ff8aba12d4073c4c3041d0396106803681630b244524093887224d2009c01311b90086065854a8027204c4aa855d004224640498647024211dc23a839b091606845d8894307a20f4c1558199059e03340098319120e23cc0d98341158a1c943828731060a135c0e2409392321574322828104f6241c4eb83cb07ea0f5c6b98581126e0a6c24a84ed1746043c6a1849b0eba0cc2010c9550aba079440983850a7e07a4322828104f609fc1008481120e275c1e58929004224dc1eb8d730b020cf414a829b092a13b40ea843f129a043c04985070936039c0bc812501621dcc40180ff0d0e1efc3c780e50cc2152c22f8143064205ca0f4c64702420e6c24581a107a60d720f2c57f0afa06841e581210a5107565d185051ae6)))) (q (q (ReplayFast.packedGroup 6 0xb3c17589370332246401a890680b3004c00a8021004600ec0248051896224da024c361098222ac47984bd1252256c01983e1018e1c744e58777036625fc02483cb086501261ba80488077004c01088f3004612f4494895b006619040908475126e0f8401d88c5011a22ac0638095139500ee4ad8475126e23cc36888828047008447980150026256c01181a70342231409081bd007624a41e884b300b2125201dc02111e6008c0d388c50026256c0de803b11560654025403b8066131449484b7126e043c0a44023804223cc009895b00760f441e983cb125209ec01180b5033e0d740cc82cf1232241c01a804d896e24da011c03b079609ec1e8892907a60efc4a6802111e6004c4ad80331156008c49b80c707c21b4420388c508ca257c2e58050804700ec1e5827b07a224a41e98023165a253401088f3009a01444af806f06c2021a037c2ab06ba066418c89190a2e241a028c94d0c0e068c0cf835d059e350c03b404d80760f2c13d856b010d00ee0118b2d129a008447980151286004c4ad80330076125405a80b706c222ac2c185810bd6257c02689291a22277c3d58a41010e1624117827a809b12cc2e88937118a067415e403b929a23cc4ad803308ea0e6c1c68937021e00ec05a80b7115617ac15e8d0f0eee17444bf83f8807711d408789370c8a00cc1558319007624a42678149011a06f4462403b88ea24dc1bb84c50cc208d44554021804609fc010894d165a00ec1da88ab009a11d40878489033e0aac26782d906320ddc05c8918809b004c0118015004200ec0268051092901361da88ab165a253413f894312b60f441e983cb1252154c48c8d4302e2164c49b847500e615043a6836101b208ac1558199013a04c4091806f062a07b201dc1a1024202cc0d08121002a020c24a4021802a004c01081a703420484059803b009902ce2b98aba809b12f424a837506c217842be403b8042068409085711575008625e89290076008468a82db06320134039c475157501364af89290046250c009895b006624dc1f08bdf155a0c4c28484d30f36258c3c487bf1a361982010c929007609fc00a801312b600cc46280210b0616042f083c70bd6188c31082ab096204dc2ad8c2b126d008649483b5115600ec1df8abb08ea008201dc3b5115600543208361092a26cc25883bf118a008601d8936802b008c4a1801312b600cc246801504fe01341da813d115600842a3850317461094211841f00e624a40598361030e26cc1d684b1118a181c49b803900760f8400f80070ea61dbc23340b38b0616042f58c770bc101ce00a804d0026008c24684bd00430ed4455827f027a13b44a1894d0a0e10fc1c685830abe15841b08cc113660aac16c89191a860f340b88073096624dc087802080e715842af84cf01b202740808307059a076c03983bb08fe1424381404d802a004c4ad8033035206845d18121009a24a404180b3096e24dc0878a98816724a44a681a7118a06840d4827f055e13b44ad88ab099e2aec2af85710ada036404e8c1702660b6402b8919086e04644af82470d6602cc1dd830d08fe22441668675180d02ce03985f90815020e090805186c22aea026c1a103522e8c009895b006612cc49b810f009a08ec034404d83522e8c0d381a10966043c49b894d0242231400a827f09da008c4a1801312b6131445580a901c601340db81bb00a21c9c3b988030f7e1e3c2a58171123207840ee40518026256c01983e50046250c40984250189013609084c51156065401189430026256c019804d0176014440a83d713ae032c04e854b020203ac07484d903e21c6c3c24051824200cc3b987770e6225fc26c858d02020f5c1b1404d8046250c009895b006629243934015891a008c4a1801312b623cc00a8929009a23140de805103522e8c259894d126e131445582d50829016649b8033016a01a445589d7018e0f5c4e5405192b6013446281bd128600cc02880b511560b54132842508461e8c39682b512ee08fc06180c7017e004449b8181064a01a2028c0510b06160401882ab016609ea028c4ed0c82190c15584b3098a12f418c8031126e22ac08780e3046a1982026c5d10672069c2c0803106dd0056479848d0046250c009895b0806005424b83e1007e231404688ab0e3a1ddc4bf84cf00b20126556895e807f0f843688b6511561e843708c5b0a7900564798937002a00fc009848d080612c425b88ab118a00e4011894312b600cc211804b032a01343218583087e141c09c8048809b06540de82d5070a04f4283843f075a181c53787a30e361cb40f982b5047a088c0618262809700e40de82d5006607c4388899314dd012605b8c7d0026256c01982ab0b36190c4eb85830b020f5c2538d3d0c2a1894310867d074e258c67b833f152900fe0d382eb091e067a00ac48d126e12dc45584ed0026256c48c803f0a0610fc4a68d430092069c2c285cb12be277c3d68014809323cc455891905a624dc009895b0066231417f81bd00720124321836119820a9c0ca831903e231bc389404988ea004c4ad80871a7e09ec483841113ad00fe48c84b7115623cc01f88c505fe12c401c801312b606f416984ed0046250c4098033129a141c05b8133027e067c53c8195120e27a405f81c0807f123401181a70962141c028813d0c8616042c185cb188d) (q (ReplayFast.packedGroup 6 0x1dc69480851146248449788bd018e0b5436889490b6e2ec40d2800b07ae24ec1be865700290216004863b0c7e34a425a8087113e247449a88b908ca022c3c787d1010a24b432b896b00d5022e01c82d5006629a45638a4106ae2d6420683ff0762007c3a78755025e291c1f34087801218ec31f8d290a221f043e8880303a216dc0ef40779262251c66c86bf01e101ce1778ae700ca005c03988be80b3198c34584bf19ba334c03289468087131c44a84b5097e091201ac4bf096a0302016c757031500561a8806a8027254c2328946801300d400488ed002a004c02c80870066248c0168043097e251a021c953124625442a386950086000c49e882d096a24c42cf8bda8087254c4918951006e02940f3402d91ae25440168037097e251c0f3868b007b144414e8227029100b646b827f05be254400184bf0b2e12d449888790086052409081b3005900d6043805900120054009803300ee225c47788e5119200d425f806511d6238c0158171007a000c47484b50b4e239a01ec4bf11d600dc18480be806b0244090800900ee004c0438059007a00544648d6711622394477889711e2030c01b8689006a239c0528aa7011623ac2848d0111d1030e00184bf11d223ac09380bf896a239a048c00900ee004c0438059007a00544648d671162239447788970a8211dc23a88e911ce024425f88f1024e23aa048c5c701c100be144802e80ef005403b82cb08ea01640098033017e024406182df091230d2061c8cf11a223641f084bf146102fe17380ca812300542e384bf00ee0b2c23a8059002600cc05f82df0342024203bc01500ee004c02c84b505be00cc06140778026005402c84b5006601dc065c3a5018712fc05f40af89de09c446640778026005402c84b5024212fc03b855f13ae0f2c55d83fb16a2114c22885c70c9219f467e4077802a004c25a8121015e0ea460b8d6300ee15cc69780c280ef021c009801500b212d40578c1710a2358c05d812107520ff425f8033092a030c2b480910526175c3cc813f18ba015c343843700ee00dc59780d3019624bc54c89488197004c02c8015010e12d409083a9015e305c05d8d63092a13b406185d718ba15a43cc868707fa21440488293027e015c21b8077006e034c01980cb1266002c49f40d3923a002c3cf40cb8f321a1c25f80cb01a501de3508077062e30ba069c4bf006e2cbc54d8ce481971e643438d870d3a00dc59785d913e60d62061c015097e016400980c1806602fe46a88cf086a118205cc0af01b2305a059c2d704be0e4a021c27f05be191c3ef84cd008601a41058b2a8087037c0c8817e8013005426180b30012236c043801311b22254467803511a20f8438e877712fe33ca004c0b3055e021c00a80130012130c4a88953097e33c44a38923096a24c41f080a5008600dc40180030f1e21e44168a6c8013005425f80b300120abc0438013098600f46b388bd096a230c45b88c1112622e41f0871d181a1dda059c009002a02cc57388af00ca22fa059c009010e00540098035097e010446a8081919a22544688435050d010602084bf098600f40fe8893118222d445c88bd116e1a6413e8171006e169c00188ba8083235c49888bf097e3504058803680130abc04380150026078c004804100e6130c25a821c80e7130c25a807300ca25444528297126101ce15288d88083021c00a801300821a1c04086950d1200dc25f894911460b5403984b5067e0cb2040c35f12b2130c25f8927096a1b442d14041802a021c15780130066020453787a10dc202cc2618040816700cc00a808114de29043d580870026007425f84c319c500760198a6f0f461cb416a8977037a0ad40a38a410f56096c304860b088a0954097870b037a00cc53787a30e5a0b5415a80c7003a012c26184b5123900760c2801c8103005404380130066256445384bf0986252449284650072290c3d58ac71006103420783ff0766007c3a7875506760ebc15e8be28013021c00a801300660e140048365010225644538a550f4e1ec44d58a7f0166276c01b40b392b2000c25f893f098625242898924810300cc0098009002a0e141b28087055e29bc3d086e1098626e4020c4b50585002604382af106200540098033008202044a881bd055e20c405987a30e5a137c15a806b001224c406388a4816729bc4a8408192a206f433780368083005425a80150026021c15783850b8e130c25f8831006601042af8561010200dc669834913ca025615781bd1896229c13e893281030e140f18095183202042fc811701a9020634e898701021134653409580060abc418838503c601ac1a08bf10e5225fc537803b076e09342184041802a004c04382af03c60e1412785c7098612fc0f2807b0bca02dc04a80410d3a085407089d70a5102561408199034214c2020c015006e0d241c28cd300260abc043883100d62fc453487d10081021e2638014810713bc53a88cc80ef0c3433b867908ad01ce2098bb48043247c28589208033130c497892d0032243448e869b004101be61f84cb02b60daa02cc4c3002900ee28a892e806b12d400a4023866a23c200ac8dd002a2552010c465101211941dc40158046004c4ad802111e6130445584bd1252005446286d100a1005601d8013002a00844798023097a24a44ad81a700b212540cf84b107a6) (ReplayFast.packedGroup 6 0x236a00cc0170012004c01b801511ae233c25f88d50006234c25a863b0d3a171c26386510396225417d85e5003213bc46888cd003a236200cc5f30d3a12fc31d8a0314ae2cfc6534017802600dc00a88d7097e235425a84c7002e00642cb8081119100660098037002a235c00b84bf11aa000c46984b508f602ba00bc2f9063900560048013006e12fc00184b50c7e18ec01980151a5235044a3802f124500560098037097e000c25a8033002a005c48e892f1262006c2d1893508ca182400c87ab00f2008c52081b318e1006e34e83c2802f005416f84c7002600dc25f8003096a006c00b869d0f3201d42e38947124622944a8882d122624f400ec69902e2164a00dc4c70012004c01b865500d612fc00184b500660084015801b06ca01fc18f801d0a16024c0b880b31175007649d88bd1296134c53a401b8012004c01b8003097e195403584c7003600540198a11004602ec013801c8057228428588a28043004c01b8003097e002432a806b098e006c019803100422284451802b06bd00d634a8afc8063230c45e88bb00571a542778afc804712d4263801503620b7c0098037001218f431d89c1142201e401d85b70b3a31f4257852a804300cc0048013006e000c25f865500d6131c00d8a99002a0b7c00e8021128e252c2db8c3706f61a1c338891103f62952010c039002a0b7c00980370006002431f80330042254c4a085b7186e13bc1bd80ed0d0e245c0ca82d702e2052a010c009002600dc25f8003096a18f401984650d2a00ac3048afd0b6e1ec4277837b053e243a00dc0330ff222744908021116e1e7c49384ef0d2a08c43c587a70a9609cc12d816706fd00562638013006e12fc0018033002a270400d802311ca227401088b712462d1c15d8a5a8047006c0098037002a270425f84b50066008c09d88ed0b6e2a6447740238036005417784c7002600dc25f8003096a00cc0118947117e22943688951026a00be4a9802b8d2a21e44168afc8047004c01b89c1098e12fc001803300ca16dc00e8a0d004e290406387ab19c500764ac8949127e15dc277850b15f9006e0098037002a270426384bf096a227c4738931117201942db85a3126a00744994015898e002400980370caa01ac25f8003096a13f40858015005e0c7c00d889f11ce24bc45c826b13de0d043a2830114d224d40898bf0803700bc25a8013006e12fc004865500d6131c00180150216006c47488eb027600ac44b84ef02e2169c2a588ef0f22044c5578022805f12d40098037097e002432a806b098e000c00a810b0066244403f821d089e044c1b28afd035d006e25a8013006e12fc004865500d6131c001801502160c7c1a0801b127601c41e784fa803701ac1a084c709fa18ec0c687e1114213bc285820914d2200c12e82b1093616dc584401591ca227448e8921031a242a009c02f0026005400d84b5098e16dc004803505be18fc31e863b03621fcc03484cb0b3a12441de4013801200540178035003606b416f8663096a18fc31e863b098e1e640d884bf0d6a2c9401d8397058e02ec4288013161e066c018817a8027002431e863b0066123c248806902f601041de89311246229445f83d7093e004c01c8b8e807706c40048035035a0b7c31f863d0c76351c21d849100d20ef426583f303ae025c655800d193605441d0402f802a006c01787990d0e12fc26382df0cc612d4004863f0c7a18ec019803b176200f4694820b182e1ad45958d63164a0a3c153819b087e05ea01ec01500360b7c0178033096a12fc3cc868700762ec42638663001218fc31d8d8705b601ec02980b7182e0a9c60980bb10a204fc0358041008600f448e89210666242a021c949114e23045d58914808314242718b2e807b12fc263803d113e24bc4868bab117100f63cc8687093e052440181b30fa2308461f403b9262251c4a8803d124500be00a801b05be12d401984bf005e171c2ea8931128e25442888923029206cc4cb84c700dd00be25f801500360b7c33184b5001218fc31e863b0066337401784c70cae013c1bc850910aa136c0728d290aea11245f287d10fa6057c56a8cab14822abc6728b15007601a452180df0f3a2492017c663096a12fc66e80330082131c59780e50fa21f545208a7f0076148c277802f12662d34561402f8f9e1efc3e88a41002a006c16f84b50066162c0d98997099600bc6b181e105250106498894712a20c24491403585ce1714102401b898e005425a80090c7e18ec46788d7006a16dc6c8820f0a5e0efc004863f0c76235c2db8d91115e225401988d1097e23543e087d10fae2b1c40186cd16b2119446d801b01fe233446988810941005626384b5002a010425f892e808312fc020804280b3223453584168087005425f88ea802b002401980150086239447688c900b223c4089830911dd016631d863f1a520f6c4584043802a151c0204015896a239c02184b5123a239c44f8547001218fc31e863b002a24c44868d29106a0d2445c80591266044c49a84bb18d90166486834900b9010625a80150012010c02c807300fa18fc31d8511016234a403b84fd0226074410e8041012a30e43bd4077801218fc31d8d2900ee224c1ed835e80ef09f448b83db116901ce31f863b128e228c49789111a52031c41a8ab2802b002425a804300b218fc31d82ef00e6))) (q (q (ReplayFast.packedGroup 6 0x12c4009895b0b7623144948607129a2f0c23284970026204c01984b711562f0401c83af169e2c0200cc013002a256c2dd88c5096624a424b800d0c0e00240198963096212dc4a68bc3115600e4232853b00c6250c3d587a70cae2b1c4d5890707fe0ebc1aa835300590056009858700ce004c4a1841f0846003425989290c0e002401984b1129a2f0c59689df0a762bf43d489630a1e1efc32a8661120e0c8c1908102801b006425980131252006400a891912be002431e863b11ba255400d895b008a2314010805300aa17941e98b1b033612dc1e281950342019c455804b11e60b640aa800f0172036c32c89d707e205f4352826d00190086009895511ba005448c80090c7e00a4009801512322374004863f18fa33ac455895f12aa006c02288c512b624a4479804b032a0d7405b85eb08e6015a00dc01312aa2374004863f0c7621c42da806d18fa34d46758057016e0d740ee80a28033004c00a891912be002431f863b126e006c010802311ba00944ad88710b6a01b463e8d3519d6015c6328018804b004c46e8937001218fc2c38045004a31f4675801900530b64592828e804b004c46e8587008a23144948937001218ec01980530bca0f4c0cd83c500ce043c4a18659029200fc0d9807911e5008e00989548043004c4aa80130036241c49b80151232257c40980090c7e18ec2e483d1142604b421e88dd0bd6155425e806d164a15444558b2d021e008c46282cf128623cc2118425018e042452d401b802624dc00a891912be002432a865711ba25544b189431632003c23888ab11e6031c00c84bd19d2002a00cc013118a23cc455895511ba002431f89290da2256c43885b50146068c1ae40158026257c0048033070a005448386550cae255466189631286006449b801b125200842da838b12b500860098385126e006c49480090cae250c32a89630a32255446e863f0c7a18ec69a8021174613041ba88ab07a60f2c55180571826139c47980b7188a0aac16788c5034200e4088809d028202ec0b1848280430e1400989370036002432b865512c6330c4aa88dd0c761acc5968021011a231404c88f305ba28fc2f281ca8043004c267401b802600244aa88dd0cae18fc31d85c907a2284c21e84bd0b0217ac6098023098a069c05b8d4a8033004c004865512c6195c4a18385096225342868b2d198612dc4f9894d14e222aa00ac01312be00541a2834106860d1c4b18019097a01440098929002600541a389630006250c2118345068604bc3b6841f12be0d0400c854708ce1a8c21281bf0ea2007c19f80330036142434185f3146a256a00dc013002a0d1c4b180031286108c1a28343025e1db420f895f068200642a38467084a06fc3a8801f11ba23cc4aa82db118a00cc00d8ac716b2220a00dc013002a0d1c4b183450686000c4a18423037e107c4098781003613cc10b80ee8037004c4b180031286204c05340198026000c4a1842303161bbc4aa88dd11e6253400c80231252008400d87728047004c4a1894d0a16255446e80090c7a18ec2e483d1142616042f584c5034202dc45580a90929006600988f305b6231449b84b70966004c4a688ab125200e400c86f500371efc00d401982e20b5c1b68c9f01ed0056009801512c6000c4a1831f002e1bf43e480190982006a010c01312aa000c4a1850b1402256c1f5849a80370e146a18b2d06610066009801512c6257c455801311ba25540018943063e005c38287430036253439b86e50e66200c534841f084a108c40984b1003224dc32d8219042e086c053824b018a00a428d81f7050a0076050808e803721d44f782d711e60b6c46240198026255446e8003128612c418f8013102624dc35887ff11e60b6c46282d701a205aa00ac3850026257c40980090c7a18ec3318015003212c427c88dd12aa330c49b84c106ea151425e8d3507a622ac49480570696049455487d10f9e200c3df83dd0432085c0df8331085e03ba00cc6630606196400440178026204c1828105020e053a00ac01312be204c4a6801512860074212841f0a1a11e43e787d70e0a1cc43668b8b00360c6c07d821904360a140fb8169029a006407c40158026005446283851a86253415b8016803b004c4af8015129a204c4a1841f0a1a11e43e787050e62006c18d80250e4208640cb401b8026204c10840178026002431f863b0a8623744aa809b189a22ac1678874802b004c1c280091a862534331863d0c7600544a188dd12aa1acc2a28d3518ba0adc44080171156094426280b503a6125425b83cb0af61d841608cff033e256c2d288f3059e35aa00bc0130012255446e8545063e078c1c28d43129a198c31e88810fce22ac47984c5096e02243b0895a802b004c4a688130846107c28684790f9e1f5c39886cd1716005445580170032085c067401980260e140048d43129a18fc0b48391071e0b3c18c8bbb11b9005e28684790f9e1cc45c587d7083e109421180131026094c12c828502d20534064804c802b004c4a6850d08f21f3c3988b8b0fae1b3420f8425070a350c409841902e207fc12c82850156053405e821b03e9004e2618033096a004c01b8003097e005446988d5119e235c00b8019098e13bc21a801b006a236a00dc5c7032500660048013006e005400b88af097e235400188d30caa01ac01980190106) (ReplayFast.packedGroup 5 0x474012c0130006250c0008007126e002431f81430ffe1dcc3bd87050dce005c19f8145069e0b3c4798b030589008e00980031286001c49b80230a36041c3ff84d90e621dca011c0130432000c4a1841f0846204c01181bf06460c840774023802623140018943084600340008547000e24dc30386610f861ef437b8a690e5e005c01080c705aa2ebc07980f5025e04ac0ba4021867e2464353866311e6018416c8079046e05dc581401b8026256c211800d000e24dc019831f00360cc43e187bd0e2a29a4401872f0d621ffc00b88f3067e0d0c652818b118a1c3c01c825f05ae060a00dc31f083e108c0068013000e24dc409803309e6006c399873510062abc11c401b8026204c08f80168033004c0018943001a001c49b803315322ab401384d30f3602ec06387bf11e60cc45088918801f004c455800b120e00544948955000e24dc006860712c60cbc007895b155a0f8402d85331881003e0008009002622ac005865909f213440068607065e00544948007126e258c552890712aa237431d8033001e24640ab88c509d6006c479801918fa10a401087d10cce199419f8509137621442714021958e200c28f81bf0e722f8c21383b31711006e16a844314d625aa00cc01312aa237421d82d903ba068403489d707e6025c5258b2a801f0034009800b120e255446e8007126e00cc12b8059118a23cc2dd822a8017004c00a8929001a237400389370c0e002401986550cae258c19789431816002c4ad80bb018e23cc650800f118a057448c4015897a0006006801311ba00244a68695000e043c409863f0002000c32a8943165a241c211841f04621ef43c583310cc2246418c8323064233ac08188ab00be02b2000c00d002600244a68695000e043c49b88130066258c44487af0fa21f4c494880314822abc30480150cae131400089071156162c10d809e802b00340098009129a1a540198007126e258c44487d3155e18242158ad70f9e08844aa87af12520f4439887bf11ba043c40989430cb22cb402383030cc213644ad8129155609d40ae88c4800f004c2598929001a12c44a684650046005430380090c7a18ec01988dd0036246400c85810afa35cc25b81a1034e311c45588c5092a00e4034853913ae256c1eb80068037003400988dd001212c44a686950046005425989290c0e00cc00d896300061954596890706621f1455789df07da08cc4ad401b8d2a14ec52189430f4e195c4d58417120d006601183cb07a60efc006801311ba12cc49484b1129a119400486950c7e00cc63e811519d62314455829916b100560098955002612cc00680150032000c4a18423083e)) (q (ReplayFast.packedGroup 3 0x24a40058907001e000c4a180190d0e346c32d865d0d2e00244628039000a146c0128bdf12b500260008013000e24dc004863f0c7a18ec019806d034e055c2818d6112b6012422a8026800b004c00189430846198c0008007126e0034303803303c600e400d8017002223cc0308021142209044ad80bb0009004600b834d084a108c0098007126e204c10b821b050a004405080cc8037004c40987370dca086410b8285014e04143998ac7084a108c0098007126e204c01981bf0ea2007c5c48499042e0a1410d801d0021006600980031286000440980090c7600644ad801b12321a9c0ab88c50072086401184f30cbe) (ReplayFast.packedGroup 0 0x84c1002622ac0038937001a181c46e8955002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1543322 : (runProg 6 (evenMask 217) (s1543322,get4 s1543322 0) p1543322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h53 h54 h55 h58 h62 h106 h108 h123 h126 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u60 := (R u62 (R u58 (R u57 Z2947 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2953 57) 58) 62)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1543322 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3922,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,Z1798,(R Z2855 u117 117)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4002 u50 50),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1249 121),(R u121 Z2107 121),(R Z3260 u123 123)⟩,⟨⟨Z580,(R Z4083 u50 50),Z580,Z580⟩,Z1427,(R u106 Z2362 106),Z3446⟩,⟨Z792,Z1585,(R Z2591 u122 122),Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3945,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u21 (R u6 Z1060 6) 21),(R u37 Z1863 37),Z2896⟩,⟨⟨Z422,Z4023,Z422,Z422⟩,Z1309,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3297⟩,⟨⟨(R Z628 u69 69),Z4105,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u62 Z1490 62),Z2408,Z3546⟩,⟨Z880,Z1634,(R Z2641 u123 123),Z3791⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3964,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1127 7),(R Z1952 u101 101),(R u121 Z2942 121)⟩,⟨⟨Z478,Z4042,Z478,Z478⟩,Z1359,(R u108 (R u106 Z2262 106) 108),Z3321⟩,⟨⟨Z682,Z4136,Z682,Z682⟩,Z1535,Z2431,Z3614⟩,⟨Z916,(R (R Z1718 u42 42) u50 50),Z2680,Z3875⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3984 u26 26),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1184,Z2023,(R u62 (R (R Z3182 u54 54) u61 61) 62)⟩,⟨⟨Z524,Z4063,Z524,Z524⟩,Z1406,(R Z2323 u101 101),Z3388⟩,⟨⟨Z735,Z4164,Z735,Z735⟩,Z1565,(R u121 Z2523 121),Z3658⟩,⟨Z950,Z1754,Z2698,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3926 u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,(R Z1821 u44 44),(R (R Z2880 u54 54) u55 55)⟩,⟨⟨Z368,Z4008,Z368,Z368⟩,(R u121 Z1257 121),(R u108 (R u106 Z2147 106) 108),(R u62 Z3266 62)⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,Z1460,Z2382,Z3472⟩,⟨(R u65 Z821 65),Z1608,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1095 70),Z1905,Z2902⟩,⟨⟨(R u106 Z451 106),Z4028,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1319 u122 122),(R u108 Z2203 108),Z3307⟩,⟨⟨(R u6 Z641 6),(R Z4110 u60 60),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1502 u26 26),Z2412,Z3577⟩,⟨Z889,Z1638,(R Z2646 u123 123),Z3827⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3968,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u7 Z1976 7),(R u108 Z3095 108)⟩,⟨⟨Z487,(R Z4048 u26 26),Z487,Z487⟩,(R Z1372 u123 123),(R u108 Z2266 108),Z3335⟩,⟨⟨(R u7 Z704 7),Z4141,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1541,(R Z2456 u44 44),Z3618⟩,⟨Z928,(R u106 Z1724 106),Z2685,Z3879⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3988,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1194,Z2045,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z532,Z4068,Z532,Z532⟩,Z1411,(R Z2327 u101 101),Z3412⟩,⟨Z749,Z1570,Z2568,Z3665⟩,⟨Z960,Z1772,(R (R Z2800 u117 117) u126 126),(R Z3907 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3932,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,(R u108 Z1827 108),(R Z2884 u55 55)⟩,⟨⟨(R u65 Z396 65),Z4014,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1263,(R u108 (R u106 Z2158 106) 108),Z3273⟩,⟨⟨Z612,Z4094,Z612,Z612⟩,Z1477,Z2388,Z3508⟩,⟨(R u65 Z834 65),Z1612,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3954,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1918 6),Z2907⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,(R (R Z1344 u25 25) u59 59),(R u108 (R u106 Z2250 106) 108),(R Z3312 u126 126)⟩,⟨⟨(R u70 Z667 70),(R Z4125 u50 50),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2420,Z3591⟩,⟨Z896,(R u37 (R u1 Z1647 1) 37),Z2657,Z3831⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3974 u60 60),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z503,(R Z4053 u26 26),Z503,Z503⟩,Z1380,Z2276,Z3372⟩,⟨⟨(R u71 Z717 71),(R Z4147 u50 50),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1547,(R u108 Z2466 108),Z3633⟩,⟨Z935,(R u106 Z1733 106),Z2689,Z3883⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3992,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1202,Z2062,Z3239⟩,⟨⟨(R Z550 u44 44),Z4073,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1415,Z2333,Z3430⟩,⟨Z758,Z1575,Z2574,Z3716⟩,⟨Z975,Z1783,(R Z2805 u126 126),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3938,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u53 (R u21 Z1019 21) 53),Z1837,Z2890⟩,⟨⟨(R u65 Z411 65),Z4018,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1301,Z2188,(R u62 Z3280 62)⟩,⟨⟨Z619,(R Z4099 u60 60),Z619,Z619⟩,Z1481,Z2394,Z3514⟩,⟨Z872,Z1618,Z2626,Z3784⟩⟩,⟨⟨⟨Z161,Z3960,Z161,Z161⟩,(R u21 (R u7 Z1113 7) 21),(R u70 Z1947 70),Z2911⟩,⟨⟨Z468,Z4038,Z468,Z468⟩,(R (R Z1348 u25 25) u59 59),(R u108 Z2255 108),Z3317⟩,⟨⟨(R u70 Z674 70),Z4131,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1529 u126 126),Z2425,Z3596⟩,⟨Z903,(R u65 Z1681 65),Z2676,Z3866⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3980,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1174,Z2011,(R (R Z3155 u117 117) u126 126)⟩,⟨⟨Z516,(R Z4057 u26 26),Z516,Z516⟩,Z1402,(R (R Z2299 u41 41) u61 61),Z3380⟩,⟨⟨(R u71 Z727 71),Z4154,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1559,(R u108 Z2479 108),Z3651⟩,⟨Z945,Z1748,Z2694,Z3896⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3998,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1212,(R u121 (R u106 Z2098 106) 121),Z3247⟩,⟨⟨(R u108 Z563 108),Z4078,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1419,(R u106 Z2356 106),Z3436⟩,⟨Z777,Z1581,Z2583,Z3722⟩,⟨Z979,Z1794,Z2840,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,Z1799,(R Z2856 u117 117)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4003,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1251 121),(R u121 Z2109 121),(R Z3262 u123 123)⟩,⟨⟨Z583,Z4084,Z583,Z583⟩,Z1428,(R u106 Z2366 106),Z3463⟩,⟨(R u1 Z795 1),Z1586,(R Z2592 u122 122),Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3946,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1069 6),(R u53 (R u37 Z1866 37) 53),Z2897⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z4024,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,Z1312,(R (R Z2195 u44 44) u59 59),Z3298⟩,⟨⟨(R Z630 u69 69),(R Z4106 u50 50),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u62 Z1491 62),Z2409,Z3572⟩,⟨Z882,Z1635,(R Z2642 u123 123),Z3792⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3965 u50 50),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),Z1958,(R u121 Z2943 121)⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,Z1365,(R u108 (R u106 Z2263 106) 108),Z3327⟩,⟨⟨Z686,(R Z4137 u60 60),Z686,Z686⟩,Z1536,Z2433,Z3615⟩,⟨Z921,Z1720,Z2681,Z3876⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3985,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1186,Z2025,Z3211⟩,⟨⟨Z525,Z4064,Z525,Z525⟩,Z1407,(R Z2324 u101 101),Z3390⟩,⟨⟨Z739,(R Z4166 u60 60),Z739,Z739⟩,Z1566,(R u121 Z2528 121),Z3660⟩,⟨Z951,Z1760,Z2699,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,(R Z1823 u44 44),(R (R Z2881 u54 54) u55 55)⟩,⟨⟨(R u1 Z370 1),(R Z4009 u60 60),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1258 121),(R u106 Z2152 106),(R u62 Z3267 62)⟩,⟨⟨(R Z602 u5 5),Z4090,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1466,Z2383,Z3488⟩,⟨(R u65 Z826 65),Z1609,(R (R (R Z2616 u49 49) u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),(R u37 (R u6 Z1909 6) 37),Z2903⟩,⟨⟨Z453,(R Z4029 u60 60),Z453,Z453⟩,(R Z1320 u122 122),(R u108 Z2205 108),Z3308⟩,⟨⟨(R u6 Z644 6),Z4112,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1508,Z2416,Z3578⟩,⟨Z892,Z1639,Z2647,Z3828⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3971,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),(R u71 Z1991 71),Z3096⟩,⟨⟨Z490,(R Z4049 u26 26),Z490,Z490⟩,(R Z1373 u123 123),(R u108 Z2268 108),Z3337⟩,⟨⟨(R u7 Z706 7),Z4143,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1544,(R Z2458 u44 44),Z3619⟩,⟨Z929,(R u106 Z1727 106),Z2686,Z3880⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3989,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1196,Z2051,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨Z533,Z4069,Z533,Z533⟩,Z1412,(R Z2328 u101 101),Z3415⟩,⟨Z751,Z1571,Z2570,Z3670⟩,⟨Z961,Z1774,(R (R Z2801 u117 117) u126 126),(R Z3908 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3933 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u53 (R u21 Z1008 21) 53),Z1828,(R Z2885 u54 54)⟩,⟨⟨(R u65 Z399 65),Z4015,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1296,(R u106 Z2161 106),Z3274⟩,⟨⟨Z613,(R Z4095 u50 50),Z613,Z613⟩,(R Z1478 u85 85),Z2389,Z3509⟩,⟨(R Z840 u85 85),Z1613,Z2621,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),(R u6 Z1923 6),Z2908⟩,⟨⟨(R u106 Z460 106),Z4034,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1345 u25 25) u59 59),(R u108 (R u106 Z2251 106) 108),(R Z3313 u126 126)⟩,⟨⟨(R u70 Z668 70),Z4126,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,Z2421,Z3593⟩,⟨Z898,(R u37 (R u1 Z1653 1) 37),Z2666,Z3832⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3977,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1168,(R u71 Z2003 71),(R u121 Z3143 121)⟩,⟨⟨Z510,(R Z4054 u26 26),Z510,Z510⟩,Z1381,(R u37 Z2278 37),Z3373⟩,⟨⟨(R u71 Z721 71),(R Z4149 u50 50),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,(R u108 Z2467 108),Z3635⟩,⟨Z937,(R u106 Z1736 106),Z2690,Z3884⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3995,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1204,Z2063,Z3241⟩,⟨⟨(R Z551 u44 44),(R Z4074 u60 60),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1416,(R u62 Z2339 62),Z3432⟩,⟨Z760,Z1576,Z2577,Z3718⟩,⟨Z976,Z1784,Z2837,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3942,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u53 (R u21 Z1022 21) 53),(R u108 Z1839 108),Z2891⟩,⟨⟨(R u65 Z412 65),Z4019,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1303,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3284⟩,⟨⟨Z622,Z4101,Z622,Z622⟩,Z1483,Z2395,Z3515⟩,⟨Z873,Z1620,Z2627,Z3786⟩⟩,⟨⟨⟨Z188,Z3961,Z188,Z188⟩,(R u7 Z1116 7),(R u70 Z1949 70),(R u121 Z2939 121)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,Z1350,(R u108 Z2257 108),Z3318⟩,⟨⟨(R u70 Z676 70),Z4132,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1530 u126 126),Z2427,Z3602⟩,⟨Z905,(R u65 Z1682 65),Z2677,Z3868⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3981,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1176,Z2017,(R u62 (R u58 Z3170 58) 62)⟩,⟨⟨Z519,(R Z4059 u26 26),Z519,Z519⟩,Z1403,Z2305,Z3382⟩,⟨⟨(R u71 Z729 71),(R Z4155 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1561,Z2485,Z3652⟩,⟨Z947,Z1749,Z2695,Z3898⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3999,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1213,(R u121 (R u106 Z2100 106) 121),Z3257⟩,⟨⟨Z564,Z4080,Z564,Z564⟩,Z1422,Z2357,Z3437⟩,⟨Z781,Z1582,Z2586,Z3724⟩,⟨Z981,Z1795,Z2841,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z996,Z1805,(R Z2858 u117 117)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4004,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1252 121),(R u108 (R u106 Z2144 106) 108),(R Z3263 u123 123)⟩,⟨⟨Z590,Z4086,Z590,Z590⟩,(R (R Z1451 u25 25) u61 61),(R u106 Z2368 106),Z3467⟩,⟨(R u21 (R u1 Z798 1) 21),Z1587,(R Z2593 u122 122),Z3741⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3947 u26 26),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1071 6),(R u53 (R u37 Z1869 37) 53),Z2898⟩,⟨⟨(R (R Z447 u26 26) u42 42),(R Z4025 u50 50),(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,(R Z1317 u122 122),(R (R Z2196 u41 41) u59 59),Z3299⟩,⟨⟨Z633,Z4107,Z633,Z633⟩,(R u62 Z1496 62),Z2410,Z3574⟩,⟨Z884,Z1636,(R Z2644 u123 123),Z3823⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3966 u50 50),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z481,(R Z4045 u60 60),Z481,Z481⟩,(R Z1370 u123 123),(R u108 (R u106 Z2264 106) 108),Z3328⟩,⟨⟨(R u7 Z694 7),Z4139,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1537,Z2434,Z3616⟩,⟨Z924,(R u106 Z1721 106),Z2682,Z3877⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3986,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1187,Z2028,(R (R (R Z3232 u55 55) u59 59) u61 61)⟩,⟨⟨Z526,Z4065,Z526,Z526⟩,Z1408,Z2325,Z3401⟩,⟨Z745,Z1567,(R u121 Z2529 121),Z3661⟩,⟨Z956,Z1763,Z2791,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,(R Z1824 u44 44),(R (R Z2882 u54 54) u55 55)⟩,⟨⟨(R u1 Z379 1),(R Z4010 u60 60),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1260 121),(R u108 (R u106 Z2154 106) 108),(R u62 Z3268 62)⟩,⟨⟨Z607,Z4092,Z607,Z607⟩,(R Z1475 u85 85),Z2385,Z3498⟩,⟨(R u65 Z828 65),Z1610,(R (R Z2618 u49 49) u59 59),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),(R u37 (R u6 Z1912 6) 37),Z2904⟩,⟨⟨(R u106 Z454 106),Z4031,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1321 u122 122),Z2214,Z3309⟩,⟨⟨(R u70 Z661 70),Z4123,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1509,Z2418,Z3579⟩,⟨Z894,Z1640,Z2653,Z3829⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3972,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R u108 Z3097 108)⟩,⟨⟨Z493,(R Z4050 u26 26),Z493,Z493⟩,(R Z1374 u123 123),(R u108 Z2269 108),Z3339⟩,⟨⟨Z709,(R Z4144 u60 60),Z709,Z709⟩,Z1545,(R Z2460 u44 44),Z3620⟩,⟨Z931,(R u106 Z1730 106),Z2687,Z3881⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3990,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1198,Z2059,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z548,(R Z4070 u50 50),Z548,Z548⟩,Z1413,Z2329,Z3417⟩,⟨Z752,Z1572,Z2571,Z3689⟩,⟨Z970,Z1775,(R (R Z2803 u117 117) u126 126),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3934 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1009 21),(R u108 Z1833 108),Z2886⟩,⟨⟨(R u65 Z402 65),(R Z4016 u26 26),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1297,(R (R u106 Z2168 106) u122 122),(R u62 Z3278 62)⟩,⟨⟨Z616,Z4096,Z616,Z616⟩,(R Z1479 u85 85),Z2392,Z3510⟩,⟨Z845,Z1615,Z2623,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1105 u85 85),(R u70 Z1944 70),Z2909⟩,⟨⟨(R u106 Z463 106),Z4035,(R u106 Z463 106),(R u106 Z463 106)⟩,(R (R Z1346 u25 25) u59 59),(R u108 (R u106 Z2252 106) 108),(R Z3314 u126 126)⟩,⟨⟨(R u70 Z670 70),Z4128,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1518,Z2422,Z3594⟩,⟨Z900,(R u65 Z1670 65),Z2674,Z3854⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3978,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1170,(R u71 Z2004 71),(R u121 Z3144 121)⟩,⟨⟨Z512,(R Z4055 u26 26),Z512,Z512⟩,Z1383,(R u37 Z2285 37),Z3375⟩,⟨⟨(R u71 Z723 71),(R (R Z4150 u50 50) u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1550,(R u108 Z2468 108),Z3642⟩,⟨Z939,Z1742,Z2691,Z3885⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3996,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1207,(R u121 (R u106 Z2093 106) 121),Z3245⟩,⟨⟨(R Z552 u44 44),Z4076,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1417,(R u62 Z2343 62),Z3433⟩,⟨Z763,Z1578,Z2579,Z3719⟩,⟨Z977,Z1786,Z2838,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3943,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u21 (R Z1025 u5 5) 21),Z1848,Z2892⟩,⟨⟨Z417,Z4020,Z417,Z417⟩,Z1306,(R (R Z2192 u41 41) u44 44),Z3295⟩,⟨⟨Z625,Z4103,Z625,Z625⟩,Z1484,Z2399,Z3525⟩,⟨Z875,Z1622,Z2630,Z3787⟩⟩,⟨⟨⟨Z189,Z3962,Z189,Z189⟩,(R u7 Z1118 7),(R u70 Z1950 70),(R u121 Z2940 121)⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,Z1354,(R u108 (R u106 Z2260 106) 108),Z3319⟩,⟨⟨(R u70 Z677 70),(R Z4133 u50 50),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1531 u126 126),Z2429,Z3611⟩,⟨Z907,(R Z1687 u101 101),Z2678,Z3873⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3982,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1178,Z2019,(R u62 (R u58 Z3171 58) 62)⟩,⟨⟨Z521,(R (R Z4060 u26 26) u60 60),Z521,Z521⟩,Z1404,Z2306,Z3384⟩,⟨⟨(R u71 Z730 71),Z4157,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1562,(R u121 Z2516 121),Z3654⟩,⟨Z948,Z1751,Z2696,Z3900⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4000,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1214,(R u121 Z2102 121),(R Z3258 u123 123)⟩,⟨⟨(R u108 Z566 108),Z4081,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1423,Z2359,Z3439⟩,⟨Z787,Z1583,(R Z2588 u122 122),Z3733⟩,⟨Z982,Z1796,Z2849,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3925 u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,(R Z1820 u44 44),Z2859⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4007,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1255 121),(R u108 (R u106 Z2145 106) 108),Z3264⟩,⟨⟨Z596,(R Z4087 u60 60),Z596,Z596⟩,Z1457,(R Z2379 u126 126),Z3469⟩,⟨(R u21 (R u1 Z804 1) 21),Z1595,Z2594,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3948 u26 26),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1074 6),(R u37 (R Z1874 u5 5) 37),Z2900⟩,⟨⟨Z450,Z4026,Z450,Z450⟩,(R Z1318 u122 122),(R u108 Z2201 108),Z3300⟩,⟨⟨(R u6 Z635 6),Z4109,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u62 Z1497 62),Z2411,Z3575⟩,⟨Z886,Z1637,(R Z2645 u123 123),Z3826⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3967,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u37 (R u7 Z1971 7) 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,(R Z1371 u123 123),(R u108 (R u106 Z2265 106) 108),Z3333⟩,⟨⟨(R u7 Z703 7),(R Z4140 u50 50),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1538,Z2435,Z3617⟩,⟨Z926,Z1722,Z2684,Z3878⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3987,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1193,Z2035,(R (R (R Z3233 u55 55) u59 59) u61 61)⟩,⟨⟨Z527,Z4067,Z527,Z527⟩,Z1410,(R Z2326 u101 101),Z3405⟩,⟨Z746,Z1569,(R Z2537 u117 117),Z3663⟩,⟨Z957,Z1769,Z2792,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,(R Z1825 u44 44),(R (R Z2883 u54 54) u55 55)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4013,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1261 121),(R u108 (R u106 Z2156 106) 108),Z3272⟩,⟨⟨Z610,Z4093,Z610,Z610⟩,(R Z1476 u85 85),Z2386,Z3501⟩,⟨(R u65 Z832 65),Z1611,(R (R Z2619 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),(R u37 (R u6 Z1914 6) 37),Z2906⟩,⟨⟨(R u106 Z457 106),(R Z4032 u26 26),(R u106 Z457 106),(R u106 Z457 106)⟩,Z1322,(R Z2222 u123 123),Z3310⟩,⟨⟨(R u70 Z664 70),Z4124,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1510,Z2419,Z3589⟩,⟨Z895,(R u1 Z1644 1),Z2654,Z3830⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3973 u60 60),(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1158 u85 85),(R u71 Z1994 71),(R u108 Z3098 108)⟩,⟨⟨Z500,(R Z4051 u26 26),Z500,Z500⟩,Z1375,(R u108 Z2274 108),Z3341⟩,⟨⟨(R u71 Z714 71),Z4146,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1546,(R Z2461 u44 44),Z3632⟩,⟨Z933,Z1731,Z2688,Z3882⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3991,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1200,Z2060,(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨(R Z549 u44 44),Z4071,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1414,(R u62 Z2332 62),Z3425⟩,⟨Z755,Z1573,Z2573,Z3691⟩,⟨Z974,Z1778,(R (R Z2804 u117 117) u126 126),Z3910⟩⟩⟩,⟨⟨⟨⟨Z35,Z3937,Z35,Z35⟩,(R u53 (R u21 Z1013 21) 53),(R u108 Z1836 108),Z2887⟩,⟨⟨(R u65 Z405 65),Z4017,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1300,Z2170,(R u62 Z3279 62)⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,(R Z1480 u85 85),Z2393,Z3512⟩,⟨(R (R Z870 u26 26) u50 50),Z1617,Z2624,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,(R u70 Z1946 70),Z2910⟩,⟨⟨(R u106 Z466 106),Z4036,(R u106 Z466 106),(R u106 Z466 106)⟩,(R Z1347 u59 59),(R u108 (R u106 Z2253 106) 108),(R Z3316 u126 126)⟩,⟨⟨(R u70 Z673 70),(R Z4129 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1519,Z2424,Z3595⟩,⟨Z902,(R u65 Z1676 65),Z2675,Z3861⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3979,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1172,(R Z2005 u101 101),(R u121 Z3150 121)⟩,⟨⟨Z513,(R (R Z4056 u26 26) u50 50),Z513,Z513⟩,Z1392,(R u37 Z2291 37),Z3376⟩,⟨⟨(R u71 Z726 71),(R Z4152 u50 50),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1553,(R u108 Z2473 108),Z3645⟩,⟨Z942,Z1746,Z2693,Z3886⟩⟩,⟨⟨⟨Z315,Z3997,Z315,Z315⟩,Z1210,(R u121 (R u106 Z2096 106) 121),Z3246⟩,⟨⟨(R Z553 u44 44),Z4077,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1418,(R u62 Z2345 62),Z3434⟩,⟨Z775,Z1579,Z2580,Z3721⟩,⟨Z978,Z1789,Z2839,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3944,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,(R u53 (R u37 Z1860 37) 53),Z2894⟩,⟨⟨Z421,Z4022,Z421,Z421⟩,Z1307,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3296⟩,⟨⟨(R Z627 u69 69),Z4104,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u62 Z1485 62),Z2401,Z3545⟩,⟨Z876,Z1628,Z2639,Z3789⟩⟩,⟨⟨⟨Z190,Z3963,Z190,Z190⟩,(R u21 (R u7 Z1124 7) 21),(R u70 Z1951 70),(R u121 Z2941 121)⟩,⟨⟨Z477,(R Z4041 u50 50),Z477,Z477⟩,Z1356,(R u108 (R u106 Z2261 106) 108),Z3320⟩,⟨⟨(R u70 Z679 70),Z4134,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,Z2430,Z3613⟩,⟨Z913,Z1693,Z2679,Z3874⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3983 u26 26),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1181,Z2022,(R u62 (R u58 Z3177 58) 62)⟩,⟨⟨Z522,(R Z4062 u26 26),Z522,Z522⟩,Z1405,Z2318,Z3385⟩,⟨⟨(R u71 Z732 71),(R Z4162 u60 60),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1564,(R u121 Z2522 121),Z3656⟩,⟨Z949,Z1752,Z2697,Z3902⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4001 u50 50),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1246 121),(R u121 Z2106 121),(R Z3259 u123 123)⟩,⟨⟨Z574,Z4082,Z574,Z574⟩,Z1426,(R u106 Z2360 106),Z3445⟩,⟨Z791,Z1584,(R Z2589 u122 122),Z3735⟩,⟨Z986,Z1797,Z2850,Z3920⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1543322 ok1543322)
