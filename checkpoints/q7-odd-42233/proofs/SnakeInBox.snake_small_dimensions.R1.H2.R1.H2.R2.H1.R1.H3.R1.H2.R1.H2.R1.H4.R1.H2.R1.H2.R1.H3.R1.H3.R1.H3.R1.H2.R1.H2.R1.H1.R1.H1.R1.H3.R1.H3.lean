import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1866941 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201366552) (lf 286725) (lf 286725)) (lf 7315267629) (lf 6375989319) (lf 139654889947322)) (node (node (lf 1812111379) (lf 16644636744) (lf 1812111379) (lf 1812111379)) (lf 105015777091751) (lf 5973286937) (lf 3211543)) (node (lf 7969822190145161576596) (lf 8523341883) (lf 6376103969) (lf 3457353)) (node (lf 11208532131) (lf 56630687948871) (lf 68726792478821) (lf 57349))) (node (node (node (lf 1220741) (lf 11275157544) (lf 1220741) (lf 1220741)) (lf 7449485359) (lf 5436448841) (lf 210015244501054)) (node (node (lf 83418980840616371454885892) (lf 131955757547606) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3825639449) (lf 14967087323) (lf 3227941)) (node (lf 2214830101) (lf 140200551833759) (lf 876611) (lf 3408215)) (node (lf 810742502202318980) (lf 99135164195684672269221896) (lf 1957999) (lf 16107044869))) (node (node (node (lf 7379382255801213173892) (lf 138550545711156) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 121510599237781) (lf 3162371)) (node (node (lf 47832447000599) (lf 17046683748) (lf 47832447000599) (lf 47832447000599)) (lf 1414164371881811994) (lf 139103053766869) (lf 3375413)) (node (lf 4228128799) (lf 5033730115) (lf 1908841) (lf 3391845)) (node (lf 127005875298467) (lf 1663051) (lf 140203773452495) (lf 868359))) (node (node (node (lf 647215) (lf 117660227125306) (lf 647215) (lf 647215)) (lf 1387139475112755220) (lf 122609976533143) (lf 3178765)) (node (lf 7895918115861830975622) (lf 8389107765) (lf 52232909938767) (lf 3350935)) (node (lf 14966841503) (lf 55531042054213) (lf 136905372803241) (lf 3187075)) (node (lf 101716705222821) (lf 7315628109) (lf 9445818463007429755056) (lf 819217)))) (node (node (node (node (lf 1204359) (lf 16644243480) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 14027448519) (lf 208915598770236)) (node (node (lf 10403094675) (lf 119860995244116) (lf 10403094675) (lf 10403094675)) (lf 104465954168982) (lf 136903762043081) (lf 3408153)) (node (lf 1269787) (lf 8523341871) (lf 1585318752055656528) (lf 3244363)) (node (lf 55528894275619) (lf 127007486189767) (lf 62129722662989) (lf 12080021509))) (node (node (node (lf 188423) (lf 139649252048936) (lf 188423) (lf 188423)) (lf 4228243495) (lf 132505178595529) (lf 17249067247)) (node (node (lf 117108525703317) (lf 14630551642) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974297) (lf 6241869901) (lf 3424553)) (node (lf 6241624093) (lf 1144019321196232862) (lf 59930162274341) (lf 3359067)) (node (lf 30239724216359) (lf 114912455614661) (lf 69826572574823) (lf 17046683653))) (node (node (node (lf 630801) (lf 116560447045686) (lf 630801) (lf 630801)) (lf 3288703017) (lf 118761551593620) (lf 3227907)) (node (node (lf 84023517438318590189256710) (lf 138553901154406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1548349) (lf 1135028616763703452) (lf 3506485)) (node (lf 6375596059) (lf 614467) (lf 62129454243881) (lf 3309933)) (node (lf 1384489) (lf 58829979607107) (lf 13577312605488510992464) (lf 16912449543))) (node (node (node (lf 1695903) (lf 12483117114) (lf 1695903) (lf 1695903)) (lf 103366442524836) (lf 999917878962077846) (lf 3293453)) (node (lf 18143619768341) (lf 68723570810909) (lf 69825364418639) (lf 3473729)) (node (lf 2214846489) (lf 117111747289283) (lf 61030211084363) (lf 3416479)) (node (lf 8560118009301034123400) (lf 14027432133) (lf 136904835801273) (lf 16107044881)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 16040714443) (lf 1711436585126035516)) (node (node (lf 29138736029715) (lf 131955623329876) (lf 29138736029715) (lf 29138736029715)) (lf 1515577) (lf 136903762026649) (lf 3522841)) (node (lf 10404224882845128286226) (lf 69823216705591) (lf 1585317652275527712) (lf 3342673)) (node (lf 55528894341157) (lf 127008023109831) (lf 68726792429645) (lf 14227767301))) (node (node (node (lf 1237127) (lf 116560312827956) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 1744981) (lf 141304358887615)) (node (node (lf 7822122132367603810436) (lf 16644784218) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614280873) (lf 6241820749) (lf 3195179)) (node (lf 12684894365) (lf 4094107681) (lf 131407277777063) (lf 3375457)) (node (lf 56628540203047) (lf 119310502125705) (lf 69826572574767) (lf 12214255623))) (node (node (node (lf 1679517) (lf 126456051843126) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 12617996333166656798742) (lf 3416479)) (node (node (lf 100615985504407) (lf 16912449642) (lf 100615985504407) (lf 100615985504407)) (lf 8389107771) (lf 6376087631) (lf 3424567)) (node (lf 86441664369572614550798358) (lf 111063963566275) (lf 62129453998121) (lf 3375473)) (node (lf 89464347826477860678582308) (lf 119860593516738) (lf 141303419363537) (lf 11274616849))) (node (node (node (lf 270353) (lf 139650460008506) (lf 270353) (lf 270353)) (lf 846777897163456660) (lf 48934106603593) (lf 3244303)) (node (lf 84628054252200188107210772) (lf 139100905971869) (lf 122610245099679) (lf 3178821)) (node (lf 270365) (lf 954875284410613892) (lf 7449960491) (lf 3539325)) (node (lf 58827831861283) (lf 8707854109071898132676) (lf 136904768684216) (lf 92369177608216)))) (node (node (node (node (lf 172037) (lf 117659019165736) (lf 172037) (lf 172037)) (lf 15906349229) (lf 8781650092566125297862) (lf 2089087)) (node (node (lf 46732801155093) (lf 119861129461846) (lf 46732801155093) (lf 46732801155093)) (lf 3825655849) (lf 52233044189211) (lf 3277083)) (node (lf 120407194820755) (lf 105015911309487) (lf 827427) (lf 3473749)) (node (lf 99517413499043) (lf 44535120453701) (lf 139104396091565) (lf 1089636))) (node (node (node (lf 40134926082057) (lf 126455917625396) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 1531272257522401300) (lf 141304358969585)) (node (node (lf 30238247673875) (lf 868452) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 8389369885) (lf 3440941)) (node (lf 14832607389) (lf 1441185969377509408) (lf 130857454854310) (lf 3490145)) (node (lf 100617059377319) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 14362001415))) (node (node (node (lf 385041) (lf 138550679928886) (lf 385041) (lf 385041)) (lf 1482805) (lf 1540282755446259734) (lf 3547567)) (node (node (lf 118208171532435) (lf 139654083887216) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860077) (lf 8523604055) (lf 3359035)) (node (lf 10671579287) (lf 46734412128323) (lf 136904835915977) (lf 3482023)) (node (lf 101716168335525) (lf 6241787981) (lf 9445818464107210014896) (lf 13422362641))) (node (node (node (lf 1319057) (lf 13422592072) (lf 1319057) (lf 1319057)) (lf 1396149973103861782) (lf 48934106505241) (lf 3424531)) (node (lf 101715094462613) (lf 1564735) (lf 1144036915530023070) (lf 3227975)) (node (lf 2885984291) (lf 47834058006599) (lf 62129722712165) (lf 3441023)) (node (lf 3020251173) (lf 6376005711) (lf 2072763) (lf 109961363914776))))) (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 4094009381) (lf 7449731143) (lf 2072701)) (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 119311441764553) (lf 3227927)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 6376005665) (lf 3490121)) (node (lf 93469629776035) (lf 98531217785703672605851654) (lf 68726792478797) (lf 139269))) (node (node (node (lf 1351813) (lf 131952670539816) (lf 1351813) (lf 1351813)) (lf 3154468903) (lf 7583965261) (lf 1720444884026638398)) (node (node (lf 83418980840616371656237060) (lf 16644751446) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 31339638497305) (lf 999920078253801626) (lf 3211559)) (node (lf 4093911069) (lf 860289795624386718) (lf 876579) (lf 3424599)) (node (lf 1368103) (lf 99135754527523827993837576) (lf 69826572574827) (lf 2031621))) (node (node (node (lf 7379454313395251101828) (lf 139650057355316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719401) (lf 119311307415701) (lf 3187075)) (node (node (lf 47832446984211) (lf 15435907174) (lf 47832446984211) (lf 47832446984211)) (lf 1414163272302936090) (lf 121510733455517) (lf 3391797)) (node (lf 6375612447) (lf 565315) (lf 62129454243941) (lf 3424613)) (node (lf 127005875364007) (lf 43435877294147) (lf 140203773452463) (lf 1106026))) (node (node (node (lf 9961593105864873607174) (lf 119859250413626) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387141674136010772) (lf 122060287959238) (lf 3195149)) (node (lf 7896026202252887867526) (lf 8389107757) (lf 69825364451415) (lf 3375425)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 136904835670185) (lf 3219847)) (node (lf 8560118009301034123428) (lf 100344827939109294114947140) (lf 141303956185305) (lf 1187940)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 14966989007) (lf 208915598639164)) (node (node (lf 10403111059) (lf 14227898452) (lf 10403111059) (lf 10403111059)) (lf 101167352037526) (lf 119311441666201) (lf 3424537)) (node (lf 50031738724379) (lf 8523341855) (lf 1585318752055656480) (lf 3391821)) (node (lf 29140078370853) (lf 127008023060679) (lf 62129722662957) (lf 12214255621))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 7449468967) (lf 941365585509941392) (lf 17249067231)) (node (node (lf 117110136316053) (lf 126458467762266) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297269) (lf 8389369947) (lf 3457321)) (node (lf 10537361557) (lf 4228358193) (lf 13134568226422339960868) (lf 3391835)) (node (lf 56628003282983) (lf 128106595147973) (lf 62129856897103) (lf 10200743943))) (node (node (node (lf 368669) (lf 117659958689846) (lf 368669) (lf 368669)) (lf 7583703085) (lf 120960574849172) (lf 3260675)) (node (node (lf 84023517546408279781031942) (lf 139653412798566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4094124085) (lf 1135028616763637916) (lf 3522869)) (node (lf 4228112407) (lf 13356277955) (lf 62129454227529) (lf 3342701)) (node (lf 26940786663461) (lf 12175328513094859710530) (lf 13577312605488510992432) (lf 16912539772))) (node (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 103366442524820) (lf 122060220711062) (lf 3326221)) (node (lf 48929945346069) (lf 103916399665325) (lf 69825364418591) (lf 3506497)) (node (lf 270367) (lf 117111747322053) (lf 7315742795) (lf 3441021)) (node (lf 32438747504683) (lf 15906513101) (lf 140754200363224) (lf 2031633)))) (node (node (node (node (lf 1597603) (lf 102265856147496) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 14966972615) (lf 17249050845)) (node (node (lf 46732801122323) (lf 16644735060) (lf 46732801122323) (lf 46732801122323)) (lf 3825655861) (lf 136903761928345) (lf 3162395)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 843877) (lf 3375445)) (node (lf 88255274378863047984037892) (lf 7896134315035445444742) (lf 68726792429613) (lf 14362001413))) (node (node (node (lf 1368199) (lf 117659824472116) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 1531274456747122756) (lf 141304358756543)) (node (node (lf 7822230220957683957892) (lf 138553095848026) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614280857) (lf 8389369941) (lf 3244331)) (node (lf 14832378013) (lf 1441185969646010416) (lf 128108608413863) (lf 3408225)) (node (lf 88859811084653856798556166) (lf 128106595147913) (lf 69826438324327) (lf 12482723847))) (node (node (node (lf 1679533) (lf 12214681654) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 1540282755513507862) (lf 3449251)) (node (node (lf 118208171548823) (lf 17046683754) (lf 118208171548823) (lf 118208171548823)) (lf 33539064504365) (lf 8523604059) (lf 3473719)) (node (lf 10805829783) (lf 1613893) (lf 136905372803303) (lf 3408241)) (node (lf 89464347826474012186542088) (lf 5436448843) (lf 141303419363505) (lf 12080021521))) (node (node (node (lf 401425) (lf 116561655005256) (lf 401425) (lf 401425)) (lf 1499191) (lf 48934106603545) (lf 3260687)) (node (lf 84628054252196339615170568) (lf 851282596235411612) (lf 140202699579599) (lf 3342661)) (node (lf 270361) (lf 954875284611965060) (lf 61030076604459) (lf 3359103)) (node (lf 10994736874783114616866) (lf 1695823) (lf 1153058409375531192) (lf 98966247473176)))) (node (node (node (node (lf 303109) (lf 119858042454056) (lf 303109) (lf 303109)) (lf 3288719403) (lf 1712209) (lf 69826438225983)) (node (node (lf 46732801187861) (lf 14362116182) (lf 46732801187861) (lf 46732801187861)) (lf 3825655833) (lf 1558297154291458122) (lf 3408159)) (node (lf 837756402579759250) (lf 105015911309471) (lf 876647) (lf 3490133)) (node (lf 99517413531813) (lf 48933166964805) (lf 138554573168844) (lf 15435874309))) (node (node (node (lf 79791760533807327459983364) (lf 12080463924) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 1531274456545656852) (lf 141304224751857)) (node (node (lf 47830433718291) (lf 16107044964) (lf 47830433718291) (lf 47830433718291)) (lf 34638710399003) (lf 68725718556749) (lf 3178801)) (node (lf 1302559) (lf 1441184869865881632) (lf 1071984270166769830) (lf 3514795)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 140203907735783) (lf 14630469639))) (node (node (node (lf 647185) (lf 139650191573046) (lf 647185) (lf 647185)) (lf 11363464596172608667668) (lf 122610110881991) (lf 3383707)) (node (node (lf 118209782145171) (lf 16913465468) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 6376054815) (lf 3391803)) (node (lf 12819095707) (lf 55530505150531) (lf 136904835915945) (lf 3506545)) (node (lf 128104447402149) (lf 7315529805) (lf 8892402629997261095088) (lf 14227767313))) (node (node (node (lf 1450129) (lf 126457259802696) (lf 1450129) (lf 1450129)) (lf 1396146674501730326) (lf 5973385289) (lf 3178773)) (node (lf 119307280507029) (lf 4228341815) (lf 1144036915261587614) (lf 3342663)) (node (lf 303139) (lf 56630687899719) (lf 68727060930667) (lf 3473791)) (node (lf 7315234859) (lf 7449747535) (lf 2089179) (lf 116558433779736))))) (node (node (node (node (node (lf 548883) (lf 10201415704) (lf 548883) (lf 548883)) (lf 7315234853) (lf 7449862223) (lf 68726792364093)) (node (node (lf 1234000593027235859) (lf 139651399532616) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015642742935) (lf 136903762043093) (lf 3277079)) (node (lf 7969822190145161576584) (lf 4228309023) (lf 6241787937) (lf 3539273)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 68726792478765) (lf 10200743941))) (node (node (node (lf 1613957) (lf 16644374568) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 7583965257) (lf 1720444884026638398)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (lf 3825541145) (lf 1810525) (lf 3227943)) (node (lf 6241394717) (lf 1144019321196298414) (lf 7315693637) (lf 3490135)) (node (lf 30239321546787) (lf 99135754527527676485877768) (lf 62129856929871) (lf 16912449541))) (node (node (node (lf 237585) (lf 102266795671606) (lf 237585) (lf 237585)) (lf 62125695688745) (lf 120960776315076) (lf 3195139)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 1414164371814563866) (lf 139103053717709) (lf 3424565)) (node (lf 2080595991) (lf 5033746499) (lf 57731273498665) (lf 3457381)) (node (lf 6715398561535624495238) (lf 58829979623499) (lf 1144046262788145326) (lf 16107044871))) (node (node (node (lf 1433735) (lf 12483067962) (lf 1433735) (lf 1433735)) (lf 103916265447573) (lf 122060287959190) (lf 3244301)) (node (lf 7896026205551422750854) (lf 8389107741) (lf 52232909938719) (lf 3408193)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 1117024664621465800) (lf 3375485)) (node (lf 8560081976655523119240) (lf 14027432139) (lf 141303956185273) (lf 868369)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 12684992683) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 84672462880915) (lf 126458065109076) (lf 84672462880915) (lf 84672462880915)) (lf 855785096552431766) (lf 136903762043033) (lf 3473689)) (node (lf 50031738740763) (lf 34638576148527) (lf 1585318752055590944) (lf 3457357)) (node (lf 55528357437477) (lf 127007486173379) (lf 68727060930637) (lf 12482723845))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (lf 7449600047) (lf 1080978823360118928) (lf 17249067199)) (node (node (lf 117110136348821) (lf 14630600794) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297257) (lf 6241869853) (lf 3506473)) (node (lf 12684861595) (lf 4228358177) (lf 1892455) (lf 3440987)) (node (lf 56628540153895) (lf 110514274869385) (lf 62129856897071) (lf 11274616839))) (node (node (node (lf 9887797121271134814212) (lf 119858981978166) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7583703081) (lf 1761367) (lf 3326211)) (node (node (lf 100615582834835) (lf 16107044970) (lf 100615582834835) (lf 100615582834835)) (lf 4094124077) (lf 1826911) (lf 3359031)) (node (lf 6375596055) (lf 13624713411) (lf 62129454227497) (lf 3285391)) (node (lf 26940786663433) (lf 120410282221763) (lf 13577312605488242360368) (lf 17046683655))) (node (node (node (lf 927837191354318982) (lf 16644522042) (lf 927837191354318982) (lf 927837191354318982)) (lf 101167217803412) (lf 1777753) (lf 3162383)) (node (lf 31338296188949) (lf 103916399665309) (lf 122610245099727) (lf 3522881)) (node (lf 2214830105) (lf 918844288368394372) (lf 7315742763) (lf 3473789)) (node (lf 58827831877675) (lf 14832738501) (lf 140754200363192) (lf 16912449553)))) (node (node (node (node (lf 873787397950718084) (lf 109962437656616) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 16040714439) (lf 16980484285)) (node (node (lf 29139004497941) (lf 138552693194836) (lf 29139004497941) (lf 29139004497941)) (lf 31339772813353) (lf 977398781112287384) (lf 3195163)) (node (lf 120407194837147) (lf 69823216705567) (lf 876645) (lf 3391829)) (node (lf 95119098552483) (lf 8486430125394151096454) (lf 110016382146554406048989228) (lf 14630469637))) (node (node (node (lf 1630343) (lf 119858847760436) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 12544200349672429617172) (lf 1153061708313116862)) (node (node (lf 7822230220957885309060) (lf 139652607492186) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614182553) (lf 6241820701) (lf 3260715)) (node (lf 12684861589) (lf 1441185969646010400) (lf 131407143297191) (lf 3440993)) (node (lf 88859811120685952352403462) (lf 128107132035269) (lf 69826438324303) (lf 13422362631))) (node (node (node (lf 918828892453732484) (lf 131953610063926) (lf 918828892453732484) (lf 918828892453732484)) (lf 797232803100295312) (lf 1540279456911376406) (lf 3482023)) (node (node (lf 118209782161559) (lf 16644964464) (lf 118209782161559) (lf 118209782161559)) (lf 33539064504349) (lf 6376087583) (lf 3506487)) (node (lf 12819112095) (lf 42336097181763) (lf 132506789404873) (lf 3441009)) (node (lf 89464347826477860678582280) (lf 5167996997) (lf 132507191877809) (lf 12214255633))) (node (node (node (lf 663569) (lf 117661166649416) (lf 663569) (lf 663569)) (lf 11437260579666835849238) (lf 5973401673) (lf 3293455)) (node (lf 84628054252200188107210760) (lf 1135011022429847708) (lf 140202699579551) (lf 3162439)) (node (lf 88521290514576) (lf 1630279) (lf 13355938164705535279146) (lf 3383707)) (node (lf 95669055742114) (lf 5436465227) (lf 2089213) (lf 100065759117336)))) (node (node (node (node (lf 565253) (lf 11275108392) (lf 565253) (lf 565253)) (lf 3288719399) (lf 5436465225) (lf 210015244632158)) (node (node (lf 83417800140907063963435012) (lf 126458199326806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339772715033) (lf 1558297154291458074) (lf 3522847)) (node (lf 2214830107) (lf 140200551866551) (lf 843843) (lf 3539285)) (node (lf 774711505958748292) (lf 57729259986953) (lf 138554573168812) (lf 868357))) (node (node (node (lf 110512261243017) (lf 131953475846196) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 12544200349672429617172) (lf 141304291885304)) (node (node (lf 30238650343447) (lf 2031716) (lf 30238650343447) (lf 30238650343447)) (lf 34638576050203) (lf 68725718556701) (lf 3211569)) (node (lf 2214846491) (lf 1597507) (lf 127558852591782) (lf 3539297)) (node (lf 127005875314855) (lf 8560262138234951729288) (lf 132507192058063) (lf 819207))) (node (node (node (lf 385055) (lf 109963645616186) (lf 385055) (lf 385055)) (lf 1387141674337476644) (lf 122610110881943) (lf 3211529)) (node (node (lf 118209782210711) (lf 17047683198) (lf 118209782210711) (lf 118209782210711)) (lf 4094074925) (lf 8523604047) (lf 3440955)) (node (lf 12819095703) (lf 55531042021443) (lf 128108608430249) (lf 3252619)) (node (lf 101716705222823) (lf 6241755205) (lf 9445818464107209818288) (lf 14362001425))) (node (node (node (lf 1712273) (lf 13422641224) (lf 1712273) (lf 1712273)) (lf 11437260579666835849238) (lf 5973385241) (lf 3227925)) (node (lf 119307280507017) (lf 4228341807) (lf 6376104025) (lf 3408201)) (node (lf 2886000675) (lf 47834057990211) (lf 62129722712141) (lf 3506559)) (node (lf 3288703013) (lf 5302214727) (lf 2089147) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131951596797976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 14027448523) (lf 208915598770268)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 104465954168998) (lf 119311441764505) (lf 3375385)) (node (lf 7969822190145161560200) (lf 8523341879) (lf 5973352481) (lf 3195211)) (node (lf 29139809902627) (lf 127007083520195) (lf 68727060930661) (lf 11274616837))) (node (node (node (lf 73735) (lf 138549740404776) (lf 73735) (lf 73735)) (lf 7449468971) (lf 101553901283135817486237712) (lf 1720444884026638398)) (node (node (lf 117110136283283) (lf 139652339056726) (lf 117110136283283) (lf 117110136283283)) (lf 101717107974313) (lf 6241869909) (lf 3309863)) (node (lf 4093878293) (lf 1144019321196298398) (lf 6778560549) (lf 3539287)) (node (lf 56627600613411) (lf 99135754527527676485861384) (lf 62129856929839) (lf 16912523388))) (node (node (node (lf 368657) (lf 109963377180726) (lf 368657) (lf 368657)) (lf 7583703087) (lf 120960776315028) (lf 3219847)) (node (node (lf 84022336846697872777953286) (lf 16644882534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855787295844155546) (lf 1135028616763703500) (lf 3473717)) (node (lf 4228112411) (lf 581699) (lf 62129454243913) (lf 3457387)) (node (lf 8486285992611741450374) (lf 58829979639883) (lf 1974385) (lf 2031623))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 118761685827734) (lf 3260685)) (node (lf 1253401) (lf 68723570810925) (lf 69825364451359) (lf 3440961)) (node (lf 2214846489) (lf 117111478853827) (lf 1080992019110232232) (lf 3391869)) (node (lf 8560118005452542083208) (lf 13758980293) (lf 141303956054201) (lf 1187946)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 13893198023) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 14227947604) (lf 1220629) (lf 1220629)) (lf 104465886920854) (lf 136903762026697) (lf 3490073)) (node (lf 50031738707987) (lf 34638576148511) (lf 1585318751787155488) (lf 3211601)) (node (lf 55528894308389) (lf 127008023044291) (lf 68727060930605) (lf 13422362629))) (node (node (node (lf 1122439) (lf 109963242962996) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 1080978823360086160) (lf 141304358887647)) (node (node (lf 6641530511650192507012) (lf 131956025983066) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297241) (lf 68725718605909) (lf 3162411)) (node (lf 10805813397) (lf 4228259873) (lf 6912794663) (lf 3318163)) (node (lf 56628540137507) (lf 119311039013063) (lf 69826572574799) (lf 12080021511))) (node (node (node (lf 1417373) (lf 12214632502) (lf 1417373) (lf 1417373)) (lf 91882494582086001678942224) (lf 1540282755513507910) (lf 3350935)) (node (node (lf 118207768879251) (lf 2031722) (lf 118207768879251) (lf 118207768879251)) (lf 4094124061) (lf 6376087639) (lf 3408183)) (node (lf 6375858207) (lf 13624729795) (lf 57731139051561) (lf 3309935)) (node (lf 89462576903014139050622984) (lf 113263389532354) (lf 13577312604388730732592) (lf 10200743953))) (node (node (node (lf 139273) (lf 138550948364346) (lf 139273) (lf 139273)) (lf 103366241058964) (lf 5973401685) (lf 3211535)) (node (lf 84628054144109948558278664) (lf 139100905971885) (lf 140202699612375) (lf 3547567)) (node (lf 2214830105) (lf 954873085387358340) (lf 7449960523) (lf 3506557)) (node (lf 58827831894059) (lf 15906480325) (lf 140754200232120) (lf 17046683665)))) (node (node (node (node (lf 73733) (lf 116559507521576) (lf 73733) (lf 73733)) (lf 15906218149) (lf 16040845519) (lf 1153060608667254972)) (node (node (lf 46731190542357) (lf 139652204838996) (lf 46731190542357) (lf 46731190542357)) (lf 31339772813337) (lf 1794139) (lf 3244315)) (node (lf 102815008776339) (lf 69823216672799) (lf 827459) (lf 3424597)) (node (lf 99517145063587) (lf 1646665) (lf 139104396091597) (lf 819205))) (node (node (node (lf 1122313) (lf 12080414772) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 1531274456747122708) (lf 141304359002361)) (node (node (lf 1237015) (lf 15435874404) (lf 1237015) (lf 1237015)) (lf 833265998702641304) (lf 8389369933) (lf 3309867)) (node (lf 14832345237) (lf 1441185969645944864) (lf 130857454854342) (lf 3473761)) (node (lf 127004935774371) (lf 128107668906181) (lf 69826438324271) (lf 14227767303))) (node (node (node (lf 253969) (lf 16644489270) (lf 253969) (lf 253969)) (lf 1080961229026328720) (lf 12617996333166656798742) (lf 3514795)) (node (node (lf 100615985488019) (lf 138554572243056) (lf 100615985488019) (lf 100615985488019)) (lf 68723570860085) (lf 6376054863) (lf 3522871)) (node (lf 14966595743) (lf 46734143692867) (lf 132506789404841) (lf 3457393)) (node (lf 89464347826477860678565896) (lf 5436448837) (lf 9445818464107210014928) (lf 12482723857))) (node (node (node (lf 1187977) (lf 119860189937736) (lf 1187977) (lf 1187977)) (lf 1396149973103861798) (lf 5973401625) (lf 3326223)) (node (lf 84628054252200188107194376) (lf 1135011022027194524) (lf 1004422578034032798) (lf 3211591)) (node (lf 88521156264080) (lf 47833655337027) (lf 1941613) (lf 3408255)) (node (lf 102266259734699) (lf 5436465223) (lf 2072795) (lf 102264782405656)))) (node (node (node (node (lf 1122437) (lf 126455112319016) (lf 1122437) (lf 1122437)) (lf 4228259887) (lf 7583965263) (lf 210015244632126)) (node (node (lf 83418980732527781374738436) (lf 14362165334) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825639465) (lf 1558296054712582170) (lf 3178789)) (node (lf 1946378261) (lf 140200551833775) (lf 843811) (lf 3359063)) (node (lf 810742502000967812) (lf 99135754527527676485877828) (lf 131957301805228) (lf 1089642))) (node (node (node (lf 6198790635083801870468) (lf 16644472884) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 121510599237829) (lf 141304291885296)) (node (node (lf 47830836387863) (lf 16912449636) (lf 47830836387863) (lf 47830836387863)) (lf 1414164371881812010) (lf 121510733455565) (lf 3260721)) (node (lf 2214846487) (lf 4765294659) (lf 130857387475110) (lf 3375461)) (node (lf 127005338427555) (lf 8560262142083443769480) (lf 132507192058031) (lf 1106020))) (node (node (node (lf 647199) (lf 116560715481146) (lf 647199) (lf 647199)) (lf 1387141674337476628) (lf 119311441649815) (lf 3227913)) (node (node (lf 6715326495144419672198) (lf 139654889193596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074909) (lf 8523603999) (lf 3522875)) (node (lf 14966579351) (lf 46734412161093) (lf 136905372803273) (lf 3449251)) (node (lf 101716168335497) (lf 7315497029) (lf 9445818464106941382832) (lf 14630469649))) (node (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 1396149973036613654) (lf 48933972287513) (lf 3277077)) (node (lf 6789122479188201341064) (lf 4228341791) (lf 6376104017) (lf 3424585)) (node (lf 352291) (lf 56630687883331) (lf 62129722712109) (lf 3539327)) (node (lf 4094042157) (lf 7449731147) (lf 1794235) (lf 119856968712216))))))
set_option maxRecDepth 524288 in
private def p1866941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ca32bc9b50cae1d6a36ac7250e761b5233bc677086d272e12681d49393030422949c7849a172a4e2c3610865270e2d1861c93830dd41dd49bf856217b24dec1c10a79073e0b981ce926b0c0449a46ed866a196632c86ec9377136430e49b982e600e415280f6936f10942e449b5884a173a4d9c0c105f609e24d8c4a506a6112a4d7c5810c1126b62a9863b0bd91b3636687750d0d19163b1864491fb23f403149ab82d60c1419c49a9812a097a47dc2cb06691986330804c8fcf026421b46438c8623ea3f1c09904bd1d3e3f385150fc516e603185b90cea1cbc3a741ed83da07c424e849b0216043c1e483c511f1269e180862286e30d341f38370934b0604141826c8cb7182c3b2865b0ee623d24d1c1bd03d126862df81bf0a7125f61c8897c822b0454251499f80260e3c29b853d0b7e07124c9c993133a20542a68878933b15442a5881c933716fc2ef4999910a153c4604993932622ea4cbc2a3007203da4cac8a7090a225a4c9c87f0a9e208a4c7c3890a6d26262dd8536930f121c23347018eb21c024bec5bd0a6d25ae188898092b70acc2f74953856617b24a8c1a3051524be303891b8f061d92481c7970a2a1e72391c4d90e3f0c1c310471589b22604355c917089d1a963af87228cef240c22746558eea1c7a329c97d0f1d193e0b28104800300043d1443d85a20b021fcc3f912d50e8e00e801908790cae031864f0ced00061d180c10f1602dc4a9800083b70b5c16041cf884a143a000c91b016e0e8c060878b017e00040b98019002e03dc34686550d561c044a8878912ee073c1658988839f0b844bb40018f1600042f38173002e006407b868b0ca61b9c343865b0ee60a2417c833513021ea431b831d0f4a0b443c6400182e6005c00c80f70d1a1954355868b0ca61cd437386870cb61dcc3c5801b03b61e244bb82e10f4a18ec31b87a10f521364310850f0c3a0be4184832b083e16a41448001039d076e00d8017129e244415582f9034617c419a85410592074c13481db0f0d0e8e05b83a305360a943c586a50f0d194614885ee89df1c543b4873287471e4c48d83a3090a19421d1c0b712361e4c27783a28ca31e4400e8019002e05cc07b86890ca21c5421a84b3094e256c3d243a38032005c1d186550d1a263a1d1c5eb0a82119c1ba801d002e1c041d1892e92bf0d2c1ca44ef8f26246c05b801d0032005c4af87a90c6e1e940b980f70d121a2c32886530e2a1cd4277890b087a1e42277c4cd09de142c255879492bf257c17c891b016e0c04183878d0f16253c3c4817312ee0b844c3495f8f26246c05b801d0032005c4af848509121e443c7817301ee1a24345868d0ca2194c32a87150e6a1c0421a84b30f4a18ec3d084250a1e0e84266837508d5257e48d801d0032005c4af87a90c6e18e43d287a102e603dc345868d0ca61954373870106720cd412682e10f0e1e24490895d0a821e3c21283a692bf1e4c48d80b712bd264615585f092bf006400b817301ee257c343498f82e603da4bfc9570d0d246e23b891a8d531d7c354473f8c421e0c39f492f92fe1e3a48dc793016e246c497498d91d2182a4c5c4dd0c4925a62cb896891d323a436249898f1a261e2fc87a4930b23a438b495385420a943c4878712a624424c1c37b089d25560de853892a3007400d801712220aac0d185ed0a8225540e989510f1d260626c862092ff17ac4bec559125d25ee1c5853692f31e0c39849778036006400b80f704b625d6361868892e708ec03648ff91fe1dca4b8c5530bd525be15585ee92db1b0c372496b87f618724aac01b002e15042b189548d871da436147418ed21d024b4c59900a91a3e39d868e92cf157c2f5491b890211f448d49658c42258e3bc86530da209da4b0c6cd0eea1b8a349c7610d25257e32d8773126618824aec5631241101631084050c3d256e2fb879492b30c1c13b466f80c6044c33786958ec61a52201c44f080618724abc65b0ee618820e7c2ad039e1e1a4aac1d30f0d254e0de892e92a30e8c3c3837b037a1e6a4a7c2ab05112536168860a92971954355443d896610f24a4c40f079d1d9e3b48766928f19443b3860a928b1e0c3604943890a17c24a0c4850bdd24fe2a085ea8d4b0ab4352879b127b06f4145493b803a006421c4939890a17aa49bc8f70d8124d6269862092671334232493189e211aa365c6590d9524be3cb85130f3524b632b871a925710e4494c261124f1c6c492c73b0d91248e3b4871492430ac42f847458e8a1b1a3c1c7750ee51e06255860a8d4b144c3cb40018f0600043c081b580c606d4338875d0d49247e15f86d98cb61b6248ec01b0032098248dc7910f1e24661c589128d5b1ab4381c6570e05245e391875f0ef11be63ae86f889c313841c0844e922b0dd429e49138906119a488c2ab0515243e34c86b58e9a1ad2486c2d704b9242e242846492131dcc3bc865b0ca61b0437186d104be0cd40748278920f105411f806c91db23b400347458caa1d12482c0c104f1240e47f871e92031944361825e91ff196c38948fd8cde198e02686478c8e198a47dc641000d23e6003804d0c821d8433048f78eea1b3247ac3110c3d23ce2c388f185c21822477c38b08c523b603186450ec619ba475c66f00c523a6329876a91cf035423348e5837a14f2471c0ab08912386449846f1145) (q (ReplayFast.packedGroup 6 0x2abe34a88ea955b14644764aab91d61a741e546db85961b6a553caa71553134c26c8898954f229c26788b4954b11241a58466954713cc27a800c8817102c20983be95430bec1688332953f108c20f88fc953b030422b4a9b90a616044274a99895622d254bc1bf0a7d2a562aa8536952700d40188466952305cc2864a8f895622b24afc95f151b0c043104a8b91a616044604a89920e21544e188529487234c51cc515118128de46988c1133f0b444d7495f8e3e2112484c06d0a2a00ba3b4c769119a160445d4907862218823e5c8c10a26232a3e1c06709f51efe0af80e080ef153445e401f80ee007a3d3c77510220a6c3f84775854a0a643fa47698af6161c45c476388ee142a3b0c7ff0182213209bc449026e11123afc0db05111c2e007870a8ebb27dc3acc6070b0e20da3a6c2d70b0e1ca447486088e77014408d472f806a00cc29f472b8fe60abc4154729831e24322a1c543103d1c9642782af10011c3623a86a513051c2e053870784da09ac377c21503391b8624786df8ab217c236dc29f031e097235fc2fb05320cca35cc173054a0cea358c961066500563d3801480db1e7c35c402f8f321ac200fc01f005d00fe00f803e8083007c020403b80de009c01d400d801a01b2005c00b00d90026004806c802b1f2c00a46b98f860052358c7bf002901960328014806b00d400a403380660052018c03100290136370804c800f1b8400340638e5e018a324c74d0c9110be3a6842e885b1d3421646af8e9a1afa215c75d08551a863ae86a08d071d74341467d8eba19f232fc75d0cbd1a763b187068d371d8c35846918ec21aba042c75f010919363b4864c8cf31da439546758ed21b6a339c7750e51054637781508cd71bbc36f46678dde1a42332c73b0e490f8e3ac870d07c5193638583e284131ae410441518d3a0542325c69b02a1021633c808480c719d403146498ce6018a026c66b00991906332804c885f199c02640078c9a001a216c64b000d10ae3248006852f0a5c4844427801a267a1f5c03514850e1600d8640819300a4064424f80e6093a04fc019013d028600c80a08327006c0c940cb8052032a063c029018d06ce01581b2870700b41c24365805a0e0a00ec01d06c900ee00b803a81470064051439580ea109a04ec019013901f603e83ea872700d44af436f80fa10ba12ac0350725010e01a8394804b00941b7402f805e010a0bbc07d085502be03e842c8043008405740b1804202c2059c021016501ee03d8254807f00bc01f407980f205da020c02f0081095e01a890681bf00c406f40e180620382071c03101c5071601981c481cb00c407240b5804202d20d0c07b04ad008e01181a082eb01e40ba41c78066071a1b6c02506d90dce0128372833f008c0cf419d80460672513c3e7144d1a7e51c8a3686e300941b846418a26147428f8007032619043b0869e950f05cc150833485ef014c17b4a85872214fa541c7730c3d10362ec840d0bc12a0614b890494ff0d2c29e47478eb21d1a53ec25d0d8b1d7c362466d8cda018a174c4b905d2182a115c22d045609da53dc31714f3137c3104095812a0ba412f4669809a1cbc3344a7789c6113a53ac57b0c1129ce255888893df10944f789ba8eaf1d5c3ac873694e31d9c3904a61923627f235eca611121191632280068c8f013432386bc94df087c10e827694db0dd429b4a6b8956181a534c0c10ff5299e4458a658a2a223a531c91b0c1129862d1888e94bf16cc30e4a5d8482068c0f44a5b8d0e03d252cc88d0a26222a52bc5cb0c1216763b387528b37166c029859c8d77018c33686ba8deb1d8437a4a55837a0a1a529c579111d29462a689c6949f0c441604a4d83820a3a2cfc051009e167a193c15d02c2242a192c32700ce0c92525c76b0e6a12e430581230a1513ae2758620949327bc47a4a47818211e422a4a4582e603c2521c393081210542ed42f380a2014c1794a4182c20ca251fc6390bd528f62378432947709b41348135016128e62fd85ff10e128de45a85fd10c528d6168886887d70fac2154a3385f609da518c561137d25ce0198972945f217c42e8a2d88f627124b3c48912cd25d64ba825e9453154c511ca29144528ae24284469453144c28a88c28cdb1d8433647458e8a0972513c34d079d2896458848f10ed288e45b8a218a3622e2342c063018e19cc3a68684943f16043034a1d849a173a50dc58706c228663038a17930a10ca38bc75f0e2d285623b89d68e871d7c3a1468b8ebe1a2a509c96104f1284650482931419283e50489fb8ed61d7c4fd46ff8ebe1bfa241c48311dd28363b586d104f11b5e37786d68dd324943744a0b8902142a4e9c47513a52826170860a940f0dd42274a058ef61734492c7590ead1c6e38d892504bd280e180861e9403030414d89c9060e1b5413c46718ce2018a4ffc9790a151ce639d873893fb15ec30349fb8d8a097a4c6c98d04b927e60b989c913ea142a4fbc2d70c1527d632a873093e7063c4f8c7710d9609724f7c5c90ee71dcc3ba875093db02ac08349eb9236182a4f4c60713cf246c30e49e58a16278e30589e18ece1cca4efc2af0209195e32b8738930f03544c349dd891a256a4edc38b0ab212241df49d988fa275e0b9850a93ab11ec4e9c4250a112596183896493a31de4368c75f0da1273e3be89cd925a) (ReplayFast.packedGroup 6 0x7cc1618ae58102044a55ec039074d22c62c484230b910d8e18082cb06c51c96467851511791c260c7852a8cdf04fc2fb8895104e237c33784cd09b22294242890b016e22fc2f7829f06021b6c16586c10d8623dc3728279150e2164157880a8cdf19bc45f46b38efe19643bb86750ef21b1418082cb15e119be4a2882687eb089c337436384be0b041998a87066a020408e8243013e19f433841ad81022bba09fc725027e210c407883f106a134c418836308da19440d64363906220d41b18836835b11b423d847d0bd617bc417872b0ab220e40d6896486c7134c3d78789151a129c3bc87770efa1c5c33c87390866145c28c8515093a126c2848363021e0fd4384413f8e4a04fc35988b511ba225c25388291182063c572880d091a17ac2f78291055e216c17d86db05961b0c37285130666232c126855311b11ace392813f164a1acc54684d3111222c455e88a8965b1c043464abd89a61f7c3dd879509ba137c0c78abd15ca1ffc24685ef05220abc4268a0306021b6c16586c111ee1b6413c822b0582145c28c88eb0106191255ec18f09a61f7c3dd879509fa140459687ff091a17bc1488abd06021b9447d4b2d831e1f7c3dd87950546026455e8689132e21dc289848915aa22aa595c3610e2e10ca572c2a3125302644948b268d671acc45884d3128a22f2359c6b309a61c42359c711128a2b943bf86590eee19e433a87790d8a0c04165829f0582097419a82bf06662474085810f030e062c038824303e61adc35986690952126c1a487bd08552b963bf86590eee19e433a87790da21b1418082cb053e2a1c15f833304ba247403981cb04ee2b9424687fb0f56129c0f64b29884a12042844b259036134c40b84a7164a2082593c47d0fcd2c963d687870fa22a343bb86750cf2148429181ed093a126c085810f021a0f141e3842b0c8219c41698313057d2c8e26680b712151c963928b1f945e20da392ca430e4a2c7c45c894509a622b237cc481007219c41d283a70df22c8619f8382963f2084392c7251627145440e472594861c9409f4b0d8a2a22fa392c72509a62bde28a88a8918f10942d185c88e4b1c942a08939117a01dc2a2854f1102235458988c68e4b145445e8485151a17ac2f7877b0efe249432c8b1f10f2157c2ac88bb116e2bdc5868724963f146c45b8971117610942d1824d0b992c4e2aa8b12963b1454469439b8d721afc40682af10b50e661cd83990a11121e2438b1b81aa11920d3c1ab034e23b258cc2cb04bd2c5e2548b1588421422589c483123225ec20b815f09f12c4606a8288961f1bd43784b0d85962c2e12686b896132334212887c958311bc3bc877d0e2e1a945604b0789de10ca582c7390a112c0e4fa89d2960311bc23a887295ff245c30e4afd894e10da57dc981150e2be632c877e95ef241c1888295035a258a57ac41d11f92bce126829f06652bc612f82c1150e0cd408e8081027a2bbe089809f0cfa1a5a576c31104f12bae20a825495d31a44573c64315a314840f9413f954e0ae409f8ad1103a20dc46088bd151a1de43bf86c50da21964180829f05962a1c12e83331002072c248827715cb1c942f74245848a1732568caa715a110b604f842d0cfd2b8e2a985ec95c3144c41c4adf89222b7615785ee95a32b445174adb821e23e2568cad110d92b6633e864095af123c56ac5590bd52b4e03a80710a1d2b4628a894511a52b3e4328acd8a2a21a2565c89b099e22a2560c739089e14241fbc34707ee10dc219809307320f5c5664a2f8a2a20ea436c51510411c4655f88a8827f21b409f86658bea149e45f851511a104fe553852710be21c43c687b30fae2194416886310c2129c237813f124619e45178433086e127424d839706ba026c04987110cca19543be87310c421874285814107fe08b455781108e232b24227413f90be11bc43184a70fae1ecc39087330eee113c22985090a16188430e83f7027e08b419586490df61c4434c8acb093a1cb438b8a2f08662b041cb83630b520e52565c13f010604740884ac190be218c2538a2f08660e5c1ae8364955b0abc2f64527954e149c4218831106e1e243d787d3106a20cc253846f1582248c33c8433093a126c1b0835d021a043c564844f0cca1df4310861d06260ffc5564ac98a261464562452794ce2a9c29387970f7a1f84460889b1152129c2378ac1124619e42198437093a126c1a18099012604341ea8acb089e2b241fe8acd803a1bc437a86430a3e0d92565c6650efa2a32564c44f08a60ff41cc85090e621e0c310890706261a12559c6830ce1149e5538abf156620a43e887870f5a2064253846f1582248c219851306c2149c40f8815157a156414885ec95831ddc5464ab3954e2acc2378ac0958f144c44e4ab3954e2b042538ac70e421ccc227850912060a7c03a83f7005a063c28b851915861c4c38e86730d96127424d825d0216043c1e98ab29587146428b8513005a10cc21b836101262b0a563c6c30db52b1601683fd15870d94003c0070df52b064a288a6957f14544564abd92461b0c130825d0a2e146404d809305a6190c3308abb89620d8c219486d90da17d446d4709879610ac3844ab9906a133c4194ab79112133c443486d954e237441288bd10da251441f4ab58a2e2ab2559c2d311f12ac628a83ca928b0c0436d89450c41))) (q (ReplayFast.packedGroup 6 0x5a013c359092e04fc1808027102e0174148882500be0a843f8405f892217ba02ec7870fa20b5c559805f0c421de43bb86c50ece19d412e825f13ee0b0415f81f902f2020425b86410cd210bc35086b70d32064c08989af00ba07ca02fcab30f5a1f4416b84df09ba017c3b587650d8a1b643c1825f05820afc30f808107e9017e26c8819099a0b5c4fb84a509fa13fc4128485145624e42228463011e15041a983750756097c40a86c70e020e7a013c2d716da009c14882950546017c31087790eee1df436286a50cea1ce416082bf0ece125c16b89f705d2182425b81fb072a17bc23684910ada2b4c3c2842f0d322dd21cac7a30fd6190433e88bd031e098c040809e80bf136402f856d0bdd017e42b88a31011009e5b6849705ae2acc3e386b500072acc16b89f70c12129425b891f000618843bc87770efa1a2c36286750e72247412e825f05820afc0c3808f0102111c2368ad30cc619043348b590e1e19f435b805d00be051409e809f03e615ec1ca400393ee129416b84d9004e240c00187d50fba12145158933011e2402001c4df05ae182448f89f7096e2acc3a4842f000600a43d8869904f2044c36786750581009e4fb850109fa136426684a505ae2ddc013806f0fba121c515890b0f9e023c05b897501e9009e4fb850109fa136426f84cd05ae182448f84b715661d2421780030052009c3dc8699090e044c3d582c101ea1a2c36e4ab385ae2bba3e3c49705ae2d8435a849705ae27dc25b87eb0f8e18843bc87770d8a1b4433a891d05822d640a28ab28f8f1e8c3e34b61892e0b5c5b086b58ed61d9436286d90f060974169825f05820afc30f8621030e020411384df0d6a044a5b0c4970fd62de43108b610ef10e5628780f500720e525bcc9f705ae133426c84fd0a021f1c5bbc9770f26121c3c247c78f8e1d225b6c893053e2db25bacb5b022605142294b6d85ae2db44248b7315df0ba43b587650d8a1b645774b738fb61e4424b82d716e618843bc87770d8a1b443b3867504f227dc1608145096e2d625b9c7b70fb61e4424b84d90e922dc444387670ff612344994b6d8f6e1f6c3c8849716e626043108b6d012a2dc25b9c7790d8a1ca4445409585d223a404a4b7189ba137c16b87490ed61d9436286d90f06097c16082bf0c3e2dbe04883f48e93137426f82d713ee182425b891f0cc619a4475874916de187c3bc87770d8a19d45ac82c096df0b5c2db82270b620afc2ca86dd0d8a1ca25b6c273092e2d8c2668b6b8d6618825b4c76f0e72142a58ac4b716292d9e26684d9090e20625b2c41d0a1d228e26684d9090e228a2b6c48509221ff200bc56d03e5000600c8017000203ca5b1c8490ff62d1c4434b618d8a1ca445e4b5f84ba0b4c5aec18711f12d6e041845296b30b4c12f842f01021a640894359827e0d644148b55853e2d525abc1410a152d562598b5393ee2d3e3b586c5169b1ca44604359827e0c041ac4b318812175a025c76b0eca1b1436c82c1057e05fc2b881f30096062c089809304c5247e16981fb123e1b021acc49705ae12cc4fb876b0eca1b1436c878305820afc30f86211302089c26684df09ba2cc41ac846d08f62d343e887ad10322054324869908c62d441c58291103e17cc2d4855f10452d363b5849705ae0a7c11386c504ba0b4c5a881870d6b1a6435a857103e50d6625989f70eca1e0c31084dd09be187c16b86d9057e089c160876f0e721dac38b8767092e0e8c5a483590fa21eb45a64359853e0d625a6c6490d322d325a3c48d16350d6638b8b490c42137c266861f044e2604362849704ba2abc169825f16a2061c04c86970d322d1c1ac86b5091a07cc49984650a4203543d8842a9663137426f84cd104a12cc4fb876b0d8a10c424b82d7169e11b4470847d0f8e1fac40488eb0d2a2d4414a8b3096a32abc12f809302252d3e25989f70ed61c5c3e387eb11d61a545a48b4d82262d2e04d84369693024c21b440389d2100a1acc7b90fba0d625a3c7cf0f560d661ac83f989ba0fe21acc66d06b223aa09fc13f163d2d162d1883a968720f42d48838812f025c07b4b4182e61fca59fc55512f50d6633083590c8919be26c8452827f19bc09f882711be2cfc40582a306020d72496c6c90d1e24b43638701013211f401c8361138a265c28283a6967f209c14f882711b60c0459e86db117d2cf636086c30f06260431088a5099a1234232893301aa2162499c6cf0eee09e431080b7126504fe2fb813e86bb0b2c1ae4b3b85f6216a59cc71b086d2cd606a8b34966f2ccc0e0846b09da2bc259ac48b0716119a599c1c107222bc2559c27910ad0d661ac8432845708ac04182c0845709e41158ab301912cc658d885687f30fe42844ad18d2e1a6421586b515a12cbe39989d4964b122456a490f8226243c0f946af9176168c45c443586c210d2326c52108550b4e169818b04b90f0e2498ad486bb0264543896d04bd018618080610c41086e165816b066901863bc86c5155e1dfc32c87770cea0c04165821b06660b0415f825d04be0184040817902261a5c34c86a108561abc217819306ba093c25883c30b12108c3264aaf85aa026c12f486d90da207210dc77f0cb21ddc33a87790d8a0c0416582c1057e097c19980810226086c557466f8cde1c92578c00d001200ca577c25f023e0b0234dc6950d36) (q (ReplayFast.packedGroup 6 0x10943278819090e2c4406a8467064e0b52111c2cb060219d4160810f02160afc149896504ba097c111817d03f21a4234dc2af0dbe0b4e40f85131039017e392801700be0b4c29346938ab225ea169c63b0d261c3c18082cb053e093419986e70dca1b8c36286750f06097c12e82d30582188430f8405023e061c0a484d30b62168c3dd87df0d3623aa387c8af09a6251445d4693892e1a4c3a487790eee1dfc33a86590e1e1e823e2c0d5091a041236fc4930dbd1e8e06a848d13bd1e8636288910f8a1e8418082cb053e086c199825f04ba0b0415f82d3048602040c38ad116a11d2624b8749151a137c18082cb053e093430f83330b62168c37386e50d8a19d4169825f04ba0b0415f8081023e061c4874749892e22443e287e9100e0c04165829f0c42260430f8405099a22845a3848d10aa24cc3618675155e020a349c2a306021a4c362835d0db6222a349c6e707b10d8e24488ee80bf10c41b1805f0f921e9445984d306020b2c14f86210ef21ddc3bf86c50cea196412e825f05a60afc16083d90666061c085810f04861a42327c47508a6143c05b864e81e719cc398405f88621c9400b863b00be03cc3bc87770efe1b1432c86930e1f0c0435ac2cb15e51a4e33a87c50f420c04165829f066a0ccc12f825d05820afc1698171048602040c38691813e2ba433d40f380be005c392863b01e60c04165829f049a188419984cd09a62a9c37387ff12161b4424380b704f22132079c935115d017e00b872500be02463bf865907b1017e151863b0602188430f840509a6137c3dd87df115e0b2c1ec80f30b621b9c32486c50d32017c12f809102250d8e3928431092e0c042fb82c50fda1f2421886211302101426684df114a121448580b70d22202c2438859052a09e44998b3d11ee19d437183628d23188426f84050c3e1fb43e4849705460b2c1ec80f30dce1b94362867500be097c5b782be8ca323242c2c513117d14161a583ab06d910f62428a2b088a04fc010834b094601444a443f5896a2d2a122c4ad04890f861a48ac487b30c04189c2cb150d0b5620984f8858b0a7c359407780ee2092122c10b093907ee28783d90a1504fe0958089004103ce1658a87058203be33a86e481db00e41d28b21074d020e12f82c1057e024c0a483f480df0f84331405f85aa26a202ec07500e201bc28880f70d161cd200bc13f002e210c02e8835095603b202ec017027e210c04188310fa61ebc3c4880f092e03cc02e87790eee1dec3bf868b0da21bfc35287670cea24942c284b709721944077882b062207ec33086930d22091414e827904ee02e402f81a503522b9c1624245862207ec3f98491048907ee16c860903f60afa122c311097212dc3e987890cc21a4c2f7829104f2017c21e40ef8cb220c43e987af0f122b7c3f985050bda17bc2a0846d090a123c419882f00721b7438786630c8219f4189824511d602fc0b4815101de2d6c05042458a821ad441e84250b620912189c315062623aa387c2d90c12164c41b46dd883a0de41d246b58aa619a641c8513106d017600b813f1086020c41880f300ba2a34328c4a5099a136428084ff09fa20cc242890b127228ac23185ef088a02dc2a0808f06ea0a4407c835307561fcc41780f1165a0e7a02ec083106201743f9894d0ee2196454684d9106612142f7850585220ba618083a080bb020c4188adf092220ac188890711ea25ac266805d10661d9c328835881e7005c41f40ed8cd224d441a4083907e020c28282e90ed61dbc39c84b308fa1c5c079850b01da10da079c71701e51416041880f0a0a0b6e14c882a80bb182c30382d905b60172282c7f3107e12cc18085050cd31ddc2c2c767129914164c08621106613345a34083907e0c04174876b0eca1d9c38b87831302188441984cd06b21fcc23e8833099a020a1d0c2d1072b05cc19a4359968e1234499882a81d303a421b405d89ba137c3e987af0f120d64475805d0cc50d662db883a85d312cc4a640f388fa133426c8833010712cc41b89c5105e1224231838b15c101762c88836802f04fc00b808310522d5444b805d10522a645a94083802e04fc04180f285871d9c4fb4083853e020a112c85103e7144c427414b896629ca041c017027e020c079c81b0602009a041c017027e0c0455980270f2a1eec3ef80830d821b2c3c187710e921882041c0270e5222a2013c4ab09a627dc48d8620802f0d640138829112e005c02ec2950546216c46e8adf1019005e1ac8027112e20a43f787a9092e04fc16b8017156623745a686c70d821b24365870111ee1b64347877105820afc4fb860903f612dc217869900be09e442d8adf101a0174236848f110a00e407a80f302d22b9202fc1450106044a00bc359004e20a409f8b4f112e20a446e849705ae27dc1748609096e005c36386c10d921c0432a868f00be1614469405f912e1fbc3e687a90cc6017c406805d08da265424788850072052c17e814f11d605e61bc844e8297052c0a080f4829f053c26b88ea80bb1294223844500ba023c1a98885090200e44cb8505127e0e9a02fc49115ba2cea02ecad50f95005e25287ef0f9a1ea412e82d304be061c334808f0d6e28ac223844b114e11b4248848f06a62034442809100722d7c1bb801700ba0b0c36e86ff0d4a0e8427f844e80bb051c5ac4017844a) (ReplayFast.packedGroup 6 0x54c07249458ab617c23f3c2e1013212cc23e8b388e37135c5b2447f813211cc38d87e6886b11fc21a48578132215a49fc4b3086524b64fd86089257071429f43178b6a19b205ec317017a09e248fc4db16ad243e06284528d870264361421b85fe086a18ac31514f104a62d7898a82470ce40918332824304a419a8125024210da094c129024e10da480c4cf13a523be3b386071246149421948ed8a6e14f42df81c491d3034c0ba48a38a2e14643214857831e24b4130483f856a17ba412c24d03a11d160c787450e11202628b851911f11afe12686be8fd711cc50047e994fa1b9c19947e3820e040c0a981748fb705cc3f384ef0a151f2e352844e8f3f158c2f8406d8a2a01b2161c2c306691e663cc85150f3d1f1e26c895e8f8b164c17186108f6f02ac135438186fe0e0447642f185de0bc402a47a1818220323a4c2e1053e1d060c78a7c8e530c1c50688f08e4f1d043a9470f85ca05b419d46d784f21adc182866c85cf0b9c2c986088d970aac14346c385ae12bc59c46b784f208a413d46b3837a0ab40f3469b80160034018469988ce104c1c9469186c222fa335c515100103e60c780f88cbf138c44d465d81ea193e33387268c931d94339849a8a0719ac3b843e785421f8a1bbc80106b3145440242db909e053e28a885281f30d8449540a9919a00ee28a88ba802f0ae40a78843101e00ec1bb80170602192426684d309b220d44198359015225343b887670cb210f43f98b4705b502a625284b310621214515890b088a118c04381f901a602a407c811b0a02128c207839286b30c041f384890c3e118c1c5850285b70b6c1ac464986020f9c310450788ea260a281c8390b6620ea280c5530be110f615282e887cf1ddc3b382d1106e26bc41d40ed890203b200bc0170076180c31f439b8e6a292c58a866085b30b642c7860881d31a9438b80e908a506ae4f086068077053c421880f002e21041bb863b107a0c04126803b099a136441981ab105e1544212839b140a187a1cdc63b03ab20f45a2884283571224231838b0cd100ee407824d060218843bd8925007606ac1488301049a18843bf8659072a1fcc41786df0cd100ee18086210ef62494407824d007606ae2a88425168a173201dc3010c421dfc32c880f049a0ce40b58333059a0b3c1ca87f30ef624943bc86a90fa61ebc3c4882f07360f9c2e68423153e198c32e803b03aa06a40d5872b0dbe20e21f3c54d106d0e6e3e987af0f12203c2d885af11d6051441b86630a9a16242e74395854a05cc19c4377829e20fa1aec34d07ce0db2162c3010729053e0018829029e0a7c41488c10e521b2c3b88a3684ff2784288414f800620a43f787cd0f52005c46f827f0c762364165829f049a0b14460818f0db6153436386c3124a252c37281d703a21afc35c833b07360ccc01b822910b620340b281710a061f142e788a70b12162c331814e858b20a431d88d9049a0a7c16587ef0f5223040c786db0a9a1b1c36086c3124a252c32a86e503ae074435f86b906760e6c19980370346216c406816502e20be43e2828d114e02dc229850708ea173c01d85890b16197c32042c38cb21cf213fc00311b906b61bb844e8193023c225405f80fe032202ec4c1088d000e392805f05ae000c3e887ad00ba205c25989f70ed61d9436286d90f060c0401382c1057e18844c084050c3e052411384cd103223ac34a8b51018e0a4c3f88b4710210176001805f05ae1c941808027103601743108981099a206448580b7035a1fc45b38811052609e450888f70a021b8c19a41ad890a118c07382a1074207e437284a50585017616b87770ece20744d788208097109440a400380be0b5c39280030602009c02e82c5096627dc3b587650ee21b4436c87830cb20b043108981080a187c0a484cd04fe012c03986bf03590b1602e802711120a7c3598ab30c4226045b984cd16c5017616b82c50546009c02e8b6a84ff00a401587ab0f7209fc5a387b080971d9436c82bf044e018c32486b70d32012a162c4b3058a025647489f680bb0a8c02e8095004e1e443db8b70858b0a8c3f141ad8f9e1f545a387dc80bb1f6c259809908fa0172001c05f05ae1c9421882c509a6137c180835d053e2acc001876b0eca1b1436c825f035a0b021aec4d308620a8c00182a30ee219641d042c588620c0401382c50c410c9e44e851311350b5640182238a2620020fcc90b1456021c21e41ed895627dc4f08508828b01d454f4083918a16cc4664061918a144c45d405f8e4a017c3e887ad06020b2c111881700c2133426984dd09b2206406387f1091a2d1c2328811016e0a4c49982790d8619d436b8aaf01061dfc30f40c785420d72030c2cb06021eb43c387d10c421ddc33a8679057e018440d84a703da2082030c3010c421dfc32c83d90fe20b2c3bb8675057e0b043bc87ad0f0e1f4424b80c7103201842468291052620445a380d5028a13c400f8103020a04bc0ba406185960c0431087770cea0afc3bf86590ef21b1412e821b03f201820a2cb3505a5031e35286c5059611bc2278b5b08a60d1c0a2817f0c8a10ac3408697018e0a4c5a8422380be209c11184d30bee206a111c43100be005c3928827060218ec41187ad0f0e18843bc87770efa1dfc36286a50e7219641ec87f1092217dc40d822310220abc34d801f102a)))) (q (q (ReplayFast.packedGroup 6 0x1fea609c88708fa1ff24c4c8c30a2a22da187c55313110c36186830f11d52f1e0b4850b029a03d20cbc197178d304623184650722034c2034bcd979a0ce256dc10b15b516de1c585b687770dc41dd4a1786c2285a607c2290d6907f60e1828f03fa118454b4c0d85ae2e6c605c503058130262538b26843f05cc17088f3043d2a8e2248137004106e655181b90519301e2ae84c2980b0c8406b828e898717042614c038642034414649a98b7626a2600c38f00692f5606e831683fb0f041478bd5062e07f401843c186422b521a8caf10a7907f61c7853e83af0f041a8416d83fa09240eb409782da025a109c5df0bae084c03d4bff89ea037429a846a854f0a9c52a4a57849a295a5fec38f0722002401a4a858382002c2e08a8497f70a9c49e40cb80fe032a5f6c2d107422fb43724a3b83d2079c10781a0929328ec058804f033916de2ae853a893f102412a43178b82170c2034201803e04120a0c5b7062d0496257849e80df0b84373876b0ef2252419a88f1141208040a0812500dd2fe6242846297ef158c2478bf5855a17c25f9c48f0abe28fa106c4a706c22c1c5dc41f7841a07da5f8c31f17df070c1434bed8ece1e025aac24d07292bae44f851511350a6629c8aeb0a79080e1e288fc83fb080c0fe41a5853206944ac474f8e9e2d52176c74f05d90bc63a782f096671d3c5994b358e9e2cd2005c74f001500263a78008801b1d3c0064aa38e9e2a8a4b4c74f12d100fe3a7803e80831d3c02042578e9e095a02ac74f00a92fae2aa85bd09870e2429d44bf8e9e130c25f805497d3133c4c147b782621eda5f3c5f50bee22d2175c30711b109c63a782ea827304e417a42198432085c1384be585d22f8e1148b8097c312cc50f4bdf8e9e15641dd83b9092600fa5bec74f051614f45be853897bb16742e44bdb810e037a5ecc3070c492f5e2ad853897ab036c1474bb582b22ed2125c2e304960cca5e9c24103d111c62388a1a97a3181c5e7c91b0e3d2f360b581449797280c5e4c91b17012f1e0db81e6978b070c29c4bc393ce287a5e0cb81177f246c54645b98f0619cc310861d093608b41ff85b8977b160441d4bbb8a2a20da5dcc46f099e14225dbc8650a26219a5dac08b02352ece41587f3105a2ec614d82fb07412ebe2c3869b941220da203c74f00121a6a1f2c40707ca02ba3edc47d0fb52eb60dc8286802b1d3c005800d001200525bec15d04ad2bc611e874f15e1215e0a5860685470a8c42b400384b2000a264c29b16f9131e26380510991215e2a78856870300b41c040e988e603a20d3c259002d000e30c8002805700ac0d3472985261ca238dc4750e351b7623a86dc95930d2456445578b7e155a4c7c98f17571d3c004800d00161cba4b9c74f12e52bc60058af09753225446f866f11492e9e188827692a312cc51e41d38d161aa407a895103a52e961708ba3852609725d0c4d91385231e2a888c6973f0b4435f4b9d85c227c25cdc2d70c111d16515808712150a5614a8744843f0cd419d821f049d2e66007818114752e5e1718608972b00440104b9393d6187a5c8c54f00720a940b9824d084a143c39a87370d521bfc49281d7157a14a44da41ab8356142a5c7c4910a012e3626c84b3089e29c43034b8b8402081c19d4b6589ba2d923f3c2a10fcd19be237866e971306040ce4b878b161982541c5a3150629425c2c2430cd92e0e255892f166f134c38f44bd85ca12f430544bb89760d7c21945cb848e2cda2c7c58f0496172a36bc6d70cc1100e32a878308052e06168860896ff0b8c1994b7d860e24125bdc24d06752de6136808714752dde0b4850a96eb0b8412f4a198af628625b9c4af0c0d2dc6114833496df12cc4fe4b6d8e4227225b5c0ab088d2d9e168884496c315845afc2ad0bd92d763bf8659066529ce1458a7305112d6600880b085db09b4134813516b10bae17582ed00a92d6610c805496af156c4904b5585620acc01f4b53890a111255ac6790936127431083ff028e02041168ab48aaf155c0dd853896a3120c48c815f01bd050630f8405028208844754b4f90de28cc42c4b4d8a7214dc1c381c100692d2e237809b167a13bc21b4b47852609da5a2c42309622b9a59ec171096a142a59bc24b11f91e6619f844e85e31e64178469b8f321a6a599c79916652bc63cc8af0966b1e6459b40658f320192018c799006100ce3cc803295271e6454940358f3200d2397c7990e5d28ee3cc8a3a92d31e644b440558f320152596c6f100392c861f7836c95e7138c30e4aef825a046a574c26b04de0ac40ce4a49884a2922573c4d90a1118461708610880311542008452921b03040784095812a2432572c55712a92b86267844e95bb13c423247498e921daa0a8c10d05fe05420c6c249031a074256ac0dd051d254605b895095a3138c2294ac58a162ace4f08a08953f0c2c47e4a7d89c61882359c4cf08a5050e2ad86b2828305040a1862094f308c40d04a738476071a525c3330c1208a63b386e4843b08a410e8332946f11cc4e44a11895e182a506c63b12e12816257843694031e0c39149df849a10942e641fd83fa0cca4d4c5570a71265e37287671411262e170830705261de43bf89758d8a1b4432c825d04ee072c4a4c2e1066523ee1498305018a09e2274c18b16b905e6274817882a70a4c17d88fa81cb) (q (ReplayFast.packedGroup 6 0x13c57440658ace0194034806702b217141b8894f11b901962518c2d15de01942f48c9a82b717ec2ff8c2308861c94011815b0026004460c83730462014c2b3819d00a230f46448c9482b7056c033806b099a0d2c009835306ce13ec118848500ce15042b381c70386290c29f86cb0b421d0c30e41c787560a520adc4cd193a27bc27682310a82004c008892b02b615640e386cb176d056e1a9852714920dcc5218c8d0aca014402982ab033a0aa40ad82c90c121dac38b893f138600ea276c4ed09e200324f7c34b002600441b38c4f187e08c431f8c9d0ace0dc456f87bf129e231a2b2ca49186e005c2b28c7518ee27bc42e4c4f89e212146274c9d882e171264dca4304d6231a517c4b3109124ae1a5801312551d0e52487790eee1d0c3b38a2f117e327445d4a2f993628ba64ec8b914ea20da64dc5150e12208264cc831031e205a64bc621189a270c1754c938e3e213a626c71f10a5110e2ff844298830c1c429464d8c9a19c2175c2eb10a930d6183885094eb0b8453a4a898966223a221c5f70bf61c940118c351446156c22188dc852b324c14a48dd987e231e00b88dd18e9110e2ac835d06da01441f685530ab6231c2f48442918f111c5b580a71882177427884ed1526133446381bf0d96292461f8a89189931065b58c491485056e3bc87770ef61d0c3b389251882056c164818504d1315e0ac80e09893292431f896f1892313645f88d7104e315c54188d098933134544ca8918921dfc32c851518f91f0e03587c2888730f431f826b088617ba64ac55b187e324e63a8acf0a2a000c41b4295918221c446f88d91052210c14a885a99232e2461e82688bbb177423242958b0e0a52647c8b7103e1b6c41c451b8a3621f2646cb0110ea11ec4434c8b98ca2292644c26f04d20acc0584bbf977e2532643c94d1236280a642c60b05a228244164c8385a20b844164c8181a2101a63fc60b0c0e28d42bd894d10d531f643488d1104210f44024c7b8602217249fc8d1127e223a637c41300852a265448c6f10d131e6047826e98ef21ac001883c98eb21a4001883a96772cec4384c7390de12cc42f4c718602219a0acc15f02b2128a637c9c310d5310e5018c4298db22744e4880298d7227c4e4880498d31fec585881696f72dec40f4c67908e260c4284c658966221a5d5c2fb10a92a5e17d88488e5f093440e438197562a5c39741b18362030c1c04c63810e00c2630c86511ea213a62fc195030527de43589f7107931762088a2698b70c1c4224c59913e314c4c04c5790de0c4442c40e5820e1c2c072810298ab0c044374c53860221a2628c23b0c16287c51a48c390de2104189880a8107020c2d485a31185008e2ff8022989f2fe423384ed080d313626c8aea9897214c2bd8854988726ec4304c3b92c22d521dbc2d1076e27da61bc01710e1307e44b88430fb620325dac97913a91d664fb875910790aa61378269055202c2470c9fd10d1224e43080c10fed140e26c89e8876f140c15f423b929a2192011c72518321c9411d802307da14141db843f0bf613045148329064a18fc03485ef0b8a0a04156853f0acd08ee01183ed0a0a08ea1dbc5f700460fb41b982f90bf60edc60c8892876f0d4c01183ed18760dcc1db8c1908c6307c470423b847e08ec6214913945612140438466918f17145d545dd976a128a2b2c861000620ca000c0010f0914ae469857b11b10ed616582c0864701ac19140238bfe17dc01143ab96d6111c5ed80a71802119a118c55b1445056e295808b90f222e440e88c7117501962518c2d088d008e2fd815b186e008c1948325011608c4035863f09f60ed403285650ace121415685ee80cb0eac1b3891301b601921dac63f099a1c94242896f15be156c2938c49002e2b32118cc370bf60ca411f823100d60ed42ee8a290c79312643288c1103a200411bc237151930de0348c36811717ec0ad806b00ce08ec51384a3185a111c616832501161c92622c34b04a9022e51584910bd20a2c04580e0876b0ed41f4817682b717fc0ad492b94460dc62ad892a82b731141b885fb02b60ca21b8cc450bf60dc452084a2988f005c56748dd8a2a2192449c4cd11ba18843bb8767112622f44678be111b530b60448c2c988b08ec11f8c3b188714fc5114c418ed2182261fc5fb14851cee012837300221cea61ec05100a60bd261dc3ab06960092011c5ff0045309617088368047309461b8023001530e622d8254986f05840ad873f944e128a011c023144508de57c843c804708fc01183ab152d008e6128a270bf608ec11f80670026003c17c83530a820db40288053046e046c0c284a30bee133454b825508c21c942a9855b00462444521873f14931da461b88be8e7f1cfc29588651176213c45c88790b46292261ac025186a288a61bc8d10af2235a61ac5590e4908de11b8c3382c2056c2514237801625cc11b818298630c8418f800a985f01a40358328976f005c5db4c2d8256046a0fcc1f917f10a5616b82949857004c1b640b38206041409780b2985321ac41e80c7100d309e259888a984b17fc03580690bf60ca2611ca290e49308645c85b3116d307e2aa8a22983b237c26c88a49837136444d4c198ab2288a60bc8a712a2225a4f7c5a313dd305641b87e71001238646d889311c223542598a19119d304e609846f08ee) (ReplayFast.packedGroup 6 0xec615986de82630ac41d8406d826205d2017c06d005d340e2ce8a1c9a031cbc1994cff98d2224267ec38d0a6d336e3688cda99f7268400549eb93d6187267cc30710b108e620984170a6d08ce119822f0a7108d611a82390a7133de453884310b62a044064cb39966222a67ac87f0b4621f2679c6af118133c628a887c85ef014417b49738a2a1d0a12bc41112e6095c29c4cd3910e1c8c4244035806600d429e4bd987122f7a281c89f11a21d0c281438199a6222a11ec53d0a6e08f42e2435186a20e02355c4d90d550ec62f883b103d12bc61568a548d571aac5ec44118a7a2bc429b440f8822103c29b44158a72105429e4ba3994a2e8a2d9c5b310f52eb61568bac879b0f341f84a6394c61882677c307153533b610b819e93ef0a4c507475d8eba27da47ec79d0f821f9447e4cd781aa0abc66b8b1099d715846714c35896630d24a3c2c9128d17862f085d7046601ea674c60b0c121d0c2c08c26986b181c50481c70b0220da1dec3bd186a1882673cce710e611f43fc4ce788f612043fd4a5f8fea1f9c41543bd94be3132057c3bf077a0fa40574ca9856632a2672c30704f1338e15a8ca899c31fec14d884898f731ec42e4cdf922225cc4a74be197c2225a66ec8cd10fa20145c88820975b0c645d64cdb852609e266cc51b10f5335e4b9828a92c7258c30f4cd58966136431088ff086d1bb61838a7b0e3e23ac2b286630ee205c417286ec99a711bc460884f117e306c667880099a318e45184ccf896627e2666c0c308a9332e16e814499930b8458542478606091c19c4cc7884a331a5ecc4d917b1331e2e585cc998b12e425b85ca84ff09fc308458d8b1a108c25b85c90b3a18420b7c16f0a150cbe3bc87550e6a0cbc287416b82d6143a197c625065e1732661c4931893158c6244cc193ce28220d8c2930da21a9447d8b4704f206c42274cbf8a2a2a2265ec581113d1b360b9829b13661b344864cbb89662efa65cc801109e32de4e486d513652da60b98b68994f15846534cb587ce2032659c3e7100132c62ef807d80fa17625d1c2a10fe910b61498ba304be06242164ca3892a17ba5afc56316bd1a8616583e70db61fc2131c63b0ac2328a0c9c6610c82190c350809304be098c14f8192841b11bc1064a838af22a0a5c8c481172129ce0078a7283fb0c7c0fe4caf8b862f1255ac0191569087e150821e992f186464b43f7805a0fda358c2930d610dee23a837a83fb170c0fe4b4b896a2d2a5a2c46f16892ee62538bb88f8f0ae43e34b3583862cd25f4c47517d12cce0e18b3285530ae41544c39882630e2656c16b0a1516ae2d588ea98f731ec41780c70ff131b663688509957221c3fd89b31091308e1808c22995312342f842a3917620f4403887f0546208a5f0cbe1118110362f0840d02ed1fae26c87ea972f2e5c4194a6994d2221a174c94d04520ba261bc897108630dc46f4ca7856a17ca652c29305361fca651c2b50bd932863fd8301193f0f6457c8980993b0bec3fa4c9b952e21243fd829b110e21243fd8c95874225864b089b299130acc2f84c77855617b24d9c29b136531861ba841b0771313e2c0888e985b222c41888910e9a205a096c7710cb22ec2095ca97185a2122058c29312650226044826b04da30f40964089811204ac0584c49856a17c218ac17306021b9c39a8779058a0ce41fc8511062a280c16682cf0442108447e4c378fce2032616c29b07412e5e4308887018e1ff2470c82310d620f4470829f172d30a641b8a51101d308e6148890981719646344a7381b629ca5f0c843110a20a4151880c97bb219441b88c11116200418080c6976f219441b800311811ac63588b469443144c5104ba190de225446f880b108231540634b979142224423f880696ff31844604b6d98c61c1a54fc361110929c6107821104dd29865ee8606805f00240174a57830a023c13649ef917622e4613889b14c22e82072c0ab05661244072499f830200ca1bdc37b0e29256e00880de8b6721f42d98884927f0bec063493185a22e0417d8c0a925f227c4828804925705cc402432380d20c8a096c215025a0152470c2cb10791d663ac88e113ed04160aa815d020923764438be1114900be005800d005d0666225870704da066425f474395122342276c859114a13b440545e98bd2227a39dcc5118e6309c4cf8a888bd3201442984ed82e624321b8c88306e213b22d4c8a51916253443040cf819e00c210cc219097d04c6097813104d501d63fb894d101501c603a80710a2113b64a6885c86130c24276407380e201cc19c45938b262e5a2b2c4dd09be23ac33184b905ca182a124c24916fd13b625e8a9e898302dc07a4443919a2c242e4443f90d623d442a43ab85a2295a066c0cd006105060a0866085d7188430e82eb0b5230d21b8c37111050dce5388a0886e312cc439415b925e187a0acc7e50f821e7403788d08047150401183ed02b2288c39285590aa6156c0ad8505087e13045fc85fb0bfe30fc2b2863f12b631221a6c4d9110d0aa61808b3a852b109443941c7941220ea0adc55906e50566250802280cb1d9c5b640238046110c009834d06961c942fb815b094617fc5148065183217ec39d806900ce05642e28931046215042b38565129e0dc2032ca29069a17ec00985ff00220d2c1b3823100c9046e08d8c2d15de))) (q (ReplayFast.packedGroup 6 0x13644c087790d4a145463548c3953e21c460b89851299184e5b38858893f095424f806b0c2520263b38675149e230a160c2c105532cec1548c5a85832024160885b10b22f2c42242c184ee1b3c3b386750582230e432886f135e21a2404c7af0fa609dc36887791a7d1f4e54d88588f5f2a2c46f4745915222cc2c088ac8d931d8444c46b3940a10e4348c6911105191e183884c89db21641838c1d12fe13b2309c5bd042510764eb87fc872708cc4cd430390b621643fa82e910890b9629c85db0466071210fc561124107e6170892c83b31c7c1838cdb0ef103c607884cd121602dc10f8c85094a28ac0fc808f05ca0764173c4d310990b9663789371a25087e3b58d3d0ee103c62428393011e111c252891a81bf237c4058859108221bc0ec83d880a31214028844708920fb41b6801106962a9406f815f08c5014624280f1099a2fe44858087154600841a5805106d903c624285f1052201743a282e50d821e0c07888df101621644208173060e1acc19a40f185ca1b143b586c90e721b043c1805d090a17c4148874501e21ea43e687ef11822214406884310b60b842408173150e2c54287850b060a0c0c20e84b90cda164c33040f1811e017424285f1052207240788c9305ce1c7c4788a090f161f543fa85910972191c10f42e580ba12142f88291011e1d1430980f10082097c170880b10b205cc18382610672061412081e50346256436887790d6503c63d787890fa620dc41788410fe620ac0b98481060e1c7c19a87790efa0b8c172868b0e7203c40fd80b910111d1604786e70dc61b143c186130e8a1c7c4154745811e1b9c36286130dc61e0c12f86b385c21c7c42c461390862dd446f439387261b9c0ec86c510562c64422439392be1de43628d1318aa230a02ec3930c2601720ecc6e30f061b9c368895f1646339202ec23119c60e4c31b84850be20ab4511805d00820a4449086b316a628ac2fb81d9098a0d2c1c8836d00a2014c0108745099a13e403381a103ca068c2fc8a43192e1de43bf86d10cb2256434c44c588ce118c0af84c483b307646a08a7f06d9350602880530042003c0cf4d3f9406316c30f4d3d8da21964637cce50d3320ac3fa83d9108916de57c83128727121468789390bde20fc2ad82b1055a16dc1c9869912150e4e24284c500d2057c1c98bf8898b2f6c06f8447002213141b646b38ac218ec49c45b788922a8c0438011121631bc23340d9818211dc359405d96a22464241808701b2017427c840b082e077c2db4b878b122e1a69dc43908660264259880d04c6237a3d0ccb710b5136e0098181053106a621884910f4226520b7c4ad02dd063626d80c3085619c418181a90486063409186409a73222c25388a89a6f052c45984a7112906e631981b8914720dc45484a70fb5148645185210b2934d628c85230b292dfe2ad85ec938f03ec36589a50e0d265e4e387738ee6280a498c85b126221c237dc84b12622182342ccf316fd13ee20783ce86570cac37d8453089e1a14002836489ef13dc2fd84fa8f6f10dc0a584a711651a9e52a81bd16f91a8e12182fd0729193e05682b309221edc083437d889a0df445a44d7889a17e42ff869f11be0df655384ab13f106ce047869f01e2193c359406383661a8c353864500c6135c1be844e9237257c48d8c8492eb0b841268997066501be1708307141201bc4ba87709737218c5cd88349a6721145cd882a953f225c54f88c09a630eac4364d2f8bfe2b3a557c925083628720c9c2cb155e064a696c2d1105930b6616885e9a57225442f88491122205c1688b9f04521832694c55b137d349e2ac83871a1a2f7a472c55b11c904b6096894c979b19d41da402d805a23aa35bc83106261fea200c6410cc210ac20080c30d6d2416090876712462aec3e2842f0cfe09e448280c3013901ce0918bcc805b048c0394029805a00a422a87b8980f06f460344018cda190c0618400921f04240b148bd90d20bec429400b82e61fe2004c0090015220645e88808017003400544db89b6243a1f2c7670e76149a1ddc3e5077501ce03985cb0cc60b34199402f859a198a005c00b005d08062f182009a4b2164517894c9937217c64d88949a47226c2a688189a431fc465b88109a3f145443c4bf185562fc268cc55d1a31167e2cf8616921b06f426143dd9176200440e872f0d710f5e0b9829b121905a60b4814485b30f741eb850884970b64114824a917b152c45e4af588422bd268ec8470d7e205246dc83d136a20ba467c8cf117a160446d4d1b804617dc2cd4d19837614ea0b8c171066928d628a8a349a2f05cc4004d09869e14da025c5c9138e012a662c2550a6d2b8e31c8ae296d7342445f4a3b9a2e235a4fdc1bb17ad27de0de8a3a91c70a7c3f8461185c227da099c2e10c220a4c4fd412f82ea04bc09984468e37109439987530e36143c28889b509b6331210cc49116d602ac159821909220acc47180230be1345e4038855114221ac4b0c961176134564fa850e9a231dac3b886c50cb234445d94d1396ea2eca41fc491107d323e400884f10ca1b3444d4867991e219a64ac7a719293446170825c9a1f123c2b185ea9a1b06f41568b7d14a911c62d1889f08e221f24a4c9490e0d342e430885f108a28dc3fb4d09904e220c5c8880a9a0f205c439888b17221fea682ccb3106d) (q (ReplayFast.packedGroup 6 0x25f467d80b91152145454740b98bfe13c42ee40a398fa17fc4564085894a0534177846d092212142478183033a0844247849108da10c4042885b10522654406888503521e9c0b9803901ea1a1c47b89b3036609ba042c4ab090a124429687a7010a212c40887f5109a136411b85ff1089021625b84b9091e1214248846d08620964183800111361f743dc8793103215b443a854f0072021427f84dd000e1b9c3b58249072a090c2b24007807205cc34586d10dfe03d40d283a5157a03b405c833f000d02160b986210ef21a2c63c80f680030c1c39184d90ef21df43bf868b0da21a9439c865900022b4c26487f10f561fe40d28249035a190433e842b0146030c5ad80848423202c413885911be30744528883060e05cc14d80390182255c52d419d829a1214247846d0aa612941778211002623b40ce837506960d3c1c68053042e112c0bb808f05ca1684133885911be1aac452426789221214255826705832a9c0b6426788da124424284ab094a17fc64782670212128c2668a350b2d099e2cc8c430ef21ddc3bf86a50ece196463e8581135e1bec30984d908ae0b44449421185322e240c0820f042e0fac4764183829a123c242855305e2179c0c18267042a1c1c5c481f780260a620c1c553094a0534177846d0922121417885e70e1609b404783fb015a0b2424784ab0bc2165c01a84cd154e26842ff81f7187a0bd40c184fb05da08440d184a307d6042429b85990b421364160884b053615b22f0c553002623b41c6834f094a053417885e704da0bbc2368491090a023c1fd82c9091e12ac2cb84cd154e128c2ff8109187a0bb40bb82e50b42166426c8c43109620243bb45998f5e24c22cbc485092211b4218816d0bfe0aa464784ed10b626542c8c80d0d9a21c2276c62114c61dfc2c0865918f905b645a884d0ffe191c14d816c87f7202c42c88df053613b21cdc8ed069600d2178c14d091e154c2f6826507360bc45908013069623b2178c2f100a629c4206439b829a129422542f18bc20fa4206823300f50bbe2a989ad141a18ec247839b05de099430a82f10bc20fa4225439b8c76185c2cc89690b2e02b42258c2b15d105b62368a25116a22643ff881b0ec200e44ab817314b505360a680750bee34e453284a7157d05362fd85f51a6d025e1cd8075141a122423689ad052217e42fb85531952025c3fa880d0ff620043ff87f907f62cda04bc173012e212444b812b1111025e04b88b50f761e5445487df10c621dc5958314812f05cc154809709a6142c39a87310e2e1e0c2198b3719260d8442340978f521f343f7882910e226644428a9f007210cc38c871d1246252c38086670cb21ccc55e80970d4605b45e38af480eb154c1cd8ca9007e01d469b812d029a225c406847d02e6101425ec7af0c0d101644b876b0ede1c5c39c84330a222a7c20d89da829b154c654814d0fea20043ff8303970608ae2c08804829b154c65487a71a6e05cc0a6884905ce11f428587330ece1f4c303414d807e05344458889189e2e0a0a6c30702e611f40388b370e3e101430f87bb0f2a22a43ef881b029a1444399873d0ece196430387c50672164411086ec829b1f7c3ca87bb08fa05cc20d89db10ee0d8421089cd0ede1bac3e2856504860ce2038c7790eee1df43bf87170ece1ce432c83a3097a181c285851100e20ce41ed8b8b09a6137426f86610f762e1440d412d9016216444a88df116605cc23e812b89a627fc59b40758aa60e6c65485ff025604b43b5877900ea31443f687a50f92209c42c889511be21bc3ba871f08fa133418a836306e104b6293871705521acc096873b10ca1e3442288710f661f5c40987f70f4e11f43b287710f06196420283950492090c55d86ec825b053442d812d10190536368844d05521e9c168894d06060ba432d876515da1eac3e787830db22efc0a6840504551ace3fd889719c20ba442f412b8aa617fc1cd8ca918e6149c09586e505a21d9c674412b896604ac3fd439b92fe24b42ff85f91a6e2a9c1cd889b110e1ff4453884b07621c7c646887507f72cac3bc439b925a17fc55385f912fe290c48287b10f161f54424884f10b21fd4426846f07621acc423898113760d84106822d06160fec4a8866d0e2e0e6c3b58592920b34dc12c8723060e1de43bb877f0e2e1b4432c86b318261f3c3c287fb1002202c3d38905086d1ace3be87390eee1d9c3bc86a50e2e34dc15983b1191a007c229850b016e059407f808f0e221acc44a8a8b9116287c447497f925a17fc2fc8d37154e100e0738c1302e6142c39887830806229c38f884a880705cc0738c130a161cc43c187330ece1cd438b838113f21ec43c587d51092216c42c840315761f141848980925b24b41d8897f0bee285e1bb8aa71826285c53fc86110be211443184a713f1285e6098aa715d632dc424899b82e632dc42d884d0f8e129c4ff497f925a0ec464d897f101a1fdc3fe880b09b232ea4bfcc9b18260aa44bf83811336237c42d887109662ec447786e49337326c26c89810ef21ddc35287671a1628dc692497f914a319445388610f4e0ba2496c92d056626b44bf88df112e12cc461497f926e0aa44c083e587ca1dda49bcc8d114a226c632888710ea285c2d4492d892a28342808291125a229463287fd114e0ba4430492d991a0aa41c082db1486) (ReplayFast.packedGroup 6 0x38e071880a802700cc571850108da2e3c242800101f6046c28580130eee1d9c0b98801143e24aa009c95f1302004c2ff864680272cdc009411b80661ccc39887670f06324c4c08a1f188103ee453884b083a00364bc871e800305042a982590066140457189ad171e1b84242800d00022a9c236811b113620642b68875083a0a9401c81730a9e03ea08dc55304b200cc2808ae3135a2e3c3708485001a0004553846d0236047428581731002142c28a892a823b1cd4398868b0d4a1e0c31082f90d96253c0e080b70e0e2b440478236823720a44cc880d110a0a940b980390a1603ee39a868b03a6295c07b400188da000442d88df114e0df44064001954e10c4236816d0002212c20e80c992f22cda000caa70f4e028c01a86a5089e0dd405687770efa19e439c849b093a142c28483d3023a05cc00087f4815b18742d08536806b1cd43bc850b0e46004e0b987f4801b14045c78553135a2b8c01980c901f616842de85bf006a004c056800c81c702e442c40e18552216c46f88a7101a325443840ad8e161214370846d0e0e023c22085ff04560aa464780e10c3e1de43bb877f0d161d9c32c8243143e31f201ac6e1090a095424b870b08da00d414c83510382136c13685ff01c60844134808f015a0c9415482c900f2165c5c98599099a243a07dc70b090a1b8407d85390a6e267c61c825504d201a413685ff15de110425140fb890a004c29b853906960e3407d84f70e16066422085ff0236128a07dc70b090a019c0e2822b08820662064c501090a1b842a980c91a12103c66240c98a022e3c4d68ae30191038642d8591114d03262d086e106ba066404785ff04cd00ce2a984a501da26441558ae3135a03ec5c786e1090a06cc38580e100d2085c2ff822b006616841338a270191099e521848508da099a019c5390a6e07041a7803284cf310c3bc877f0d16196463e82430a2a200440e843d10c9090e40588271372220a115cc571866253a10bc0ed055603ec0d980e10aa626442428b8f135a2b8c55381cd042e08ac18d86008457264423682ab0d96253c0e080b70e0e023c11586870f06195430e84570b4229b2115c2370956202c1158826846f1ffc40d822b854a291210bca9911bd073645284ab1131038607682ab01f606cc3858553132212145c780e119be0a2c2de81c119fa00ca0d9c0ed0283154c68640fb81da0aac4d68ae30aa605046868991039a03ec0d941cd8762264424682ab04da136c38341b39322123464583b108da0aac145894f03820be4383808f0366225446f8691130223fc21c414181da0aac4d68d370bfe2b8c2a989910d4e07340a0845d09e22cd414541cd8aa6129407682ab135a34dc2ff80890d4e128c20781cd051607044a4801109f6014c64841cd8556154c0438cfb0382057436540878e0e021c4a4414185561f0c52086cb129e07045b680110f7d03b62a98085056224844d680ed090a05040d9c973184d050604282b1135a154c49080ed090a06cc69b85ff18e633441548ce3091201043f687a50f92202c44a88df053605cc25884b5039a187c53d85a117ae068c13b86d1028223420e6c7790efe1b4432c8b4f14ba0ce20a0c6e70ef20b1430f82cd028103b604282b1135a149c2a98085124203b42488c27056226b44b941b3945e2162076c08519a20ac44d680ed1096216c42c84d9095621342ff88450fa62f02076c08519a20ac44d680ed039a06cc40584ab0bfe1ffa0e6c8a5095617fc44c41b3817212ac084819d85721a7a05cc8df183a02e2076c085056226b466880ed11be229c406814d92c221c2076c0ed0ffa200440587f709b208ac5e040ed81da2184084c1090e4503b614d80ed1136229465e8be481db1c8c4e889b28173042438f4085894a154c0a682ef010a17ec5718639147e2fcc14882b3127211b4051846d0bf612e425b84ab144a1eec3ca884d11521f7c3ff881b1132153c01c8173018203d4344868d0d0e1d9c38088f70dba164c36b40a39016209c42c88b3110622940b980d90072030432e4085894a05341778553010a140414882b30146202c413885911be05cc076842714562d4c04780a7015a2a4c5a889a111060d744be8015090200e405c80f711661a1c0c1c783166d03b646f8173060e3074452895708ee03044c086e30d0e1de419c80f50da2073413e40a3810a140415984ab01da028c55388b5109a22643ff86470c4204263bc86d10991028e252814d010a12e425b84ab01da028c280874f056625c42a982ef088e1114047836706d613ec2ff82a903060dd40ce81b30212128c2668237042e11dc121885b0d9a1a7a121c95f09da1de430986a51539085e40682170fed08de4538861042f0b4427641b3833a0aa42cc823709b213b40d9821705a21fda11bc89f0b021bea10bc98109b21de4276868b07ae184a0d9c4fd09da181416886fb08ee1fda0cec801113611dc64741838a6e17441df40a38a020acc1488553086209640c18447088a028c053839a8147111c047850105660a4417785530026268414c81a30bfe028c4008879113611e464740a3888a2c841b6805307d201ec2ed85a10bfe0aa461f8d3f0ef21ddc3bf86d10ece196413b80a30c2626ba0c1c8b5109a22643ff8477000103b6252814d010a12ac28082b30aa6109c5158b53014e02b45498b5106ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44608829114e05cc241890b110a02dc240803901ea03ec344411b805200043a78033023604ac0a088c1114e05cc0a6873301f71d9c07d414d8a161434240841b13b622120a0c5530066046c09581410bfa31420a0ca3f08da2da2095c02900020acc0198553101a20043fe812b0c7228fc3b58967127211b438b87f9138a1fea08dc02900020acc15880330aa6046c4068639147e16ec236812b0ed61dbc3528739089e14241ba841b0a76084c11785de8257000415988010066287c402411b88ee00a400082ab006605cc28587330ece253408d885b0bfa211208dc7350d4a11dc4e440298c06000415982b1055600cc30c80750052046c095814111362004084884e82370acc14884cd09a61364241889902361ff20a0c00105560acc019812b02821fd4425817308ee142c39987310ece1e0c50f8c4c82830004155812b056600cc5e78a1f189a1df439c892b113e1d8c4024139809e132a095c00105620aac301861900ea00a43a782b313b6120c1c5891916a210a40af8913094213e2014c03300020aac15886030c3201d401485ff05660a4409581390ffe0c0c3fa413982720b9c4238a9b02e612040d5413982561864301813910ee206c3a2848102e600e43038bd10ed61334553868b0982242a09cc4d30e3e1ddc3be87670e72287c4958a0b10f904ae40088791152213c0b98481025502e606c88008053000415882ab0c06186403a82b3052200cc15480b90eca1dbc3b880290f061ce432c87f710ba1f5c3d9878d108a204c2408173072a09242888b650c3e088421086ec817300cc62840298c320aa43b287710ece1e0c32c898100521ff42b689330fe900a630c82a90741004e3b2878312bd000601985530a022b8c4d6846d0002004c01480b9154e00d465484890082050426987ff0272218a0a0c80d10e205cc202894c81732b8c52189ad0172149a08ec1ef057d00be167802e817326b40008553006600a405c8c510eca1e0c3b5871715c614040098ca90912010408e81410fee21744328173086a023c0a68d3f0c3e0be44a78a550d962694043414d8c360534164826a829b182c3b88659066e0cd4120829b054a21144d18812828326b40148553006614045718001017232a42448041023a11b44a6876b0e2e04e440089c50ff104e64d680010aa600cc4a687710cb21d943c1876b0e2e0b441808ae3005214046548489008204742368173087a2ec419b82410272213c4e288468273268c40a881d086a280c04785a10e0e070429c411d912e225442f86b30ff6253418082d105d205cc3b882a50cb2205c19b81bd17a502e65718001002602e41a6889681732b8c01489ad00263074019800101720ec446184d9126d02e64d68ae3002630740198501000200a424a811d09b221c44a687670ed61b3c38b80b8823b26b45718013183a154c0198029114e21843fe82e905360a944258d0d103102e62a980330a022b8c4d68001002600a4266846d09b2254421b880d10e20d4c04781731366216c05c826d011209ac2888c3d042a04e420d86a70946349c5ec83ce8053004c00089ad15c6140401985ff154e1134244846d005200d4303876b0e2e1c442698995153e10ca01ac8df09a622ca014c7af09a61d12009c9ad0002154c280846d0066004c0148895110e32a43fd81730a161ccc3b38a8a8053154c019850115c60004009846d006a229c6548489101a2a7c01440ad8bfe22d201ac553006614044d68013006a11b405689230e2e1ccc3b5850b0a12181c1ed8c510aa600cc28089ad0002004c01a87170ed6182c103846d12461ccc56987130ce61e0c2ff811d19521d14495849b078e287c2b487bd0f2e0c24311411d8e2e1dac44d88dd113d02b62a980330a0226b40008013006a11b4056889b023a17fc21987b706c2023c43a826b07620b244f1841c823b2efc43040ad8aa600cc28089ad0002004c01a846d1952122421980ad0bfe05041b08801023a22a20a0c7f910ee04760b98a050a16023c399894704d502b605683610ff22da41b840ad90022da411d403588da2294654848910161a44014c173160e142a009c9ad0a4e004c1d889ad00022b8c0198029112e2a7c51e87170ed612f2014c0330a0211b4000801301ce113429680350ed61d943b787170d4a1e0c39c83f913762604569822d05f200a4669894f14aa271a014c91f089a113c4a8802907320c1c19540358aa600cc000860b05921404236826b011e2a2c21b86770e260dd43c180ac802700cc57189ad0a0211b40008013089a00d420187f4806b154c0198ae3135a14042368001002600d422684950172142c0b9880d0ff62efc3fb8141023a0a9c0de893d175a0c6c5f58406828307045be8286823b021c383894f011e0be466a40b980022b8c01987330ece02e446080fb943e234a05cc7310f061ccc3b3860b13020b2417c826914aa1b2c4a78181010d00d6226880b10b222540b9850b0e6a1c5c35284371752113c04780b706ea09b41358bfb137a1bba009c44d04e60e0400980b91015004e009880d199e225a009c273006a04245e887170ff614944a8400180022e3c2808485135a2b8c0198013154e307424b80fb114e212c2b6829b02370ba42ff886081f7136442d880d033a0532009c0010a0212145c7846d135a2b8c01980fb01c6004c42d89f91019) (q (ReplayFast.packedGroup 6 0xf9c447434d9086225c54f8cb5124e34ea06bc2f3069a222a018c0d70061105628a892e882300cc511440f90a62cdc456426b856209aa205c65f1151101e13b8698880b12242ac838b06c6105c0c0431789122c942ac838b0c7e18bc2f8846917aa0c5c06982b6880709342e3882f0aa2236a1fdc6e7042f1b1410b43e99042160440e421184221fea1efc301126a2be41ca43db8cae0ce2161c17305360b0a1ebc4cf13f10f4e4808757073500b617d86d30da2249437389b5135615f401641698a1605a428440fb81f62a321e7c833157213642fd8842853b030414e89c90daa2bb21e5c0af08c50e0e2a883828773204c40d84cf1a4102960528908875f126419c439b8aa2277a1ccc41709ed0e0e3b989de8703156c67142c385860ce21bec73f08890cee114833a86e317c42f7855f0c7d028607a80f700fe02821b3c835108620ac419883109c612bc5e8435b8c8a0d6c33142a79792187a11fc76b0eca1b443c1862719ed066e2278455099e1d820aecb0317d104c600083b10ac62fec15381bd16f205740cd832914f208fc098853a86bf134c28988aa86bb21fc51688ba86a320cc3ed87fc869b228c400433f907a1fcc4178339884a067219bc4d313d10cd65b9832b930a281218ac4ab032b1924535412d832a04b462f4309870e0d9c1dc418188ce06042314303901a168c40242ff8472104217ac80d0ffe029c3fe42f39182134c45442f18a7210542e242ef891a17ca176c5bf0b7a0022173ca490eb212ac5cd42e587122a52145c8a5039a1ff44198819141208a466440778a8214dc1ba8955051617ec4c98b4d12f6263c03b832101ae0a244a78291055e0bcc31a85fd099a17d42f582e5091e0bb417782f11a6e30b417387db10650bce2fd863705ca0bb41778d2305cf0bc4255847705cd0bc6400854d0fe10bbe454854d10350b9e26782e70f961daa176c8bf0a9a209a173c1ab0d350b9645788a1107a201c46b8477099e05cc167c4ab158901de46a888100ee06f46038c0500110a2e2a08cae84fb13cc27a838b1a320022137c2ab042909b62dd8b3e84d30bcc1b6426780222a8a127ca7d122e2b42124c31f06422434004424389ea13cc004422d8c3a08b4310423b884a12ac530423790b6184c1548b5d1a7d08ae41082ad10a508861908008842f0964165825d19661a8464c4215913632e4432421186c21fe2105c2ab04d5081e402885303ff11dc4fc41ef9006232c44e888d0fd621420e9c803118a073c43d41c58c6e290a0d9c4850716156424180af881602ba0d5c58714d506760b984810a21059e43c857910f904ee529888a825b082c0f240ed894e24a206fc10d02ce0bfc27280bf179a192a053cad109c62bfa051c9cf166d01d605385ee806b0ac40004007800e003451185ff17422d5c003800d0bfe2e84511880b112a11f407188df104e01d446b863f164a220c45f86910281003669b812c800f038c42c80350ca2001c2a98501001a028c22340078a5a209c226880b0536237c18387c90f4a235c31f8b5512722c94373854111062dac240842509ba001a01ac585119225142ad82b50bd600d431f40a78be2158431f401588920fb4515400d81c612142f8880b094a237c42c8035002a00fc213844907da0db424189db099a106c0068a90806b154c42c82b1108200d42428a3f11be014448c8483016e13340ec403590b2202c452803508da038c2fd88b3099e32dc2fe886e806b154c053401590b2154c05182b11082155c0e482911016171c3f687c9090a25f451f801511be05cc09d830701be17fc4598035166e07643bc877d0efe02dc36887390cb224645438339110607fc537824f09022d9435d40a7947e038a051c0a3014e0ada051c29101da17ec5f98a3f08da121405140ed90b2237c41382911016023c3f687c90f4a0adc07680e302e62d444418481007203dc343868b0f060c5459b886f0bfe22ca071c0e3114901ee658807b04250666678887880fb0e4c11985bf00f90606230815f082105de442882f0ff231ec2ff8877094e134c3ed4155894e27745928ce71a52171c4c9852d089a055443c88c11002207421284d300722ca439a87330e621bfc33c8783157a0e9424d835f06ae0ff41c186f70d3a270c1e54155894e27745928ce702ee0d840aa8433101a248c2698b2e82ef2c9425389dd19ce1fe444284d302ee275a043c1c1010d05de26987b50fb2129c39a87330e621c5c3c1843702db2ad430e415588fa129c4ce8361084a10cc38c89230e021ccc55e8829012f134c4ea4033800200cc1558096829b1214159864f0156040c474810680db0acc3d18b1102aa01b20a0c4250a9a2e4455e87050dfe19643aa8b550c36277a095c55b1a19049e5f18aa0824b218413b86d10ef22602026c7df0bf61fba002c767124628443038433040e049c1ef8661085e013433f86f30e960494002809d0a4204aa002c00511de0072092c92308660f7c33c836106ae1654095809d010215ac092412b924610cc1ef8b491a6a190a08dc4d9099e216c2fd884c81f72c143be40298052180c00082b305620aac08d84cd0256203442d80fb08ee113407082b909ad04ae00082b10556154c31c8a3f0b7618d418785fd0646095c0338213075e32c403dc17700a601ea07dc12b02361334014860300020ac415582910066) (ReplayFast.packedGroup 6 0x24e2007c5f70bf6156c00780350869003e10782ef001e123c02084850ab617dc2fd813f03ee050c08d80e30232179c008802103ca0904027880d108604b417081730675013e008804103ca094c25f85fb01c611b40ac8577009e015208ac2ed0a75015667784bf023617ec02a8539053214f42d082ed069e0d2c30f811508961de43bb85ff099a023c3458767047e323c2f48605135d056602081e5048217ec29c85a10bfe0aa408d8237054e224c394882c809f14e414c85d506d20f32010c1e119da067c029840c802307dc020815903ca067c02785fb01c614e414c853d0b4200441a58021089612945218a490c0e1d943c1815b0c3a310428a8c1a82b3056411981a082b317ec12882f08233156c5bf81190c7d050e2ad82ad028504fe007820f05de068c0de84850bf60b6c09f8069108504fe2fd85f7090a038c08d82db090a17dc2fd813f0d9e1b443b3877905c204b4304871f060e05642c08c1a827f09ec4ac81a8823732943fa82a1105504660f481e703ee094c0cf40698fe6042441940658236212a007c0690b42083c2ad85eb128a0ab41488b5705de17dc2fd80070c7e16f4007825500ca14f4133829880cb17ec0d18119099a01942ff82a9025a258c3e98d32825b210c3d788f080cb1d943c1861d101a229c42d847700c90496303860b038e1ebc5e18c248233068c2fd8119094a17fc1928c848233111c09f837c801f01a42ad85eb0bee17ec4a2863f0ba2003c0ef8535077d003e2ad820f00d217ac2fb85fb128a18fc2e88309080a174c17682ad05de001c2d0829116ae14f413085ff001e04641d6812503ca12940c28d111909003e0078aa318ba0dac1d6812d097e045402a42618ab6083c03485eb0bee17ec4a2863f0ba60ab417780070b420a445ab84a1024908fe154823f190904962fd8445088e0eb404785ff03ca06140928c4310861ebc22041258ef21dfc362865904c22eca034c20f128a0ab414885f716ae156c2f582ef0bf601a44fd83e50012115429c8537034606dc0ee83870bf617ac2fb80070c7e04641d485db0aee17fc1548325170234cc0928870864b0aa43b587710da219642038cf68233242408c85fb088a112409b8c6300f217fc250832502c50f961c4853b03be0efc214863e80d3083c12a89fb00d109564a282ad16ae0bbc2ad85fb00a101a6107855b0bd6251415685f716ae0bbc2fd80070c7e0a4429c853703ba0f94034825504cf311413343e580120e341f585771642112404781f9163d0bbe24882b51289083e511820f056a1b7c511855b07ca27ec4aa8a230ab6083c15a85fb0bfe10f400482ef0bee0aa41f2897d0a6e323420b8a42887b288c107845707ca156c2ff85f70bf6290c64682a90a6e105e1ba84170eee1d9c38a85a8882f290c1548c590a2a105a1f2c20f144617ec2ff85f70b4210f41f24457891a034c56e43e594860f9469f443d856a156c35342ef8bf617dc31f82ef08791156202897a887b290c29389ef149214544668743111e11c4281420f8bf617fc1078a23087a04ac2fb8bd70b4230dc5d0873b0eca1e0c69f420f8bf617fc511843d02560aa42fb81a3186e2e8439d876b0ee21b4432c8699168e2eca0a1c1431346083c0cf41778bee292451185fb0bfe18fc2178c3717ba2e84592873b0eda24940bb84250a96172435e81d50fce0c0a220c8f105c22e8c4f8443d8bee17ec51180350873156c21ac63f137d10be46c8c2310d5109e15689448843145467944158bfe311a208c38f0a6d0f9e15a8b7e8773143c4fa89c8873f11ec50d406f853e01ba1bdc3070fd10cae14f88f305c227ca188c14b06562822013c311004d0d366738b2708660844400433f867e238c3f9433f85420a94407431386261ad43f842c19a6e20d4418833f108234b44f08a10853b235c4058339110509be40588591082225449f886e84c7302433542038406223a0bbc17710e5088e2778338840720144568c09107504a62a887770dfa109409486f8835b0f1c101418d86f20e7a0bcc8010fe21b6c3f9414f88620d841088877181220ba042c46308ce13140af8bdb0891000e514863b0bea17dc2fc85ed0bd60a442368003090a1244553808516c228c410a80ed029e2a9c06b82a9042a1c8c3bc86d10829035e15488610ffa20cc42585b70e3d02162fb85f50c7617ac0018485154e1244247846d0bda0a442fc80d7055608541608179114e212c563871f010a1df439c841c82f306340bc83b8831b21c43d0880c82f30aa40bc87f5108e21140b987c706f61df44288739010a142a0bcc1790fee2cdc48b80d882f30a743c287ab0f9e1fe42a78b370ef21df43bf86a90da21a9439c865904f206940bc81ad162e063206bc5f90bea311a001c63b0bda17e42fa80d70566098c5db800301db17d452140d78c7617d406b8a310821028e25380a281af18ec07685f90bee17d411184210006035a111c5eb08da2d8411180d7163e2b3416583e70a2a1b043c1840e8447210c43882cb069903b631d85eb08da17b42fc85f70bea122455380ed055628c4019826f14b207bc1118a7f13362b1a076c63b0bda0a442fc85f70bea109c4638be710862304406882901da225a213c5eb09122d8450b40ed831e03b2210c5f517c1000e58f8515000621a220bc98111350236046890887cf2c7c6828515100a))) (q (ReplayFast.packedGroup 6 0x21e440a837b105d015627280bf08a50016257800480a32dc4305404f8ac2013c6758050804f288c30188cf00aa1f4c3b480270f5e064c3a284ab166e1ddc3b38a0901a1064e3b48603119e154c0c980270f5e01543e981a707ca042420b84850be2003c01482b6834f180c46781930ed2009c3d780550fa6154c177837d07d20acc1f5801713162b3c59b82048327180c467876900aa1f4c01387af081a00cc21e8c350e8a060e0c18764824b12444b840d180520faa013c7690c06233c2a985fb0c721d142fe8acf004e0fac571895307ca0a44301805503be1f4a02ac603119e1da42a980d10a6e1da400083eb041e049420b860303261ebc02a837509b2005c23a81a7040a2b3a107c0d115ca1da20c9c0d10ed215dc301819306420c7c00488cf0aa618e4598830e8327034402a83970ed215dc0c9820f0aa618e418785d9082608cc572807a8327180c06887690c6a18e446741258326095c09280dd051e06f4299828900ce0e440688055072e1da4301820f025a00041f283eb00f6009c0b984810bce2b3c2ff84650e8a1334167412584ae064c3b4860316660a3c09282fe84af1da430181250326180c1c8826d00120c8418d80d100aa0e5c3b48285037a01ec12b863c850b034429c426d81a2070c29c87690c06049212bc001159e009c1f5422f850a14fa0c9c76901a2180c29b81258aa6233a068c603119e1da417680d1082e0374096800107ca0fac0138acf06360a3c29a84670fce121420640d18ed2083c00083eb0c0616ec3d785a109b2009c4dd8acf0eee1d9c09284ab040901563b4840700aa16f41724055880e015430180d107d6064c4678027159d064e3b485550326105c30185ff0bfa14dc3a287af0b42138c2558cc081a31da43018001119d015620380d100aa1da42aa820f00020abc1f58289004e095c18d8ace841f180c46740d186ea101c30183e5119e064c20b84770ed2180c00083eb004e2b3c0688bf30f5e13640d382058bfe1d120d3c4ab06e6113a068c7e7081901560c986030ed2155402a837507120e1c06883e5119e00041f580b7082e180c23b8027159e17fc3a284cf09560dcc22840d181a233ec066405583261da42aa81a701a214dc29e85a10b760a0c1f280b7082e180c3d7876908ee029c3a288cf00aa10f20d3c76905da2a520c9c7690aaa0e2c4de819301ba10a20c9c6030716119c24488ce804f180c013840507d20b5c3b4820f0e8a12ac3c0898d0ed61d9400d8205031e061c362867311721ef43f0858304da08bc0d3840d03260f2424d8acb05e6123451f41a7845e09b43b48491147e069a117c027144609641f2822f034d09b65148768841f009c12c85fb002d069e0d380278ed2180c15c856104da1ebc1a78417004e1d14107848517ea03c2136c6030bf61d143b486390ac20b5c15c80270812105a013c02704da0a841f244098c0617ec3a287810eca19cc25587690aee133c24d8a230ad616ec4d485d915ca068c12087d3117a1ac21a7c60309b22efc25580210e8909b63b485610c060ae41368407004e0f9424086c3081a121451f85f10f5e0ab407840278ed2180c246834f194e1f4c31c80270f5d09b625582d705721224507826d081a026462483e484db1da43018bf317ee03c43d7422f8ed218e430185fb0e8a12ac1f582d7080a15dc2a985bb0bae176429b8539045e1024136841708fe10345f9807a84db16ec136807a80030aac000444193a225aa21ec5fb086b288c01985ff041e311a214c2ed0822036a17fc38f0722037467d80da81a7119c23180d305fd105e44f85811135103644785811115101e43e858110f1101629383e90522292414f88cf07d6000451143eb977a20da1f2c8050b0220021ebc88f16e622b21e6c4e7061618820bac2e1142104a615786de82072b9c30d812881570aac37082ef092202ac00f81030c9e27b406881748773154450e416b89be05aa1d6c54b084a172c66385cf0b6219b45c340b3891a02ca1d4c1ab13c20ce210fc63916c101d6156807481e312140018ceb043e046c078437d892217c21bdc74911e10dae244895d007e15641c583ca86d30c2c275434f825a288a091c4df16ed0016491800480e7153412689ab024601cc3368b8714390c362ba85a70b4a193208ec42b0c8a19c4186811c82c300640b0433b88ea1c6a059c12d0165035e30c80d682ab10c40aa413197ee04c219bc6030e750c9649d8ac283c311340f0431788de1c52184c47707710bc6149837a854f0a7c4ba429988de2e32019c0350065045e08b890881b7036c4844267854a2092130c8070fe21ad43fb4255894e32b2129c8b3099e2292128c4cf084a240428784ab03ed08fe67c88de846f16744da41f782e6202a0f4c8770ff2211c25581e588ee0f5a0f0cc6d18ce114c4c180c10ff1077e17d8bec838f235c435880717562fb445741a99a3a21720d0c8951112217c5f687fa829b1bd41b240b381aa0abc00f8a7300da02ca002c005086d039600f814d01c9067e255833682c3127424d811f068223e20adc4930ab217ca0accb9d1411050e2ac8b2512f618dc18b412d855e123458d88e702861d7c0964143891a239c1c88b1b02c2335a09fc5330d9504b66008461149904662ac84548023017400840e381561f8a02ac48f06e1013e242821e8043003c51140118c7e) (q (ReplayFast.packedGroup 6 0xa9401c855102e61204212868f0e061ce407b8abd0672023c4d840a18aa214dc29c83750346042a03cc2af06f9014643e8339100900b601680230be2288c01185a10a6e117c2468693005a250c02881770122008c2f680a90bea17f43168a491a6e0b0414481b5023609bc10181f9033a098c1024051944600b401185ed0b4214dc22f8693082230e4246846d0a72250c5cc80910bea17f4044808d011e029403c80508123004452140518bf617d42fe862d1a6e29241448163036a2ff40dd84371a5500b60508127027a17ec0168d3700a2024451180a90b42292405780d1177606d41a6819c836b248c38b87330ed6181c14e419d99ce22543fd829502e609fa068c27d06c502be028813d024e17ec0508a490122288c05480230b4200fc15b807701a20e2c24480af06c5028615881270bf604f402880a90122288c1b58993014100b60118939024e00b4315890a805b049c51180230b4210442fe8acf0a72068c349813d0bf6014405480910b4a169c14880b70506067463181b7005a06d4413881b102a204416884ab05f60b0a0dac24d036a21644268c4b108e12ac2a883da836b0bec61d8274805b1f3c3c287ab0ff21fd43f88c9d049a15440168274833b121451180230b4210443498a2b08920fb41b6413d8bea049e210809082170e9435689ca80a302440118011091a01440a88a3880a30acc15a801105ae02445868091015215ec2fd82b3056a16845118693025a169414885fd159e320c0ce81b50f0e1f443d6881b102a204440784ab084a29d41db8c0d00a2049c3b687650ae607c409e810f0216172c36c811d06aa0f8a0dac57b049a09b419986e90805067656782fb102234cc1f288468123288c05480110046234c2fd8091025a0ad4159848d104220ec0a888d1151e17f445e82a682a318dc2f54091815200444698a23004602440a885f511a105462fd85a1151e25ec1b94091900a02a400888d30bf6288c2fa88d106d60ea443e4083941229d454740739122129c4704055812224d2008c0a90106168c00888d100aa054435e82ef0922208403981b482a301542d1801111a218640ce882102a206d41958cf2836b18640118c8903a906762d1801111a2020c30c85a1033a1a4c0108cf5077e33cc257839e833b10c42d1801111a2020c44f8151084e292401083d7077e1d9427187831899054621880550b460044468849319ea1d0c1cf86ae80ab186418185a3002223440418619004618fc02a882102a207542f58c7710a631040848b55113e1bac59282c90e7233d4584819c82a3168c02a882100222344039c32b0d5d015630c80110c7e168c46880830046072469481d50fce1af449c85ed113e042411540118b46020c30c80230b4217dc0a88073060600440d380230b4617dc0a880830c3201cc181801104e624ac1df84d30fca1e743e085af0b6214b4410803f049a0a9416c81b3091e227c4c8847703aa33cc2a680550dce1cd43bc86b90a1e05bc1b48cca80ab063c35486a50a32074402a81b485b3168c66e86ae80231864207885318821dfc0848659113e2d54008882080e717dc30c8083004605442d785b10b460df417782af056620840ea80730d5d05462fb83bf0b5e16c42d180830d7a054416e889f05b204a467a8b09041a1aba16cc46f094e134c3f287c1081e214c62087790eee1df4051824f0d4a19e439c82d90f320314555849a85bb1af42fb83bf0106054425384d30b4616840968693081e2ed467a41518bee0efc35e85a301061864181892b09a6129c23e850b0e621cf43c186590bf23134629812b16aa2082011c1510c3233cc28a81510106156c1ae80230bee156430c8cf3003e0dec07185f918e901ce14f818f049a1f943ce87c1081e214c620877b0efe0bc4492865905ba01ca1dfc8af0b4622b21aec15106ba1af21bdc8ad09a633721aec0230bf22b3c0a880830ab217dc05485a3115a21f42698b09094e11ec07d4219894e0d720a8c37b0bea008a091c925077102fe05f81508207145466e4023877e17ec6798515077e17ec4698a2319e623442ad8c1910fa166c0118a490a5a2c2408184a515122d4c44f844509b2124466e4103919a17ec46985b110421f943e086070ede1d9c39c821906061204594812302050866466839f111e17ec46982190bfe31d21dfca231492156c60c8541077e233446888b910fa208445681ab084a340a1dfca231492156c60c854101520efc068cb1301a22c341f4c4ab15ed03461268b0d01a208de11b89fc877f288c60c855b0a8202865898a490a4e096400f83bf029612ac25c84b70966038c3ef879510ee22a43ff842507720a940b9803909021d543a9868b0ece164c56c80a0877f09341df83e907b6347a1f4c8010ffe1fe40d583e5884a16741dc43bf849a007c07188570eda24944da8d1e81c70acc248864f01c50ea645c8a8f075222b21bdcb1d19e50b262428cbf184d082e164820a86e7201443e883b15660ce21a7c91907160efc14185d10a750c2603e807a85ff109418442d79086237c46082d711b10b965ed895b06da1122114c229173d0b5e1958828859f16b42d5428f9a6202a2142c587170109b66078a7484af1fe441782cb054211fa119c80f1036205c36187f0841f21dc41788730d861fe2102c7ff013222220d3c55b12a9064e2b7831481a3) (ReplayFast.packedGroup 6 0x49c022800483d3049c02282ce823b049c022811c83cb049c02283ac82c3049c0228160805f011401741d5808a049c1ad4169824e05a20e8c045024e13a20b6c127008a05b2031c127008a018a0e6c127008a10020d8c045036106ee0938045198d06e6093842c836f049c0228ada835b049c02285b8828b049c0a241ab824e19120cec1270855065609386428327049c02288ea82f3049c022867082ef0114093866c82c70114320415f808a19820abc127158100ae022802a8297049c1c2406f808a049c3c9883310322294037884a828f01140938837109e1e5c40e806f117d04f66188286825f205c57e881a81a715741c5848b01a5049e3de85150f81010e20981b90085048e2aa83928217129c44340f5873e211a02dc0af0eed01665d7860680af113c39086a50ece1cd44e98877035621e2024c2431821011e24884870f46055c0974045808e016c0248059008a015c47e85150fc10396019843881c30fa454740af8ece009c47840ad8686126c22783d515920ff400e8b0f06c9029620f84d10a1101c626a8254801b2fbc6408288800f290c31f80af1a6e00342448b2513ba25bc0038a59015a089416a87a705d60c1c23e817300e100360068c190149003660c80af154e34dc521800d14b20c9c175822502121de43be82d50e2e1a9439c8493012100360578aa71a6e290c1d8800d002229244f78bc30a05004e0098c7e815f18fc5218a230bfe15641d88b25014a28ec00880ae81a3102c400884f146e226a057ca43015e1e9c2ff8acf055234fc3bb877f0ece196414282d11a0102be44a880b047e2164452861f018211cc3bc80a70da222cc4d98d2e815b0d7c17940a58c7e31da048ca3d08de0d4c2848c61089d020e0b982a501e901362428bf908ce057c1724031814a1d6a016c3b101c9008e0168aeb0046004404880310a56234c05780211169008e0188091010600b451180a9004617ec03b80ad056a013442687f50956058a026c0231446024401880ad05620ad405480110bf6038423b80d1151e12ac02687950f76048c41a40d192c2079434f40ad8046288c0418031012200b405480110bf61b840a580771986304c0688147099e04f203bc24915e100c604880a9002200c441088290bf6042c40d40318122180c524802d006201dc2fd80ad1446020c04880a9024e0cac1d88835015e20ea093c8a91596064c45c40ad806201dc2fd80910c0600b405480110f4e29240568a8f0b4e169412684ab097212dc02687950f7621343ff86c9024e182417186610cda0c1450989aa824f1dac3b886d10cb2049c1718b0a815b02a404885fd0159058e23b80d081c303844024147840e07fc070c57b015e1ffa068c85300ca1fd45b489fc815b09345678c7f05a21dc432c8b0b15421fd203bc0910c06020c01680110046234c295863f0bd6124c05780ad01c100c604886030106288c0088023006217ec31f8ad70bd631dc2498c36806302443018083005a288c008802300622a9c54c863f15ae17ac63b8493183d00c604880a90c06020c51180230b4204a401f8031063a0c7c19080090712130c03b8a4905021b842f68337077618cc3b68aaf083100c651180830b42008c09480910152180c2fe85370a722f144c78acf070e070401882d1129e0b9c3b587710d8a196458581788123149c2fa8090814321d40a388a48107008c0548a23005a02442fa85fb0142226443a88a5039a020c41981630ffa0ce439987670356226a041c875084a073445280830ede034439c8c8d110e142450d8aca82c70734452887505660df46468147910e286c44d40a1812217d40508526824715ec2d080830ed61db436886a50e8e148c2b7857111f614dc18683751999028605480910bf6028443e8877021715ec057c4cf032502862d080a9144602442fd80a1004617d40918475015e042c69b8889143622a2057c475099e12ac48087350d4a02ba091c0a9012217ec050802d0bea048c441885904a6202c0fb82fe8247024405085fb0022048c426813d8ffe258434f4123802202a40168091014217d42fd81e90246133c25589fd040d049e060829b0dad048e2fd876f0e72048c23a825082471dac352868b0ece01343ca87bb115a21343ff86c908ea15ec523829b02e603d41ce833a821722b42bd8877084a0bbc072881b106a0ee42ce808281a3227c43a88a5039a10942bd89fd0eda1dbc492873907720ce440c82ef0ff9028604885f50b42288c01680a1034e02442fd80a91a6e3234068810b111e234450d88b8821734dc08588171032206c4138b6f13c22402085c425049a154408588a51166094c48087330e6e19e4492849b0ad20ee2085c57b046d034643e87b50fb221cc43a88771106169c2d28a19099e15ec5b781950ede0f241e2873904aa19b428a8b2c814302442fd802d144602a401185a100f2069c2fa80a110fa1ed43c787d90ff221d440a88771106169c23b8173049a0a94267857b0956142c399873d0ece19e432c860d093a126c1ca870f05c6051c0d640a18b42008c51180910bea01e40d385fb005a02a421280a1100a1fc43fe87ff101611d4128857b02461cda050c481015210942d080231446069c2fd802d02e6028440c881b099e143c39a86a50bf6206c26780af940e14da050c0a90902109451180230b4200e415280a0814b)))) (q (q (ReplayFast.packedGroup 6 0x7409684310252323400280e90c7202cc05a822b055e17ec259801f001a104c29b87690bc6215c3b5876f0e2e1ce421b850b011e059408340e9800a288c00e82af0bf61c440ad8b7f15c6008c4c98027019b02a411d8198816b04b4157862f07322ab42988c028167288c00e82af000a02cc2e081f9001902ce00e82af144600142fe8acf016604ac5568ae30046009c2a0828e816702d405940c9804e012a05ac62d000902ce00285fd14460074096822b055e17ec38884b3086218d431c8c7f0252003414482870ed61d9464681c10e2e19cc21980cd09360d4c1c681d680e307f4121401d886200145118071010e04ac22682730bf61c4404985fd159e1a4c673801c812717042e1800917fe0f02043cbf10486021c0fc85c100e9021e155812b129e021c365407583f20e44117846a80e3288c00284b300e201d42fe8c7e80eb00a42fe8c8480e312cc2188c1304561dbc39c85090836288c0028071015218e42a98a3f043e048c24a407189661dbc39c8431182608ac20e85090836142c002876b1446109438b843306a61a94074844f0ff20dd42ac807717bd00e6237844f12760fdc5dc401d867e10c4119820f190612cc642876b0ede1dc438b868b0e72196400e83a3086612ec03884d106ae00e43f9809516920fd40e8401d896600745a089e4803b12cc218817505c21f6c188876b0eca26343f887f901261c5c339818b030e12ec0b08432800b04442e380b50c0610c452181350e220074155800508da11ec23e807506e21fe40598c8c800b096426984b3000a188411683cd01921ccc28583f9065a05e4508867d01390326259812e800b12cc3bc87770efa1c5c39c83a3000902763b587650ede1c5c3398739086e12744ec8b3d0102027200ec0c90cd212cc52181350e22134c5df801c819312cc52181350e22134c5df80c90c420f3417c801d0a5a02d42598a43026a1c4426981110b8e20dc0bb89d90e661cc43b38a1f035905de269827308621fcc3958b1102520a244198c8d016e05b43374135822210c421a401d89a612cc2188a0905c21dac3b289eb0e2e1e0c339822d079a126c24e83ff02ee064c37886950d3a03d4188843b08f60d041ea8ab10039044e2698112822304440c18a428223290c26987110bfe2b3c0118a430966321a07ac081023e044205ac0b501ea1c440cf84b3026a12cc0f787170ed605c20f7ca4309a6187425985b3145a30820cfca4301ea1c4426980b5096614b40f785c702e21dac3b287170f0619cc24d802703e629ec0cf856f035907ce4238a2d109d07be52184d3030712cc089c02313ce05c207ac0b5148610c42598a230bfe2b3c08980c9030600cc011843f11ea03d20c1ca23001e1052089c4b3026a10c42ff8acf1446044c0078016822717fc51180330d0903460898695032503262598134800b142c0b98004816b288c08c852d016a0e5c5218603086212cc11580c90026001c2ff806f028e02a4388846f0b0e0c541b38299066a146400c809307c103262968a430c0610c4259803300de051c48d846f0bfe1c440b68a771206009c18a8367066a024c28c83e0816b03240688cc30169034625980d1026b1ddc097c76702e103460978a4301a217fc38884d3077904be06885ff0e22032452180d3025d03460648a43015e1ddc06884d30043008438840d192be290a064c02101910046008861c81931c446618563148612cc30180c9137e034431f40c989a61fcc41580c913b1034652187111986158c21880331242122421881ef03e62cdc3bc86a501a104be12c84b31412060c52f40b584b2290c2598a090fce297c3b28a010ff9021641e87f3105e20c441b84a7044628b2032c527000601942228ce7010a04d405a4085811e149c2f785eb000617e41588265159e008c2fb86170bea15dc0548a430a82280c4cb87790e2e04ba032c527000604d40328b590049019629385f9000602a42938003026a17d456785ef00ca185c1328b9504d1019652183010a4e000c01185eb0a8217bc2bb83ef164214145ca896f056202140328997044204243f84135826a167a129c63f164905b639086a512461de40b6843684a30f34116819284931104576423f891e1e7a0eec6390b760c3c5e2807b071a127a03ec6390aa616ec571897d0a7201f465881dd00f506f631c85bb12e218d422d830e824f049c1d5880e824f02bc3a9804a8137024c04d812681fb156c31c82ad195e06f4213807713ee010407e81a70c620a3211bc213113908ae575821389b2133c041ca430bf61c4201cc0390d46020c3418178824715542dd8123042505be2c3824d1495050623e8361028104de50e87270e1102463b5876f0e2e1a9404840f7890a2d4c09b84ca81e70d84583833880d73454283406780d6019c27b40cb848a03cc0b7408382e60a9404180cb01ed078611581e108ea1fe2115c47703c104e60298138844b21e435f86e90735088644d88191506227a0e7c7fd039e21d2032c84f10aa1fd440880651722211a05cc8a90172213a034c06910550816567830107b20982017c02f0325080e101854d0a85080e4118545118907e618f822083ef25f41768bc5001107c61b7859b07e105c60138606819f033c23240918e7202420abc7790e2e0c940ab40d18a2603420afc2df02e1049e0ca815e808b22ec00188be800b) (q (ReplayFast.packedGroup 6 0x9243bc877d0efe240c53480c1018a1c5c36886a50e72196422780a90fe204845a281a50d7e0d1c16681cc8003013c000844d0bf6290c0048acf0bee292401185271792310a000c001005b02ac177802c80031c44000846d08ee11d45ab88050fe21fe402786e101520aac400805305b500063888009159e01bc09582ab00021b84011803101521fc43fc838307a6290c25586648063008c040881d117621e4018839a8103084c081406f8426002456782db196e0dda02cc2d10af612ac044860c80a7171c2bc802314a2022c3aa404f800600ee0148526806b154c0ee400f855a03f45bf400d901e20dc180816e8013288c004802701a5002601a80530076000c293804f0c0e1dac2fe8a430aa6003c00680e900120b6c15b81471286022c0374053801e00ec0018527009e181c3b28783092e154c00680e90012124451f8a43081e14540a3404f892e00ec00180e10a4d00ee2fc85ff0e2203a401d86e10522013c293822b001e008c006843100120b6c15c80a914d612ac029876b0eca1b943a983150d8a19cc614849d123a0b840998081174900ee2938023001a264c01d85fb019a1c4201dc00d009e08ac0118a430c3a1dec492803a809f013c38885fb0bee094c007852700460034074863f007624e43a98d1b0ece02a45a984a500b1013e011800d0bf2149c535876d124a046401dc993009600ec221400f801e00d62ff8710801f17e42fe8527001200a452184d3192e1ddc0138052801b00342fe8a42801b03a4006800f0e2217e42938b57090a08ac01a8023004e18740298776801b17e400685fd023203a42ad89390012013c31f404d890a0054224836d06960132005c5090a161094005400d801e03a4177800905b617e42938711004e29ac3b586a5001a20cc06c87f2801b002416d80e905de17e42938711004e29ac04681a30ede1ce43b586a50456156c575853d06ea003422c408d80120b6c2938711004e29ac3b787390ed608ac08d808d0e2220cc3f984ab03fd0236368827b001b1a9401387110956003404587fd083a03ac099408b8d4a03641ac4081823e02040bd8349033a065434b867b01ea027c1828a8680ff226c4808878802b121400a40098bfe17f400480d2808b149c0018203008a22dc2a4881c8013002451140538ece29aa004c7111486009c045860314d61dbc39c876501d2041c2a9807902560ae4004822b0f060cfc25580530fe62854419405389560564029881d00fe22e2029c4ab031e0234410400981d2154c242800900a60bb42de8ad50a6a0602004c55301d2250c18d8319050202cc00440538aa610440748079025600fc242893912860d3c0fb85390382045c07b836d00a6027207bc0e916a603dc09c809d85ee0272083ca430e2212ac089408b804e180c52180e905560004370863f0bde2b7c4a080cf1a5211b41158023020e02dc4a782f90c4a1dec49284430a2a022a083c71105ea029c44d881910ea2e44450407f94120b8414f876513d61e0c03f4025804a129c20e401180061cc43c1801080f701ec53e40ef8232288a074c5f90a4e00145334025894e10c46098af30ef21df438b86a50e7210cc1a9802481a717e4293401b8032006c12d40d185de288a067c5410bda17ac156848f1325032617d815301de0ed2059c391022902c616586e70dca1b1433a825f057e0ed411381490102047c06840a1919617ec455409d858e08d40fa409196aa0aec585408d85c22f044f5807f8b6a01fa044c7650db219cc24e849b021a043c1e483c70a46047203fca090eca19cc310830b05c2094434a849d01ea283a03dc91714ed019e03f827880af20cc44d832b103101263f887411001010618380b0804b10c46098509083a106c4e0844e803b077c3f84005800a288a006c0b911350016002801d08620094609822b001a17ec25981710ed61dbc3528739083a081c28a80b8804b007400285fb0c0610c426384b30092156c013805719ce01040338391071e00941e8807d036a02440f8843705622d5c0cb808f08be09ac04682710111019e002804900ae009c00e85fb00ce16ec03d80918862339c2598603036a10cc0a78c1480f7001403380490c5234a2033c0490ab614da02bcb2509120e2c231862f04f90126002801d007e01242fd871100fa008c30184b3004e264c0b881b50eda0864492804a809315645928489071618e41e5401d800a00741d88559092628fc02480d302850126115801d0ab2124c2598aeb012205c200ec0b3000a007405486390b76154c0de83e70c6a08e4033807a8073171c2468049016a170c2f58539082218ac0df80ce803b171c25980b5000a17ec388801d19c608ac2188c8d0a5a17ec259802702e2015c01c83150ede02741fe83450e7219ec4ea814c803b171c0138993003900e62188c8d0bf612cc30180570142009c0b883150ed61dbc1fe87170d4a1ce419280388167001431680b280af10c4646860300ae028205ac55b004605c42ce80b48167001400683c307ce02cc05480230bfa12cc63f876d0ede1dc449287390cb202d44a985eb190612340d4822b13a902d62a080c8816717f42dd855306460c2200ec0050bf610c442b876d124a008c025400d800a288c00e82af0166003418e8633159e056c0138ae316fe02a44c980231a6100360028a23003a02cc05a81a71446) (ReplayFast.packedGroup 6 0xae0168213001600cc01582d28067000c0048acf14862a3457c8204805700b4000833f0016000c2fd871105aa01840048acf0596084c000817308ee2c2c06f897701961b9c37286eb0d521b1435280af0e72219c2708ae1008a07ec1bf8453017607440158266805b000c0008009159e20cc3fe881911420b2c58586e70d8a1b6c44d400b8016009e0048acf0002005a005c0030002002456785fb0e22002c0948ad70c6e149c054822b09561d7402b87650ce609140048acf000600043ae87710cb2320c013880f16161fca013c0010012320c0018acf0eba1dc432c83dd0ede1ce43b586c5067e2634024891d0626064423b82fd02d1002e00585410bea009a012c025005a1ff2013c0030046002456780010a4e02a45248126801717ec001800100f2009c31b80a900160a2c012c4750049009e03c85eb08da17d4005c003004617ec3888527015208ac255800a8007288c0198ae30522000c29385fb0e2212ac002800100122b3c0138831015e025436786e5006a0b6c00f8a3315420ad40e58816806b288c0198ae30006149c2fd871109560abc00e811900f9009e51180330c72154c5f98939004e087c01a40278006149c5118553006618e449c822b024a28fc23685fb0e2212ac000800919062b3c16d8215004e183c3b58771011619645d887fc806700245678001002e290c0018527000a00245678001006620c405783010dca1ddc35b83d9151a2604266822b16c612340204033944604ac51182ef14860024001852701e200040048acf045601a402d8a8c805f008c2938a49000a08ec439402d890221d2012c4770ff1007e2938025000a338200ec00500122b3c4a6876f0e721fec0b98c130456142a003c4ab02ba02a2000ca23000e000c0118007000602a4000800700122b3c00e801f195227741d88381025a150431b82db148623d43bd877d124a1ce402585f70276059c38884a7012d007e00e8001000e000c1b585f70e2200cc017802d01d9002e00f8757001500b6000800700060dac30c802c805f17dc388800300122b3c31b802f148500ce00385f70e220004001836b003a339c0048acf1a5204ac31b82db148623d4269877d0e7201bc0058173094e1fea016c15509a6341a00ec009159e001c00e86371486000402e8003005a0dac2fb80318e2200be269801f0ea21e0c4d3401f9326012c0b384250b9a1cbc2bc8cdc803b0004003805d00060024016836b132612143018acf0bee25bc38882db009a01942fa84a51486134c47a877b0efa249439c804b001601442bc816709022002009c29b02e6091c01782c4801f0a6c0b9871f0ef21df43bf86d10e72196405e850f03f6091c162841f005d00060008aea800f00040048acf0a4e0014003800f10ea221c115802d009e1ff44508481039e1ccc3b382851135003e003800f0ab6007c00982ab00da00740438071090a2504231862d027d0076003803b001e004c1558527000a18fc4b78941059202d44484013801e00ec0048527003a290c009803118fe129419b8d1b16a500c60048acf0eca1e0c014c0231405004e52180090e2212ac2698012803b001c007855b003e00ec2938005001217ec38884ab003a038c054888b0b0e34aa00ec5fb001e156c388803b0039003e01d8527000a00245678ca90052003c1588d29128618fc3fd8a9719c217ec5f68710805332a401d82ab18ee250c043863e801f32a401d87a7001e17ec388801d8a4e12ac3d382db00122b3c0e3801d04522532012c527000a00245678a970341003e293800500122b3c521863f0bd624e416482e90ff5001e1d88007009e0daa003c3b10a4e00140008009159e221c3fe86e115ae013c14882ab0c7e0b6c2fd81df0e2100060048acf089a00040188711004a149c69b800500522244168894d0ed61dbc3b886d10e72196448088730762001c67f800f1955009600180a9089a00040198c1300621c441098009159e02342ac80250ff632dc16d82ab18ee18dc5218131102e09341ef4025800202342ac8397089a00cc6098003001200c438882130a5a129c04880250e9e00fc2f680230c6e290c098816d15a2187416d890301861ddc0518679015902460188711094e113400080331826084c0048801042a276463b8011038900960188711089a00040198c1301da15640018213089a00440118024811b113400080331826000c0048acf00621c44109849516ae341c253800b0e6a1ccc39e87170d4a19e432c843708661274047808d04220d840488814811b02e410583dc806700cc1f3800301520ec400080310e22008c533808983320206253842507a6083440e4033800211341d88c8d000602a415980310e22084c0048acf0c6e290c01982db05522a3403d824f0ef21ddc3be834706ea02dc48180c3018a1b4433a873900de0594040853d03462e9c11e83f30662022421184a915cd022652782bf02fe06740db81eb02f102062ad820080df143c28584a7052900ce31b80031486000422683b1191a0acc00480310e22008c57980a70ef202dc3528911129e2fec53b81c3185e0ca400f8375020a178c11e40318002084c2fd80330bee02a45218009159e149c002888b0b0e2f02003c001006600c422680e5000e18fc6514053800a17dc29340319486084c2268009159e0a4415882b30556304c16d82a9151a))) (q (q (ReplayFast.packedGroup 6 0xf9c193401180122b3c00180110ef200a2008c00b0456002c00180111142001c16d800d0526000400486d112b2068c5678aed016e004c16586c504ba06240c8818505f6097c033808f00361bfc007890701ae1dfc14b82b50cb2086c0af81530666087402f814502ca09046618681020203fc0f1887503aa11b401b8541074d00460068013000e0b6c1498009159e0b2c362825d03120bec368825f00ce256400d800f0392002c109803312d61dfc32c815f002a004421885170371005600382db001a0a4c0048acf05f60b2c4b5877f0cb20ccc12086c504ba1b444ac81a3030a003c15a823103c5004e00382db001a0a4c0048acf05960bec00781c90016226c60d8797021225ac124896510021de43bb877f018a030c35286750cb20afc10e817d198621e423a870d00c500464b5877f0cb20a4c165821d0ef21a9412480c3018a0bec6098010801f003c01340118362018a007c001163e000c0048acf000e02a416d82cb001e1afc436400f8dca02bc332400b9446000c00780a9004e003c0778003132617ec388800b01de000c2fa802e801f00245678001000e0b6c077800b0022290c1548381000610bc08d801517ba339c00b8789105e1fcc079800f096a12c426e84df03ca1ba4009401780122b3c000800705b603bc005801114860aa41c08003085e046c00a8bdd19ce031c10880a30041005667388310f2221cc35b87fb05961bac0b9800f00aa0a5c39c8b650162280a008c00b000e17ec2fa8381003d002e510800b001b000458f400b81de002400382db00062b3c1658293001600740068a231326207400a825f011e0044026401581de000c3638925004620842bc804a80231214077800705b6111c00a8449094a0db41c78aa517f202dc26681d9148617d401c8526801b001c16d829300122b3c16582fb090a10c4077805d0a4e02bc37289330742057c52185fb0e2212ac3c086110ed61d9400c808f0d8a1b6400a8449009a076c1b682ef021e0cf40dc88b68017000c054800705b6002456782cb05f603bc00186b50dce1b1436d80230449001e5118007001610c408c812b025a000c00082a3001a20bc40788370fe602140a08082801b0004001800b000e04b4095843102320a8c4c9833f19ce240c00688010fe21fe41088425026e145c28c85890b16026c07c400d80122b3c0038001001610c408c812d02560cfc67380050a4e02642fb8711094e00aa005c007000200245678a21003a002c418888d059604b4095833f07f631a2005c007001a002c038809317f2242c03a863507220e3c06e80db150a2ccc09e85e5195d002e006801d1442001c0008009159e20e4165800b100605cc1508011055a2fdc4a1887b0a82005a008cb7b12da219a005c007000601e400580110acd003600e8a231486001c001800100122b3c095812d067e00b42938c83001a02bc3728204805b001c001812d025600fc0d98a4300122b3c2fb80230061007600180a8802f001c2fd8711000601742938a49004608ea008c2ad01aa12344738b1b008617ba005c00700f2011c1d98986800f288c0038a670016004400b812b004d005e00180a9000a149c2fd87110c6e0f9c011808915d500460058007092a109c001800100122b3c01385fb0e22129c039802315d6020412b400b8016001c0048acf0252004438885fb1486014c65088868023125c0048acf0016001c0948011094e34dc08587fb059600cc0764011800e04a460984970ab2002c0018009159e00444488887156e1fec16581730066142c521873d00ee302a008c129000e00742938c13092e0024567800b0006000400b863714862a9c21783510fb60c0400887850c4201ec0528156802f04a40038c1300122b3c005800116be0cfc00b87fd013200ae1658b38802f0024000800300e6084c0048acf00020cfc48182cb0fb62d2c3f8824d042e1b9c39687350626086c24e8bb905fa0af40a288050afe062c104400b800e000441880050a4e17d40008833000e20c40048acf14860c0400b831706ea23945114007800600040058bf7025600ac0168833107a0f3c41784750a8e10940038a4316861c3419740078002000c41e8425106611d41e785fb0e22001c035852702e618dc41f87f2805b000c01680a880670c0457d402d80122b3c015800b02562fdc001802d107e00cc521863f0bee1c445548a8d0ef21a941938be90a3500ce005802d107e00ac5fb85fb0e2218dc29384ab015e1ccc289807e805b00ac005812b17ee009411583270a36109403585131a2d00ae005812b00060004462883900122b3c0058bf7000600b4012812b0f3608dc44e887b1006074c01982cb084a0a840b987350e6e1cf452180a1017e1b1437f89250056032c45b80cf004609744db88b10a5206340dd403380122b3c44e880318e2327a016c00300122b3c41f82ef0f3608dc44e887b116e109423a802b148618fc1808a8d01f617dc3bd877d0e22249439c807b095212b40b5837903c900ae0048acf0bf61c4431b81ed0a4d002e001800100122b3c005802b00f22b7c05480270bf61c4431b8527005a20e440f829f0e9a22da016c5270456000400180a900ae12ac0048acf129a1d94339876d124a15040ae8245093a194c086810f005a147428f819d035607a42c6858f02c500b6000866880570004015800b0cd1) (ReplayFast.packedGroup 3 0xbec00781c904262a0413b82790186005c00c880303c206bc2b181b108da054429384ab0496052c04a4019802e0024567800705b60bec0068293002a1b4413b80190a5e262200cc2130d4a003c227846f08ea0ad452c823f19b1005e0048acf000e0b6c17d800d0526005436882770346084c35286c50596003c2ad8017056a0bbc12e81850a7a079c1ba803d1602113a00bc0111486003c2ad8009159e001c16d82fb001a0a4c00a86d104ee068c2fd87111502084c16586c500361a9400180a9100a0164293815108da24540cd401580122b3c0088a430bf61c4400682cb0ed61e04332401380161ff4005800f0c6e)) (q (ReplayFast.packedGroup 2 0x2c0088a43002a000407380130a4e001406888868003005400180010016002456780070022290c2fd80a90e22003416582db05f6003c3fe8b97150e05cc37286eb019202bc39c85270c6e343c0128875075e073a00ac00705b600341498009159e0b2c00a86c500361a9436880030022290c2fd80a90e22) (ReplayFast.packedGroup 0 0x725001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866941 : (runProg 6 (evenMask 217) (s1866941,get4 s1866941 0) p1866941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h48 h49 h60 h64 h114 h117 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u49 Z2916 49) 57)
  have u59 := (R u57 (R u49 Z2920 49) 57)
  have u61 := (R u57 (R u49 Z2923 49) 57)
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866941 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4025 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1073 6),(R u7 Z1976 7),(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨(R u1 Z373 1),(R Z4110 u60 60),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1353,(R u48 Z2241 48),Z3424⟩,⟨Z576,(R u32 Z1538 32),(R u48 Z2439 48),Z3656⟩,⟨(R u65 Z821 65),Z1763,Z2758,Z3895⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4043 u117 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1120 7),(R u48 Z2022 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z446,Z4128,Z446,Z446⟩,(R u32 Z1387 32),(R u125 Z2305 125),Z3491⟩,⟨(R u6 Z644 6),Z1579,(R u57 (R u49 Z2505 49) 57),Z3718⟩,⟨(R Z897 u114 114),Z1821,Z2806,Z3931⟩⟩,⟨⟨⟨Z189,Z4061,Z189,Z189⟩,Z1163,Z2156,Z3317⟩,⟨⟨Z484,(R Z4152 u114 114),Z484,Z484⟩,(R (R Z1451 u25 25) u61 61),Z2361,Z3563⟩,⟨(R u7 Z694 7),(R u1 Z1647 1),Z2647,Z3776⟩,⟨Z939,Z1852,Z2849,(R Z3969 u117 117)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4080,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1293 u25 25) u58 58),Z2214,Z3372⟩,⟨Z522,(R u32 Z1494 32),Z2393,Z3613⟩,⟨(R u71 Z732 71),Z1707,Z2691,Z3866⟩,⟨Z988,(R u6 Z1925 6),Z2911,(R Z4001 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4029 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1079,(R u71 Z1991 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4114,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1371 u89 89) u123 123),Z2257,Z3433⟩,⟨Z580,(R u32 Z1543 32),(R (R u48 Z2456 48) u64 64),Z3665⟩,⟨Z854,Z1778,Z2765,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),Z2043,(R u125 Z3239 125)⟩,⟨⟨Z460,(R Z4133 u114 114),Z460,Z460⟩,Z1404,(R u48 Z2331 48),Z3510⟩,⟨(R u6 Z653 6),(R Z1584 u96 96),Z2560,Z3733⟩,⟨Z903,Z1826,Z2811,Z3937⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4066,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1174 32),(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,Z1481,(R Z2378 u112 112),Z3569⟩,⟨(R u7 Z701 7),(R u49 (R u1 Z1659 1) 49),Z2654,Z3816⟩,⟨Z951,Z1869,(R Z2880 u64 64),Z3975⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4085 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1317 u89 89) u122 122),(R Z2221 u123 123),Z3378⟩,⟨Z528,Z1500,Z2399,Z3617⟩,⟨(R u48 Z746 48),Z1724,Z2703,Z3875⟩,⟨Z1002,(R u70 Z1944 70),Z3098,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),(R u71 Z2000 71),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z424,Z4119,Z424,Z424⟩,Z1375,Z2265,Z3439⟩,⟨(R Z601 u5 5),Z1547,(R (R u48 Z2461 48) u64 64),Z3696⟩,⟨Z863,Z1789,Z2770,Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),Z2117,Z3246⟩,⟨⟨Z469,(R Z4137 u60 60),Z469,Z469⟩,Z1416,(R u48 Z2340 48),Z3519⟩,⟨(R u70 Z673 70),(R u32 Z1599 32),Z2627,Z3758⟩,⟨Z916,Z1834,Z2815,Z3949⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4071,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,(R Z2192 u41 41),Z3331⟩,⟨⟨Z506,(R Z4160 u117 117),Z506,Z506⟩,(R u32 Z1485 32),(R u48 Z2384 48),Z3575⟩,⟨Z709,(R (R Z1687 u105 105) u113 113),Z2666,Z3826⟩,⟨Z973,(R (R Z1904 u69 69) u117 117),Z2893,Z3981⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4089,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1321 u122 122),Z2225,Z3385⟩,⟨Z550,Z1526,Z2421,Z3632⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1744 u114 114),(R u49 Z2713 49),Z3879⟩,⟨Z1022,Z1952,(R (R Z3102 u122 122) u123 123),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4038,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),Z2005,Z3211⟩,⟨⟨Z437,Z4123,Z437,Z437⟩,(R u32 Z1380 32),Z2280,Z3446⟩,⟨Z619,Z1571,(R u57 (R u49 Z2497 49) 57),Z3712⟩,⟨Z876,Z1800,Z2794,(R Z3926 u114 114)⟩⟩,⟨⟨⟨Z161,Z4057,Z161,Z161⟩,(R u71 Z1152 71),(R (R Z2141 u41 41) u58 58),Z3295⟩,⟨⟨Z477,(R (R Z4148 u114 114) u117 117),Z477,Z477⟩,Z1428,(R u48 Z2345 48),Z3530⟩,⟨(R u70 Z679 70),(R (R u32 Z1612 32) u64 64),(R (R Z2642 u113 113) u123 123),Z3762⟩,⟨Z929,Z1846,Z2829,Z3959⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4075,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1269,(R (R Z2196 u41 41) u59 59),Z3339⟩,⟨⟨Z513,Z4164,Z513,Z513⟩,Z1490,(R u48 Z2388 48),Z3589⟩,⟨(R u71 Z723 71),Z1698,Z2681,Z3830⟩,⟨Z979,(R u6 Z1920 6),Z2907,Z3991⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4106 u114 114),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1345 u25 25) u59 59),Z2232,Z3405⟩,⟨Z556,Z1534,(R Z2432 u112 112),Z3645⟩,⟨(R u1 Z798 1),Z1751,Z2754,Z3883⟩,⟨(R u6 Z1063 6),(R u7 Z1967 7),(R u125 (R u121 Z3138 121) 125),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u6 Z1074 6),(R u7 Z1977 7),Z3158⟩,⟨⟨(R u1 Z379 1),Z4111,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1356,Z2251,Z3425⟩,⟨Z577,(R u32 Z1539 32),(R u48 Z2444 48),Z3658⟩,⟨(R (R Z840 u89 89) u113 113),Z1769,Z2761,Z3899⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4044,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1122 7),(R u48 Z2025 48),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z447,(R Z4129 u60 60),Z447,Z447⟩,Z1389,(R Z2324 u105 105),Z3500⟩,⟨(R u6 Z647 6),(R Z1581 u96 96),(R u57 (R u49 Z2506 49) 57),Z3719⟩,⟨Z898,Z1823,Z2808,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z190,Z4062,Z190,Z190⟩,(R u32 Z1168 32),Z2158,Z3318⟩,⟨⟨Z490,(R Z4153 u117 117),Z490,Z490⟩,(R (R Z1453 u25 25) u61 61),Z2362,Z3564⟩,⟨(R u7 Z695 7),(R u49 (R u1 Z1650 1) 49),Z2648,Z3778⟩,⟨Z942,Z1853,Z2850,(R Z3970 u117 117)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4081,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1294 u25 25) u58 58),(R (R Z2217 u105 105) u123 123),Z3373⟩,⟨Z524,(R u32 Z1496 32),Z2394,Z3614⟩,⟨Z735,Z1710,Z2693,Z3868⟩,⟨Z999,Z1926,Z3095,(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),(R u71 Z1993 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),(R Z4116 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1372 u89 89) u123 123),Z2258,Z3434⟩,⟨Z590,(R u32 Z1544 32),(R (R u48 Z2458 48) u64 64),Z3672⟩,⟨Z856,Z1780,Z2766,Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),(R Z2059 u112 112),(R u125 Z3240 125)⟩,⟨⟨Z463,Z4134,Z463,Z463⟩,Z1405,(R u48 Z2332 48),Z3512⟩,⟨(R u70 Z664 70),(R u32 Z1589 32),(R Z2567 u58 58),Z3735⟩,⟨Z905,Z1828,Z2812,Z3943⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4067,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1178 32),(R (R Z2168 u105 105) u122 122),Z3323⟩,⟨⟨Z500,Z4157,Z500,Z500⟩,(R u32 Z1482 32),(R Z2379 u112 112),Z3570⟩,⟨(R u7 Z703 7),(R u65 Z1670 65),Z2659,Z3817⟩,⟨Z952,(R Z1875 u5 5),(R Z2881 u64 64),Z3976⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4086,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2222 u105 105) u123 123),Z3380⟩,⟨Z531,Z1512,Z2401,Z3618⟩,⟨(R u48 (R u32 Z749 32) 48),Z1730,(R u49 Z2706 49),Z3876⟩,⟨Z1006,(R u70 Z1947 70),(R (R Z3099 u122 122) u123 123),(R Z4009 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4034,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),(R u71 Z2002 71),(R u125 Z3187 125)⟩,⟨⟨Z431,(R Z4120 u60 60),Z431,Z431⟩,(R u32 Z1376 32),Z2269,Z3441⟩,⟨(R Z602 u5 5),Z1549,(R u57 (R u49 Z2490 49) 57),Z3707⟩,⟨Z868,Z1794,Z2771,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),(R (R Z2138 u41 41) u58 58),Z3247⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,Z1417,(R u48 Z2341 48),Z3521⟩,⟨(R u70 Z674 70),(R (R u32 Z1609 32) u64 64),Z2630,Z3759⟩,⟨Z921,Z1835,Z2817,Z3951⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4072 u117 117),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,(R (R Z2193 u41 41) u59 59),Z3333⟩,⟨⟨Z507,(R Z4161 u117 117),Z507,Z507⟩,Z1486,(R u48 Z2385 48),Z3577⟩,⟨(R u71 Z717 71),Z1693,Z2678,Z3827⟩,⟨Z975,(R u6 Z1909 6),Z2894,Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4102,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1322,Z2227,Z3386⟩,⟨Z551,(R Z1528 u96 96),Z2425,Z3641⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1745 u114 114),Z2716,Z3880⟩,⟨(R Z1027 u5 5),Z1958,(R Z3103 u123 123),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4039,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1113 7),Z2011,Z3231⟩,⟨⟨Z440,(R Z4125 u114 114),Z440,Z440⟩,(R u32 Z1381 32),(R (R Z2297 u41 41) u61 61),Z3462⟩,⟨(R Z627 u69 69),Z1572,(R u57 (R u49 Z2499 49) 57),Z3713⟩,⟨Z882,Z1801,(R (R Z2800 u114 114) u117 117),Z3927⟩⟩,⟨⟨⟨Z163,(R Z4058 u117 117),Z163,Z163⟩,(R u71 Z1153 71),(R (R Z2142 u41 41) u58 58),Z3301⟩,⟨⟨Z478,(R Z4149 u114 114),Z478,Z478⟩,Z1431,Z2346,Z3545⟩,⟨Z686,(R (R u32 Z1613 32) u64 64),(R Z2643 u113 113),Z3763⟩,⟨Z931,Z1848,Z2837,Z3961⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4076,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1290 u25 25),Z2201,Z3341⟩,⟨⟨Z516,(R Z4165 u60 60),Z516,Z516⟩,Z1491,(R u48 Z2389 48),Z3591⟩,⟨(R u71 Z726 71),Z1699,Z2682,Z3831⟩,⟨Z981,(R u6 Z1921 6),Z2908,Z3993⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4107,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1346 u25 25) u59 59),(R u48 Z2234 48),Z3412⟩,⟨Z557,(R u32 Z1535 32),(R Z2433 u112 112),Z3651⟩,⟨(R u49 (R u1 Z802 1) 49),Z1754,Z2755,Z3884⟩,⟨(R u6 Z1067 6),(R u7 Z1968 7),(R u125 (R u121 Z3143 121) 125),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4027 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1076 6),(R u7 Z1978 7),Z3178⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4112,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1365,Z2252,Z3427⟩,⟨Z578,(R u32 Z1540 32),(R u48 Z2450 48),Z3660⟩,⟨Z845,Z1772,Z2762,Z3903⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4045 u60 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1124 7),(R u48 Z2028 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z453,Z4130,Z453,Z453⟩,(R u32 Z1392 32),Z2329,Z3501⟩,⟨(R u6 Z648 6),(R Z1582 u96 96),(R u49 Z2547 49),Z3722⟩,⟨Z900,Z1824,Z2809,Z3935⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4063,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1170,(R (R Z2164 u105 105) u122 122),Z3319⟩,⟨⟨Z493,Z4154,Z493,Z493⟩,(R (R Z1454 u25 25) u61 61),Z2372,Z3566⟩,⟨(R u7 Z697 7),(R u1 Z1653 1),Z2651,Z3780⟩,⟨Z945,Z1860,(R Z2856 u117 117),Z3971⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4083 u114 114),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1307,(R (R Z2219 u105 105) u123 123),Z3375⟩,⟨Z526,(R u32 Z1497 32),Z2395,Z3615⟩,⟨Z739,Z1716,(R Z2694 u114 114),Z3873⟩,⟨Z1000,(R u70 Z1935 70),Z3096,(R Z4005 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1091 70),(R u71 Z1994 71),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4117,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1373 u123 123),Z2259,Z3436⟩,⟨Z596,Z1545,(R (R u48 Z2459 48) u64 64),Z3675⟩,⟨Z858,Z1784,Z2767,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),(R Z2061 u112 112),(R u125 Z3241 125)⟩,⟨⟨Z466,(R Z4135 u117 117),Z466,Z466⟩,Z1410,(R u48 Z2333 48),Z3514⟩,⟨(R u70 Z667 70),(R u32 Z1590 32),Z2594,Z3737⟩,⟨Z907,Z1829,Z2813,Z3945⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4068,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1181 32),Z2170,Z3327⟩,⟨⟨Z503,(R Z4158 u117 117),Z503,Z503⟩,(R u32 Z1483 32),Z2382,Z3572⟩,⟨(R u7 Z704 7),(R u65 Z1673 65),Z2660,Z3823⟩,⟨Z957,Z1883,(R Z2884 u64 64),Z3977⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4087 u60 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1319 u89 89) u122 122),Z2223,Z3382⟩,⟨Z539,Z1513,Z2419,Z3619⟩,⟨(R u32 Z751 32),(R Z1742 u114 114),(R u49 Z2707 49),Z3877⟩,⟨Z1013,(R u70 Z1949 70),(R (R Z3100 u122 122) u123 123),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),(R u71 Z2003 71),(R u125 Z3193 125)⟩,⟨⟨Z433,Z4121,Z433,Z433⟩,Z1377,(R Z2271 u112 112),Z3443⟩,⟨Z610,Z1550,(R u57 (R u49 Z2493 49) 57),Z3708⟩,⟨Z872,Z1795,Z2776,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1148 71),(R Z2139 u41 41),(R Z3262 u123 123)⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,Z1421,(R u48 Z2342 48),Z3522⟩,⟨(R u70 Z676 70),(R (R u32 Z1610 32) u64 64),Z2639,Z3760⟩,⟨Z924,Z1837,Z2820,Z3955⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4073,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1210 u96 96),(R (R Z2194 u41 41) u59 59),Z3335⟩,⟨⟨Z510,(R Z4162 u60 60),Z510,Z510⟩,Z1487,(R u48 Z2386 48),Z3578⟩,⟨(R u71 Z720 71),Z1694,Z2679,Z3828⟩,⟨Z976,(R u6 Z1912 6),Z2895,Z3985⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4103,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1343 u25 25),(R u48 Z2228 48),Z3388⟩,⟨Z552,(R Z1531 u96 96),Z2427,Z3642⟩,⟨(R (R Z789 u96 96) u112 112),Z1746,(R Z2724 u61 61),Z3881⟩,⟨(R (R Z1053 u69 69) u117 117),(R u7 Z1962 7),(R u125 (R u121 Z3132 121) 125),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4041 u114 114),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),(R u48 Z2016 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z442,Z4126,Z442,Z442⟩,Z1383,(R (R Z2299 u41 41) u61 61),Z3467⟩,⟨(R u6 Z635 6),Z1573,(R u57 (R u49 Z2502 49) 57),Z3715⟩,⟨(R Z894 u114 114),Z1809,(R (R Z2801 u114 114) u117 117),(R Z3929 u117 117)⟩⟩,⟨⟨⟨Z187,Z4059,Z187,Z187⟩,(R u71 Z1155 71),(R Z2143 u58 58),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z480,(R (R Z4150 u60 60) u114 114),Z480,Z480⟩,Z1442,Z2348,Z3546⟩,⟨(R u7 Z688 7),Z1640,(R (R Z2644 u113 113) u123 123),Z3764⟩,⟨Z933,Z1849,Z2838,(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4078,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1291 u25 25) u58 58),Z2203,Z3352⟩,⟨⟨Z519,(R Z4166 u60 60),Z519,Z519⟩,(R u32 Z1492 32),(R u48 Z2390 48),Z3593⟩,⟨(R u71 Z729 71),Z1701,Z2683,Z3854⟩,⟨Z982,(R u6 Z1923 6),Z2909,Z3995⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4108 u117 117),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1347 u59 59),(R u48 Z2236 48),Z3415⟩,⟨Z562,(R u32 Z1536 32),(R u48 Z2436 48),Z3653⟩,⟨(R u1 Z804 1),Z1757,Z2756,Z3885⟩,⟨(R u6 Z1069 6),(R u7 Z1971 7),(R u125 (R u121 Z3144 121) 125),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1077 6),(R u71 Z1988 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4113,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1370 u89 89) u123 123),Z2253,Z3432⟩,⟨Z579,(R u32 Z1541 32),(R u48 Z2453 48),Z3663⟩,⟨Z847,Z1775,Z2764,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1126 7),Z2034,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z457,Z4131,Z457,Z457⟩,Z1403,(R u48 Z2330 48),Z3505⟩,⟨(R u6 Z650 6),(R Z1583 u96 96),(R u49 Z2551 49),Z3724⟩,⟨Z902,Z1825,Z2810,Z3936⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4065,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1172 32),(R (R Z2166 u105 105) u122 122),Z3320⟩,⟨⟨Z495,(R Z4155 u60 60),Z495,Z495⟩,(R Z1475 u89 89),(R Z2376 u112 112),Z3568⟩,⟨(R u7 Z700 7),(R u49 (R u1 Z1656 1) 49),Z2653,Z3806⟩,⟨Z947,Z1866,Z2859,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4084,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1312,(R (R Z2220 u105 105) u123 123),Z3376⟩,⟨Z527,Z1499,Z2398,Z3616⟩,⟨(R u32 Z745 32),Z1721,(R Z2696 u114 114),Z3874⟩,⟨Z1001,(R u70 Z1938 70),Z3097,(R Z4006 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R u71 Z1997 71),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z421,(R Z4118 u117 117),Z421,Z421⟩,(R (R Z1374 u89 89) u123 123),Z2263,Z3437⟩,⟨Z599,Z1546,(R (R u48 Z2460 48) u64 64),Z3690⟩,⟨Z860,Z1786,Z2768,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R Z2062 u112 112),Z3245⟩,⟨⟨Z468,Z4136,Z468,Z468⟩,Z1411,Z2335,Z3517⟩,⟨(R u70 Z670 70),(R u32 Z1595 32),(R u49 Z2610 49),Z3756⟩,⟨Z913,Z1830,Z2814,Z3947⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4070 u114 114),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1186,(R (R Z2191 u41 41) u59 59),Z3328⟩,⟨⟨Z504,(R (R Z4159 u60 60) u117 117),Z504,Z504⟩,(R u32 Z1484 32),(R u48 Z2383 48),Z3574⟩,⟨(R u7 Z706 7),(R u65 Z1679 65),Z2663,Z3824⟩,⟨Z972,(R (R Z1901 u69 69) u117 117),(R Z2885 u64 64),Z3979⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4088,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1320 u89 89) u122 122),(R u48 Z2224 48),Z3384⟩,⟨Z549,Z1525,Z2420,Z3620⟩,⟨(R u48 Z752 48),(R Z1743 u114 114),(R u49 Z2712 49),Z3878⟩,⟨Z1019,(R u70 Z1950 70),(R (R Z3101 u122 122) u123 123),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4037,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),(R u71 Z2004 71),(R Z3210 u122 122)⟩,⟨⟨Z434,Z4122,Z434,Z434⟩,Z1378,Z2276,Z3445⟩,⟨Z618,Z1553,(R u57 (R u49 Z2496 49) 57),Z3710⟩,⟨Z873,Z1799,Z2793,(R Z3925 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4056 u114 114),Z141,Z141⟩,(R u71 Z1150 71),(R (R Z2140 u41 41) u58 58),Z3291⟩,⟨⟨Z474,(R Z4147 u114 114),Z474,Z474⟩,(R Z1422 u96 96),(R u48 Z2343 48),Z3524⟩,⟨(R u70 Z677 70),(R (R u32 Z1611 32) u64 64),(R (R Z2641 u113 113) u123 123),Z3761⟩,⟨Z928,Z1839,Z2821,Z3957⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4074 u60 60),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1213 u96 96),(R Z2195 u59 59),Z3337⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,Z1488,(R u48 Z2387 48),Z3579⟩,⟨(R u71 Z721 71),Z1695,Z2680,Z3829⟩,⟨Z977,(R u6 Z1918 6),Z2906,Z3987⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4104,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1344 u25 25) u59 59),(R u48 Z2230 48),Z3390⟩,⟨Z553,(R Z1533 u96 96),(R Z2430 u112 112),Z3644⟩,⟨(R (R Z791 u96 96) u112 112),Z1748,Z2753,Z3882⟩,⟨(R (R Z1054 u69 69) u117 117),(R u7 Z1965 7),(R u125 (R u121 Z3137 121) 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4042,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1118 7),(R u48 Z2019 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z443,(R Z4127 u117 117),Z443,Z443⟩,(R u32 Z1386 32),(R (R Z2301 u41 41) u61 61),Z3488⟩,⟨(R u6 Z638 6),Z1578,(R u57 (R u49 Z2503 49) 57),Z3716⟩,⟨(R Z896 u114 114),Z1820,(R (R Z2802 u114 114) u117 117),(R Z3930 u117 117)⟩⟩,⟨⟨⟨Z188,(R Z4060 u60 60),Z188,Z188⟩,(R u71 Z1156 71),Z2154,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z481,(R Z4151 u114 114),Z481,Z481⟩,(R (R Z1450 u25 25) u61 61),Z2360,Z3548⟩,⟨(R u7 Z691 7),(R u1 Z1644 1),(R (R Z2646 u113 113) u123 123),Z3775⟩,⟨Z937,Z1850,Z2839,(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4079,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1292 u25 25) u58 58),Z2205,Z3353⟩,⟨⟨Z521,Z4167,Z521,Z521⟩,(R u32 Z1493 32),(R u48 Z2392 48),Z3596⟩,⟨(R u71 Z730 71),Z1704,Z2690,Z3861⟩,⟨Z985,(R u6 Z1924 6),Z2910,Z3997⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4109,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1348 u25 25) u59 59),Z2238,Z3417⟩,⟨Z574,(R u32 Z1537 32),(R u48 Z2437 48),Z3654⟩,⟨(R u49 (R u1 Z811 1) 49),Z1760,Z2757,Z3886⟩,⟨(R u6 Z1071 6),(R u7 Z1974 7),(R u125 (R u121 Z3150 121) 125),Z4023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866941 ok1866941)
