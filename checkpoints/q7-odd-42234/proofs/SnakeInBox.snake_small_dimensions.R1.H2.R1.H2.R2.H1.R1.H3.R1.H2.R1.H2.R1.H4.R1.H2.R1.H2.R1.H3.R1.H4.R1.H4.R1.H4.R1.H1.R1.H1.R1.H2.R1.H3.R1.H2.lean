import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2453518 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 958563) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 16912449543) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 122610245001371)) (node (node (lf 270353) (lf 16980599019) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595545760) (lf 140752388325536)) (node (node (lf 3246879176145877762056) (lf 17249067257) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 103916265447573) (lf 128658296356966) (lf 103916265447573) (lf 103916265447573)) (lf 3837283095438648967176) (lf 1071983720075411622)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 136901614280873) (lf 14027448521) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 1728691) (lf 1122437) (lf 1122437)) (node (lf 2066251531580122365960) (lf 13422362641) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691405495) (lf 16980353243)) (node (node (lf 12013756563) (lf 4722929499901061333052) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (lf 15235375299) (lf 15504007331)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 101717107957911) (lf 58829174300739) (lf 16712016103)) (node (node (lf 3422871587) (lf 12482723845) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 14698602707) (lf 69826438291535))) (node (node (node (lf 110512261243017) (lf 7986798647) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7084410014100092207262) (lf 69825364451359)) (node (node (lf 12147990677) (lf 70927023726687) (lf 12147990677) (lf 12147990677)) (node (lf 12953460909) (lf 125357211287616) (lf 12953460909) (lf 12953460909)) (lf 15369609413) (lf 130307497681093)) (node (node (lf 1286173) (lf 3260687) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 5436448837) (lf 9150634525732254580904)) (node (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 52232775721031) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 140754200363192) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 100066832859176) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744829) (lf 140202699612367)) (node (node (lf 118209782161559) (lf 1153061709118554302) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (lf 127007486189767) (lf 4353927054535982596166)) (node (node (lf 4228128799) (lf 3326257) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 14027448519) (lf 9224444022773874507946)) (node (node (lf 8412526040113556504708) (lf 12885426183) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 118211594469526) (lf 15906709681)))) (node (node (node (node (lf 1204359) (lf 974947) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 10200743953) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956091) (lf 9224371956933029609626)) (node (node (lf 1319057) (lf 17114816731) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (lf 1597507) (lf 1859683)) (node (node (lf 88520954929289) (lf 17249067201) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163571348) (lf 136355146301546) (lf 846777897163571348) (lf 846777897163571348)) (lf 128106595147973) (lf 57731273498665)) (node (node (lf 10625612834976808796176) (lf 3309953) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 136902151184537) (lf 1712333) (lf 15906676909))) (node (node (node (lf 1105927) (lf 8121131061) (lf 1105927) (lf 1105927)) (node (lf 3837174995301750325256) (lf 14630920282) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691372719) (lf 1810637)) (node (node (lf 29138736029715) (lf 4722929496601989447740) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 109963645616186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55530505150531) (lf 1876069)) (node (node (lf 120407194837147) (lf 3293443) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841255) (lf 120410282221763) (lf 136904835915945)) (node (node (lf 15235063971) (lf 13422862408) (lf 15235063971) (lf 15235063971)) (lf 105015911276715) (lf 14698569875) (lf 17114718443))) (node (node (node (lf 237585) (lf 70926621139033) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588483047582) (lf 14967070935)) (node (node (lf 47830433718291) (lf 4722938507100450177086) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691421747) (lf 138551351017536) (lf 3691421747) (lf 3691421747)) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3211543) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 14832738507) (lf 131407546245323)) (node (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 52232641470487) (lf 16040960233))) (node (node (node (lf 9961593105864873607174) (lf 2056315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 117659019165736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691323553) (lf 9371950412022486253726)) (node (node (lf 118209782210711) (lf 2105473) (lf 118209782210711) (lf 118209782210711)) (node (lf 6863008549520194945170) (lf 139652339056726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 127008023044291) (lf 4353927053985891008550)) (node (node (lf 3468267126628559306774) (lf 3342663) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101717107974297) (lf 14966972619) (lf 68726792478797)) (node (node (lf 56627600613411) (lf 14362001415) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 48934106505241) (lf 17248886993)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 12080021521) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148527) (lf 68725718605901)) (node (node (lf 3422724115) (lf 16846119099) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (lf 13356277955) (lf 7181492323)) (node (node (lf 6789122479188201341064) (lf 2105597) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (lf 128107132035269) (lf 66527500738633)) (node (node (lf 12953329823) (lf 1106053) (lf 12953329823) (lf 12953329823)) (lf 9150449853405433594008) (lf 5839151171) (lf 139104127590573))) (node (node (node (lf 581639) (lf 8523817079) (lf 581639) (lf 581639)) (node (lf 101716705222823) (lf 15436226662) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117023) (lf 16980353181)) (node (node (lf 99516071190675) (lf 141304224653501) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 126456320278586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13490495683) (lf 59930162274341)) (node (node (lf 102815008776339) (lf 3195149) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552530086) (lf 129206509461699) (lf 15638241449)) (node (node (lf 15235113123) (lf 15301640197) (lf 15235113123) (lf 15235113123)) (lf 102816351084699) (lf 14832672917) (lf 16040911055))) (node (node (node (lf 9887797121271134814212) (lf 4722911483303528562776) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 2398355985748246003744) (lf 14967038159)) (node (node (lf 47832446984211) (lf 141304358887647) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 125357748158536) (lf 3959873587) (lf 3959873587)) (lf 56630151012419) (lf 1044961022799544484)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 15906513101) (lf 131407411962027)) (node (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311901) (lf 4353854988144777674774) (lf 17248936169))) (node (node (node (lf 1302663) (lf 8389615675) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 128654135607336) (lf 11879686315) (lf 11879686315)) (lf 106115557171361) (lf 17248805073)) (node (node (lf 7896026205551422750854) (lf 70926889590849) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4279914871868140961812) (lf 136354072559706) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 8486466154191170060422) (lf 128108608413863)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 136902151184567) (lf 16040845519) (lf 13429720636300764741676)) (node (node (lf 56628540137507) (lf 15301640199) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472861) (lf 1794139) (lf 1153052362330144976)))) (node (node (node (node (lf 73733) (lf 2056403) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 12482723857) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 14832853197)) (node (node (lf 14161191059) (lf 70926889492573) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (lf 13624729795) (lf 15369789635)) (node (node (lf 828750302635278472) (lf 17249018049) (lf 828750302635278472) (lf 828750302635278472)) (lf 4353710855362368126998) (lf 8560226109437932765320) (lf 15638257893)) (node (node (lf 12953329817) (lf 11275378728) (lf 12953329817) (lf 12953329817)) (lf 1531963) (lf 1761491) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 8523800679) (lf 1630343) (lf 1630343)) (node (lf 128105521160359) (lf 16644186232) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866543) (lf 52232909938767)) (node (node (lf 12147925139) (lf 1153060609606779068) (lf 12147925139) (lf 12147925139)) (node (lf 11879702697) (lf 139650460008506) (lf 11879702697) (lf 11879702697)) (lf 15369543875) (lf 4280113054993776934948)) (node (node (lf 837756402579759250) (lf 3326221) (lf 837756402579759250) (lf 837756402579759250)) (lf 855784546461073558) (lf 1053955576194228418) (lf 16712016073)) (node (node (lf 55528088969251) (lf 15704342533) (lf 55528088969251) (lf 55528088969251)) (lf 9224227824150619963546) (lf 14094467220) (lf 140203773485287))) (node (node (node (lf 1417349) (lf 4722911483302723125304) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (lf 4722659249834531618848) (lf 17114587295)) (node (node (lf 100615582834835) (lf 140204578824383) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550840499) (lf 138551887888456) (lf 12550840499) (lf 12550840499)) (lf 113812943986883) (lf 57731273482279)) (node (node (lf 14832345237) (lf 3227943) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 8707854109071898132676) (lf 9224444023324234498218)) (node (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187757) (lf 118211661586583) (lf 17248936113))) (node (node (node (lf 1695903) (lf 8255266907) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 100067638165556) (lf 11879686309) (lf 11879686309)) (lf 141300197728417) (lf 14832771233)) (node (node (lf 48930482233365) (lf 17249067261) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973740181) (lf 128658162139236) (lf 101716973740181) (lf 101716973740181)) (lf 48933166964805) (lf 1071984270166999238)) (node (node (lf 12819095703) (lf 3309935) (lf 12819095703) (lf 12819095703)) (lf 106115288703145) (lf 114912858317001) (lf 15906726061)) (node (node (lf 88859811120685952352403462) (lf 15704342535) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401697964) (lf 122610379350219) (lf 1153052362061512880))))) (node (node (node (node (node (lf 1204357) (lf 958547) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 16912539772) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 9224371956933029675210)) (node (node (lf 401425) (lf 16980599003) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 9445602264933595480224) (lf 1153043565163184288)) (node (node (lf 88520954929301) (lf 141304358969537) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 136354877866086) (lf 101716973625493) (lf 101716973625493)) (lf 3837319124235667931144) (lf 1908841)) (node (node (lf 35736342749209) (lf 3178881) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280857) (lf 1712335) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 137454121795762) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750325284) (lf 13422960712) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691405487) (lf 14832853149)) (node (node (lf 14161240211) (lf 4722929499901061201980) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 138550679928886) (lf 12819226791) (lf 12819226791)) (lf 8338874188302428700867) (lf 15772442819)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091751) (lf 113813212455107) (lf 15638257865)) (node (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 138001528627387) (lf 14430134467) (lf 69826438291503))) (node (node (node (lf 6198790635083801870468) (lf 7986667575) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588751548590) (lf 69825364418639)) (node (node (lf 6641530511650192507012) (lf 70927023726655) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460905) (lf 126456722931776) (lf 12953460905) (lf 12953460905)) (lf 8412634141899923931268) (lf 125909316706469)) (node (node (lf 2214830101) (lf 3293455) (lf 2214830101) (lf 2214830101)) (lf 66524279136309) (lf 7315628109) (lf 1925227)) (node (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311931) (lf 52232775720983) (lf 140203773452495))) (node (node (node (lf 253969) (lf 17181909176) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691389105) (lf 140202699612319)) (node (node (lf 100615985488019) (lf 1153061709118423230) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 128657222615126) (lf 12282388627) (lf 12282388627)) (lf 127008023060679) (lf 4353927054535982596134)) (node (node (lf 6375612447) (lf 3277119) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 14966989007) (lf 1941613)) (node (node (lf 8412526040113757855876) (lf 12886007872) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 122060220711062) (lf 17248919761)))) (node (node (node (node (lf 1335431) (lf 974899) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 10201735192) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956087) (lf 9224362949183415074970)) (node (node (lf 1450129) (lf 17114816699) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 4765294659) (lf 6913040483)) (node (node (lf 88520954912905) (lf 17249050873) (lf 88520954912905) (lf 88520954912905)) (node (lf 828761849185206420) (lf 138554169589866) (lf 828761849185206420) (lf 828761849185206420)) (lf 110514274869385) (lf 66527500755017)) (node (node (lf 10805829789) (lf 3342721) (lf 10805829789) (lf 10805829789)) (lf 136901614182553) (lf 1712329) (lf 16980484301))) (node (node (node (lf 73735) (lf 8389566565) (lf 73735) (lf 73735)) (node (lf 3837174995301750308872) (lf 15301640209) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691372703) (lf 2072797)) (node (node (lf 29139004497941) (lf 139105067180253) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (lf 55530505183301) (lf 59930430972003)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841239) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 11476983971) (lf 14362386518) (lf 11476983971) (lf 11476983971)) (lf 105015911276699) (lf 14832787653) (lf 16040943823))) (node (node (node (lf 368657) (lf 70926621139001) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (lf 9371806279240076607646) (lf 14967070927)) (node (node (lf 30238650343447) (lf 4686022498755334094910) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 139650862661696) (lf 3959857203) (lf 3959857203)) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 10537361557) (lf 3227927) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 15906480331) (lf 131407546245291)) (node (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977645) (lf 4353854988144777773126) (lf 17248936173))) (node (node (node (lf 1302673) (lf 8523849851) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 141300197744817) (lf 14967087313)) (node (node (lf 6715326495144419672198) (lf 70927023841401) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (lf 127008023109831) (lf 128108608643271)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (lf 136901614297269) (lf 16040714443) (lf 68726792478765)) (node (node (lf 30239724216359) (lf 14362402902) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 66526426882073) (lf 17248886961)))) (node (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 12080783412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34638576148511) (lf 68725718605853)) (node (node (lf 10134659219) (lf 9372081034554964132026) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 105565330604086) (lf 7449600047) (lf 7449600047)) (lf 13624713411) (lf 6913024035)) (node (node (lf 720660063086346376) (lf 17249050817) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638441930791) (lf 139654889193596) (lf 34638441930791) (lf 34638441930791)) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 1089553) (lf 106113677893785) (lf 106113677893785)) (lf 9150418326558640242840) (lf 5839151123) (lf 9298226494919463764140))) (node (node (node (lf 1122439) (lf 8121147495) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 15704342545) (lf 97318121824393) (lf 97318121824393)) (lf 105015911309487) (lf 16980353229)) (node (node (lf 10268876947) (lf 139104127525053) (lf 10268876947) (lf 10268876947)) (node (lf 106114751783085) (lf 128655343566906) (lf 106114751783085) (lf 106114751783085)) (lf 125907571876035) (lf 4280131071041755430980)) (node (node (lf 120407194820755) (lf 3244301) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530070) (lf 129207314800843) (lf 136904835899593)) (node (node (lf 8338730055520019054755) (lf 15301910628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7010609527555859234970) (lf 14765670596) (lf 16040911023))) (node (node (node (lf 1417361) (lf 4722911483303528562744) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 125354526933016) (lf 102815948431523) (lf 102815948431523)) (lf 4722659250934311747632) (lf 17114587351)) (node (node (lf 47832447049751) (lf 141304358887615) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 126457259802696) (lf 3691405347) (lf 3691405347)) (lf 56630687883331) (lf 1062975421309026468)) (node (node (lf 12684894365) (lf 3309861) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 14832738501) (lf 131407411765419)) (node (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 4353854987594686316566) (lf 16040927441))) (node (node (node (lf 1433735) (lf 8523833451) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (lf 141300197728441) (lf 14966988961)) (node (node (lf 1253401) (lf 1729453183866994752) (lf 1253401) (lf 1253401)) (node (lf 4279896855820162596884) (lf 138553095848026) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 8486466157489772093574) (lf 131407143526599)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 8781650092566125297862) (lf 15906726117)) (node (node (lf 56628540203047) (lf 15301927012) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971885) (lf 52233044189267) (lf 1153052362330144944)))) (node (node (node (node (lf 172037) (lf 2056371) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 12483436602) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 16980353243)) (node (node (lf 10403111059) (lf 70926889492541) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 125356540198966) (lf 16040468655) (lf 16040468655)) (lf 14161600707) (lf 15369789603)) (node (node (lf 828750302635262088) (lf 17249018049) (lf 828750302635262088) (lf 828750302635262088)) (lf 4353683833214512447510) (lf 1044945627757707400) (lf 136904835916005)) (node (node (lf 7084274890716363292816) (lf 12080685108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4501284810151336230954) (lf 1794259) (lf 61030076833839))) (node (node (node (lf 1122313) (lf 8523800663) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 16912449553) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866527) (lf 69825364451415)) (node (node (lf 99516339658901) (lf 1139548160517701820) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460911) (lf 109964048269376) (lf 12953460911) (lf 12953460911)) (lf 13758963909) (lf 4280131069392286416932)) (node (node (lf 981871590655615122) (lf 3162383) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 1053962173398221003) (lf 16712016041)) (node (node (lf 55528894275619) (lf 15704563818) (lf 55528894275619) (lf 55528894275619)) (lf 9224218816401005428890) (lf 120960373522580) (lf 131407411994831))) (node (node (node (lf 1417373) (lf 4722911482203211497528) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 138548666662936) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421881) (lf 122610245099727)) (node (node (lf 118207768879251) (lf 140204578693311) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 139651399532616) (lf 12148170915) (lf 12148170915)) (lf 118210990497987) (lf 61029942616103)) (node (node (lf 14832607389) (lf 3309863) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 6375989319) (lf 8781713157805590528170)) (node (node (lf 6641602578041397330052) (lf 12214919222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187741) (lf 122609976533143) (lf 16040730801))) (node (node (node (lf 1695919) (lf 8255266875) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 106115288670369) (lf 17248788641)) (node (node (lf 2066179465188917542920) (lf 17249067261) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 103915996995733) (lf 136354743648356) (lf 103915996995733) (lf 103915996995733)) (lf 40136939708425) (lf 1071984270166999206)) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (lf 106115288703129) (lf 14027448525) (lf 139104127639781)) (node (node (lf 96218610196643) (lf 15704580202) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697948) (lf 121510733373595) (lf 1153051262549885104))))) (node (node (node (node (node (lf 1335429) (lf 958515) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 17046683655) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244535) (lf 8191345281055680184474)) (node (node (lf 663569) (lf 16980598971) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933327044768) (lf 140752388227232)) (node (node (lf 84122774184073) (lf 2105599) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (lf 3837319128084159971336) (lf 66527500755045)) (node (node (lf 35736342732825) (lf 3211649) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 14027432137) (lf 16980484325))) (node (node (node (lf 1351813) (lf 8389599349) (lf 1351813) (lf 1351813)) (node (lf 3837138962656239321096) (lf 14362001425) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691405471) (lf 139103053766861)) (node (node (lf 7748434236364146507923) (lf 4722929499900524331068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 139650191573046) (lf 16040452263) (lf 16040452263)) (lf 1613893) (lf 15772442787)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091735) (lf 120410416455883) (lf 15638257833)) (node (node (lf 11476967587) (lf 12885426181) (lf 11476967587) (lf 11476967587)) (lf 103916399648923) (lf 14430134419) (lf 13503516619794991923246))) (node (node (node (lf 7379382255801213173892) (lf 2039929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548574) (lf 69825364418591)) (node (node (lf 1237015) (lf 4722938507100450308190) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 128655746220096) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1630279) (lf 130307766132933)) (node (node (lf 4093911069) (lf 3326223) (lf 4093911069) (lf 4093911069)) (lf 35737953558569) (lf 14027432139) (lf 61030211084363)) (node (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 33539064504365) (lf 48934106488855) (lf 140203773452463))) (node (node (node (lf 385041) (lf 16712007864) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 105564391079976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691389089) (lf 140202699579599)) (node (node (lf 118208171532435) (lf 1153061708313116862) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (lf 118211393151171) (lf 4353900032388126785574)) (node (node (lf 6375596055) (lf 3350935) (lf 6375596055) (lf 6375596055)) (lf 106115288719541) (lf 16040730831) (lf 68726792478821)) (node (node (lf 1368103) (lf 13422362631) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 999917328870719638) (lf 17248919729)))) (node (node (node (node (lf 1597575) (lf 1007667) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 11274616849) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956079) (lf 9224371956382669815962)) (node (node (lf 1712273) (lf 16846250203) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 5570601027) (lf 7181475939)) (node (node (lf 101715631349909) (lf 17249050873) (lf 101715631349909) (lf 101715631349909)) (node (lf 846776247694688404) (lf 139653681234026) (lf 846776247694688404) (lf 846776247694688404)) (lf 128107132035271) (lf 66527500754985)) (node (node (lf 106113677910169) (lf 1105925) (lf 106113677910169) (lf 106113677910169)) (lf 7084382990303170461848) (lf 1728595) (lf 16980484269))) (node (node (node (lf 188423) (lf 8389566517) (lf 188423) (lf 188423)) (node (lf 92919941079177) (lf 15302008932) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117047) (lf 1810589)) (node (node (lf 10182728842672787832836) (lf 139105067180221) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737416605737) (lf 119859250413626) (lf 35737416605737) (lf 35737416605737)) (lf 11953940561512800755716) (lf 57731139264549)) (node (node (lf 120407060603027) (lf 3293449) (lf 120407060603027) (lf 120407060603027)) (lf 100617327796375) (lf 129207314784459) (lf 16712016101)) (node (node (lf 12013854883) (lf 14630469637) (lf 12013854883) (lf 12013854883)) (lf 105015911211163) (lf 14832787605) (lf 16040943791))) (node (node (node (lf 630801) (lf 70926621024345) (lf 630801) (lf 630801)) (node (lf 96218878664867) (lf 109961363914776) (lf 96218878664867) (lf 96218878664867)) (lf 1581121) (lf 17114587355)) (node (node (lf 47830836387863) (lf 141304358985951) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 117661166649416) (lf 3557187619) (lf 3557187619)) (lf 56630151028807) (lf 1062977070778040516)) (node (node (lf 12684861595) (lf 3178785) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 14027432133) (lf 130307900137643)) (node (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311925) (lf 4353854988144777773078) (lf 16040960209))) (node (node (node (lf 1433745) (lf 8389615723) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 141300197744801) (lf 17248805085)) (node (node (lf 7895918115861830975622) (lf 70927023841345) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2213861519564692815892) (lf 126458467762266) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 7896134315035445444742) (lf 131407277777095)) (node (node (lf 10805829783) (lf 3178841) (lf 10805829783) (lf 10805829783)) (lf 106115288719529) (lf 14966972615) (lf 68726792429645)) (node (node (lf 56628003282983) (lf 14630469639) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 66526426767385) (lf 15638077617)))) (node (node (node (node (lf 873787397950718084) (lf 4501537042519412064306) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 12214255633) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 1567303803656044572)) (node (node (lf 10403094675) (lf 2072701) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (lf 14161584323) (lf 15504023779)) (node (node (lf 828750302635278484) (lf 17249050817) (lf 828750302635278484) (lf 828750302635278484)) (lf 31339772698647) (lf 1044949476249747652) (lf 57731139051561)) (node (node (lf 10805813401) (lf 1187973) (lf 10805813401) (lf 10805813401)) (lf 9150449853405433495704) (lf 6107586627) (lf 1957999))) (node (node (node (lf 1237127) (lf 8121147479) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 15704662122) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 16980353181)) (node (node (lf 99516339626131) (lf 1153060609606910172) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 136351925076026) (lf 11879702701) (lf 11879702701)) (lf 13758931139) (lf 4280131071041755430948)) (node (node (lf 120409073901723) (lf 3260685) (lf 120409073901723) (lf 120409073901723)) (lf 828762948696850582) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 9224227824150620029098) (lf 120960373522580) (lf 17114718415))) (node (node (node (lf 1679505) (lf 4722911483303528431672) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 126454038577176) (lf 129204227498147) (lf 129204227498147)) (lf 4722659250934311747616) (lf 14967038111)) (node (node (lf 84023517438318590189256710) (lf 141304358756543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 128656283091016) (lf 3691405331) (lf 3691405331)) (lf 56630687948871) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3162407) (lf 14832378013) (lf 14832378013)) (lf 66524816023605) (lf 15906480325) (lf 129207851638955)) (node (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 122609976631495) (lf 16040927409))) (node (node (node (lf 1695879) (lf 8523833435) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 138549740404776) (lf 12684992683) (lf 12684992683)) (lf 106115557105825) (lf 17248805025)) (node (node (lf 48930482233367) (lf 1729453183866961984) (lf 48930482233367) (lf 48930482233367)) (node (lf 4279914870218672078868) (lf 139652607492186) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 8486466157489704943750) (lf 127008828350631)) (node (node (lf 12819095707) (lf 3342701) (lf 12819095707) (lf 12819095707)) (lf 136901614297257) (lf 1712209) (lf 16980484331)) (node (node (lf 88858040197222780681601030) (lf 15435874311) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971869) (lf 4501428942933745877018) (lf 1071986469257216176)))) (node (node (node (node (lf 303109) (lf 1859795) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 12885426193) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 14832853149)) (node (node (lf 12013723795) (lf 68726792364093) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (lf 15235342531) (lf 15772475619)) (node (node (lf 1269787) (lf 2105537) (lf 1269787) (lf 1269787)) (lf 4353710855362368028694) (lf 1044949476249747592) (lf 128108608659657)) (node (node (lf 1335331) (lf 12214255621) (lf 1335331) (lf 1335331)) (lf 4501284810151336230938) (lf 1728707) (lf 69826438324303))) (node (node (node (lf 40134926082057) (lf 8523800631) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 16912621692) (lf 101716705222793) (lf 101716705222793)) (lf 140200551833775) (lf 52232909938719)) (node (node (lf 10537345173) (lf 1153060608667254972) (lf 10537345173) (lf 10537345173)) (node (lf 106114751766697) (lf 117660629778496) (lf 106114751766697) (lf 106114751766697)) (lf 125907840344261) (lf 4280131071041755185188)) (node (node (lf 981886983952629915) (lf 3211535) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558581) (lf 1053962173263995074) (lf 15638012073)) (node (node (lf 29140078370853) (lf 16643981317) (lf 29140078370853) (lf 29140078370853)) (lf 9224227823600260169882) (lf 14765555860) (lf 131407411994799))) (node (node (node (lf 1679517) (lf 141303956185273) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 139648178307096) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421873) (lf 140202699612375)) (node (node (lf 100615985504407) (lf 140203773386943) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (lf 127007083520195) (lf 57731273252903)) (node (node (lf 8117414157133615939732) (lf 3178801) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 7449862223) (lf 9224444023324234301610)) (node (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472891) (lf 122060220809414) (lf 17248919785))) (node (node (node (lf 927837191354318982) (lf 8255135803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 105565196386356) (lf 15906250925) (lf 15906250925)) (lf 7121298999747529801888) (lf 140752388325584)) (node (node (lf 3246879172297385738248) (lf 141304359002305) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 99517816152213) (lf 138553766936676) (lf 99517816152213) (lf 99517816152213)) (lf 48933166964745) (lf 1044962122311188646)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 136902151184565) (lf 14027448525) (lf 130307900350669)) (node (node (lf 100616656707747) (lf 16643981319) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401632412) (lf 138003542139035) (lf 974965))))) (node (node (node (node (node (lf 1597573) (lf 1007735) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 17046757502) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244511) (lf 9224371956933029675162)) (node (node (lf 1187977) (lf 17114816747) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 9445602263833815416992) (lf 140752254009504)) (node (node (lf 101715094462613) (lf 17249067201) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163571364) (lf 139653412798566) (lf 846777897163571364) (lf 846777897163571364)) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 10625473221738958618640) (lf 3244417) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136902151184553) (lf 14027432137) (lf 15906676941))) (node (node (node (lf 1613957) (lf 8121131109) (lf 1613957) (lf 1613957)) (node (lf 3837174991453258285064) (lf 14362484822) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200686117051) (lf 139103053766813)) (node (node (lf 1220629) (lf 4612235521360850026556) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 55530236715075) (lf 8634112179769926238370)) (node (node (lf 102815008792731) (lf 3227907) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 129206509478091) (lf 136904835915977)) (node (node (lf 12013838499) (lf 12885991488) (lf 12013838499) (lf 12013838499)) (lf 103916399583387) (lf 14698569923) (lf 16040943847))) (node (node (node (lf 7379454313395251101828) (lf 70926621139049) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 100065759117336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751483038) (lf 12913148743045081579550)) (node (node (lf 30238247673875) (lf 4722938507100450308158) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (lf 47833655337027) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3227925) (lf 6241361941) (lf 6241361941)) (lf 35737953558553) (lf 13758980293) (lf 61030211084331)) (node (node (lf 95119098552483) (lf 17046741118) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 52232641470535) (lf 9372022478413690945710))) (node (node (node (lf 647185) (lf 140754200363192) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 109962437656616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744825) (lf 140202699579551)) (node (node (lf 118209782145171) (lf 1148555359906676926) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (lf 127007486173379) (lf 4353927054535982366758)) (node (node (lf 6375858207) (lf 3342661) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 13893198023) (lf 59930565189677)) (node (node (lf 30239321546787) (lf 13422878792) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 66526426882121) (lf 15906513073)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 11275477032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956063) (lf 1810525)) (node (node (lf 1543675923) (lf 16846250171) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 139650057355316) (lf 4228243495) (lf 4228243495)) (lf 3615931174303144902723) (lf 6778806339)) (node (node (lf 101715094446217) (lf 141304224751809) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163456660) (lf 138555109113976) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912455614601) (lf 57731273269289)) (node (node (lf 10805829785) (lf 1089543) (lf 10805829785) (lf 10805829785)) (lf 9150449853405433594024) (lf 6107619411) (lf 139104127590605))) (node (node (node (lf 319495) (lf 7852564533) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 15435874321) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117039) (lf 16980353229)) (node (node (lf 86321931657363) (lf 139105067049149) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 125356808634426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 112713432342723) (lf 59930430971941)) (node (node (lf 120409073885339) (lf 3178765) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 120410416439491) (lf 15638241481)) (node (node (lf 15235080355) (lf 14630821978) (lf 15235080355) (lf 15235080355)) (lf 138001528610971) (lf 14161584277) (lf 17114718439))) (node (node (node (lf 368669) (lf 66527500640313) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 117657945423896) (lf 102816082665643) (lf 102816082665643)) (lf 70922862469153) (lf 14967070879)) (node (node (lf 47832447000599) (lf 141304358985919) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 119860189937736) (lf 3557187603) (lf 3557187603)) (lf 56630687899719) (lf 1062977070778040484)) (node (node (lf 14832345243) (lf 3178789) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 14832771277) (lf 131407411962059)) (node (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311917) (lf 4353827965996922093590) (lf 16040960177))) (node (node (node (lf 1695889) (lf 8389615707) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 126455112319016) (lf 4094009381) (lf 4094009381)) (lf 106115557171377) (lf 14967087265)) (node (node (lf 7896026205551489900678) (lf 70927023808577) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4279914871868140961828) (lf 128657491050586) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 8486430125394151096454) (lf 131407277777063)) (node (node (lf 12819112095) (lf 3277149) (lf 12819112095) (lf 12819112095)) (lf 106115288719513) (lf 16040714439) (lf 68726792429613)) (node (node (lf 56628540153895) (lf 14630838362) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472877) (lf 1549287205854838808) (lf 17248690353)))) (node (node (node (node (lf 1089541) (lf 2056419) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 12215001142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 1810651)) (node (node (lf 12013707411) (lf 70926889558125) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (lf 15235326147) (lf 15772459235)) (node (node (lf 828746454143238280) (lf 2105593) (lf 828746454143238280) (lf 828746454143238280)) (lf 4353710855362368127014) (lf 936859236700815496) (lf 66527500509225)) (node (node (lf 12953329821) (lf 10201636888) (lf 12953329821) (lf 12953329821)) (lf 9150449853405299277976) (lf 6107586579) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 8121147447) (lf 1368199) (lf 1368199)) (node (lf 101716168335497) (lf 16643981329) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866551) (lf 1826911)) (node (node (lf 10537312403) (lf 1153060609606910140) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783081) (lf 138550948364346) (lf 106114751783081) (lf 106114751783081)) (lf 125907840311491) (lf 3984965149814424109092)) (node (node (lf 120409073868947) (lf 3293453) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 29139809902627) (lf 15436128358) (lf 29139809902627) (lf 29139809902627)) (lf 9224227824150620029082) (lf 14765670548) (lf 17114718383))) (node (node (node (lf 1286277) (lf 4464643554372395663416) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 128653061865496) (lf 129205167038635) (lf 129205167038635)) (lf 4722659250934043246624) (lf 17114587343)) (node (node (lf 87421443301523) (lf 140204578824415) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282405043) (lf 136352864600136) (lf 12282405043) (lf 12282405043)) (lf 98530627489893313900199942) (lf 1892455)) (node (node (lf 12684861589) (lf 3211559) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 15906611405) (lf 9224444023324234498250)) (node (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187765) (lf 122609976631447) (lf 17248936145))) (node (node (node (lf 1433759) (lf 8523833403) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (lf 141300197728433) (lf 17248788689)) (node (node (lf 31337759301641) (lf 141304359002361) (lf 31337759301641) (lf 31337759301641)) (node (lf 4279914871868140847124) (lf 126459138850916) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 1646665) (lf 131407143297191)) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (lf 136901614297241) (lf 1513254010252525584) (lf 15906726093)) (node (node (lf 88859811084653856798556166) (lf 15436144742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084401006900703232156) (lf 4501428942933745811482) (lf 1153052362329948336)))) (node (node (node (node (lf 565253) (lf 1859763) (lf 565253) (lf 565253)) (node (lf 57727649128487) (lf 12886089792) (lf 57727649128487) (lf 57727649128487)) (lf 96111964126363120197550110) (lf 14832853197)) (node (node (lf 14161207443) (lf 4722929499901061333084) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (lf 14161633475) (lf 15504007363)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (lf 4353710854812276670486) (lf 1044949476249731208) (lf 128108608659625)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 1728659) (lf 69826438324271))) (node (node (node (lf 79791760533807327459983364) (lf 7986798679) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833759) (lf 69825364451407)) (node (node (lf 12147957909) (lf 2089087) (lf 12147957909) (lf 12147957909)) (node (lf 11879686313) (lf 119859653066816) (lf 11879686313) (lf 11879686313)) (lf 15369576645) (lf 128108474425541)) (node (node (lf 981886983952621714) (lf 3244303) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813353) (lf 1053962173398212802) (lf 136904835670185)) (node (node (lf 55528357437477) (lf 16644087928) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 1761367) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 17181909224) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421857) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 1153061709118554334) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 125358687682646) (lf 12550856883) (lf 12550856883)) (lf 118211393167559) (lf 61029808365607)) (node (node (lf 1302559) (lf 3244337) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 14027448523) (lf 9224435015574619766954)) (node (node (lf 8412526037914533249156) (lf 12483354682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665325) (lf 122060220809366) (lf 15906709713))) (node (node (node (lf 139273) (lf 17114833147) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 109963242962996) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595545776) (lf 122060556337312)) (node (node (lf 3246879176145877778440) (lf 17249067257) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 103916265447589) (lf 139653278580836) (lf 103916265447589) (lf 103916265447589)) (lf 57729259986953) (lf 1071984270166769830)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101716973658265) (lf 14027448521) (lf 130307900350637)) (node (node (lf 127004935774371) (lf 16644104312) (lf 127004935774371) (lf 127004935774371)) (lf 9298010295745849426076) (lf 122610245066907) (lf 1007733))))))
set_option maxRecDepth 524288 in
private def p2453518 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x344616483189a1f21cc3cb840b16ed343605582f09a170f0422a4d099066215a683c1e50dc534161aa82cb07822d02497c92f00a1340e1df88a29a030f244514921848e081450b491f9242247a67fc4cf0b9533f6216848499f7022c0448bf1143e227c45388eb077e0f245208483084e286a5f8c3cd11e2228a4bcc88d0b422fc24a1c0690f4a250c4b8897887f71d9435943f987f6016c1fc4cf983460c9c1854cf78b36181a5f2c91319ee2f043c58be499ef22e445b8cf58c6a312a626c589189933ce04e80ea99e30db4677c205048d2f061f88bc099db15442a686cc99d71ecc10486fa99d30db41984ce599ca339e317878f116933965f68ce099c7065c318868099c322d445b86311781337e46f88e308622dca64dc4eb193533762ab80610c621e4a66dc01309d21be437e87b3041d33663d987f899af1c0c012802713521c3c38a89b71366335634a86d099a7334c3c6878b0c4e01841f888b899a722d445b83ef0c4d33465a68ad30e2a29ba5a6c7070e12299a313c6271699333e2178ccd8f6e2392665c7b50b021fe2664c38503320462663c3ed0611331627086f8998720742dc4cc18f5e1be265fc717197b0d7c42c4cbb8ca219f265cc35f10a532de39186fa996b07941134bd383322f4a627c5e7189d32ce2f38c00996321d44644c2782aa155c6134caf858611fa656c4b30da132ae3fd829b0fe132a615e8248994f07f419a4ca590420cca651c70b10a1328643b88c8993f194464ec4df0bc5326e3d886f8993320a44294c978df63256381885299271e544624c91906e214a647c71710b132360f28316991726e43b289b0991309fc0304c878e26214a642c38310c5320e205831692c71ea45b84941907a102c464441f80d2107c4a0897712c532060eb87310d9d31fe20488c898fb133c3704c7b8b162e8a63cc35b181931de0eb87310d2e1dcc3674c7586f2301a639c37917a531c616c83d7060d30561bc82c308f925ce1a78c14928b25cc495c06912562512637c3c907392e364168b8c98db207c3ac4c6b88062322614c5a1185131a624884ee98bb20e462e4c6787c622ea632c78700c1318e386885298c30fb445c4c5f9062232262ec7a11189316e477883110a531663b987f498af194c4714c55879a1152629c4bf0d9931463c5878d02a20182627c83510a131363c387fa98971e2c6134c49885a2f6a623c68b0dc1311626786bd8d161b9235bc6b710021af2601c4211805310e10286fa988320ec4644c3f8ade1fe261ec66518771f0c46f4c3989c61be261bc7a3118d30d6151807c98671c8442f4c318c7e1e744654c2f86d6218a616c37d10c530ae31b88c4985319242ef4c278f1a0182612c73910bd308e25f86d098431e5c3744c1f8c52307625d85b298370b4418b4c198e7e2eea60bc83711e2303a60ac837181d304e0be8448982323242ae88c6981f209442a4c0d90522152605c523094530261f683650901301e1618484980b0f8c1db4c0385be0cca600c83510a92ffe18286d297fb18ec4644bfb8b061fda5fcc5b3103222d25fbc4c100c12fd616b836b06652fce1e188a297e3196c299860c97df12d42d94bed8f2201825f5c1a504c52fa63d788e097cf13a42f24be58c6622d25f1c91b10bd2f8648086530d0a177c2f185a30ac2217c28684ee97bf0df44304bdd8c6e177a5edc2d706ca0cca5ecc59917af194c2ef4bd58e1a089a5e9c2c3090d2f463ca86fa9793166c5e44bcf90520bca5e6c5350c192f2e00e801b05d92f2630b8606978f0e1c5e2c2c3048d2f0e31b88ca97830fbc0304bbf85ae0d9c19a4bbd921e218a5ddc38110c92ee64778858976f16645dac4bf0c5616ca5d9c37903ae09025d8c82710ad2ebe41386b8975b13343704bab8b061a0a4acc97d12b10bde1b8886085db0bb440282f697531ff440582f2974f138c5cd4ba58e5e2e8e25f851e97431dec44088b6973f138c37e4b9d907e163c31c84d50b952e6e2cc85e0973324243298684972f0b5c1b58334972b1c845c9c91710bd2e464148856971f1e643704b8d85960f241774b8b91d6214a5c4c68b0d692e1e4808862970b02e42db4b8387d201825b4c54916d12e062cc85de96ff1b4436785550f1201825b9c56f16e52df63e2856f00f92dee12f876096f323ac5bbc831118d2dd63b28b6c96e70a9c03e4b7191fe237a5b7c6a100292db641683cd11da22825b5c1ef0dc52da62a588b496cf20841d2860696cb1a844114b638d36208a5b0c7b511f2237a5afc1f103e62cd659a800096bb0d244294b5b814e0bca5acc3b702fa181a5abc1370c0d2d56067831896a707bc18b4b51819e17325a7c69d10452d36312806096970f9c3c04b498eb21d84141854b00c124f615181b2926324f4492c051124a24c248fc91f00012d1e35185350ebd2d160008051123e25fc49747818f061e040304b4385b20f5c1db4b4190520bba59fc81f164d2cf641e8415118d2cee1e688a09673138c2ee4b37907e1b8259ac0691246260449e4b33927a01a2597c11d165d2cc64788852965f029c0524b2d85a2205242dc49709261d5a42cc85b0ffa2162595c1ff0df92ca607085e0964f081437e4b25897216e2591c1c906152c8605f85b8963f0d545494b1d95262c6e1af8a6096332a542f38a96962f2c54549835514f12c561a1834914f9) (ReplayFast.packedGroup 6 0x2340448685147a272c03785dd123a287c6a98ddf1b7e13ba6efc82509b6288c3858b8a9b13166404680890d0a28f42ee84e31446377c50987191b11377e04680890d0a23a46c18ddd923a287a6c4c695147a28e441288e9123a287c6a98d89141e1c5c5c54d8983ae36243674ddb88c20c1a6ecc08d0112245c3424dd788160c626eac795118d374e20183309ba30b646e7c6971b9b223c4114dcb914a0234044868511d228f43078dcb148220c441c883d147228c450b891b0e36287c432836b1b06284a6e5c8a5011a02246e4c9050d09371e2f688589b83229404680890d0a289c6e08835107628e44808a409b83229404680890d0a37046e2c90514813706452808d01121a146e1862b114a02340448685145228f44378a270b1e18ec6e28dbf144623a446287951b8137164128dc3922e28e26e0c5e710a2172c381870b098a28c434a86f89b7f1cbc5d14dbd811a02243424ba3811a021c5d14dbb90fe237a6dcc90d10bd2fce5f98a129b6f23ec3424db592221a126d9c785011a022c485872d0ff536c625f8a229b5f16642ee4dad8d2a075c38f86d09b5710244634da985960bc26d3c68d0d6924fe49f80689b4b133c2e74da38e321b326a6c08d01161c0c6a64d9f8f2a1fda6cbc7971189362e20a88c89afb209c35a492186c624845074d518b322ce2680cd011461351e28b8a229a031a545164cfb90da228a64ac60f11513116437889e982f21c46804bf386920d846a88a171416036405f8d46914b19b44524a1b8692305a454c87117e5229667d862b147a35f464a8a270c1e229450f8a1b142e311451c885f0e5a28b441588a90c5628f41e68c2f1425311651e808d011620946cb87a9146a21b46c588251889365e412808d01161fe4622c703106a214442985e706be369250dc60f192a289c6be862b19f628f4046808b143628e46228da70ff1311651e87a91b4e28f451a886d104a365a50dca1b0f2a1ebc6cf8a31188a283c6d0c73b10bd311642181ef10be1c0c3714a1b908602340458c450ff1229651e808d011602246d18da1090a121c46e8427077e1fdc50d876310e222926d3c7031086209442888530bce0d346d2ca230e7a283a6d0c33b06fa0dec6d04da3947a02340458a13105a368c46e84270fee286c3b188710792229a6d1ca13147a20b4045808909060efc454c08d0116228c454886d0ec628d43d487f69b4328e45058d9d904a36162f58c0099f718ac51e8d7d192a289c30788e91b0a28e44788825143e185c514886f1b3a0cec4128835011a022c6d08a1319f61d8c3fd87f70e061ea442b8a350bce1d94511872f1459368619d883506f60de45058a0f0bd6215c38b8d931445367e3d787a914621a4451a4d9d90de02340458089090a121c46e83bf0fee366e3b188a69b0b23a46c288629b3321b44534d8591d2217c64a8a271b0a20fc3908a309b2307041134d8591d2217c64a8a270c6e185c514858f188a285c1bb8a0b0e421ce45188a23099e17a42e54c458e061cec39087390e5a283c5188a23145a07bc6224d7d992a01bc03586170cd132563298a410c5628f46c28a17192a23a447588ed1472287c42f873b0e421ce461688630e061cb45078a311446284c19d8389145a07bc0e08a0b1a0700f41134c958cda340c64a8863147132563368d85142e35f4329862b147a29043078d911929340e3368d851afa194c3158a3d148218dc307833b1a0628e464ac825192a21ac6cbc08d0116362a681ca1710be340c3968a2c9a0720ac435808b011223244a08403143e340c2414d9585b20eda6c9c08d010e1c0c389851f097e28b26c8c089010e0cec1a1834f1b1f284c5058d8d817e046a6c2c653148218ac51e8d7d0c6e361451c88eb1b1a0cec6a98a1f0cda21ac045808918d612126c6c6530c5628f46c28a39104a2904475886b1afa183c046808b17161c0c3368d8b8ff636263b1889e9b0b36146c3c66d10c536163298a410c5628f4435860f06e20dac50f8a1311da360e1e68d81905a228a6bfc88f169d35f63298a41106220e451c8a310cda30ca6bdc6910dc135e616583c105dd35de16482ee9aeb07bc1114d7385be0ed26b8c40308ad35062628d409adf02e41864d538112021c19d834906c2354c50b4d6d81c22e6a6b5c70510a535a61c780bf0729359e41781c1171135960e086b89ac71d441de4d61811a022c48587210ff1357e3b186b29abb0b2440a4d5b83820bba6acc1c10d6d355e34588149aab03841b781189aa7282c070811899ff20fc67f4b6f9396265434f8b6e9aa30224043833b06c2353e08c8a0a9a9b1fe43fd87af0f0a28c43828a2c9a9707041794d4983820bb25a8c84316a1351e044808700d6272c07680f106d2046a6a2c86308b601b403583e3185e11026a1c7650d6935063ca86e09243022c043833b069e248269fc8171a7b082c3804d3b84161bf269cc8830c3622e269bc87f11f222da69ac87f11f222d2699c4cf1a631e5c3704d2f91162382696c2d1063134ae1b582d7060d34a61ae80fc9a4f209c419870510a134963cb86e29a470d942434d2186c6216268fc60f0b753466413886d1a3112ae25586b29a3b129c26385029a371d944534d1991e2345e3b288a09a2b07bc3724b2d90f62cb24c0c0cf01fd255e0008957124726044914931926201a2689c0cf0635)) (q (ReplayFast.packedGroup 6 0x524aac98d002901d603a8014806b00d400a405192ca01424a8c96512c100064b88000925b25c4496492992ee24a2493c97d124d252e4be8950928f25f44a5493992fa251a49ac97f12a9014649c8050926724cc0284929926a0142000c9290001249e493800096f71a944478b7a9d9b0d3c7664e71911e39c266dc00d19b52d7e0178b5e984f02246134e578072395a66fc03919bd334e4898cd296eb21b45ba4c6d911e31b2759c82d1d653b1e34b8ec69dff210c72c4cf985c233e25f8c82d17e1345e4158d169a1f23bc6874c218d2230825c5c8311715398644288b89cab00e472a4e4985c239826b3c36f1c91305e4168c16980b0b646024d4d8e12359a675c8f91a99338e4438de6999f241c6674b7d8d4233aa5b0c91519c515de01c8b7c81ab00b406a42b181060ac2157c083055d06260408188830f02040c340ad803602b20e2c01d038907de01781f683eb00bc0fa41f9805e07e226bc03109ad00fe43f8b608033006401f44ad810a15da00fc01f09592d9e40d8b669dfb221c5a74b6d90d62db25bcc86b16f13a661398e989df70df46384e7586f239d24b1c88712c531a601c8c6899e700d467944f5807213d2276c03909d913c601c84f089e700e427944ef807213ba023c033008d030e01180c2858b022c162419b8112066a021c03300850116019804496e700e45b940eb806a03aa076c03501d903be01a80ee842b00dc10a420f806e083a078c03501e1078e01281e2842700dc1094217806e085a108c03704212d1e4468b468987009c26141e1804a07820eec02503b9077e01281de83b700940ed4e1d8a8e387277cc73510c93b3641b8ecc9def17ac5a84ef585be39b2779c05f08013bc629986029ddf13ac3804eed83321a1a775c4cf0c76163c7084ee98eea22da773c88507ba309c2434ee58326121a771c5710ac61fe2770c7f30aca1fea76fc4031db13b76299869d0f761d5a76dc0410a393b6643588c69daf18dc33f4ed58082046a769c1d504913b4631d88c49d9f1d8c4504ecd8bd62152765c14909013b2612782a89d8f1df43ab85470d993b160bb83b69d8716243414c27916e309c45c4ec18eee1de4030493b84ae0ed2034c93b00d13afe29387569d7b09dc1314ebb8cae239275cc4cf1af53ade1ea88a29d6b0a4c14883169d6702ac1ea82f0828f051c1784eb1834a0ed249bc05112e224da757c63b1d5b163c2e54eab82b219fa754c7630da53a9e3f985510ff13a960cb84829d4721ac450492392460002636cc6d07693a8612e83b49d3f029c1784e9d8bd6215a74dc19909093a660d281e09d2f01040884e95835a06ac1da4e9380820462748c0410a3d3a3e13983b49d1b079418d4e8b908207c434986e29d13161433f4e879032177a742cc290bbe169409d4e8384be0ed2740c4db0bb9328e2f38ca29cff1cec4304e7d8e7e219273dc6510bb939e629884a29cef24742c587f89ceb075c6384e73897a1b32738c3bd076a05345a44c658f123192737c88d0eb139b610283309cd72cf44638e6988122a4a733ce67107a210c5744e67952e20ec5524e65906a20dc54b4e63960e20ec5704e6184160ce272fc59b0c4222e467b8603050605345b480609cbb200c3fe8e58888b05e40be8b808887111403b84429cb719144644d3b8d4234ea72cc0cf0bd2173a72bc4ed0ac215bc3fa4e55886a2dca729c62f0c620182728c47308c20cc2727c05d00be0fda726c17d088d392e41988271ad5392621580dd0665391e34888149c8b2acc1e18ac49c871a443714e4185a238fe20283169c7b072c3674e3b85a238e64208b529c6f00f42814e3590821b82719c72d10bd30d601b8c349c631edc21c88e09c570ae43db87f89a8b008c01385b897c323fc43f8d451c561ed43db87af1c6201f433388e302de05e45f04e31806a00e45cd4e2f8e5a1b52716c27b07ed38ae43f88ff1c53194c46f4db385960b245484d618b3216da6a2c87f11fe022c0468de31b6634d451687631c5223846b087f914621c0c39d8a0f1a8a359c5094d459bc6351445c4e2991fe1f2442f4e2782f21792712c58f1029388e345868d16012cb64218b2c9c43070435a493b92fe24ea70fc2cb1029387624985389c37008c0ab8c4a9c33029c07e4e178046009c2dd4e15904e2142709c2cb05dd384641f85ca91ef23dc6dd4e0f85922d52706c8ff10bd37f64368dfc9c1721ac44f4e09894a1aca6a3c08d010e13142678d469c0f0c0c3684e059122380e16f88229c0321dc59e4dff9206218a6fec765113d37ee48c8c329bf324646164df78eaa18326fac86b1b0537ce34587091ac9316662c8a2c9be302e41844def90e6231a6f6c755077937ae05081389bd31a546f24de78f72237a6f2c2d71045378e30b8d889bc30e1423e4ddf8c3636263158d889bb323e43d78dba9b7f163c6ab4d89914a023404486851b122fce48e8917143e28e41aa8d5317e53626452808d01121a1448b8a391b7e1c0c452808d01121a144748a29147a21bc6c48a2d1056183c3828a31113e372e046808b0ec61d943fa87a7146936fe452808d01121a146df8dc29b8307fc37d4dbf914a023404486851b1228b451e8dbf106237126dfc08d01121a14474882b10a53626452808d01121a146e2862b145228f44378dc1114a376430788a51b9636245188a390b32) (ReplayFast.packedGroup 6 0x41a624990678a8e130a832cf8110a5418e38e902c9987330c3685061814e16ea82fc5990b65417640e86d2a0b7166c310900c878f22041e35059894a140a82bc5470c15415625f85b8a0a731a42dc401b8036007417a505188123282827c2e305c2277a826c6891029412e1ab8d0d078a2492824cfb514b540f681e860292731dcc36640ad927202b2823c7190d2a1e14367504596121a3457d5043818a0c62820c2e1207f1a94411503d82ee182a81dc20d0e0140e61038330a06f052c04a80c2a06b052c2dd41478596051a819c71d187132960708ca51f650f1e3bd88ba828f0f1c0a34d0d85960f1c6864a078ede281a7d1c2d11f4540c638689e2a05f284c004800d00162722816c69518a540ae25f8cd492df16642dc49298d161c2435c46158c2a24a44b75029801625f2813c00b13a540965049023818a03fa810c72d05ed407e16087faa03b1e5c581501b81c20ccc5cd833705c20b8c2d98491006d40661b88862a02f16dc80ac60f182d404e25f86d4a023038408b500f8b3616da806c4bf0b6506de0db8b44a01712e42d950098ac21fc2803c64318b940163468a88a0071e547005001910622e445b87910c4d3ffe3918c389ffb1a5c3674ffb835609827fcc31911922f760628bdc9fef07941114ff5959610145524ff387820bc27f8cd4b15fd3fbe17082e3139d3fb60708fe89fd716847f3820b0bca196c7ec4fe989c617827f3c20b09d63f627f2c07f010608aa7f1c73310bd3f860f28d24878b0f140de8e129fbf1a9412a8e6e9fbb033c5214fdb82e2120a7ecc00d001200da7e9c6950ee63f4a7ebc6970efe1b4a7eac6951fa71c643674fd18382384a7e7c2f11f9b029c2db4fcb8f0222da72fc5691c39385e4418621117222d4141859b1c2e397c7e4815700c22da430580951e713f262cd86210b6d3f1e3d386f89f8b1c6c66a4fc381c204527e0c637018a2e027dfc597124d3ef67bf88529f7728bc4fa89309f731c5c5684fb786b2214a7dac5991f6703842ef4fb18e2e214a7d7c1b51a093eb636886cd0502076a7d5c0e106653ea60f78d249f4f2a946518aca9f4b0efc45e4fa3882a0c627d0c56f09d93e7e2ce84b90945105e20c841712613e7640f83329f371c844304f9990c60dc41bb8a4a9f2f0ddc4314f9586ae384a7c9c72710bd3e2e346881499c322047c586350c661e046704f9199462a62514ca29001a002400589709f1f0e244314f8d90ee21f457a4f8b910222d445c83f10f013e260f282289f0f0b841084f8596d2128c2aa855311693e0e1df8e129f033e041af835514bd3e06532835914f93dfe7bf834d06b229e27bfca5f068629827bec35910a933961e08ce49e6b21dc43a8aac9cd339a479a4f7b84a21d727bcc6650cce00327bbc5630ada14727bacf4b093a17827b9c4050786114a7b8c25f1ce13dbe06083eb06113db606785d09ed73dac5308363148d3dae1a7834d14853da654f876515353d9e4288831106e2a927b2c17702753d8e57f871314ed3d8663280611ebf13043694f5d85420a940d94f5b84121c027accafb13de2c227abc25f1d821d627aacec10ead3d4e03d85691ea31d8466982609e9f1c8c37c4f4d90e221b45594f4b807200d42f04f4982f603ba7a3c5e916a13d162b4853e9e8715b427a4f4190de21b45774d258d2220e46924f3f9e6a39a46c5883915393cf62048415152539a64648d8b1cd13cde79b8f3b961a1d9457f4f3982ee04e279bcb0d1e662bfa1fdce2307f53cd6553894115213cce34686b29b1720f46c54d1595fe29dc5838aa50d16210468a4f31804a008c1854f2f8d4a0b6c4114f2d8fa21f743ab4f2b90e221ac55c4f298b3a1a8c4114f2782f603b2792c4bb0a2d3c8e25885169e4305ec0784f1f8d3e1be278ec2db104606a41834f1b86120c3c16d81dc9e33021c0234f179e2e29841a38a429e2f0d741a28a469e2b29440678a989e2716e40ac85b29e230b742cf88229e1f039c1994f0d90de21c45564f0b84e21d62784c0bf02293a6600782dd1d313c1e1748035006e0cda782c039006e1c02610c1a518413c0e522837714f13c060e08b8c9dcf2a6c1bb8a529d3302e468bc30b061209fc0ee45f98b3614d429685f9098616ca672c2cb06a2356a66dc73310c9334e3ab82770ec1328e4208c04984309cc0ed4c0585a210141a28b52940f06fc5c44a0392263b9a4ffc833194527ee48a8ce493ef1a7c66d49f39106334a4f7c86d1a2d279e41c8c2093c720945c54015935600524efc9a713c5276e4cf89da93af270c4f349d3937e277a4e7c9c713ad26ee4dd89d2939726a44e749c99336272a4d7c997139126364db898c92ff26cc4bf497d933225f24bbc9a312ed25c64d7897093d72214602407d932a01f24b2c99512c925864c98960806700840194029931e00a24aac01712a926460128e98808f008402340438042010a022c0210089006603f802b003101f64c8807c801b003403e400b801601f2004c00900f900564f5801493c7278c00a49db93b600524f3ca030029277e4ff801493af281c00a49d393f600524e7c9e70029272e4eb80149393273c00a498d93ee00524bfc9f3002925f64e9801492ef277c00a497193de00524b2c9cb002925864e4801480e701cc00a407180e2005201cc039002900de01b8014806700cc00a40298052))) (q (q (ReplayFast.packedGroup 6 0x435644584370769374e0f28dd29f8f1a747e350d386d60cc266fccdf0bb943464818f8ea19f242462b50cd82e603aa864c319051e0c6a263c591098e173a85fc20506ea091280bc0a9059e0bc280ac3cd06a620ac17682ef015602a440882cd0d6a1ae43b6876f094e2d127a8c91920412fde2db85b902b62fda5c1cf6f17051b1e36386c90ab1270e40d881f1ea10f1625d905e808f002c006803480370e644e1889500360fe448e83c9082a100c45283c5202a3f440238aa0a02b0f141cc89c3112a006c1fc891d114a0f2420a84031536011e80b80472029405e1e283991386225400d90c907f10f161cc89c3112a006c1fc891d114a105420183c5202e2a840238a58a02f0f141cc89c3112a006c1fc891d082a100c80b8f19213a2a5485f8a4ca197066408d50bf86de0664242811b04f6055c1ff501b8e06278a80bc399112a406c1fc4ba58e5e2e9425f80210b7a1b543168c64878b270c80b83c49a1b18fc62e43c5937a305c43b83c911421d8c3078357059634345c683c505e206d40538fd5217e16da80bc0f30732270c44a801b07f221dc80b8f7d0bda17ac5668599079222541cc8c171142183c3b185b70b66055c06183ff012609fc2ef85e11faa19446345017923a22940798043079221dc60b88a10c1e1d8c80b501b923a22942c583c910ee305c450860f0ec61a1c0cc8043202d405652c8a531fa30d647e841058f4e1bea00dc9c307921024201801b20e63cf45638fd11582432c525901b174a405425f900d0b7a208408781050665432e20483c91fa22b0450f80f300862e9480dd09b1575006e48e89c30792102420a84030036432480d90cb1fa1432648e88a5138603cc02190c906ae3c0457d909b15a143262c583571e022bec4f18c0f0e061c342f5851d15ee138c56f4fb195ee365c57c401b923a270c20a840300363ec486490cb21362a848428a58a1970cec1ac848103322962864ca95210a2932863c023004e16f27d8c72f0b1624744528ba50042010c7d881990ff61a1c160862d0c52018200dc9c30036427e0118027213d43162c18cbaa1871784860c56d18d142e62f685e915c9405e48e88a50b161cbc28e86870ff61fc485c856f03220aec160800b03b5006e1ab89c30792100c1658eb3171a006c1e282f1036a029c7d88fd5202e42fe1ab83c910ee20742cc86cf0e06305c45089e30a8627f451b8b0315ca401c20b4fb1923a2294632862d1f6142ee2f68c0ea1733f543fd87f10d9e0aec2b786970f8d270e20484151386245c85c8aa320322b2285cd0b9081218ac1df8917210642ec79e8f9910be0d5c3968fd1158142f625285b2a177245c4528bc10b121a1c2388862a173245c452908320f618ac45e8c4b10be054485bc7df0d0d42ce2608da2a0c3129483050b18c762b7a023c19906de121413d83ff02b6055c343811b0b16011a856c5890d0d41de0cc836f0235406e5608a9b210a294a7d8c91d18ca065c8584c398582120a4e1c409082a100c4e189bf14722c3c5508ac7122218ac5f28819103616dc61c8bc107e21624343847103320ccc628c093018530e648888bd2166312a4e1c9c30c6e0d6420482cb18723f4462888530e2e1c3456c90ad160a18ec6a88ae698a30d6485c4c3986b2102420a8403190e0efc31b8359187228f457e8fb1216d30e6488862b210641ec452868118a222f24e1d07706b23f44204841508060b2c1cc8c392172270c5518ac9123a42ec52d819906de121413d83ff0c5a02f434386812036424c08a858301ba19a285dc3591fa22bf451e8fb181e6010c5d28fb115b142e6488862b2106229485c88191f9d42e645a8be50f0a2b0261cc3591fa2102420a8403187242dc31590b8a16f2a8c5648a5b123a421261cc3591fa221dc7be88530bd617b4381870d192630e285ac2c10fed2e962c58ba4a0f7244483d507786b20efc7be88530e061c5c3868713216a17c485b8c390bd641dc315862d1b12270c5828afd15b231948315077a0ee42e648888b92106229445e88190f0a312c2db80bd14a542de43b8c92987330e45828afd15ce40cc56c4c39922218ac45c88bd102e1e1457b8ad118722b7a85ad0a7215a244445c88bd110642ba859c1512163120c3f38686a15f1e1457550ad95e62bf48388ad8a0ef2c1457e907715b142ae40c90a9922222e2853c62b0c2e2bca80dc5992035428e50490a31429429648d8f8ea147246c7cb50a1923640627e1c19906de3f0a84fd0150b7942761ac909b8e2e278a84cc1990d01425e0a880c2a12b142424884c2a127166c30b85b6928b420c6704647928a191a71ac6910f2e38d2848c4990ace13b2837c5e920dd423e31484c293f722044fd877b1bc622d2846c24b0735422e32a86511fb14226015802f1b2227c25f6c78f17d9421e7f281c1145542160cc836f090136f60a8868693f727ec34b877b004a009c36948a5914a36f2841c023004e18ac2de48a5811202344528686a10318ac6b0507f833235527e5c8811f9541ee315907aa0fb00c401685ce845708ac1138289056127ee4408ba107e227ea83dc8b920f320642db5077897e1a5438e8cd51f5a068c37d50338d2a40ca83ac191090541ce1ac8351158d41c630b859b201941be26786e1101e172a836c72110c940e617090388d2707bc60d41e98d2607a4371506b8b66) (ReplayFast.packedGroup 6 0x454c47488b2a2a7001c0028003043e267c82689a7080a25dc20589c7111645f289dc003000e00144cf904d134e10144bb840b138e222c480917c843f41746cd899b133e44440118007000a000c012821f11d20c2c89d89bf070225f46199152a25b195c8965153a2a6263289dd05d043e41344d38007000a000c89f505d9b36266c888833b1e6122ce6cd899b2222009c0118007000a000c012830d2276209441389d71366431c6a288b320b944ee8888023004a366c4cd830b000e0014001885510a644ec4cc837f233326bc8cac5eb231144ee38991651365087e4cf8317043e46544df421f933e0c6418b8d9b133641344d391110046009418683bf08aa114c89d821f10b1465e00380050006209489e51959b36266c4cf91110046001c0028003004a0c2c1c0897d03de2e544db43cb87960bbc136c26d08a5464e3078df4a3231c9437d518f84ba0ef28c6c8791029462e2ad86e09b37000c00380051b3646268ac8014a30f0b2419e9042a30b0a9c224517da09a269c4cf911100ae001c00280030806101447188e112ee195c32c864d22f9460e12e84390779456e1e688ed08a506de0de81b6843f0aac0f28021004a1c0c10f82431331342e19e84051a15366e00380050006420c4eb90c70c2e25c44378d9b1a891ab635688529b37456c4cb85bf2306431c307904d134e0f34416899f05920cf40138007000a000c012881d17e226fc177838b12fa07044d98d9b0da5460e01180210006045c08d918182da03c28add16122b545ee4648c110c8d456e00380050006009c011917b12e2166c8ad517b800e0014001917b13a641344d3908313ae23c48bfc86f1b0545f67b2807d05420ef28bdd083209a269c0018005000e275c17580f30046431c307909312e221bc6c1904d11d245de431885f0e760e3283dc86310be1cd41c6504da0f626fc4cf904d138e009c0118007000a000c8a7891b0b72424c4d7858d0b3225c442f89ab0c761ce47a389a8a2eb246439c8866a17720b4450509f8e76449a83dd09f2222008c012907b13360f5c186507ba13e267c82689c7000e001400190bb12fa41ec4d9917522ee275a8bcc79d00d145de1a189e322cb009c01287030e1a45928bac007000a000c4be907b13660f744429173922a1e1445b507b800e0014001917313ae0f74011907aa2e71c4c1a189e2a2df20f420e831902ca232285dd04d138e45bc4cf9135135223ac1a1883d000e00140019171217626ba065c83d083a032c18c5171870a432a89ac73d004e008489a516fa13e001c002800313ae22141ee891322db18ac45c516b8b3616ea657c913195d335e01380210e0644d466b5169818a044a84fc003000a001c84f913ca2b316646a25155882a0b44883514f8712432a84fc9a3209a267c84f899b22aa453c4df5155933e413484f899b138e45544758825107a44440138023000e0014001802510a61c0c1858d4506f220744be86d10e2626ca84fc9c7000e0014001915913a623ac84f51618c1e431a8acc91b10c6001c0028003070e25f48ac8be30e5a3c044d950cb8046008486551598046008419d83412196265a826c99f2222008c0038005000600948b0916922da275c8ac840311b6109c217843100fa41344cd830b08b60c32826c003000e001433089710cca26ac2c788430ada268c43882d1105a45ac8b789bb209a3d4a8b7c2d1102a0c5c344869103ca1c044db5159920e45848ac4ef78b1e3bda8acd15911c145b68b0916911fa21fc470842f0862195c03e5169a2c245a28b5c343068226fc8688996a2d3241c6a291679032237a8b2ccd5136d458e4148343106e215a8b0d12322b2457e218890922bb1964471514fa222008c012914ea2b7185c2dd5159903235128a9c84103de454c18b515787da0c328aad11106760d0c8a85153a2220cec19f91519e62266a8a7c37d0615453621388e2a2970f5c1da414588ae0514229514991f636ea8a3c203056e0aa28a2c64d11c5450e1008429066d3ad620d8eb516ed450612e8758a27f23c489ed08313ad44ee0c080c50046008407a8113132d36ae43b8daaa27318ac4eb51378f4e3ffa893c021004a449a89ac58b0a3d44ce4148c86a26305f40bb83b8a25f195c01f512d8cb201f2895d12311bd44a6477883106aa3032893c2c30491449630788a2a2471edc3da807ca243210460d511f90820c5a7fcc83d1ff144761df82f0a23707bc42086e2a2330e2c4314cdf903620843298cdea22f008c0109010a22b0f341785113879a356a888c8211a89443e0018005000e0d041a989db2142277a886c7070d162cde2678b36a21715a43055109868e441e4218b54a20b20941b18c009b4f070c6d3477d8efe1df40305103817e0c22880c05d00b61e4a59dc82d167543fe41f85cea1eb20fc87a50fd8e72147a87dc4cf1dfd43e624d856109e9134e26984d5166943de1f983f500c1322645b88b50d9e056c64450f5899e43ce38786e49cbb133c72e50f187ca0f9c72980610aaa22d270bce170c4222e445a83e507ce155403050ef825e182a876c1950d0d43ae2c5851ca1d3124427a50e78b161a1a872c3cd05dd438e0e08a76a1c30edc13a83bc9d7b36541dd829f1d79437e0eb86cea1bb20ac1e683510382436e35a881105dd4366446859b2126185c81b86070bf2182a86bc1710335)) (q (ReplayFast.packedGroup 6 0xfb40388037006a01cc45982c30582263c4c9ce531179263e0018c4b0f0a077478d830702b2206c45c48b38006244c1f68a0308fe121c4598c271896206c0a88308916734dc45b881b066a112a10fc343192106fe001896519e906e634e87b90e0101f6184830d0702077202cc69d0e01009e001802680af173c2ad85cc804f24546704023837e06e45a24021885a005e1b68336800f162c391851e8007420c00140058676215a001c07d1366001400180070046275c02b89a711e226fc10f805906d627241ba897d03820ddc4d78993131e005c01089a90e2a4052010c0230006001400389d700ae269c47889bf004e008487e4059800a000c003802313ae015c4d388f1137e23b45c389c680af000c002800713ae008c474821f00ae271c4759019137d015e10f842d000600140038997116601f44d9913b139226644e9883500ae0cec1b6897d0e262e4202bc21f085a265c2df802311d2444402c805700060ccc89583ff090242140b680ec9333265c2df802311d2087c8888371229e0bdc84f833122ca0cca4cbc007000a000c8c448b38046087c0038005000622cc4cb899913a6266c00a911706de44fc4d3499b800e0014001899913a6008c84189d711e2268c4ef49999166265c01188e91f2e087a459c02311d2001c0028003116626fc8ac89ab10be17a439c89ca9167000c00280072329009621690ce8047087c003800500060094011899b11660dac1b4919913a522ce7988023804a22cc19d8023137e26647a889969333008c88789be80470cec10f80230042001c002800306aa0d641ad89df1332265c808899e916701f44d9882f000e001400190c70c1e420c4eb861712e221bc44f80250006001c002807d1366087c45981c1133244d44d490bf13a6179c2f68015132e0dcc8b850bf8e762e4a459c02522b226ac4d188b3134d268e10f8007000a000c48e901913a617ac4cb836f219522ce0018007000a431c45989bb2106275c4d19193138d268e85f8b8d134542fe3d4821f086e241469748b3a18e01f44d98007000a000c3b29138804b01f44d9821f000e001400188b3217e00944cb837706e645fa8cdc88f0d3a1ef48a04025843e42fc459807d1366001c0028003004a266c1b5836722fd44f63dc88e09a8b23e447040258006001c00280f32336009489e4cd782e603b2600c173027526de3e68682804b42fc6a289b705d611348ce807d136620bc4598007000a000c01289d318024622012c07d1366001c0028003004a25f466b90dca33b01f44d9821f000e001400187630eca26ec3d3869d233a467e3928c42a33b1a743d3821f00b2001c1cb91590e423f1c37d820d058a1fd42c58e56a337000c003800500fa26cc10f90bf1166277c1b8836d22ff274c4be871310b135168ce89a7217e087c0038005000635148cd836b1392166c4b89083218e275c307917ea1fb162c87e4ce5905e33928cdc07d1366001c00280032335467603e89b3217e087c003800500060dc48cdcd2713a5465e0748338a2fb0f5405582ec9e633cc44cd5171a22e087a8a9c58f22a54596002800301da01dc39082108d1f129c34786b8a2a718ec2e651518b061fc2896c70310b144ae10f9111086e222c697833111c60a9489650bfa17e449e48b886297fb21d45fe50bf800e000c00289d3000e000c0028f31217e4622891c87f11f2238a85fc07d136600140018007139220bc60088b3800e0014001833b217e274c79889c911660d544d348b38676001c0028003217e274c79889c906b226641ad88b2a17f0cec003800500063cc44e48f51135e0d5c1a98999213e277a7a8c21f004600847cb811b0cf6431a798d1111e61009610f8021004a1ca485f41638c0615c43ab416182c2058c4644d9b879222824cac35510a5203647387d111c50a260708c2880fb009c012880d000e0014001828913a601f484189d711e2277c6cd897d224e45944ca88251a122632717c19b0d090a26144821f00fa23a40138007000a000c0128f511c5e1cb44d387850da221844eb881706ea23b44e39151087a10fc896912a80fb420c03e4fc585460842144c027004a3f1203ec07d138e000c002800713ae0a244df91531392087c01380251ea238bc4d390218ec62db203ec21f051226fc02c8027004a23fc810872d10c21b4466a8375102e454421e843f058a01f48918ee316e1454e10f9111004600941b5830a8513009c0128289101a26da144c007000a000c144897d224e45944199152a2c321c44505153a32e214a8a8c817043e444400288e111c6448c3db817b1987084419c4ba5920e330a4cac9950046001c0028003004a45644d585e7174a272a89dc21f2222008c01283650615449e888833b06b2454220fc167083d41360c8867e9b37087c1b68731224d330e21688e0933f26ac2f588b3a2e2265a144c027004600943988cc283430a3c144419f8342067c17742898512114a406c71919a9087e10f899f0006001c00288432311087e6cd899b209a269c4cf8007000a000c10f82d112ee22cc4eb880d11da23a44e3888b1c6244b446f88e30876448a82ec637128120360018005000e366c4cd899f043e0b444bb88b313ae458440648b3a222008c01283e30619203610f8805101a366c4cd91110046009445183bf0619087e10f8003000e001482e913b13a6) (q (ReplayFast.packedGroup 6 0x364c34d896480a746f476b8a392366290444a881d00a60154452900d145a1e4c5f989e31dae28e4046808b010e1c0c38287f50a3a1bcc51851bd9dae28e434e8697146228b438291bb914a46cc5208ed714722fcc4f151b7903a16ca8d9c90511493c862f38cfe87f720ac1fd4ed7922e22926e5c7c70fe936c609b860a9b27125c2614d47892e26fa5d1c833143f1c2c42b49218b7e0234044806b00de22fc5f58d47146224842f585e71416288c4528ba3145a378c8de867f0e06364c3348a0f12ea244450f8a3d10d6372c6a78db11e42024c8494db18116021c1028373048d353e044808700da01ac037811906fe2cec81749219a8e28c45f58921018a36c43818ed70e3e283c42c8089010e353a76bd1bb1b63248406291b31446351c5188beb106a36c476b4d89897225942cf80b90b6e3f246c44ed790aa303c42c8827105228f438b8a2d1426283c34a878521bd36c604480871b61363e08d8119012603c2490d1c11b1e36243108a3d104a24826c7d1c1106a3b5c2e68803124346cc5118d4714622fac41a85bf01160224043806b1b1e215438b833b124246fc50782471416004410280f10231363e6a38a3117d620d40448087236e2164414833b1242363a8e0d1c1106a378c76b85cca38320d45f58d4714621c0c40191b6a3771c0c6a38a3117d620d48dd8a2ca367351c5188beb106a46cc516882723821c0c8db4d4f86760d8c6a751c19a8e46cc516882714622fac41a85bf011a021c28e851f092246fc42a4ed7811a022476b51bf81160224043806d00d601bc19d89211416046408d809301e202fc4b2820b205e091c1ac8a0ea367351c5188ba38e3a2e8a6d8c33b023224845054d47917e16fc046808900d601bc6a385e7144646cc51690710cd2362433f4d47a38216fc8df8beb106a349c4288a2d100638442678db11a8d4706046808900da01ac03786370c7628a430b867ea37f1b5c046808700de1c0c38591b5144546f64188beb2377209c8db51b9817e16da8dbc5bf01160224043806d00d601bc4298851067617ac2f38a0b1446046c08c80bf016640bc078835506b2287c507872b19e146d628e90e90a3d46ce5f587051062209c4298bf311492fae47488a4968710841b2805b2362052c0a88b43076611f4447829517d60c1a8d8c365061146be16c82d715260f0c54851ad85861fca8d5c73b06ea218289ec8872279419e42d9066a3532a4455c8fa91565469e19a8fc50665469641c8deea347223c12f875ea32b0c2c18381572329468616c8307233b0f7c1f08060a3330b6c34d830b060e1b3c36881570aaa46561418060927b1a943a48281127a312a8c9c2e505ce276a8c4c3810706010a7b2c3bd029a3d928bfc5e919fd45c634d86d29f7f155c0ad80608b2b16547df516585b2440a8acc6030c0a22440b581490271453e3d886510ae544fe89d88850c6232445bf83e5116d44ee44288b9116a0f9c5bf513991021e041fa88b8a26b22e445e8819103616ec365830ca257162c33e51178e4a444610186fa895720ac3b684aa940f20ac503510f8862238a885c7c521fb10bc4704a17942e002c004800d13b543e648990f785861fea4d4c2db05ba26a2878d0cb159223bc58950cb91d623c45654e3f95922adc71f8aa2a18f0b7434e82db19c20b5c16c89c309321be43808725041d25d62c5891d0d0d1dc602889750ee1427e2cd910b19ed422e04f8f26a10b282c005800d001226ba841c2c9108620bc6ab501185920cf418b500190420cc419a8feb82f203b27f3c51f21f2146a7ecc15701853f2e4718f2706713dd670b8843062e0c640f780cf14a9385e5708e3b1555000e0018e169ee3000c8784b8380062e0a7b0c00321ed3d5e001908a808f000c0234bed80062fb23bec0030ef93d560018fca9913000c6444bf780062fda7a8c00320013d2e0018fe69e63000c7ec4f0780063faa782c0031ec13b060018f569ce3000c7b84073800601ca729c0031ea901c60018070806b000c01a4075800601d201bc003006d33d60018f4a8073000c01c4ce180063c1266ec0031ee9309e0018c2698cb000c6324c918006394a625c0031ce12f960018ec09783000c66e4b7f8006312a5a5c00317c92d260018bc093e7000c4f946278006189a5a2c00316fd018600180609407000c5a4478180061e024f5c0031695271e0ad814f077126fe2aa84c288e7000c23989651896000c23988210c5616cc2aa89bf098612942db897f0ec6206c01c80330182055c4e488b9138e1474381882f0d663564345897d0e5626324e3c7e308e526fe3c28472936721d476844738c5611ca4d4c00310423d2a239c81b116a243440d88bb116a11cc4ef89a913a526ae2a38536935320842db83bf058e029c17d89c910520d54178447380060fb4230847307ba3c1a4d3c14d0271268e315899f922222d24cdc27304c1263e43f898e93330fb4232815502a222e44c9c81b061104fe1f68913027e1e34459c62b117904fe00188b306ca0de409f891307da01c40398965132622f445c8c4b0f0a206c43f888503ba112c186899782a2120a4c9c00312ca394a4c7c885089504fe00188b312ca27cc48983ed00e2118c160847b027e22144f58c61037f053c09d413f800601c44b2813f131e312c0df80c102b9263e0018965132522ce00189651226) (ReplayFast.packedGroup 6 0x499e21f843d205d49960cc8684a4c7195c930c7b511bd497e39e87faa4bb0ad43fb525b886210bc81752598582121a92bc63b1195172e31b85caa4ab014c3f987f1058216246488b491179494e0728070a4a3063c342423d80a608f4021524f8c1e382a18fc41505a20c7a926c0d700e1492e0c88680a49321ac4a0524784e20b12922c0530ce6065c5f287f6a487080467452418c1e37f291fc1ff048948f610686faa47710544655239899e1e5c623493d80a614d4296812f026e018449e8072a46f21ac63552358f2e2592919cdfd151148c643588c4a45f133c623522d94f60b4453c522b8a9214e2914caaf0382298a913c33d06a22982912c1790881488e04d8138a443014c471920311bd487e0298009008d4876285850f0ab1486e12c83b4a433037c2ef521784020cc290ac1570801484e43e9082a42321f440a520f887a4822906c66524171efc46f52098f822382903cce514e94816029800b001a00244eb520382f22dca900c041049147fe0208246a3fb0a9479851fb81d2177a798c0531e61006e175801a9c1f20e48fa43fb8e860fea6d3c3411c1d1d9e3b38da69a6320e46984f0f85c63c3a8fcc0530296018200dc2190035008e00e8022a3ef20d460744d38062134a8fac8731b2d436e41790daa0df20fc8374fd1904e3f42899c35922653eee4da8fba9cd721dc7354c83907a320a707c8431c1d087e414821ea1671e1c8594da7905e369a882c5eb22093d4e2b88f529edb210c7b64d318d2234c266ec81d19b9281e3848a069bfb20ac6fe51a58f2e469288bc7b3222d460e447918297fb20ec5fe51a39076454a686c8751a1937d64768df49eb71a847ad4d8b90ee362a718c88b1c61450e35291a29dbb223476e50d586da450a7fdc2df21a93e7e34c8f9e9a8f0a747fd40898ace0222360c6c11a8d266e0d2899aa19b026c86651f38a36158428f51f180a6002c004800d131947be1a88f00a3db014c0058009001a277a662ccc523d5335e04d8cd6a3d7014c004800d001633828f4ca73040a2c0a61ac05318693cc60058f30a3cf076c36951e586ee336a730c3dd1cc1478e168831aa3c30d948efc42d0661477620a8c1aa3b7079460d51d9905a0f346bbc33d1aed475e20581ef202147561728822a3a707bc34890f4a3a3166441151cf905240ba24fc49f0a6d3df64148f7ca39b0b7c21b8330a3970b5c07083690669470e00780c29b3721c46cd4e478596391a8d9c0bf06fe0c2a6cdc82d1b353b5e1bc83069bc7209444f4ddd9116208a6e2c1ad041d2f460f28bd09b8706940ee4d8981c231226a9c25f0eb1353e05f830c9a5b07f41984cb7880a34b2630c37f017e3b52145c45508b20a2c15748fd90fe23f46304c87819e3166164831a97e70d846e34beb885a33a25aac7af196d29062ce84c2947b3e3c61680c2947300440614a35814e0402518c68b0dc528b616b90d2944f068c0ee4a2386be22924b2c83d0d161c245b548a5904e321a046c249048e068c0f04089893213ba043c5a5104501be3ba88b480d720f45aa4053914a370c0448de3011a19fc452806b00de46cc52089650cd2014c6a98ddc80a7014c5118de30112023433f91b300de01ac52089650cd216648068a2d17d6021c2718e4b1461021e0298a23011a46cc5208d89147a021c80d851c941f18dc63f4053914a014c6e24a0b904a2142490c82d0115014e0298ed71471014e6c48a3d10d6014c5f58de3011a02244188c2b0cfd022e1e682c905e1014e4528dc31b1228f45f98a3510da1e548e58beb1bc6014c046808b0112209433f8921144e470c6a98a410f2e20c45188c0f10a6426c2f68703141e282c3fa86f90ec6176c6a74921914a24846e24bf3914a2fcc3ca88a5122e28e462c8d89147a24144f18a4098b3023404587030e2231628e5cddd114947260078138a38f21ac46451c586920c727c3c3331f0e0cda8e1c08d0112289c6f186530cfd45a60539168a38310b447151bf8b4e208a675c347059233aa8dec36d1cd946ee2d481371122181a8dbc1d10619377e43883c31141372e1e784529b1324444524ceb88162d52593c5350c05284e38f8b2692cb0234044867f0c922484513406d893a13ba02ac8fb1171014e76b8a39142628b44138053147a377c5f5881d00da01ac0378d89092e16dc02a8ceb0d3a1a9451889650e0a02cc05c8a0b205e0d6c4294b6f867208e41994055903a014c51e8a131bbe16dc02a8d891b263b5c51c8833106a28c45138b6f01262e9a675ca3519d6289c6e58a1300aa36246c9808d010e14742718a31098a284c5168ed714721c140298a3d0d1202340458d310dc229043ca88f90ff1372e3818d89094a3b5c51c8a13145a209c0298a3d1bbe205c34486b30ec6267a675cd89094a3b5c51c8a13145a209c0298a3d1bbe1a244908a4119d6357c69a4d8980a628f46ef91b694273b5c51c8dcb1052284c34d8053147a20746f18d890b65372e76b8a390d2a28c44198beb1b961c0c4288de30e5e46f26e5ced714721a54518883317d61a24046808b010e372c4288de3237a147c28e86c1098a1b843ca87f49b971a5434b8053147a3b5c51c808d011601b40378ceb0f0a372a029cde300a5340609b83ba80a73b5c51c8053144646ec38587111a0146f65118ed71472207402a85ed141616cc2db80b3092e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c442d68bed117530062cc859f0b3a00548b28c01104a209c4148ae715be2a041f181d126222fb498551658b324c0c57488e90b3e167400a881926264594573531391d238c44788abd084e34bc47187b50cb2002a3f4c7e90d014c4641080c106194c3e1ed83d900c14c3638e8cc4a617206440e86d3098216ac45d930587ce48761f280609ebf20740308bed1ebd45967fd916d227f0f946484ffb91f244ea7b2c3071ad20c32762c911227d30068b285990b3e167400a859b1042206440e8f650e063f2c5708c01152e399498486fb0dfa4c142b784ed26162b7c4528a69222e1e9c0058ae30a7e4c340d98253243a0edc762812702d601842c38ffaa43b16742cc856f09da20641df89ef15ce0f9c5bf8c91116a018490e87d70976147a986c1b5034a07241da8a81077e0b245a0530b9eca1c0c2cc8fcb15c2207498486fd0b3a1bec2b784ed260a167c00a8821103212fc83186d1034a0ed41de814d18c94c262cc8fcb15c21c0c2cf859d002a20740d181ff14d21c4c38b8adf18462b32982c4030b3230047328f651f962b84381859b15ba207437d86fd0f2a2dcc21d8ae910ea231a600c5991eca3f2c57087030b3e167400a881d041634ec37d8e551eca1c0c2cc859f0b3a00547e58ae11a76207410586fb0ade13b42cd88211032392498281a5076a0ef40a68c00a60b208440e81b31eba094c90f817b02da162c7fdd2b50cfd3f2e38185990b3e167400a881d0e161c343828acd14d22b7c0e58c229ecb45942cc859f0b3a00542cd88211032214c41888331cca2ba457084371c92082c7b28ffb243e03747e54ffb903220743e188e70ada1c027b2c43704b24a247b28ffa9f9710dc4828fcaa2cb16649828a97068645945405305867616642cf859d002a20849828a8106b20d545348abd03fa4c1e2108330a60b0cec2cc859f0b3a00544109305066a0cc48008421017e2af4973835f14d14c1619d81a303fa31c4534835f1579459619d8349069e2af452783d722c94c0e2cc881911d623bc5738b4b15794c0631d917e9e4318ec790494388122ff2169c9110c5616f42db86870b3a162c261426f90622ddc608894284db09bc13641e7868a0b4c0f38c82a5ff094c1da52fd905620b454252fb8f561eb400452f9a5f21a8c352897ca5f32234968875f05421eac81452f7903a2ce297ac0b30b6d4bce9798a6d0e1a2bda979c7050e2629ba7dfcafd0e2629d2029c0531f7d46260299188a32b014c8ca51a180a6468289fc053227d44ee029913aa333014c8cc402780a6009a001c05300053dc60298f709707014c5c14f6180a63d827abc0531ead011e029804697db014c5f6477d80a61df27aac0531ea92516029894499bf014c66f4c8980a632225fbc05317ed3d460298f509e97014c7a54f0780a63c1a782c0531e093b060298ec09ce3014c7384e5380a6394a005c053001500260298008801b014c0064f7980a63de2632c05318c939560298e549923014c6484c4b80a6312a5f2c05317c9386e0298e1a9783014c5e04b7f80a62dfa5a5c05316952d260298b4893e7014c4f9462780a6189a2bbc0530aed2d160298b448087014c021404580a601125b9c05316e5018602980609407014c501478180a61e024f5c05313d506fe1dd83b502ea06fa631c83318c54bc639187b125df138437f52ed80a63cc4004800d001600e437f52eb8f5e2d5437c84e118694ba634587050d65188e02986230c3e0182973c8210b3a167c18581c900694b9605f815302aa440c41085b6a5c70d842f58858a5c3179c6d252df90fe220c57a41f9906620dc0fc4d438d1a350a96ec27f03c14b6e029823f173e011295ec59905be222c5ec865301ce03a447385dd0ade487c95e82a1077a053409d52d986e63eaa96bc90518ad4b560298f61116e4b4e140830ca04f014c00690269a7f15b42b88d3ea5a322343ab52cf91c247f419c52cd903a4b2e2aa85570b753d2602981d721be1b442aa91949baf176c7a44805900a1ff46eb52c9922e30928cec05323394b1e13f815b07f94b161418281061d3c6e05d837b1e354b0e02987810eb126de3e589b6a053014c0069028a407014c19a86fd24061bea960cb81257f024c07552bd911610e41da82a111cd3b160be8ec4a5771c243458d65905e359295cc81f0dfa3c7c95bc2a5041d4ad602986290c5a0182959c61f0c154ac695785a90b4e275c43589cea55f4ab4589886f15e94ab6435887515e54aae3af875705420982954c053001600240068976a547014c434913925460fcc64852a78eae1d7435292a5853e0982951c05310d244e43188f54a273014c89c88b4a5432b144778b08a53f43c4587529d80a612fc80686cd0da23c4c2ab828100c14a6e48d8866a1e707bc8794e7f870e246473f52998ace126429b5297802614c4131529580a614b4030861d0252181a5cfc72b173d4a4e0738338a523072c7ae528f80ee01ec946c4ed2517004407652898f8a239a911c17324454a1e34087e30cfd453e2758583229d4a160a8819aa5071c6437d52818e3a1bea93fc12f077549f63828a86a4f70a643fa527989be177293bc5eb0bda2a0453f92758ca249ce26f8daea4e31e5c54451ff8e7a47fa937ca8b1502179c0cc8a7f0082363a936c34f14f149ae2c5867e929f24748d64935926a253a934c83716b9) (ReplayFast.packedGroup 6 0x1f0c05f9360a6cf1ab488188230616345c13f887f0d920ff40ad85baa6c33d3c9b053659e3204629b1cf790b4617926f4c22d1e0e0da416b8833106a2b847d591cb01c2100c21e842d087e47c43328de90b4600dc0fe81a314de0c1c1df9363193a3c629b1c83315860d7c41a8ae10cca178c08c856f0302459c47484549bd320cc41a8ae11e0e0da416b8fab087e10f48f886651f6508b61b482d7001e036405883351bd2469c08b822d061537a61b482d701b20cd41998f07087e30d421e80b1001e08143e18de9103a345c98693619e32045a6f4c36905ae036419a8333087e30d410280b1022e37a42708f189bd302c406c82d706d20cd4199843f186a1f0c102800f022e3c646f488170df21c7468b4de985ae37a468b535f87860e72783d35b06d20b5c4198831106a2ba45838fab23960384106820504164d7401b85a501623fb40528f1902ea04447838447032604f29aec83110662c1c41a8ae901c213a49af535b86d20b5c4198831106a4d6c5748b071f56472c070820d041610d47a5935d139e4d7e2d185e0a6bb472c1b482d71f5610d41068f4b01c216942f0535b86d20b5c21b91cd06663eac06e8ae1041a3cc43e1865726b310dc44588e6a52b193c94a53578f5a0ae43fa5355870a066408a51798f3e45e29a9c72521f14d4671888e10f6a487a9a7c0bb06114d361028334a6970b5c8e580e11f56359c64f8c34a69301849a3c7eb0fba0a129a2c3eb07d201829a1cd6120be055c2aa8060a68302f4030533f8b3624d667b8603025e14b403043cb879a0684229882d05de0f2c10d81f7126a071236fc8ed10d6102c41e86df118d4cf640c881d0ec2334c6a3533b9232309202ac62b10fe015299cc87f11f6315a99bc833106e2a7299ac36705ae4652999d33314960d24523533386c20d3c549533194ae0d8456250d78d0e435c33e532f90f621e45564fcba2da3f2c995532d8e723832995c8b7116a18cc7b0532984ea0992993c43d041a4a2440d8330a64b0df45c35323903a16742cf84bf002a4c860e586d0980316643568ae51802102420a8abd21422a5a98ecd9715c530062cc859b15ba21f44648637180216643568ae5122e30cc42f8ae10fbe469433e8ae3261718b45f24c018b32166c56e881d0b1a300457386ad15ca167c2ce801526164c74416882b15022b7c0e8931f8e5a1b3a98ec87d122e30cc42f8ae10e5a355c56f530b8b321ab457282d105962a5c5409309922e30ba981c1c9060d30062cc86ad15ca3004540890d0c5620648b2c8b9116a3f2e3c58f60980316643568ae5121a16646008abd0d5a2b9442f872d0e762b7c6728a68980316643568ae51802246c8508b5d10be2a5c1c38a6907321c8470b4fa18df63e8437e4c018b321ab45728b8386762d7648d88629647074436946ad8b322d7457486ad15ce2c8c4f19165152e167c2ce80150e063f2c5708b7d103a4c2437d87b100161e9c5719303106220946008aab10422e0c56f8765114a377c5348abd085633a25c1c5991f962b8440e93090e061bec3d8859d0dfa13b45ae8ae926061ab45738c011556167c5c18014a2cb16647e58ae1103a4c2438186fb0f2a2d745749303180238045554b83a0c612fc3b186d11b3607445404b238b322c8c54b9165157a4c2c214859f0b3a0054215800b16ba2ba498186ad15ce30045558b8315020d6c60b8a4f0c1e2474800c5831dd92e0e2cc8b23152e459455e930b0852167c2ce80150856002c19d8b5d15d24c0c3568ae7104a166c56e8c01155621f4410931d2002440c1df8e5108be2e0c451857d0c1e1a1a98ec59916462a5c19d859f0b3a005441081a303fa0c2c53480bf06c6293a985c59916462a5c19d859f0b3a00544108331066607f4534835906c62a0452780bf19f12c8e19d85990b3e167400a882106860d3c1a68a81149e29a405f8b2296bb2d742cc859f0b3a0054767c90710324c2c3db87b5001610c48ae4b5d920a166455e86ad15ce23c46008aab078620942cd8add10fa3b3c5ae51658b32167c2ce801506aa0d7c5408a69039245925aec5990d5a2b9c55e88f118022aac1e188250b362b7443e859f0b3a00548928abd10322d7447188df054e1ed498e800a96bb23c441286570cb2002c3db88e1053210f43f98a971cca1c0c5ae531d82de1a0212dc25b00154c6e3ba93178c5634d2356c5990d5a4c0c57488e9103245b498ac62b1a6a1e143c58b7f1c36054c169530b9032459c470817d0cae10bc00551658b3220849854f8386ca3dba356c59910324c5c3c58b7f0c6a1ab45408f6121513d7e4188c7e8d5b16647c18adf262e1dd43c6881916962af47af859b15ba3004555887d0b3e167400a931526121c4c356916514d14c565558355262a3ebc356caab1042163440e81b304ca3d7414f931915d220c435653199032351298bc62b26254c5642988331cca082c57053139032267a985c33b06c20c2c05f8a4e8d5b0b2c1aa8d050d5a20528b2c1b5039234145404f838b323004555859f0b3a00548b281d11502072c5348359036a3d7c40c81cf19221e147c188baa2cb45943c28819103a22ec2d586d2a2cb20648b2815b26154c463e288e0a6171e144cf5165903220745f686d30b56267a7afc5990b3e167400a882710522b7c54081d10b5b16b41f983f51ebd16b64108819061a)) (q (ReplayFast.packedGroup 6 0x20c4286883515d217540438833160e0b5c9e193cb139e4f1494953cb810e4f2c0bd883110661434583869f106a2ba4328800d041a4e9438053cb906220cc2868b07106a2ba42ea93c3010e4f2616b93c786724f161068f56a78720c4286883515d2021c0be93c30ca230d29e1c8310a1a021c2ea93bd10662c1c41a8ae90e0220749e0c69f139e039c2f053bf9b8e2b6a9dec17d0ae20a9c9dcc009001a273a2eac087106220cc2868b07106a2ba410586a10baa4e449bb85db25b74eac38045d5906220cc2868b070d42082c043883515d20b5c53b92db277213ac2ed85d506720cd40be800b053e06cc0da81d106062bfc40487fd0d7212942dc53b98d42082c38093ab1c9205ec9d253ab8ae205f4153800aa5b71c0c38b8d3b09c62b6a043c83110661434583883515d208b404393b909d6138c56d93bd25b629dc38b850d106220cc583883515d24ee42718adb045a297404384eb27622b2c1b085ed2756216296dc6a104160d9c9c881c902f2487c14c92daa77b20c4116850d14ba021c41a8ae910662c1c9dc84eb27622b2c1b084e315b617b427493ab139e039c9c88c8f14ed4eee89686fca77320c4286883515d2178c41888330a1a2c1c043883515d205e49d153b795b617b469053b581ce16942f253ab810e20c4419850d160e20d457482d7275629dc1b382052722039c9b0872524054eae418850d106a4eac6d78ae8a7571434418883515d220cc5838087275618ac9da53b188564ec29dac8350a1a20c41168a5d108e21245748833160e1ab42718adb007a131482c85b2a7671ab42ef53b1986a0b5c1b28429243e0cd29d5c2d721e20d94215842927564ebe27593ad80164e629d5d3a30bca0cd42d285a32753082c4e753a381ce0cbc9d293a1a6c21c02043c83110661434583883515d20b5c9d080872746039c9b091d0a74739242f285d98b4a168c4e7408785ae13a42ec83391c921bd404389ce8bb30b5c07385d926c2208a9d0c8310a1a20cc583883515d24e849d153a78f7a1eec90f53a1a74220649d385dca74b1ec49d253a785ae13ac37b8339274b1ecc90f53a3906214341168a5d106a2ba44198b072742205c9bb8a7705ae4e8c19887010df60d942718adb274a23a487890810c560c04942928711794e962f687031a414e8e40c93a1041a3d2c2ee53a181d23a1a9c4c7f90fe209f4162450d8a1a4e249cfc0e917b14e7633380e9087e01dc72486f726c617942d280709a33346457b539b8e2e371a9b6c7af26d94e26286939b0cb24e229cdc83510661ebc57053898a1a10fc9c5537785ae0d9c736450d845a20cc41a850d18924e242018437087a4e6c5278ae1157a2aac9c983610f86195c9b9914915ce0f0c22987c306c20aac48285830ff21c0c3919376a73714345ec539989d213ac0048038a72f082c350800b0f863bba9cac15303354e4e0068009001600529c8c2d706ce4d32375d2ed23d61bac40e85e4a71f237c8b388170bca13ac8f5538d91e22c1275dc20d1e621f0c75d538985ae143419c9389041a3cc43e18657271724144725389906620d45ec8ae0a70f08347a585e4a6b31ed48fe450d8a1a039c11682d70ca624149c2935911ca10f42168325008e160c9c38dbb27120c2413f83fd02a6056c3415389a50a1a129c3c30b018238ba9c2c7b70f6a011a9c1c0430a394e0690f843d01ce47f410388e7006a2064740537d85ae0d9c90b537b80c24de626085b2a6c31a8434f80349bd31bec1068cc48a1b14349b0843d1bd14d86116883526c22af4076809f012620cc570936726f22b9c9bd937d26ff2414470537d91e220d43fe888b11522aaa9bdc60f0b6d4de643f8d44a6c3143441a883315c20b5c1b2936b1bd3195c90f450d845a03b4049800f106a20cc57093671bd2143455e935b885a4db26f4d3670e064d6c56693611bd2138490f535b8e060b5c388871715be29a434a83671e91143611680ed002214349bc856726b613b29bcc83510662b849b39373045a293c1b080ed0126003c6f493779b8e2b326f4d36705ae37a440b869511ce0c941978d171e0f1cac37f4de9a6ce37a416b8701261a0c9c1028d168a1b20d44198ae126ce3c1c566850d26b615cc6f4921ea6b720d44198ae109c2487c106843d2512205c5aa450d906a3c1c566883315c24d9c9ad84e10a1a487c9b0c20d087a4a2440b86faa6b720d47838acd10662b849b38de90afe487a783c83510662b849b39373045a2fcc5274de9841a10f494488170e0136de2b084ec98170b1472b422d85ae20d41b4935b1e0e08b46f4936101ba03849b3936b008e302c03a820b0d420cc4380842d0ac215b455e8db726de1ab48818efd0616208c13f81c910fe233c16283fd22021fda9bad2b50b6d4dce47488f126e336ec573536f83a20c2a6dbc83515561ff408186851b6e19fc4748c9515cd302e9b080dd045a0b5c1b48f071bd24dac02384e7017e302a9b6c90911c94dae1069369887a0cc2605cde90d3e3c1c9b080dd26ce1c041028c0aa6cf1f0c3e2921e981737a434f801326c203741168f0726b60da416b8f1f0e020cbc106804726ce4da4473881906160c2468b93450d92302a9b4cf071bd24d8406e869f0e0208341168657008d4d9e41a869f00264d9a9b0cde9045a3c1c1b482d7066a0ccc9a6820b087e00dc61a869f09ce) (q (ReplayFast.packedGroup 6 0x4d9c21e9393279a2b3438888590bda293c1b980d926994f3639592eea293195c8a4536781524eec41a833926ce23849e688fb15cd4f361e689eea78f4f1c05453cb81521a849e3c2052321465e43f8822965f081459786a123212cbe1028b2f065a212c21e9399232e4f1c380881d26c217829e3c43d27324b6c46e85990bc92cbe17182e126ba208440f8205165d4f0e10280a9010e20d454093c3103e0b8c17089c909d21c043e292db26c54f0e04380a9106a2a0410293c323214f16196884b087a23649e253c3865a1a8434f884b139210f49cc93c2a78b4e6438053c3a76a199c8cb53c1982e2ac29dfc1cb15ed4ef600684e526c54eee21f80e306714bbe3e192eea6e323a49dd843d085a10fc55e939311e21f0c32b9370a77723a410287af2322205c47053b7887e4eb606e8336a3231ebc8c853a98a6a4b429aec4e900712cbe3808b2f25b703a49b35197a76a19940044b2f8ca61792425c32d06724a4c9b39361175200d2196c43f232d02a6418883515d216644188833160e20d45748b2f01d202a41068f4b1cf63cc2054cb2f106220cc583883515d2039c9b080e11096021c42280a915b6138c5cf85dd0e020e5c7f8832d066102a6597883110662c1c41a8ae901ce4d840708a5d01d2021c547884b159602a442285ed25b64d7427584e9243e3fbc1989117072d4d76418883515d220cc5838087151e02a44258acb165e039c9b0835527754b6e073936106aa0cac192912d24052cbe41a883115d2177c4198b070bc213a47f792db067205f42758087151e212c565835526ba2cbc4e753a186e63c64089535d8d42002c219829f15723ebc0d94b2f8806202c3fe8807001210cc55c83c105e22cbc1ce52db906220cc583883515d2177c106820b1ead3fc69d593bc964b47f437e4a138d2a284a425c0a9106220cc583883515d24b6c425820d04162c947f88c9b1e6203a482ccf570bc93fc64188833160e212c1028a7701524b6c41a8ae90e061c8c56d8ff10bda17840708a5c9fe3021c4188ff1151d2c964188833160e212c10580a925b620d49e08ae8909702a496d883110662c1c41a8ae91096207c17087010f621ecc9dc80e90bc1212e96d883110662c1c41a8ae926ba4ea459293b908521ecc42593a106712c964188833160e4b6c41a8ae9164a0dbc52e833b0f624bc482c86fea7531a8438087b10f66002a9aec0e908560ce296dc831010e2a3c4198b07106a2ba427484e31fde2b6c9d191bd14ee0d6438b935d164a0dbc96d53a389d610ac21493aca6bb20c44198b07106a2ba42718adb0e2e021c547835909d23fbc1068f4b1ace4b6e6e38a5c865b20d44188ae910662c1c7f784e9103e021c54780a9065a17744188833160e20d457484e90dfa1c0c52e835b26ba297402192db09623c8c335905ea6bb2e7c9df52db94ee1c0c9db505995b61c0c6e34ff186b221625d4c4e90e01212e171820d08524a4a423c421076d02a605480a71096021c4188a8f10161ff44238acb21e23b147f98ab8964b0cd419880e908524e8c275921e909308141b687250459211e4188833160e20d4574884701c23fb45cd836f20fe13a478c8fef2699211e41a883115d202a44748833160e021c423820506da2c945d48fef109246f419a800f02f210a4061800b02a205643288680975313a439286fc90933fbc4244b25903e1a8434f8849866a039c4e74847810e20c44198b070152029c4258a8f14ee211c34a9058908f20c4043883515d220cc58380a914ee029c4258849108e2a3c40587fd164a1c647f84b2594ee07e456d8a5d014e2a3c64d8b250dfa13145d490590b663eb436881cf2569416640587fd1fe12ea601e9058964b08341058f311eae47ea4abcb49117907e62718ba71aa203a40738651243e4d8410687230df902a64188833160e20d457480a914ee08140fc8725058633c47e18045173e17565d380e726c108b690191bc83f3420487840a99096211c0438831151e20cc583883515d2086411680e101d2039c52e804301520794106820b1e623d2c4e781f9164a2bfa0fcc1c1044e00f456d8d510ac63c8a054c831106a2ba411680e114ba039c4198b0726c203a44258849108e28140438a8f138a4e9438086fb1ffe131427584e90e322b6c90f89cf15fe00f4143819d03822ea405482270a0607e42538956845b20c44198b07106a2ba41168fef09d21782116c219106220cc583883515d2021c422822d0baa4b6c1cb8335041a082c7ab8be7139d4b6e4188833160e20d4574935d04161a84724842b0852002c27592db0bc94d76418822d10662c1c41a8ae9139e13a42f293c7106a20c4574842b0852194400645d5906220cc583883515d23fb478c85d506de0cd49ae93a88bab23a487885df0bc2044c328865509d2065433989cf16fe392400593ab0a1b0a643fb422d843220c44198b07106a2ba400780a5045a3fb478c82890bbe1784089817727320654106813d08664a4a116c00f043220c44198b07106a2ba4043822d0a1a4a4c0ba842900124e6432893b48a1b20c441a8ae910662c1c9d9820d001e3d5a116c845072e0ccc19a8175041a3d5c9c34087906620c441a822d0a1a29745748b07010e17542ec93c309d6176c27484e319ea4e4456d8a77278a4ec49e490f1017242029e4c36327354f162ed93c8a787) (ReplayFast.packedGroup 6 0x19f29f5c03f1542210c57253e98b36180a9f2c035006e0cd4039807500e240bc9f2807500e601c48178829007e21544298703006600e49f4897d0e2e272c25f851aa7d301c401c807500e6284c1b991f1210a030c38585eb02b2272c9f3c6ad20194f9619d8343066a285a9f1c6172256162c48e9093250a19fa9f0cb5f062d4f7e43593dd91d6232293fd19d24fd4f6e1518448998305cc04d80f0863f20f418f475d902e1c84660475b8eba205c3ad53d980ba017c1ff4ec1911e3b029ebc1c106a2089a9eac91d24c94f4e01f870514614f463978c52964f22342d38b2696af16a45ab53cf83ae0de41874a1f807e0d6c50f53c1903a1a549dfc5e10bbe15b403653bd83da1e6c37153b98caa19449dac00b277142b648e90aca73f15342a98686a73b0adc9cbc42909094dfe1618725048d4dce4138d08a6c7166c84f8e1d0c154d3e4148e9f0b753d46310859b1ea222d43bd8bed029a055c84f860b1c3a16ea99cc7ab0f5a487a99bc7f70fe20a54138873105894c9e8658ac711da2c42986c061268a4d3a8cbc553268945762c58684a12f1cc47a44f079b5e2a5a732c17917b134de41182db05ba00e2671c81f06152cbe35691b8919b074c18748378bba177c27580df243d20d605f896e90631a5438f86fa810f138c783403f906e00fc7328831154a4cdc0438a93120e1ebc41a936d199e459c2188a17109713ac2ee4835906e00fc73288310ca62a92404c2a3041d021e4188837007e2a9499b87af1cca021c3078653120a23945ec8d610d0205e4072c103257d021e01f93371cca20c441b8aa5010e2a6c0728653120a37646718aa31bfa2a7a375c87f11f23f2a043c837007e4cdc7328831154a021c072c8f1154602a63298dd8810f00fc7328831106e2a94329803f266e399434a8719193620c441b8aa50f5e1bec0438c352715021e01f8e65266e20c441b8aa50f5e1a5438c86f909d21bec2268835108a021c4ed81ff035a068c0548a7923321b3c6b486ad0f122fdc18640a9807e39944188837154a4cdc3d786950e321bec37c84e9010e276c0d18dd91546201c36787631675021e01f8e650b4a03942ef403f906a021c0548b2f007e1bac5408a6910961ebc84b8ba5157a20249bf87af086e10f421f8aab272615b437c871919ca2b7a404c835010e1bac5408b2f14d200fc34a8adf03821c4c34e8ae3212e02a43d7884b119a0d6440487fd0d6a1d8c3b28ae711f234dc47083bf080610f421f845327260aac2b187f6a12f00fc05487af1096236648288de91a71a54986447385c60b8423948cf8d2a1c7494e48cd91d223343e187c5272610fc8ae48cd91d2238446f843d087e195c9c9484b8dd600fc0548835102e206c43f8ae7119e236c46688d7109623c455e86570cb24e4c75d936b0e020ce45aa836f251d212e41a80870dd62a04054888b155621fc57383c9110e2b8c01f884b0152233c46b8817007e1bec37c820d0ada19648f548cf815200fc3d788cf0152239448280a8919f20d404386eb150202a44458aab10fe2b9c4438ae3102e2cbc01f843d085a10fc46c88cf157a4e4c9b988d30df215849c448d38792212e4f7871915bd1bae01f80a90dd6205c40c881b1096234c7bc843d087e23649c79397065e4f127bcc8e525b60ce49ce938691a7205c333866511b6235c41991ea909702a40438b2f007e1bac40d8845119e2334469884b041a4c9c19c80e112120e5a469d39f0151212e054803f0dd6233440c939727321772419c6670cca20cc106884b103e0b849ae87009097083419c884b0bb63d6a419c2e30012083494946eb8ca620cc37587af11bd20ce00793b5106610f421f939890674ed417188e70dee4a4a375c6eb11ce4a2496d8e4926ba17949b18821006e0ce2375c43d087e234c9cb93990dd601d434f93bd065e1c02375c0470dd500fe0548087106620d45708f79007e183c4828fb517b2358407390970d01360e1708070807f3de4419883515c202a46c188e9007e2c144788ac3085a333c47287b5273e47c26c1c8331ef220d457080a91b062c1401fd339087a00fa6c1c08710662a1c41a8ae10152201c8cb8d82a703038474385e318ae237c21f8b72a32f009444593c0807f448c01f843f23e13de6419883515c2194c0544d839b062b0a6a2c0e106de0cda68cc87f0f6e3512597c0a9106620d45978ae10ca63de441a8833165e1ab45708087150e02a47da93bf279e2b4c93c85dd0bbe03a407391f1270226341708beb1586465c58283cd0f6e239c44393c7160212fc68c519790fe465c47393c703520a6c285850904854f3e59784f71ef24f3c2778b2f106620d46d78ae0a79f4efc4198b2f106a2b8435680a90bba15bc9c553bf965e20cc41a8ae11f6a295435680a9087e10f48f8927915a617b4022842d1586021c543835b1ef217742ef8b7301ce0c94197898d22922c1447888590e061c449df8244a79b011411f4f79965e20cc054883515c23de43298daea797080419c4f79810e20cc59780a9106a2b8427293cb1ef2124400886ad278d4f2e21e843f00194f1e2dc8f1301853de60708fb506e63de49e1c201066d2cbe0548205165e207c8c853bb8e56137459f537186e64eda9b3c66d0b652cbe41a80a927862cbc9b8820527962fac55e8355278e205c34e869f0d2a2b8c00a8adf2776)))) (q (q (ReplayFast.packedGroup 6 0x500c8078447292e18dc221859b08061294381864929361cec39089170b6e30bca1793632932481ca088ac111da2bfaa4cce6328da481c97e9498a937500c8078447054e525c20186490c6e0a8c2cd949b293b52549b1549ba8de4a7c03d84a50e06524ca28d43d28125142a49c8170e46524aa4cc8c928b9500e03c9402a92f166c03d80771c3a1814a4ad42f0b6d524e3809491892213b2a47cddf158d523655a8d9b15154fe647593f8a9172c2c3cb8b04a91348144dd897f0eca20ac7995207956e2bf456492071519403e444936302ea50bc807548783be0a12a42cae9160e27fc56d548391d6274a58fcb1f15420cf45634b1f962a2c7aa40c8531a222a82663c2d7198d51fe330860328fb169c2d48074a8f7192c006547988be1a1aa3bc9130fed51d64d388baa8e751cc43b8873156551ce55c887b161951be01f946f162151c601f8b0310722c42a17c095285d51be41d8ae4a8db3d3455b887b161551ae2d385a900e5518643184650d0d517644188891e6d516ea1e9457807e41929fec299054e4d1423093f58a9a1fda9a4d1590cfd3c7602e805f07f92ebe9a4940300162ebc44893f528ba3c729fac69b0d92515a78ecbaf2692500c005843911224d8c1d088bb0b363874301863705ca10cc14c82a70026100c25293fd16ca3c749fa88e928c14fd6a3294430e06516c46493f4a8d32b041e68a84a8cb51045528841160d3c760098f1d28c1518e0e68284a8c31ce43fb854d09853c7642e8f1ca7fb2ebc4489363074222ec2cd93491c3a180c31b9403001610cc21c842308061294381929f27fa50f401f945923725034a28545b91922c4aa2cc03f253e516457e8827289d516601f9458a7fb4d24a01800b054e51945d793492806002c3509457087222449b183a11176166c70e86030866108c00984c300be4a7c31b859b08061c0c39281e30c924fac2db80bf28762c3c56c8ae70bce4ff2a1dd29f288650eca2cc825289d50ee4648b10975f4d24a01800b053e0a9c61a8baf0d361b24737943aa81b5034a1ac825105a2a2aa06cb0f10522a32a01c17d02ea33dc302888d1c392ebe5d786a5111a511a5d7d45b053e0a8c03b859b2692003c25287031c3a518ca01943528762ebc39f85b7285e4d8c4348883281a23a4431830303c6016c51e80c306ee110aa06d4590c6e100c324940ca8b32bfc589882b1e6d2ebe03b82a3053e500ca1d800f26923874a1a851128c6516c2cd84a528b20a64153870328c22ebaa33c19700c12ebe201943d007e21a40da86371c4623245d78afea877166c00794592873205ca1d54358b3650d43025403a8c64d2470e945b05320a9c03b8013001e1294261805d0a9a04e49b188172872500ca30c8e90fed500e201870328065182a0ec82f0d71500e0da88830e06500ca268e23283951860da888328c1385601f88c9007e2bfc56d8ae90bce3852a31c2a728c651962848f5aa8c74d2470e82a700ee004c00784c300ba04e43028f5b0c9213b2a30caff161a350c589545f807e20f4550545b9112516ca2ec6a5288d516e44480770b36003ca2cd43526c5515e17282a328ab09640d95453887210ec0055451a886232479b544fa666214aa25c03f28962bfaa26caf7234a2be279bcf371625510e4369442a89729dc5118acaa8933cac43b8ab6a88f0a9c14f8758a88b232453b8b11151e0d6453b8b0718c62c42a21d4071625510641c883d153950fe48e87f6a87b50045885439a87218260be81750c0b181440c8608a873002c61a9439053e50ee40d81b2a873003c0058c3502720a7c3058821036550de21f843d001550d6a1785b6a8670b84a1180c1039a0182a17c14b02714d269a4942f0c96166c007807b00f2111c2c1891d0d064564234856b0fed50c601f8850a85f4d2403c800f1112427c09c814b201d50b61658c6ea8571d946ac54298cfa11b433f5417807e505c57254278b421772a12c883169222eaa11d34528430d94183541f8a121772a0bc03f107e2c0a9f4c8bb08c222d29a4c89105ca166c5b188910b360b9400984a526921ce4261805f0a8e15349f494170352208aa0ace23282a507641586b8a8372c3458983fb15fd505e448859b0c06196c39085710c6e450c39d8739213e0e8445d82e50e06505c77d940fa576503ca0cd4112829505e3908e630e7601ec2018703058a1fdc474885d060e503ca0388c8a823388c97e9410a82b2be456f8af715a2504e2678d30a8231ae41fd8a89038229c2a07cb1327eb4bf479b4e63a7ea398c57453498c964d22a06ce631191502e4289409904a209c57e540790d621cc585540586f6440a6a1c82b1a854ff67b58858a693224484f83a111764ff409783ad0b3601ec03c80130806129438186030a4a14cc2af84c300c21c8c39e867d0cfe23a448e9349033611240da81cd0512501401f93f515c95016711932728023e044f18baf15f94c9e5888a7715fe44cc547529fa64e4a7aa01cb0b234a2c12a00cb09234a2c0a80ed01d16114ffe57c879715ed4ff6448866127d2157c9fdc9050cf94fa633093e8a7f32c241fd8afaa7ef2bfc4158f36a5772bf45828a7525762a32731c8391cc5388e7118af90d222bda436c86b10da2c329fac83f1cc54fce57e8a8d14ea00fc89953f18c96180a9f7d3ef1086210457053ef952e20fc54e53ed8a22) (ReplayFast.packedGroup 6 0x223467b83ab1b9d3fc61e383e507ce0e7c03085470ebd3d4e8ce830c9de3110c050888d0b363bc445d83e507ce0e8482b80609de34924a018443254e3bc46d8859b01422ebc2018f5309623fc400a8739139e20ec4eb886b28893fc66d88cf49ea7500c31b859b111a100c8348f530c161e542b88ff1075a4814435875f0d3a47c441c88caa49319349534ef1a54e18dc2cd8443014222345d784a5054e108c21c829f0866511c8cd8ef11ea6207c09b852d20d20eec28892f5233a16dc05b806107ca435c39c88e928ca1c0ca06873d2576513c5888ac724922a82953d4030b36110c050888d175e12945938b57267e33dc301807312fe01d412b83a120d222ec902935f254e39bc34493e922554a9e4e7807300ea48142018795254d4d7e5d780a1111a110c5ab8b2700e601d4a018cf7074222ec9028039267e095c01b859b0c0612940dc91f10d164d7c3a788df27d320ac38186b9036a4d1a9afc7a91cdd4a9e39c8b79204d3d4e44692d10eb620741d6860a9de30a9c42d8072888702844468baf08861afc36494470972500c2608ef126be110c25c8baf2806028444686bf288e1b242608ef11ea60024954840313ae21c4953844708964284952c009204e00fca304ef18b362234a23840319ee180c778811d027214cc4bb805b029a4a9445d8e6f13ae21c43d484470896508ca16902ea6bf22d4a12935e9de322342d48ef100114aae0ba80710b52181a221c0a1111a500c22192ab117622d439f846126bf235422352ab88860284a01859b111a1cfc9558009292a427a955c63708862ebc0509403254e112c223859b08064aac258949f13ae01d44e793931e56428441d93e8a5572234834860b0272017402d8d9325554a9e0509403111a419e326873f8b3652543034443975e0284a01859b111a0a9c14f8299288e4a9c42d9067103e1a7429680730a12144497a85b7285e02e404980b719ee2e6c03086370c9a398c221873f03be0a14a3c90d7121a4d7aa3cc91b28f1110e2cd85b7012602e41518703292e22d4a1288e908860cd419d94a9156a2c448288ac6a953214ca53c829104e2a12a4bc299054e525ca1f8442a93b2a6c1a78a52a92f024c05c8299053e0a8c214833526be08ec1cb52a7854e31067bd92a68143310405088910d7e166c9b183ab104551864e794458c6e4fa6a3f88c8a40f23244e74e1591222d5ca4b86029b6300242b48609912216a46d843cb833e0f2a050c0a10c12220c9f4460998821cb43044d6f92365182304cc41098212fc2cd84b91c2a51b405086090d922ebc20187310e32481c22582a7053201cca5486371ade5034324891d287e16dc33980a7016652741c98487077e5114a598adb15d2179ca535445a8e251126b7d34505ba35baa54c609089601ec70e9498a40f3854620871928e251b40508609175e100c21492070c6e51fc464864b2769508e16b9422a40f481c0504d338d2234caa53cb1115b62a3c5838a1f14b952865858aa3160a3ea453a549d96122b5c5818a731542474c5725489a81a520c7de943ca3532ac48d48a62a90700fca2f8b10a8ff192c9da800d0012520c9024a0b807e282a70ac59b1112310435f8baf1c29385e54b8e1714d151ae9a2830c9c2b193470a40a18c122ebc050844700f651ac70e947f11065144305439d956a2a2c165839ca8ff18240508447175e51ac14c829f18821b2425c84c100e616dc9afc0b9016e0fe414280609ea300fc42940a198821afc5d78403111212e42cd9363023a51fc46a8f51104651b416380a113be275c9af8976a8ff222470a460980f238743045415a8e221429edcac5234a2b0a807c07b0881385641186070c060284a4b4c41975e100c2cd9403201e22449b18137074204bc45d94970c0631042118421084e19247338e15123628f42db4e15a88618dc32593b529524812620c59b201e22445d79363026e525c30183a1117604bc1d6940308061294620947f089246149ed829900e6124425884b5092e018414286491c2a1c0471181b50e061ceca0d941515ce2a8c56c8b0528b329d4a1dc1ef21e9385673386370e064a7c70a86370e061c94a1d4e15a8863854a1e543b83be46e4a2c943b161d51fe4488703087251fc0069488988318dc2018433086e510c3258649276a48148f6939311da3102a4bce1d092601d2807d403201e220c9b19451a85e3f22a14c2d706154ff697e94a0a45348a453d5207a806526470e855f2851403e903900f2806100c2528703123a529c225807b054e0a8c14c94970fee1924288949d27fa1cec7c78df928365064a565271a4e22a1a9fed403201e529c225807b054e0a8ca4b82990c92481c48e87f70a22527473386730c6e100c25287030e82424c0539451295e121c1df93fd281a52c4a5994b595f62c2456b8ae524722c0aa59c8eb156e2a8c54682d106860bc2a58d40d1e6d52be1bc8385281a3cdc9fc94ad95462a345738da714b551467338403094a5142a55caa506862a3aa4ec59b29265272a53d207201e51b4a01840308524284a5386370c9619249da8009240a51bca54d3dd204d529e903891d280644ac8349499a9321812917caff15d22b6c9178b06a94b0d9468b54a38f2e232aa50cafd105e2a32607c03f181d527e32d800d001233d2a4dc5df1b5e487c07384e500715266a179092a40f)) (q (ReplayFast.packedGroup 6 0x545e3248daea9c72dbca7154cfa99e4d8c9f185b6aa2b15ac70e55139036205c0e681b304ea0c32a84cf7f16dd541e325800a8e7f2bfc4138b1084cf099c446873f2a0b1884488806ea9672bec4178a8a9fbf2a9c2058a908e7f166c30b873f04ce22347ef903d20d2519e0c88974a6730d644f14fdf84ce22347ef94b31de2099c05087032a161c8ca3894670f5a4bec3d591fd2672002c9da920512fa274c475885306760d3419b8a16a8cf099ca8585110e7e12ec48e8975216a519aa6ac5e1012633d2827c6a504b639ba39fc61704ce223439f8fdfa97a151ca8685b69e2f223481e852d18fe35a63278cf698ff04a409994d500c11cfe133950b0a26223463f873f1e2e40f43a785b71ad2193c446860702960254911816b0232527c0614f178e7e099ca8584bb209e16da39fcc7f04ce542c391873f0f2a1eb497d87ab001640a48f89027142e25fc0f793d28e7f099ca8587231de252cc94f8c7f254e51c444680a1097616dc39f950d0c6e14cc7ef95130d4a1d5478b95090426018415a82a898ff099ca8584bb0b6e31fc82787d10c9e4fb2827c64f2a0931fe133888d2a1652cc3919471209e02842db950d0a6612ec288873f0c6e31fc7ef951307f21a943aa950703be01849a382850d0e435c15a8103021a3e1a63fd29f0f5a4ed49548c7f23d9544e7378fdf04b654441289509240954460308261016e01ca7efd29f018202e40308fdf139e277c4bb8c7fa89231faa87c5e11046039c3528034aa1b180c9f1860aaa1741a43a087a70d3a4b42a84c00920524aa4813902f12fe4bd47e85505911a181c39f91f9012a53567ef8070a9675354a824f178b6e02f406080b71e2e2634a59897ca09f0b5c17082e3209e27244eb897d12fe25dc1e18fd113a5541e2db80bd018202dc1cb9500aa0b099c446864d29cd540e2028aa2a45b36cc91642678b36099aa80c333066200d4103921e84cf099c441899f8c42267aa6dc88326c63f249f1c177285d49be44194ce84cf536c05084a50e064f8c31b86170c9e192413385130a221c8c39e926f298753fca0f946f1de2530c474929f0d0e0664a8054c3a83e51bca398b6f29860cec6c781991e7d49be324946f0c2e3bc4252941f24de23a494f8687033254049fc8b0eaa0323ac53a8ae71d3b296c1b18e9ca4df129493794ff95f653ee58483fb161d49be25286170c9e1924a0f946f0c6e51cc25d926f123a25d40cb8061192642d2937d46f16de0cec7c08e9905ae46e4076833284cf536c9f1864928de193c30b80a1094a1c0c261805d00be153413394fb0e4a388ca0f8b1511d24a7c16187f70f2a4fe463e4b15a8de3bc4a6e8b6f1ece0cec58c8343069e53f48dc926f162953f652785e7149953ee324946f0c96193c31b87030e82507ca7a929f29f2002ca3f54f98f660aeca1f54f5a9ea2ad4a7bcd8b154153d65b78f6b23723dfa5b7cef110a5099e324946f0c963874327863728e6129438194f50e822dbc3058f39244604e400790d505720804133929f05521e54462922e96df51bc778870310362dbc90f820119d20cc494f833b28ba214ca7154f5808e182c9118deb0272083419c4047903653d400480471e620ce2a7ac7b3041a524aa79cc930fed53c6a0f94c3a8e23bc4a6194dca9df2c5458f8a7896df206c5b754eb956e1054551518182363a648c08116a7c7185c9f1891d27da53aa63ecad9160a31f457354ed956e2c3c5518ae714b60b4420a8f6b220d516e3cb8e00a823504454d541f9de23cdaa08ca9f1ed23cca9f1d4db0142185ca678617253e3bc4252870328ba507ca7685110e461cf433f92a727c6516ca0894cca9db185ca75d06909861534a74c6050cfe05aca4c541fa83e51bc38184a5253e3bc4a2e94e90a221c8c39e867f29c64f8c83254cd955e102456053e38b6e02e48dc9159299a4f8aa74c81b20d2130c302805d0a9a488c19c833304721d0472486f10dde083401b857302660022a73d0690986154c30154e5956e102456454e3a53e538655a8ac7081250f2a6fcab308122b12a6ecab515421054a1e541fa83e130c02e90690aa61814911881b16de206c83484c30e8201742a98605244617943788338a9b7028444494d98c9a2032a6bc1c11519535628894d0a9a70aec3fb4139801204e2a68c64d120a185c33e52a7961e29d4551834d254d533e301873f299b01e470e54cb880a2b02722d249114637f472254c986fa0c22a63c64b0ae552de16c94b6a98b1cb439c84c2a9873dac42954c195360d0c54254bf84ae1d7aa5ec7310e7a130aa5dc82305ce0b9467a54b9a19a178aa5bc2e503bd52ce63189d29ea70b647a954b1875a1832a57c179243d52a655a8c17151552961a68c62a93f208c79782dd00e1525e16d82dd19e951e622f8684a8c305640ad830c9fe301e47f8544586ce50a2a12caab019e2922233c46508ce1a12932c90924c9500e1b49428a7d30b5ca52535f82f205d403882e301494bd61e483c314f93c5e7c08f17158d4a9e5828b0f18c629d2924caaf11522b02050c6170141415e9a283088a1b0a9c2864ff180f6112a778d40915f620ac5874baf858251da221c68508ca218a050c403175e028444684431de21afca238ff10972500c92490571b6201d44eb89cf10d61cb495252498b36223482b88dd1cde0ea441150578b36) (q (ReplayFast.packedGroup 6 0x5596561840b15393a3e12f83bc8bff04cc44880a105b217fc2a985b10c4646747478f52a9b320fc69784cf0f2a311aa26ca9b1582102ca2645ff8bfe424c06080a10b3646e4099889129b21ce483484c329ce40f402f854d0c96559439d891703ba3bec86b556585b2002c12c83b507ae245c86b54d985b255929fdc2d907ae5012690cac10eca2b124d7c4c11ea517fe2cd85b7017246e4099889118ce0284381956727f61c8c392906929ce40f423994d90bfe274c03989af12fa42e4a3f8d208bff192c2ff53fb8b3616dcab38ef1017246e444893fb20d21d0402294e7207a11cca6c864b2ad2274c4e58073131a0054a3f89feaad30b640e4800b04b207ec15c83b5060208fa9fdc59b0b6e559c77880b9018246e416c88910e06144425d873d27f646740309471076a365412b824f04a604d44e98e15135e25f4a3f836310a5559e2cd82d91122559635f88228bff0b6444886a1001609641de85ff104532e657d8a6d19722b02ab1cb09158a288c538555d95c229a45719235152d5006563940108162a82a25d29f28962c42a2ad455001553a656985e715c14fee32693fa826704cca7488830c42556a952d2a501d953a6099872129d154ee1068330a8bb223457f8b1310565172a74c1332126557430b859b2a76129438187390e76531448b906900ba1534343950d29d2223473188631c46043486b837d08f6506ca1f8795283231f2ab0c38710c5557ea9791a6aabb1cb4099555b921a22d2a74c64929d155665748a7715b62a3c5528a5d007a0cfc06785e901f9555e2cd950d26c63874aaac079285d01ae20a834b00d53e9e55c8b071f4e29daaa9c0c121ad54ee0509145026553f657b8a6f1586339454354ed980a2a8aa70c82b1bbd536e5368ac119462a6aa14c2d706d650a441181a91a2d45164448901228951466028aa0a5c73cac4514f679e56228c97a8ab914f637d45534e35960a2b9c56c8eb91615342697a953b14f504ce30b8132901b037490f413993e65382099c1390266220c2cd936329b6180c70e807928a111ce2d086490c05099e23988228273099c0998883116a22ec36486bf0fa239bc13a8f0502ae3f22099c80d04ce1c0c09c81330e5e1c6439892e30b3652246848f6716122b5c5818aa115ca133c71a4f679a1251c47b38801104a50565828b0b0f2e31f27b3cd091ece505447591b929d93d9ea388f6723723ef27b3d0b91ecd34265888b0714ee2b6c5528ae92a9a0d342f38d08a9bf2c245398b031f522a82971c133027252244068267026604e405084c10b361c64398872f0d921c0ca6f92e3282a2c445848b0315ca504c56b5415a8e25054475943d960a2b9c56c8d3316155056a06947114ee2b6c5748a8f06b2179c42b52e38e061b2439787190e62166c26094df281a51c4a7e943d0e061cbc38c859b0d921304a6f947125c62474a0a90b906de066434387ed09095056a069414a7cb18dc34052e38e5e1c0c1fc92e30b361b2435f85b7285e02f405993631e0a206c9f29551040e06ac79893470b06192c33e55518662041c19c54fda8e22c4453b8a8f06b23262a6fd47128464a7ca6f94e123724b8e85c8851104a2b2457392e314b542e6a7e90b90bd62b32a88caa908122aeaa6fd29f16222b6c57485e72a2150f655a8a73287a006c54554dd91925374a6f554f9e62487c19b54dd8f2e4beaa4cc56d09dd522632494991c3a159c6d75349861611bc1864ed7a68a3b5a818c09b006904ceaa782670e621c64406813900f2387438186bf0d924d242cd903d103640c494f8077042a51c4099807103664ca47b2940d29123fd483294dc9feb3fd455c554f8c9e549e48e924aa69301dc38c873100f2387495280a10b3640f440d83390422003c2cd864f22b21fa4327859b26915446a388b112a9a214297dcab108122b0a952c17b02e61812818c64f0c0904e640682670d921afc050888d0e321cc42cd84c102c65444aa792a5206239bc827813919ee2474a9350318f5a4bec50b800b23e24ed4902902913a60d3481852a5aa9e099c35f880d0e3251c436492a4aa23099c35f84c1101a1c64a3887310d920284aa7859b02c62234952891d28465444737904f027233dca93d527216a09d416095378ce6120aa88d40d0f5a4bec00592a9240a40a481789d305960d641e48fcea54b166c0b1888d2aa239bc8279553289204e467b85b72a2247b49548409254904e6a9b8f0504a204e2aa9c59b02c64ed4a8885b6aaa34a7c3ca87ad23da4aa46d593b4aa9f099c260954aaa9b2c444128b12aa9722343278cf718fe05ac3e887d30d05058e4468162aa930184aa3c0bd26e9058e2998162aa8b0acc1425543806a00dc00b5541951e0d54565553f85ae0d9c183553d80c203049ba53f1911a14cc9f8506796a2295a406d0670cc62224050880ca0cf2224833553b879a2a9a765c14d1d95303601f8c0caa732aac54b8abd080a385a4cbc157132d54de02d812d00e60982a9acab514e62c0c5638ca3154154ce1688aa099c347ac7ad8ce0aa6320bc178552f812600d2a96c3951a2d54ae1bc830aaa232234a94852d209e39bc1289510aa531d5c150875eaa4f54442db552586860d6c5235523955e380454d5521a9de214aa8fc1c7047d54760e381b2aa3704cc0384d8385c6360aa8ac8e72a2a180aa8cc1d3060d) (ReplayFast.packedGroup 6 0x12e409780a102120b6430084af00c246741da824f04e204cc006460185b251c4a2188910c6e028425287030e82192c00682b902c60ed48ce941b0a9a53ca2ffc2bf00c104ce2b185710fed0426a3880030926169c448860b207a125c06184b9025e18dc00984a50e06192c324800d021212bc39e806103be093c15a8285261e560ca7f4109a8e23bc40018493092e224406194430b4e182c09780130022028425287030e820ae40998163076a4b74a7f941b02120f1c649854d261d042615c870304020aa43e9885306760cdc11f92a502121a1a1e3d4ff28e23bc4a9041b1958a250454f4163849e0a849fa806082671d0415c94711de2510c2528703074a0b7c1d8941f02660a14030854d296a214c64994ee82673bc4381823b08fe5484a0040c38b4e40f40b195290019000e0d8859b026622441e381b102662244aad8002802b23fc7184003800604cc2ff859b036200544488e5f0c1604bc30494c500be100448c8f8f018616da00ac0030362166c09988910bfe028445d80151c2a55ec17292fe802b224472f8609207a1804330865d002a0b9490d800a802b0054381872d0e721c8447f897f139653644c646019122397c81e84a50e061cb439c873b0e42180417283b504b2002c32d940e8c031c8439d872d0c121c0c35389bb139e26344be8e051f52276a001c1b10b3604cc4488003078f180c2a394c4800702840998ded0c0206c42cd813311221cb439c90690c160e9c3ad87d100060f1a331c3b10ebd1806050813311223a0c45d83c783621cb4099873920d218244bf873b12fa1c844c684a50bfe4ff46f989c883630f1c0d8859b0266224405086010cc624d4ab583d929f64a7a331c0a10266166c0d883c70c0223a44488ded0cc61824305903d00e60e9c3ad88b50f5251fa331c8e91122151c7b8930f0c9a4a7a300c8e911223a0c45e860116ae274c4eb88eb29f6273a300c8911d061804304903d00e61934a3f460191223a0c4748601076e0ee4173825d0ea601c4697947e878f028409981b116ce37b42ff8703078e52f42a3860913a6272401f950b19310f1e1e380a1026606c45b38ded1aca166c2ff87030cc537b644891430c023a3a331c663103e36c430489d3139200dc01a8339043e276a6d8c81f112218046f646639eba151c982940d1b621ea432e86631cde505c71a825707b601826d8d40d1eba1804448947127f20ef412b825d0ea601841ed8e351e2e36c21e3c1b1026622442ff80a10e063a0c1e394bd0a8e182445d89d31392503401f8fbc9d070b9474143c79aca0f1c3a08b670362166c09988910bfe028438188bb281a4be43d4865d0cc6505c71a89071a5d4be6a06889128e24be42a38601076e0ee417382571c6a01849f6c19712e90f1e39883c69f7b542c42943c78d921afc5b381b11aca166c09988910bfe028438193ed078e3ef4172825f1d2a06ca7ded40d0c9a51c444892f90c023ef41db52f9a81a2244304903d25f2274c7db89c8a7db1afc5b381b11aca166c09988910bfe0284381864d28e23d742a386011d1e4c149f693f9a81a3ef617382df1f794fb67ae860111220ef412b918380c2055c2db4f5d9122182c1d3875e9d1f0b9474746638cc60b9c09b91831b612d9e2cd81331122180c2a394bd27da17fc0d8956b281a04cc448859b126a095c30381350c0614cc6b280a10e0653eca388b67076a31b4a5b93f896cf22445ab8b6707b209fc71a86a51ce23d7400554fb8f52239a9f6c133036222442cd893504ae1afc73786c927da4fe63ea8284a7db06c4099859b16ce373a71ad06513a506c60998891036223a445a8e34a64f0b143fb4e35826622442cd93271cbe182c097903d036223a46b2951528e255dc172957f0bfe0284381929f0c961924005825905760ed41ec80610a9a1fdc3ca93ed0e7a48bca5a88eb1c694fb6252870325764fe4a0f5327836223a4abf859b026622449f694e6836304cc76281b087cb29bc3cb8a708363166c099889107ca397c81e957705ca0284a8381b1297a153402f957f2a2a17fc09988910b360f9472f860b025e18dc6b284a50e061004161941b288651c464941b1aa2a55fc2ff81331122166c1f28e5f207a3594abb82e501421c0c3a08511264e0ed474a8c21036255f2993d47127fa12949938cb92b0653ea993c8911cbe182ca389327288604bc1ec80610c6e42b423a8c93992650fa1f2cd652a2a51c4099957705ca55fc2cd88910bfe028438194e72af61cf412983b507ca0f649fe932720ca5602ac1d3fd20c956065458b09161e2b1c5ba8afaaa0f0ed412c9506a9a71edc48394d2aa2b04cc2cd80a12a2955fe09988910b361afc8ea9576aafb192ca2a557b9122180c3038547025e0182abcca9f08162b12abbc59b026622442ff80a10e06385472f8609207a274c4e480731052542c01f864d10a623a445a947eaa1700d401b833b06860cdc4ed4d659aca1c6439187252a1555ae2cd8133112255ac49a5575807e3edaab7c4c100c135962cd87190266224439194e720d240f438185ff0e4a18246b284c300be078cab74d13867e344a6b2c4a5139225fc4dd897d0d1a3592ab9c6a123a955c62b685710e0155be325956d85ca1a84a2a82098412002aab5c3e51175559e12981b2aa2b224432695149f7b3ef44e9422f845e0aa2a6bd4d714e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166c30b91b8a5633ae45725207a61e211a304c3bb0e9a182430588210b4e0eec1db825f08064ac490354d9926a1814410874d0775533e1ec82770769532e9a386c525fd211e16f88468cc3198458854c782a61a0a67bc62319ed530e56c84cf15cd52de3da87f6a9271ed4472547f8afa1fdaa3dc4350866002a680c2e71a0151d631185baa8db181c301812f0a520182a2ec60f113d4fd609b93f516ad3ede53a8fb71519512e3118680a87b19f423c867ea61b0dec98650278012409aa15cb2713ad507e005800d00124e4c2f389caa3270b7c8c9541b8f5a09747374ea1a88e3a82968c5330f564b42a0cd037077950562cd85b2a81f108c4c652ff8b364bfaa00c85110b2209453a836314b54fe60ec8f52a7eb438431142b180d2257415853478b36000c97fc6170b654be6297800ca5c736541dd829f04c54a960cc8108a4bb42d40305239960a29d45878ac9245f0d7c631521d84fe100290dc58308cd45665818d31161145162d3800d026a183281ecac7079a2a2a79ecf3d1fe93ef66b3954e987330e40304f5d877e4b8a7acc03f160621045504f398cf2120a79bce430dce133c56a4f178b06531a117cf5305b209cc1174ec9aa062ada71ac6910dc938563b28ac09c0b00e401a85e29bdb0b0498782849b8b09d43af4c05a61e0ee25b7c83f1d7114465548a6715a62a546028aba808f1edc92e40038c2e000c0238510962b192c327800c947b0ed414a847e934f093c030498d8576120a050c88d0185011e023891701421fa644188b48143000c24984970c9e192c00687e90142011c324898d162a4514390872d1cc6245c39c85a70022129438185b7147a1a1c3f689a7283650f44768ac1158a2af4561923915752c5648b864f0b4e004458a8a3d8b4e00442db886302a228f4086819a962b192431b914528861c8473189170e5a129438185b7299e1a1c3f689a728ba1c840b149a7932e28f24c6c0030c9e192c00680470926169c448860b025e02848a284970fd21c8439686490e761ce4381898d0ce6398c48b8011094a12d42db8061056a1fdc3ca8a3d033646e495d9419245d263624985a71122182c097864f0c96003448b87210e76125c00984b51c061a1c03082130fda1f4c76447e9911a54a2289c2c306da11f2023c0470006144600884930b4e456408443a79eb22c3a084c7e90cfd011e00184930b4e004408480471106182c81e9474808f042431b8003002202842528703131a269c40d8889111a4a7c32586490c9e003415d84b9008e144c28887230e7a25d4a1f819923fa3c9c19c94c2808f2224446864909724a7c327864b001a0aeca3788e9014212943818b150e4a53e402387b30a9a19cca0f9493074e12140f2934506762dbc4758b0915f629cca158a8a96df48b4a75831715452c56778946f0e063cdc71194b511d650524d3c98d0212000c24985a700220284305903d1e72269c3268149074e4a7a4c6c00302122634434881b1112223425c86370022028425287030c961924327946f001a2c5428887230e7a2dbc0b1945c96df193c324864b123a0aec4ba87f7033247f4076833929e12c564c688890006042440d888d0972125c24880a1094a1c0c6e2945d0c96193c00686490b4e1c0c58a872516dd2c56a3787030e82538c58a833b242d3716001898d021212e4050864b0c9e0034324888d1112125c24885a7094a1c0c6e2872516de507a6e2c7030e82359458a941e9acb206c921498d8c9a2632649d4cb155d263605080030212169c249903d092e030c3058011134e3ce40a484b9074e1244381898d0e4a512c5b7c6370b4e192c324800d28de1ecc81d94f4931b51b431b84a50e0651c40b1941a8fd700fc5b743a7923a192c24182bb001908e611c82a882c7537446241098212000c44884930b4e182c09788bb096a4872084c003092622442d3860b025e40f400980a1021223a4326929f28fe0aec0b194f90a9a19cc987848282c70e9c009864d28fe4a7c15d88e9014212c425a874100c24c3c0b1823b08fd0e9e32680130d9212dc0308163a53e51fc987816282131934084422fa33a0ed20b1c24f2a8904260018493092e224406185a7207a182c08481630926169c448860b074a125c411416382c61c9438c812f11220284381822f074d1986550840b158d1806560894115350e9e44884970b4e380c1d38a8b161e2c2457d8a73078f07046a143a7a90654220b1c12f02c60e9c25c83c7096a46721e3c703094a1fac3e880a1078e12d498743c7a9fe51c4ac183c70c960034257c2010551058e0508163112208be16c83b5096a198403041638fd61f4405081630c96003411784b500c108be127822f0509058e30080130e82077c25781628cc3093ca3d46018d9212dc0b1c64b00c2003412793468213000c24984971122030c2d3860b025e40f424880a102121c9433082d902c646741ef83d70a9a26343004b1d963a2d9e1a4834d14c91a9e2f38abc8c030034162813282c7125c1da8601052a058a300c0130c02098a330c1090006169c2498891207a182c097849709721c940508661074a208a330c01303be125c248866100c2153470186a7131b1ecc3fb82970e011a9e009800d041e55c2330c4970c020ad40b182848c0300340998271076a0b7c6e295708213000c24985a71122182c81e84970186) (ReplayFast.packedGroup 6 0xeb44b58609000533de5638aa10ecf0db4161873d051e2474242847f032e06440cc80612a0a011413f8583047e080479845c9851e107a11dc2bf0475107e1618379123a4d1423f428f8b123a8a11dc37907d2247423f4167a99604e439e94710e0608ec57d8b0f083e2c242e48a8b10d62c243b38b030f2e1a2c56b8a3713fa26f48ac8d25118e156c147816700d227bc1ea84ab125d17265818797161e21aca3885c9156a36ac56383791a4a231c70081e508062a84428c2d7066117262cd8b030f2e2c3c4358ad70c6e51c44488eb9118e2b9420193f50b92188c67b946d2af6180c8b5813513a620d48fc80450a4a55a22e4c2d900be0f7c0e98ed72a7e198220fc23b161e532c57d8b030d1618dc778813928e222342cd941b1516107c55a85c90c4633dc59386030a5a0184094812d13a6413c3b18d9a8b9318dca47441f95162c3c43586370e06107c3bc82bf00064ea48a2885115420efc1ec82c90cc22c7ca4088150b920bc457280a712dd506e2cd888d0c6e04e439e94cb2836188c593860329ce53d2a0dc1390c6e506ca47c77924fd506e10e841ea54b1e8c518828f118d08763bc821c8c4f185c313916b285e03045f2954a90a3095c4468d0104aa274a11dc63729963bc409c873d28e21c0c11d8ad110a2214c2f385ed15be294c30b92a529ba3ed4a77423b8476532c77894cb1c46412682492fe8b6b0f7c0e982d9060d08ee11d8be50ef2223431b94cb02721cf42cd862319ee180c0a5906922d508ee11d80030c6e22342cd862319ee180c29691f90b69413e35292d100161eb4827533f923a31ca11dc637047649fe2cd805f111a185c5e48b272a96525212ac1c704aa0a126f6c3850332121a4e4c6a30a6a334a4cac91d032231ca11dc63704761f743ef877917ca04bc4468623298e536211dd4cb1de204e4a38823a883f223499f423b8b3618dc8a2888d0e06185c5e493f116ae24d409a821d132a272420f86170b364fc44ca821d13920afc12b80030c4e1c0c48e83d91bda08ec243847f03321084a928852a28b2234351853525a2506c8a24fb785b249fc03049958d4a506c00546278b123eda10ec3df057e087220fc99513bd087612b81d3050904e620f93470f1a189c3ba87dd043a44ec09c441fa68e1f7410e94cb0e8251c4587841f2b22509e31b957c883f087420f8b0f29963bc49a387c90fc21f743b18afb0e822f943bb9427156a377c5638a731606065ca588ab507d6348ca7b5427961e18dc55a9427291d107e10e8b0f299629cc57d874128e21c0cac79577089a107aac7c21d268e1d8c53994cb15f62c0c3bc8be52b1e52c2304c89105b24674304441fab22107c58155778e06564431b8b0916061e5c5638dab156a22448ac84c52aed56465818b090f2e48c2a58cd4d1515107e5848fa90d160e645848b03146e27f48ac93bd234a156c20f53a985be166c44694b127ea4ea43d587ad204e04d48708cf6a75339c44e986a3275152c644684350866409c29987ab29621d6a738c6a505ca39c29fac2e727e913563d084d50dc1563621a8433204d4cfe311933ea8c70954a31421d843a4d1c3bc87dd0fbe2f94311958cab1f188c2cd80c10b6d563634381512125562e16c919d23e95626040808308ad40a60049028ab0f161c2ac55639ec222ea8fac88d23e954165f2925caa071eb415d8423248a120a8fac3b7076a04bc8fa4ea38eee000c7db43cf8ede0f3c751544b83da1e8c51854278b162474a1387792169509e0308197289547d612b80609f6f1ddc29686190ab1372e018802f0dc932e64469504855b0ab46e5421da99651c47db8cb9043a2be453887032ac6214c19d834d06c62a7c52b82d72a06561c88150498e0612946af80029b8709cc6e14cb99f6e532ca389409104e27cc44186211f964ffc56087dd18ce36ac557421d9f6e532ca38821d14de2bdc3818a2310a62b0c1a68363153a562452a421d90e63edca6594710e061e5c65c821d118a41244f98a6510a60d84521859b0c4246e2824c637281634c426285c1284e29a210ec85306be0d8c10e89f329ba292a10ed1f5281618dc1b18d251a6208742e08d4315ce4124a504cb9a99651c4381958b13e632e2ac5d4cb14da3edc3818afd13c60d7c1a6836315822a6c529958985ae5014a819587a68a15540015585923a560e0cc915cab030f7445e557f922222f2832c16b0292066a7dbd4cb294e3edc4f99064a267100c5bb4fb7a99651c43818ef11f6e532c38191332afd55f630b912aa26751c4abe944328e21e5cac095831a62502c46285c114d244cc54055838f2e34c446284c50c6e509aac0ca6d26722a12abfca7126722a22abeca6f150e44cc57b4b6b94da2dac54d55778b362f242c58617225604243ee816b0292000c0cd8517021616d2ab5c91d06ca16243f68583268a4ec423f555ba7620ccaaa2d3351e3a54faa90c35f06c2290aa8acab10f2e2aca832d4710e064192a85c59b0c4216ca4cfc785133d542606c8034aa0f02ec18755038b362c82a7fc6490b42509c2ef80890c06183430e9222a9f729fc1a18a94a9eb14b44b58060a8eb0d2c18d4693882a0d34349496b8b360304a3a44ad925625ac25654f38bda179c52d8ae729e3192430b92a48a830f24165839a8a070d641b18a44895b140c28285410959538e75c8ae6a9bb)) (q (ReplayFast.packedGroup 6 0x53b64768daaa9cf13bca71c17929bf004407554d995d21e5c57154cba4e22a3aa63cad50f2e2b6aa5ad3ff15fd52c655b8a7529da2b22a4bc27904fe120aa4ac5892689523e19f8a8aa8eb033ca3a5489885e10c481354818f22073c369546d83b21b4aa24c1d7288950ae5628349153d403e03c900ea837053403054158e063d429fac1d32a7d4fc60ca867ea7531c0ca1853518a66334a98eca0304ea0ff282bc37920ad4b46217843124094ac615e847c9c6b07bc71a52a196063d64a28527f8f521dcc93f4005a99600122a0c8710a8149fe34b94470eb2266c369526f97ca4b42922c2df086e4d4496751f5801600344bf516ba2d6345c18581cd0c4537de03c807b0f6a11044724005800a19346fb88890b36185cabe860320d250528cbc43d11c145860cb8682a2b30e142425145a5ea45826fbc9050009030e35185350185340640e81371bee3402877ce6f103e0ef232ec8890cba237a827c0db00694126310859b110622e445a83e31ec215542a5950d22d53f6e81b93629f6329ec1ad8a489daf0a740d582169d7321dc4624e9d84fe09ec11f4d97817a424a69ccac306aa2a1a696c8351a5a12c4a4b4d2d906a46e48cb940498fb0d0c6884c4184be06ca3f4c355148917e60a88153061117267409496851f386c45a423985ca559a002d4cb000a2bfc583868b0e7e412209cc2e507750016a388139000a2c0c11c828f13e618dc44188e9158e186c2e48ab510ee102403794a325410a3e1478239027223a430d85f90fbe531c5bf45f98c361fa22e4c61b22750a3e11c828f027111ce0be8fda851f23a469c4255853e0eda11cd4cb000a2bec09c88e928e21c0c94f8b0f0b92095432484730e8252d430b859b0c9e192c81382bb0c922b94446828f0f5a32e49879345151617e452c934717ca0534305874d188208e42424c41880610a4696447396061cf4539847316121d94a58934509764bfa49ac60f114d11ce39e8a730b16193c325902705760a3c3d69345287e2a2c3b18d4c84ab001409c94cb11d251c4381957d04aa24d45818b090f2e2244239425582724a7c12a85c982724a7ca65800515f62c0c474870318fa1924325864f15ca409c15d8c410e822b5c6f680450b92504c58445c98c9e192c81382bb1bda29643248ae50b9232e4545848709060db42018d2d9b4e2a82620c64f0c96409c15d8617161e2c0c381873d0b1629cc3438cb916121d946204cb985761eb49224c7d8272001494f94cb160623a4a3887032afa1d0463e8b090f2e11cc4488935926a52d2239cad7160611cc9584c7daafa0b0c6f680450c2e166c44693f1164e172430394e7206e45aa620d4df085211fc1b294b096af0a048ca45c985860a3c2e4933f132a30d40cb816300c1001609c88e9000a189e441862122da01bc45a8b7f1c3605349b1916a800b04e447588e9299651c43818ef1253e2c14696874115b20014313864915ce2d5c585948b1d712d5e327864b240a2b64a79828f261e4d145468a1f14b617e616187ad248a223430b83850d0e17e424287df1881189e0028139253e23aca3888e929963bc46968ad9160a1c0c12a8b0b2916189ca7189358c2e11cc743810902da2d5a313cad90c4e2c1212ac88d051e2f249879345029a0ffc5f2927e800b04e494f88eb28e223a4a658ef115fa34b456c94f30e820b0c582868b0e060954324864b0c9e4814002848708fe0a9c63e92452915095609c88eb253e23a4a6594711de22bf46968741058637b452d8ad929e62c1412a948b126a32e4a458b050d161c0c4ca8c7d16af185c2cd94890b6524d65858ad9160a1c0c313c89108e6538a12ac8eb11d20b0c6f68a5b1a5a2b64a798b050c2e166c4468b271792539c12a86271971095644682c316ae095449a4d2d8c2e1c0c39e957d0b1629d4324868715ce066474e4cf78f1a0fbc45e493591222d5c1478b27126a018498789d7104204bc12f83ba9973287c546425580b62f9412a942a90a74c3c211848282c70de40e9823e8273214c09c9471197218dc4418cf728e62d2c0b14cf78b36188489d87dd000616ca65cc853197204e430d859b24de505265cc1390c36244489d4853997204e2304c36d0ece3c3caa1416787820d542294139a8e2059c30481392b222c3a09cc6092886059ca6594711f62059c304944328e2214c38194cb02721cf40b386091b2e33dc77894711a5a2b4c5808ab10eca377c561940b0bda53c452a4d2d8e06532ca38940b0e0651c409c873d02ce1824a218d2d2996365c67b85ed1dad3ede27c8d309daf231446487972a2a105452b8289153d365e77894711b2e53a4a054d97a88634b44ff931c9a5b365c56a4cf782721cf4a65889108e5214ea4588c48ecf0b84696460982721824a388167161e21ac4298ab5118a23248288d8b0f2a100c67b460990a651240b394710c12532c09c87030ece502a239c61708e641a497f47679192100c4628795111a1cf42f394ff155641446c58abd0ece2c62429d4cb02721cf42cd861710a65052751c08500fe2894267850490a72234001906921de2f92304c16702721cf4a388ad90c1221ac39e8aa9118a23246c58795080654443b38a948c1304e40b394cb1de251c4304873d0e060a3c4298a7f06aa53ec55d82df084225ae98791f48c1308741478623111a51c4ac58fb700c2) (ReplayFast.packedGroup 6 0x531c569563d97ca1d6ab1dc16f0d09581eb038b12ac7315fc33f558f99a2563c568563795be2b4457b8a9b287629b2b1acea518c9563eac78af6ac67335c1de563191da228ab17cac111da513270acf692af2102c70a560ba05200348f8960b142d58b65618abd15764434560562b84f61feab14c2c504e209ec1da562785020782b0ecae9154a5874547562580263eb2b11c8ed1c1d5886675902e85670acc429561f871206646c7477d8d2e095c3be875eac3b369c52e561b808a0922b0cd6150d9a152c030561782c21152b0ac6d105021b32ad0cae72b422c12b09c38b1df158461528760926326e44fc8a331261583e4d889f1145624c2b06c039006a1792b05cfa91375553e223954eac130ae41008246aa03540455b4dd78e765652680c5a111220b64411903f007204dc680865f1bae0024052830104a9475634d91d484ab09541dd5607960a2a345648a7523ae2a8a641c1ef190558163fd87f105360b12b01cad115a6531c5338965152958063cb86910e1e446aaffc765151157f6074921eabf70ae4123503f85ca40faafcc90b235557deafb9565119157a62d085dd0bbe0224af455f79c1e06c2afacc650d9957ce39a95a6a45718349158606abe32b0c6928ac4a42f0b7c2199216abdf0cf41a28a5eabdb0cf468855eb958629947d48ac4abd3433430655e7886610d47988334abcb0a0c2004ca781c2329aaf1c035006e0cd2af0c40b1db151f6299947d0c15434e38490d2abbf18dc7074d01826e20744488d010c1a14b48ce4e738f0e39caaeec69705b2074462055db80b607645a255d98da6000c36755d7a1c2098aaeac2df0661574e1a281ef1022320a36fc2c9067a1b7c6ae554b8876238a87fc031005a43faa29c43928a610ec006954a9abb21ac6ae51bf8d4646faae8c3772b9f1ce443255cd957a37d4573487790e221dc589547583de51d2ad2c1d72b4924e634b8938a0cf419c54f55cb94a62d4454d55019592540453a55c5887a5712a58d4b115cd572648e82bb0ee61eb43f955c786e64f0a36fc6df190532ae48b87390b1632aa904c42f241145d61c49174ab8b23fc3db88e0ab87100c60d49cb8012003400589caab831a5c3b99446ab7709ec3fb42e98022004c174544b857a07549004f4d84fe1b5276dc58b1db5346e7a68d1aa78b205c9e253438b4656ea419c43d10653c6e1f58f1a879f23b41e753239072512a50fc829143d4a4e39b9322814314d4050520f80a64d0a8f5c887241d44e64409138987b0b8c9494a2387c2288a32ec7b90cba1a74443913d187a237c33391eaab7f24447e54ce7922a45cc6738b48a7c31ee4443890111be193434e865711c205f48f5cc350e0247ac14f8761288e152c94c40d1907e0c6406980d127c1346e97e8d1aa96320fca5855bd8e264372722cf4d1c892d9616d8b64803722fc00d54ef86ca53ba158c08305613cde41f8f36a80300fca0055bb89d2177251ec42314794b8e16c92e2a89f00fca274c99807e3262a4dc599293556e647688a890671f14419493d8e9a24f2adbc8ed1bbd4b5602f92d49e37016c78d4ceb908633aa75ec2d91d7932e633a8cb8a48b222c92244d5907613521e7c82b079d512e384944a9d43223c750422f80be08baaabc5b12aad4aae0be92aaa81700fca05545585ca51529dec6912779287e2f68a1ea6471664991534b86d24d2a9d0d3a102294a564469294a1e7210487952b980264ae292ac91d24a94af621b92bca5d71c8c97552e1807e4b822e4c8210b9134b62cc8d2ca6a322349a84c7d807e31f20b1c2bd02c5028635180a0a97f223ca5f4baf8f1a2ebaa16c87128594d0e1419342a73b22040374d3d8d4234f2940c69525014e061b6939ca6e71c149b94b2f8b7e2cba974c65327014a4634d9290a41b221c90652b38b364aca961c88125853e8e41392e8968720f47d14a2385ae2d0a452c03f1149266601f8a2288db11b44cc4f71910a3dc266fc90919bd3d2e1068f4a9efb00fc7be4ec18d4a3b0263cc03f18f12e4601f8b90a90300fc42b4855807e215279ec3991e7933de4898cf6a7731a6ca404d65885235924cfc883133d3a0e4478e829d1f223c7474b1f85d62c7a663c365198d42e642290b8a6df194c9dc529785b64dba859c07b252d319e4428c66a1171a5485949fb922a27ea2ebc5d7211526ae24989aa80a70a0c0295201870a4802adac081010611627fec77b1ff956ce3cd81f31c8556c63c288b4ab5f210418c55ad83ae54fa8ccc1d1233156ae2a986ccab5307bc62c55a195b2568455155a783ae0e04ad2d1990492091415c82169a671c3c69955a384f21feaad0d0fb14b5567e0da8d76aa5354a44cd875eab3b07bc114559b87062192accd0fb154939662678e58a213101416891089a372a9c5608ac525ea346aacbc27f00c156561c58864ab271c246a155918aae153c3fd558f8e1e29b2ac5cddf158555f66d38a42aaf713c42b955778c1e4922ab4ca812acf3534534554b801225faaa1cce51591548e19f8f00aa2b0a8c10b5511a9b62abaa82d52315fd54066518aa2a9ff54bc68b54fb84f209ec18654f79bbe2b2a8fac00923e953d6a7e8ab0a9e740545244f678c1e3d9a8c0c0bf07064602a78c1a3006d53be16b93b12a0150a61b58f2f05ae50a441191a70d4654ba869c2d71a4a46940f2840321a5))) (q (q (ReplayFast.packedGroup 6 0xecabb9c6550bbd5dc641e88c697771cec5dd576f94fe366c554576d8ca619f2bb5d0c318d201e495f576984022faa90ad0e1242a0edab4fc8850c565a7abacc5990bc217740bd9758aecf5d6c95f576582f64afa735ce6b1fbe231abaec0932eba430abb1c40b2bd95d86439887515dd592e172964aaebf546403050c38b32430c5c0575d8b325d64badc07902f631a46d75759a57e03ac2db80110c66130a049c5990b724f1c04980112eaf2e04a4c85e0aeab4abc44f567d8b3e59f2ba9c4e909851e0e45c878319215d465528b0728ca56a2ba7c1d900c15d3640b80132e97068c7d05741840a2e7a26bc78527a1133626484cd1669122e24584d6a27f221445b913f11695cde25d85bca9ef53dc55c564fac8a14e2b08cd472c2153c61238245057a078274bc6951886284c2158b72815f01041c2974105864dfc9008f31031a02bc13f8587923a121a057c0412e860b0c1c2937f240207fc2c3818d00c2078405794f109ba12cc28c8e9722b2121c0bc815702213a5e3f19736815f0e140578e968b0f017402f858703c212f4632964f0a315be61c280412df2091aba4c1931da95d1e0b18060ae8b136428b5743870a02fc0cc8ed4ae83080c15b824688fb01ec03b82b7048e30d423e573fa68a2334030573d802203c2b9dc4c50d793a5e06b818d1d2d5ce640d88171cda081490157378d2a1c7436646b9836a54a434486b8ae6b22d42a88686ae6715942b88684ae6356fc87849cf8b3a167c4e752e581820e0c972811aae5f203ca1d567f858a0a5414c83b4a65724349954ce18bbe037c6705293a52659fab96ca911b3629e2b95c54900c15ca602a8d3502ae2fb2b93c91122555c9634a8822ae4749a45655721904e3d42b8fc34714b13c2e3bc8f0b0fe55c7613e828309055c6e0ec86ce9d2315fc7484bbfa43e3cc45df57198e3e437a36ec0cf06361b742e757178e1a446ab8ac7690ed624cab89c43711c526ee0068009001626eab88ca6506c6292ab87c1d10d9d5c3662b82a711bd5c2e3e288de9a6f1a5469b57098e1a52028acc18d22b15c1e3db9196ae0b12642765703a20e2af2b80c7890fe95bfe34a87190df15bf60ff919099c3002467056fb8356083ab7cd2010346085ab7bca9706862a02b7ac7af120e237ab79c6a11a2d09ce1398262a71b0b5c9c6537194260814b7893710aed5bc61028830a71b03749c651db880a476ab77cab3080a2a7ab76c6a103fe590a941c6952505586670e96189f172d140ea806096370d2458d487b90f63e2ab75c71b0d2a591a5dfd02f177e40a29e1c33b27863e02b74c47f090a4c3c9a2828302a60ffab73d6a515a65b963888af6adc72d4452c56e18d1a2cb2b6fc2d110862052b47c72b2d1d5b76a488facadb71f9414a87589a0f1c146838242821b120c086847eadb307f419c56d79a4e2a12977c20525dd48ae915860cadab080cb69c04104855b469798f50ad9f1ebc39186fead9b0ad439e81fb038e0902b65c37300825822b64ca11210e2832b63d2f328ad12be15c84aead8b536c57b56c3808246d2b60cc352c1a425438056bf95fa24a453a5679acf22b0a969c05325a55af657e8c471609321e5738a5b151a2a8c1ad8c86ad770e4412056b9963e2c5c54553218e6e4c82936d52524da2912b5bc1d50481585638e86952c2948ae2b3849924553a4e1c28e92a2e307448b84ddd8d2a3772b5ac6a10df5594ea53885499272c2c3468afc9793137425148d99536324cb2948898e560902326cbc90f52193444488d8ad6710bc3e088e498ff2c9c30186070a5a04a45f28c7ead6307647eb406d80da31a436654d18ec61d6a9c6c36906654be63858858999b4e345614bc9979222242cd86172126555c2d94bc98c9a22245e481350b36185c301890529a216242c1853925f210e466656af8e163d42769c2bd1da55ab650f8a5aad570afc0e98248ad532aec1aa8a7ead4f1a6c0e786cead4b1c143858ad091772fb403088bb04fe1b3ab51c2bf04920a043fa56a186fe3d22b4fcf7111715a769998854ad373e0442a56999f023262b4bc69509724754b4b8822accf1a7cb33569785ce00da6f0c18d1bc15a565848afb0eca2c3ab49c7110e26299ab48c20310615a3e10186fead1b0b647a983df04e60eeab45c7af16e14c4621e9310ad132b04b43cf0114c9239e21e88e6ad0b0d445214b6385c22d8ab41c68b21e55a06345943aacff1a5c94e514591d24512b3ec0b30b7159ee834875b20d21b043b0567994aa2b845589109153959dea1d8aa8aceb2b0c55e8abb14ca50ec54954b1a9622c12b39c6c100054bb6a1d84cf101e3bfa888c72125d91ef63de9110ace313b4b23566fa40639b2b36d6450932591ab35c7bd0ec14bb63d792ecacd310e4988528988724a22b33c7c309ce1be217bc91905ed599603b807105ce575ab31cb7d001559863398852acbf09c4131565d9592102c551565b8ada15c437c55d7abae0ef2b2cc29b052e1beab2bc67110bd595614e82a10df5594e56f8a9b1b4e294ab28c2570ef21d62b27c6f70fe93bce02e8ef2ac9b15ac2b38d3cac97094c1dd56498b4e16a401b560dac8e30d45b986fa806f00dc01c86fc99c30034005960c964b2c9467052b989ba4ae2b23c6fd23fa1be2b22c56b0ace1be2b21c6fb0ade1bf2b20c383170d58fe9878480a98f) (ReplayFast.packedGroup 6 0x25de014902713a623ac5e249718016003400489eb12c325dc4b0897092ef00a4813800b001a002401c80331e62163c5e388eb13ae1c941618fc71d8a04fc37e8cf1137625dc8178689142e20a45964bc78c7621d4006800b00122f1c4eb8027137600a4813803f0016003400480390e4a5ec25e3c029204e274c5e249eb9396274c8f8906d12c300a481389d312c227cc4becbc5240925860149027001a002c00488eb13e6275a3c1c87f19cd101e4f5878282d304840c184070c7a03340b44955885a0cda014c02912c2272a014c00d00160024b1090850052375c4be40298012002c0068cf5272600e488c91f52dd647c42678029142e25548f68bc7276a574c8795621801600340048039223247d4b7591f119ea4e4c0148a172c424bb481451198052285c004800b001a33d49c99119210a58848149681172a47c2b10c73b178e4ed44aa91ed0052285c48b88670702588288cc9170012002c0068cf5272600a450b8c3323e2133c88c968320512f1e5e391f50e5a38325e3c64d145244448f880090016003467a9393099e163c01488ff142e1a2c5e3897d2232587e77f9084978f44448f880090016003467a9393099e00a48798a1692ab3cc4006800b001200cc5e38954a0db3bac5144bc78e762f1a4b0c00b001a002401c80332f7125568148029142e2464006800b001233d49c9933b1396217c619872d23e25a044bf4029a142487c7988b97205e002c0068009007225840198955005247b48369085122e5ee48d589cb10be40a4381872d12fe0704b0f8ec5202a4812b0fd1ed001a002c0048ce512ed578e3968b92a0db0ddc5c397ba93a7487c006800b1e6200246f997bf210a274c7cb83772bc60cdc47f891905be111a4e9d7bf210a0024005800d1be633d49c989d3142e210cb0f906d276a444499688ff1c1a44648f889cb0e5a40a40f784cf0d7a25fab0fd7bf210a0024005800d1be633d4019961ea0db285c6f9906d2f7e42141c1902f05920e2c814833b23da102c004800b001a33d49c98843122e30cc5a991f0ac1718ac9ce506da3da285cbdf90851be6274c006800b001241b4bde89d7122218ac6eb939d2c155efe004800b001a37cc67a9393007200cc2f497b913955ef6006800b001200cc90f8117017e029c045902eaf77003400580092bc60b7caa7408b905a0cf40454d75838235d2bdcc73921d55ed605e81950225569e02a862b050634d2792c5851e49507e31585b69df302fc08b4df3a04e002c00680090072487c6f98b9b2f7137ce77c9027000a002c0068009007200cc6f98517283e33d62cc8cf48a2f162c28b4df3801600340048df3210a17ac9c986ad19e937ce8f889d3001a002c0048033243e53bc6f985990b5e507c08981170e5e06640ca833b12fe47b441395a70cd25ed447889d716fe34d2ad3c00d00160024397897f104e44ac4748f50a9df274c005800d001200cc90f862b0b6248140898117104a066419d91ed20f723c47a84df3894a00340058009237240bc414907b283e1cbc39e897f1be640a283dc00b001a002401c921f17353be6813800b001a002401c921f1df22e6ca0f4ef980160034004803920f5274e005800d001200e4019870313a647c477c94ef204d3be677c89cb0016003400480390e0641ee01990ea9df3274c8f88703001a002c00480330e1e1c1c4be91f51df2569c77c8e7f2c26245c83d49d38e06002c00680092f762e4c4e957bb80123cc4005921f001a00e438197b919bb337437e57b59ea21c0c005800d001200e401994ef8e1643ac4e54bc5904a303c5e297b523d92f16a18870306760034005800900663cc4a7791f10e1a2f144be54ef86760034005800900663cc4a77937f12f953be006800b00123df41a6902f29de276abdcc00b001a002401c8033283e5ede2c587230a395ed6006800b0012303c50d835f2f670d545df89daaf633cc470788c523e21e5437f57af80e201d403988ef11e24ed44eb97ad8f0a34d228dc4bf007200cc397851aaf57244c77455e98ada137caf457a98b72154c6b04b85a0ba35422ebc17b01da175c5c243b989c6178a1d9c3b910360eca744c6291d11035e05980d702255e9e5bf80c121015e9616b8f489c7f38fc55b82d115455e8e06f80db2cc600d24d4c4e926ba26a426181d11ec95e862ed817b2c8d4ade95b86fca523010c28f4fe99fd23ffc06f93a4987b284c27482050e3e1a54b2196f1187a00dc1708e49252257f28b9c3ed22e55e7e33e86852aaf05540cd550b8ade14727ecc6ad0b6d3f2631590811fb222f277cc3751df12e3e57a92df1f92555ca8544d3ab66034c06884d3171d3716029815b0d46154c2498dc500c15e762ce84b90b76014c369579b8e265202bccc3790b695e5e4378aa50c9a2a628a6c88b22995e562c7917eaf271e54918579191522ab2bc7cfc70f4e223c94c8756af1b4bc490f578baefe471abc4c40b238d459648591651036206445e878d16fe1e2c06085bb00fa004c261577d8f2a53b27fac3bb076a05d48c24fdf89da36dc03d977c9e7b3fd479e8fdeaf0f2a9c4768ab69ed33da45514f3b9e762c4abc2caeb15e61d945774f159e2a2b72bc1c8cb0c765dec46357818b125812bbfca9908162afabbec7b127115dee57388ed15795de679e8c1aaeef596466c56ebadfe1ec4b75577587c2)) (q (ReplayFast.packedGroup 6 0x473c40c8869007e232c5a191070c6e03142ef8abca3eb068c107518995262b2c5328881158a3b1455387171f522b0c52591cf007e146c8b2c1e52ef1146e38b85ed2506146c56042319352292c55d85ed11d2473c43f8ac9104a08c453291198e2e5202118cabb1036205c88c87030e221c2c5608ac303ae36b45a28f490f5e4644a3082310df21fe42488db70182358288cc87f159220948e79480935323a48b2887f23ea2b2455d89a92232206c40b9188a3eb23a48e791f4a417299440b87030e1a2b0c3d79777271147d62c5887f1592209440d8819017e46e49ba85b925a653ec3fd87f70e06235c3da87b7290245740c794ee9353299443f8ac9104a222c8e7881b1032211455d87172902179c05f91b90b722af49ba85530ca62f6496985dd1bee036c24884ef1352130c8f8c27f1fa947b60628bd8a3131c0c8c45165a2ca43c28e7ca9316ce2c5c999881b1032464e05f91b303a64dd28c4c7112d422b028b2c81922c702fca0f513f8c4646e288cc887158a206c8d981b503ae350c560508595922b0c38589e3159541b63858acb20da2b144409084a0db1c2c565906d210b278c564506d8e162b2c54988170f0a3ea45328c81143e29f2817c5ed26e540a65608827204f1c44a404c679922319a7fdc43d087e4bbc0044d83ade230f41028a1316e605e419a84e91b053df62c688149773199c3328bb89e6300b40178c5913b10a4e46282931191301e1c28c069dd3002432b920a9d7b07044178b5b283d218648688612b7e206442f87390c56507c4318e1186024592430c90d0e5a1e14adf88172bb61b3c4308c9105fe22f21f3c885227e2fb431883e71171381e31d8e109c0b0df494d4cf58e66336c25f8fe32312147c33b900d0b7a20747034cdd8d2e1dec44088b50d9a32f62a98c88978f10fc0044bc591023ba25d0cabf14d633945754b25921a582a250c75b14061fdc25085830a6d275e80788e10ae2238a4e9c5550b6506fe48681be939701ec224497f86d60c224b0c40317f918864df85bc87c716cc2db855523f106fe1f188851172258431081be92c30f8c44288b71172155c4b082d9001e25fc7aa80611d7a025496a497f80b6056403e41bf87c6221445b88b905b206fc13b8c9092e30b6409d8255089236524b0c2d907c6221445b88b917422fb43c8814f28c20744971413f9f42126c37e40398d4a096c3ac400b8ca65c32004c13f276a002c006800900722ee48f88f3112aa25848148029204e274cb6787af13965bfc38b897f0a37209ca40413f92c240a4014902713a6002c00680090a3623ac47789d723da25c409f902f06b22c94bcd897e964b2ee48f886950016003400480390e322c924bec713078d146e014902713a625f44b090290052409c4e9800d0016002428d91ed027e3df4817451b92c240a4014902706be25848148029204e274c006800b0012229464791f50a36272a5dfc03d09592ee6014902712c240a450b91ed06be1c344e989db17724ed250bc961205200a4813870d13a60034005800912e2285c4eb813f205e0d64a404a1792e2276c9da8961205200a4813870d13a623aca184693807e1a4a373cc5d0f42156c37349eb8842464c19c495592c240a40149027243e00340058f3100120d7c4aa91ec93b7276c014902713a625f44ed8961205200a4813870d13a600cc65e91ec93b725848148029204e1c344e9921f001a002c798800913d647b44b8948112ab0cec1a6895513b527ae4b090290052409c4e9800d00160024226835f11e2275c43f8a17172240ba4b0c029204e002c0068009004247b44b091f513d623c44eb862b2f5d27ae798800b001a002401c896123ea04448f889eb0052409c4e9851b25f2272a088c71f022127ae01091ed043200a4813800d001600241a497b292c300848f68029204e274c4f5862b12c24ed443f88f91f9600848b68ffb1a6a393c5bf8e1b02a61aa41694b2d8e222e4250bd1ed0052409c006800b001223c4adf89d693d727ac9024407880e44fa4f5c8f1178925860149027004247b447788bf13a600340058009178a275c4b0834910aa21644f5882710521c0c8fa902f03ae3ff482387c692c3002c00680090052409c01091ed11de22fc90f8f3113b62584aa79193066927ae005800d001200a481389d300723cc442a8859104e1c0c8fa86ff0a3647c438589ca92ef09c412149618052409c4e9833b06ce473c42a403390fe2d2a010c00d00160024010939312ee27ac8f88961139600a4813870b12e20864006800b001200cc90f8cc9210a287c8178bbf027e285c902834f171527ae0109393001600340048039243e3cc43928cdc92ef4dbc70249718052409c006800b0012209441489d7027e40ba4b0c00b001a002401c80330a33162c39e851c82231a5437e402192c24ed43268a290b1e487c7988021142e2424006800b001200cc16185190e7a1c944e591f1099e25c48178379047e587c1bc81991bda0c1408849718a3200a4813870312c24ed490f8f310042285c4e991628a330b0c4b093b50c9a28a42c7921f1e62008450b89090052409c005800d001200e4019824704860de41c29085019e14644e592e123e21ebc37f45198b1614643fd86cb2c4d258645f800d001600244b8897713ae009c4b087c713770b0c39e8e7692c3002c006800912c1) (q (ReplayFast.packedGroup 6 0x223c7294cfb961e48c45884c979212442a611d6d32d752f7640c921893530da47d549a5aeda2f64329862d01d238ba28dc8190b6616dc25d80c100c108c64128f5081af08c48e78a93102e21a401f80d7157e1934446888311222b2c5628ac9154e3cf441291a515865de40f28e6b0f2a325a06bc0d7157a08c401f851b15922204442887f1e7a2b2c4d28abb27b6205c4348dd51ffd269628d8ac9110a21fc5658f3d110208c49ed8a930a362b244428aa710fe2b2c11890030a362b2443f8885154e08c48e78a931032205c01f89a514ca1c948b286fa934b1c5c7a88dc71052292c8b18a7c8a3708c48e78a93007e2254412851b158a221c4478aa7134a2aec84287a72ef207949418bdc934b146c56280d7157a205c4d29137158526964128231239e00fc4d28d6b1581269628d8ac50ee6269228dc51b0e8617c406b8abd1032205c30785b3094a26a455d900d097612c4560853d0eca308c7d18ac298472e9c6a88723229e5e824d4c89501ae2af43078d6101ca209411891cf210a26a45eecac113bf1c447a849a981ae2af46b082311032205c38c8c9b13525e8432a85e10012598c88b935d14ca02e438b969914f926a638c80d7157a20648058d610462177c455952f14964afc9e4816d14ca4a1c0e58fd481cb24145ec86530d0205b4072451b904a08c48e7881710d237f467d889f15821d8c28d8acb11162a9c97a8c8114ca269455d87171ea1146e3b1851b1576269640b93d08a3722fc44a80d7157a473c40b90850e32326c28d85ed149622ac32a80092136445c53248ab902e326c40c8daf0bbe036c06f966326b9146e8e78825046221521cdc9050ca6239206bc23101ae20945648885110621fc79e8abf17fa2b2a06bc231239e206440b8869007e3d4442a87030bd6179c5258abb253a2b04452870514ca2b0c88b8edb008213742708009031e035c4ef96fd03fe2b2c37d87951cd626cc4488abe84632a4c434823114fa20a41cd90f11d8a22044418aa7158a2afc4558ac10d1a146c55e858f2dbd146e28d839b21e2220456288ab1d8a3cf45538acb046223a48e78a931032205c434803f108a2d0c06285df0bc218dc32a8651119600243cb8ac31fd213a488b838f1e3204640ca866f16fe16cc45e8e4f098522ae1cd90f111022b147628f3d154e2b2c54991cf103200fc4d28abd11562f745a149a591062afc4408ac5159618ec455cacb152621a4bbc88cb03ca1e543cb928315850e6e28d823114fa20a454982c911d2473c43f888b110e2b245538ac525ea26a41cd86590cae235c4558ac3171a0bc40da80a7134a2b0461190e91a361c2c3868abb14ca146602085189a372af4a4085e7097e2aea611c819102e1b4c3c49374934b29f44148ac50d22206435487650e0a1acc68d84a51a3d22ae0048a7d102e445c53288ab12fa2b02455c8170012445c38c96ff2cc65ddc7d684d38b1652421cdca93239e23a41188a7d0a36222c4438ac513522af401f8df718462394201839b1586222c553887f1592205c60d81e523224a0cb44439b91d221a4549823114fa0b24414851b10fe221c56289a5143a473c3268abf1592222c55392f513522af46fb8c2311ca100c455881b1032205c01f8691062e07940cf8c7d171a0bc4a16839b011e034c0da80a7023a092c0d980a513be12245af84d3109a2e72611c7950f5e1edc56180090d22063c8ae8abb0e162cda455c8e9111637dc3268abf152608c453e851b13522af42c780c511561ebc3db8ac30012063c8ae92e1157522ae0628a9311d208c44558a7c9353206432985df018a036c06f9385115723942018c7c8a3708c447491cf1032292c455888b13522aec611865317b237dc2ee902f0f5e3a3439286f10a362992817c81909de31a400893c69d1b222c40b87af0df6239415192249847292c4d48abb1156222c553864d157e221c1188a7d10522a4c16491cf102e00fc55e921f019e163c9708ac115861c643d78e8d0df526a6455888b154e221c1188a7d105223a45498819102e26a490f8ac10e5e4a724d4c58b231122ae525823114fa23a454990f11d8a3cf46d38abd115617b455d862b2102162c6de90d691572a4c1188a7d14962b2c8788ec51e7a369c55e8881158a2a9c8e7881910d200fc5a180c51156177c2f0863709c6528c56148ab9496473c55d88ab158641b48178ac09157292c54991cf21e23b145538acb046229f479e8da7157a2d0c062803f2ef2079441494811032205c38186fb2c861eccbb98008846323a48e78a93108a26a45258231184629941ca920b159643c47628aa71e7a0b44b81858b103222ac94d86551b6a05b42ef529b8012194494d48ab91022b1403b92d50d0e324445582b50fee1fec3d987031f522b0a96ac81b0bf2066a94dcdb52aae19f2905c9a9184608c452588e90b16482c8c4c65323125db434280772aad482e2c5920b10fe2b2441291cf157a40a62f59480984708c44748a93102e40a443f888b110e2b2455388250e7a162c7159189243e2b040eb8c22a43f193455f8abd0b1e5b8456251898b16222c40c86531bee177c342816d001140a611889a9149623a48e78a9321e23b142c58aa71e7a0b44b81862b2aa64202118c9a91496473c40b8abb0bda08c4878918920521e1464051899d8a3cf45538acb149646243ca8a9305a2) (ReplayFast.packedGroup 6 0xc246e183b5077605d44bc80089df70df444782d906d63bec6e1825f061a169441186a300e254bc04a83b7285200240be85dea85301e422486650bbd3bee44783b507764f1c0ba90cd001219943df85df0bc620742b3876092f302540a5813b0b32196ca1492c086fb223c16c8efb07ae0df46e18309076a3b741dd84210846002404a814b219a04ec2cc85e112f257a2aa7c093094a24a22d2c5a50b4601c2aa6c8df11c238c4a95c17d0011547681b83b6aa1b0db460154ef903a467418085b70aa616e28c7c88f0866463aa30c0bd02b616da89dd305121618cc89d4ef987063be2a16c07900f6111a59fcb3f269939f673e8044a78f0eec1da817508914ed62058bfca72710ec21c8008a70b199c004537b876e533c0a78060a377482c2db900b016f02dc0384b27964e46ec038536f8bce502a8d3c2d706d6469c03b8179042228b2990c69519aa1b3c2aa9194979b169c5e64139911e097c09c5161923a458297ace6f25321d6a50bc431085e285a931c9051032498a977c45f27294b562cf859d00e2207425f932092ef071c4bb951ca597137494dc4b10a294a565878b11158e56e455a504d8caa4132937c69f09d248c62ee8651244b1784bd085dca43f42e45728a590bd22b5a842c69521161c64aed806121e21c642cf859d0b3242140388ae514b207442f48cd5097e2b5a905d2b526f5473e32a8e87231305b433f514f8ad214ea885c6cf0d9a0764ab750f18182431e31685b6a10b167c2ce859900e242e40e8902aa0db0a040ee5057acb6591a039c71f00e5400e0ff81b29dbb10941da4e8d884a0022713c061057a37b26d6ca5d069e2a922d4c5a90b4e01c268dcf3511892f260be8e2680e71a547a44037806e01d42aa855717920de403981ff039232a639282c304812f2605c859f0b75273e446950c8fcb4ec49bb40738fca01c603880728fcb00dc03a85550aae16742d94675819e468a0c4c94d031101d61bc8f6f268a5d7a01bc379103e0b6c16e8725006e19d403a89cf09721554880973f017e0bf43f249cf8e4a0b7416d881f006e20841bc82c3139e152c2ab8bc90b7602fc17e961a939f01d439286751b5a0b0c88082dd05b6207c01b882106f24d14b9f8061017e5aac02284dd17921be4b3687cb139d01d640d8b4a80e701d4039800898ff20842d949cf890e05bcb7449958c76362a3f1d0b9286119d633a82fd05b6208406080bf01721a741bc80370fca1f8c03082bd0492011426e8bc90e921be23f2c555096201840228ca88fc71a743de88210a96431c2518bc90dee011412246758d3a1c943f187bd259619d23f1c8210b3e1674a9581c9006d19d682b87a7218d08ce39287a720da2c444ca82330cea1ddc2c487f48ceb2c448368995122255341198f4f154a2474565834916261c9434e803f222e04140ff87e50ec61de44e79189007e3d3c552891d15960d24392810504661a7488b81ff0fca1de45f287e30f4e1be433a8cc527322b6c6598ae88ceb062c0ff88550cfe3d5c33a8ae88fdf2234094860a8fcb24743d3869d0fea19dc338858300121fbcb2487e48fdf04140f2869d154a5e3cbbc8ab88fcb223463f46758bd6551c52e45d99b3a2972119cf4f154a2474565834912222c4c392869d0fde1f9415f82b91a3619d41198061031606540048a5d1936367457442339e9e2a94565834905720aac7a787250f4e1a7408286f903fe08cc87887570a8e14acb22851f001213b40b685d90bbd346e15c82bf0e4a1e9c74680611dba00242938d1b20061d6a76ec7a70d3a1c9437d8079057e1e9c34e8e8d00c20ae41558f4f154a2b2c1a4872503fe08cc87887570a92151c29586f90cfe147c7ab84ec9d1b0afc7a78aa515960d2458987250f4e1a7402e8edd1d1a223c3ac875704be4212746c2ab15963d3c7468aa49dbb0aac7a78aa515960d245898e8d0572002476e805d0e4a1a74bc749959e9e2a9439287a720da1a74588899505860afc15c8acb06924594030914f0012326c2c18ae90fe21dd45898d9d2216065452e514f8f4e1c9434e914f0df5462630786232ea945963bb85890fe1453e7a7899505860afc392906d03fe2c441558aa515960d2487887a70d3a453c3ab87f10a8a42128a7cbe50fce062c885d2b50d0d43c65658aa51102223c5898e8d9ee62ae24cacf4f0e4a1e9c8368b110fe63a9c3fc87630ee61dd45f2858315fe3bc4589910b0012062c8788e8d03ca07fc8a78869111e2ae445094e1077e2654565514f8ef21e9c34e8761210b42147e350f18e4a1e9c3fc85830fe62f942c5877315fe442c0048adb0ef23a9c7a78aa50d3a1bec0c5871103fe43c4b91510b8d3a445a836c69d0f4e1c9483686faa1e301dc8748260a0db41b494f87a7162223a439291ad17ca065c16187f90b063a9c7a781e5040600248748ab9132a1e9c39291ad17ca055c02981ff0ef20b0c75381970ff2160c101800921d226ec34e86f9210a4cf46b094910b75265655282c3007e265424194ab2b85421634e92992c924212874d30f084a120a842d295253141b6474869d11021e9c3928f0b19224e72801cd4702093a4e0cc8e929e9f0814746c725020938be3d987b1001137f631d8af29bab24545a4848092f325e4299888d0cb61684301814f0d3a49ba6b5c4e11e9d041634e81049a3f442452a4d1b8d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x29ac54c943b15d925164858f8f006625148b68db90e721c8471982eb2eba2ef470b8fa7952e163c54c4e17a2da36e439c87210e761c0c70b8a6915c23ea45714e178b1e2b3c535970d14a12ef6574858f15e92c9659285111b721cec89d8703121625143908e3323522d2c7c788191c461ce431585b7177a029c19d955916865c0c20a80cf1c2d2c9601985119b721c8439d8e330a222f84a328b25150a29b454d8ac115ee475c57f4b5384ea09ec2504b259c6636e439d8721164a3b14a7a4b259b721cec390851117c25194b4c8b2514ca2a4c0f7833f2ef244ec5534b25ad3236e439d8b251d8a5d52592cdb90e76489c390851117c25194592913b1f4d2c96164916d1b721cec2058b5314d621d47628a63164a59b453856999b721cec52f8a79242729f46518ec514f5320e164833f190514466dc87390e421cec9f7913b0a2244ec6dc87210e7638ccb98913b1b721cecb4c913b1b721c8439d8e3329ea44ec6dc873b24265d565498a7914c2339454852139b721cec8b6913b099e1a2c8798a6b14c6297c2c79212ae635b145575723ad322b7ab67d6cf15a145b64858626851f45b4315828f283d5c369768aeca277242c442913b22d921ee2c7887aae07293c52b8a4d14aa1e5c59b56eb80f201dc3e356e1951e2bfc55c8acb19ca29dab6fd12f1a325c1c5e356cf94fe2aa45338ce515755aee53182cb14bd5a66540969914d15a8655f840915595a665558ce5157902960528070a24720bc40a4d199a3230fc8915005a00a2a126ddc8e102fa36eab44c4310905038e55c82cb151d00d60718034a65f4cbc559887d15dd59b620a94a2ac932b8431d8aeca16342c45754cbd997a22d2719c90b1c65589615282970fe558862cc862b2eb216ca2c3c1990b0d39ce3978e72ac3f155c1408be518ca1e4a2ebc2d7085a0cc42eb8c3f11ca4db43da91fd042206440d1848528461f6c31486828baf312466793970ca619bc2eb561bae0e4232afcc2bb085e121223bc7f508ee1fc2af4ca710eca29b29bdc55700a64dea800ca5f1f020cec7bf835b123a290c0cc939720024ad41608487090a014c21580090b0604cc3425259a4b232429b2c7951db140060cc93972002002406e819912ea4d9292cc3ef24b155fe45e845d02654e5e15d9396a11b47048af908caa0f0664489837b07da31cc2438f1b05822dfc64891449fd728b47f58b96a74b18acabf532b85ae508295bd2b70df14b7e1bf9506a51f06b4a8a514587da44e648a88bc9fe722044868ff2a11b195c0044ff3a2722f14029932a9a6f13a469b4fef84f20b126d1c6951b453df616d82dd00e139566488d34816b02d403847918f225c6a61fc657187d378606291a29a0b100c69747298e52565261fc65900111ff63fe8dee85cf0b9c0384b8f89da36dc61f42678ada05ec004409b8e4a3d3c1028de11fde451406c833b06ea0dcc1b68b1114ba00fc6828339018a099c9b080e701c62ba49d285eb0dfe131404d8e550b9e163c5c7409b840a1c946f08fef1a0a0ce47a7914501b20cec1ba836d06e62974133936101c64e9437f8b1101ce2ba42f5809b0d42205caeb90e1076e0ae494781e10486143c66c87f511d222c48fb8b1284cf3fbc19c80c516221bf437d84c51c5e03a457485eb15d22c4401f8e550b9e163c96f858d04cd39565888b13253e303a682cde11fde451406c836d15960dd4588833b15fe2a3c4178f4f161a1a34102872508063fcc37e86fb2c86583472a8ab928e60b2c1e08f7d1a0a0bc40da80a726be42340d94f7d859600fc7be4ff39bc23fbc8a280d906ea2c441b68acb06e6297419d8aff151e20bc1028725103a1a84af492f11fe638bc004808705722ba42f5858b19b223a46064ff3a6be10d40538ab905963fcaaf4cde11fde451406c837314ba0dd4588833b15fe2a3c4178adb0bda409a06cc2050e4a39b49a6817924064e949b086a10dfe039c06c95e91b6e0114b5181e1048957a610287250dfe4bc400482b92c12222428796270fe945166f08fef040a1c941b3939126ee2e54b9c817924062c449d293610dfe039c06c8ae914ba45149bf87e509c201128a2c5eb15960d84adf9731181e2c4a6f0c2050e4a1a7c6f0836705ae480c9bb4de18e4a081434f86fd09d22ba426e8adb0df638bc0098aff151e378456591451622179caf451458e4a081434f86fb1c5e2bfc37e84dd00263784b0d843515722a3c4178f4f2bf246ac5898f3b2289586e5658a8f0e4a081434f86fd09d22ba426e8adb0df638bc9d68a5d0bd242fcaf4cb110e2257a29d6c37327593786102872505860db4a78842b1952011496e8de0abd320bc1aa9480aba7004c3508fa0ab875a5c7d6556fac861bf47d094912c491f463e987d10d0e05c433e55578f561eb400455538b4a5c92a14c16f02da0ce24e5c079139512a649184a9124941b616c83ba9ef71eb43d580090f9605bc0be87cd0d093bee02989b69ddf1c147a84d0190322074614c7590ad61d7a4bcc7bb1ddd0df644782d906fa25e44b8c69d23a10df61be888f05b201ec12e8255076a10cc15390cd12e20c341848c29103a168c2d0854b8eb21d842a58536985301ec44782d9207e208c2f081dd20da1a8c680805f0a6e3dea4b8c2d9111e095412e83b50866433421c8077012a052c614897092f3223c16c8efb060e) (ReplayFast.packedGroup 6 0x445641691148dbf210436f4d078d16341a6aec82d1ab938864178e20ac0722fcb015239a81a48e2b91c82d05dd321e01f8c86abef5104afb550f8172543ab36c8732cd941662d29058adb723c464c54ff9efa53fa8ddc13b23754f0e3868fa893d70c444f54b17a7862c5a14dc29b2db53a062d18e80994f0b84653566582625992a6ac5a529a95b7e16d96dea4df168c937513f8b3644fab86c62b2e4d26ce41d89b2ab670b64bba53bb8c565ca295ec8412b65463e32692bca0170b7c8c749a985ae26a22cfc59d20150b8e9dd80b88277167417140b985c204ea038c0b900e104ae0958070824b04940384131826201c2073c0e700e102ce0598070816302c40384137826e01c204bc09700e1028e0518070813b02740384099813201c2171c59f00e1025604a807082770b8c038409f813e01c2008c0110275003e007813a81d7003c07540ed801e03b2078c00f01e15c2e21f8c34acbb072c11f82410e6e01128e2c03f23894236443890923d64232aa5c0bd0c5a12fc2de54bb85ce373a904c153029204e25dcd65d1625240ea5d8a788f7f2ee4aa580288ccf221c48192090f7e483433380288f7f221c481920911be238c3df843100515c0e4819018adc3328c55f4ee9910e47ac21f8ee8a37718b48dd56df83a206ca3e0c901110e238c47087c1187d5a665618abd14962a4c87d8abaad0b0f0c4534f119e223ca40384f2b8c5a16ea787cf0f0ece01c2096c12d00e121de43b8f2b156d5a0e19d8d9cacfb29e452f94a5150d592674793ab16f50b9e17282e6abe7066433f55978aae120423f815504fa01825d8c03f0e262ec2972c3ed006e22da77cc0bb198d373616c8dcc8cf718ec2e942dd817e0e0c78c92e51b1a3be40b695f30cf603c48c082dd0982440cacb830a8cf7166433d8c84abe73be41c18d8d02da59f441a80f0a10702fca0146e7911e380a158c58f2105088e38481ef044645bc99186e7056136460f7833f0e123642889c3450592444a8e6c88b239a10dc48088e31a5e196432b91fca6c302f42de4d77838220bc6bb47278e4e219a06dc0db26c119ee1c191b90cf63632912c4e924494d76787935ca70f5834b21965b065e4e1a9aed35d0bb63922aacc17d2c1954467078d310c6e51de2628dae9be3207c6f89476a9fb38bc37f54bb94fa102c5474fdba5fe185c7ed54778d3e1a84038526189d23c7a8d4c15704fe0c141fb513ba27619348b69442a27714447084c3b91c630ecb858feb88760022708cf411c222c2a74cc2a3042939f60e090da9cb3396452596851489396672c835706a6299272cca7d06ba297a719c4ef0ac201e4bcf4e178cca4982708c87915e536e63df87c10011344ea1b84eb1a79340e711881497435d844624b258e6a5654af983811cf9242e0bc85e291ef07fc5cf45c7911e52ea288c511121640642e34861948a45fc54045c78a22242c617890b0a22171c7cb8db90e721c8470845c79d8a14442e3916d1b721c8439d8e33121623dc5928aad15622aac7cb8a4910c24c045b896e0964b45b46dc873b1c6621845928ba115052ef6543883f15012c964308db90e421cec71994fd121614445928b7190fe5b7a592ce331b721cec2e388f710c25c8c48585111f2e5b8431d917f128b294c5218f9919ca291247bc5111b721ce4390873b0e0638cc4858ad31f2e5b3c1b58fcb1d3221fc4408feb15b63f8456a45119b721ce439d8f191c662c94681913b1a264604b678d031b721cec719913b16e254446818db90e7638cc39c8f19164a344c8c085110c6e1c8489d8b7122da2ef4886879511ee5b8431d89449a072c944858f8e96e32c944858f8f1b721c8489d873915a638cc592873b1e32344c8c08d0316e22c1a689cb250b32385a681cdb90e422c948b687390e763c6471991812c921442592c861227645b46dc87390e4238cc6818ad3153a5d745929649160e00cc5b84d03a3521a2c91685c722da36e439c87211c665d749f78d0315322a4453c887d2245340e6dc87210e7238ccbae93ef0b8e1cec6818a6714d239645214d039b721c8439c8e332eba4fbc91681ef1a062b3453f8d131499340e6dc87390e4238ccbae91a90d16340c8ebd43b1501340e6dc87210e7238ccbae91a90d1645b439d870303822c9419f8d0314a2293c524863b19ca297401996749a0707bc68151a99b721ce4390873b1c6629b45688af71536294cbae92ed15bd3c9e19983311e4e003c10850b78c5e2d227e4cc27090d3e1e15d947697c3002406e842b1f0d2dc643f8be11b721c8439d87031c66144431b8b7112c61e547119723166e53d24a2ca6b15322bb457a8abf19062a0a2e3c9452142171a4a2c90b0b8e3e5c6dc87390e4225146178e118126430c07380e90c5642047e49285216d251648585c7185e44ec8b68db90e7638ccb91858f15d629ac5418aad19ca2afa2e3d13b0b1a45b46dc87390e763c643908e33128a384470b8bbd2302163c2888aeb159e29ac54c8aed0b8e5a0a70bcdb91c66242c64288630a2218dc5c08daf020e16dc2dc8633212938464858db90e721c84719873b227625148b6880f177a5d744318db90e7238cc3158e1121012ef655e8a9714d22b846518aaa928b45b46dc87390e421cec4858945101e2ef46168a80977b242c7c78db90e721c847198df92eb9203e407858f159e)) (q (ReplayFast.packedGroup 6 0x5bd40044f17afe65fd419d97fb1e32381c83f8ae705ae359c717876323be54ec5ed833100120314105950909ce2b64b4a85e72fea0cecbf785231e2e468cbc251df85ae359c717833b2762160ca1f845d220545ae513830e9c0f3c64bf997f520fe2c1419d97f32fea2bf4bfd8ad92d2a3bc416b8a7515ce179c2679083220602fc0da83e9144e24a4252916b2f0a163c70391df16255fee48c8c84afeb5fccbfd8a7515920d7c1a896952fea2a32bfdd7f32bd25ff4bfd8ac0afff2cdc56f57fdabd25fcc3b28ac52ff70d7c1a896952ff35fd4aff57f7922e3e5abfac91719095fcebfa95e92fe20d7469097f31ed25fd4bf895e906c64284b4a55ffabfe2a12bfad7f31ed229d452d83632d2a0d748508ac8afe75fcc53a834b14b55fceaf4834b2fe3295c3b28a52afdf24749a2848108fe065c1608060afdb30fc47256f5adea195c9b656f5920e1d8c21692d11ed25fb448387af0fe2158c2b096f5102e1be2bf6c7630f5e5f9c56c8afd0e4a1c8453a96952fd2179c57386ad2fd7194442557e9869a2ec2bf3c7230b021fc2bf2c9070f5e109c69757e38f5e1c647ea8907250658948fa57e1afc205cc00757e1a06205cc0084cfd921233f2269c66b09a616cab44c1912d115f7e9ea94d3187d5f7615f925eafb71e249e857d9881a2dda8c5cc5d0f42462ab05c9112c155f5e9018330afab179c555516f86860b248b757d38f422eb2be8c725129d3ad601f8eb4af0f190420788c8ae77066448e8c06acef23c46075517a56a16f28ddc1d903a246eaa79c17901d9509e7a58338a84b3cbc038406f972a01ba70cce190b3a130c02e854d21ad386601e8e190b6d4f5e0d181daa553065c9114e4589c6545a6d0d3bd173935de06285d280df578c03749a19dd21f0239ac7351725199ebd294492332113e34c807080df01bc4d088ff1b4101be4d08aaf1562298c3848d770a222adc0378aa7214237e45488a7b1082509433383c7156501be55789a11aee144455b882b14922e1c480806f089e2ac4531844d2552221c559876516764cb453d8aa906d62a449768aab0ca636bc6fb8c6920be183c72252a99aee29244d0890114c62ac49eb8aab265a509c5548c3f25da238c46f92a91521509e99695c515524bb454853d7920248a63298bd9244236ba6bbc9a112022abc53190d12c823e5c5538a7b152235dc2888ab69aef34246bb4f3fa18616e2227c8e914c6113c5488c2f1f2e29244d09703154e2ac455787090c9a2ab450c89dd265a2aa401e8f3f03da2e7455585990ca6024c4d285dd0b0631a25cec5e9099e163c41f85cf173a03342564f3f94922aa401e8aaf14f62ac438493d6889f0c444d088e910c60cec5318aaf156214449968ab7089e0b7453d922d1a9a38e43b284030f822aca227c9a1265a2ac453181ef10820c44474886306762abc3848a49089e37e453d922d284a30b68f6831a889f2aa401e8ab103de0c444748aa725da2aac2cc865317b217746fb80c518d216e40538229089e03ea4d0cab1157220e42888c2d13422a4479f88e92f0e39fc5318f8f284a29ec70287392451509619f81ef284a316279fc9a1152230b45558ab9122e3cfc39d8e7f1bae219c5538a49070233ac53d4f3f94c63cfc914cab1155e26845488c2d15561a2cb3b4f3f922e26846168aab0a222f1455c8ab124523cf479f8bfd284d48a648b873910ce0cec54881ef107245d4702942518b229ea4d0d0a1122e14445538ab7155e268450c89dd185e3e5c8d5885f14f648a452487030e7240545544c2d8a222adc55789a11432277461690a1154e245c9648c2f1f2e46ac554958f14f648a4a794c2d955e14445588ab90d165cec4749787184a39fc7c78c2d2b1e5f44049573b955e2ac485f8a630e122a445588ab910722abc0f797d30c6e5cec6d757d395622a440f78599157220e455797d3018a5cec2f057d395622ae42888bc5152207bc41c97d3123230b4431922d06760c6abe9cf3f15715f462528a7b24525072ad2c7372b490b4e01982d2af9f06641b78484a8e73884531539d8e7a38aa169c62b00aa569c69a86eb1c9e0fdc0ab81530f0a0b4a037cbc500de4cbea39932e978b2adc43b864d1e1901be3158869178a2ae447d806e978b24443ba88691e6a186c45a4b538c9a1dd43d4939d0c6232443178b5317895f3610282e3067115762ae828d00d15f2e7be830caf9316948e58fb304023d5abe3c16d257d0086161858b0e7a26ec3fd87750f0a1e345bf8bc122c2065c2b8847309060a9c01057c5989a1e145a48fd5117a075464852df968a0fac96f57c3a2c616b62d681d102750ee632a80df0771509ea138aac9cb7103c72d52a9887e1ed495457c18e3e3a5c8de54738c9a51ca6eccc3f11c5256e43f8dd90e4a1ebc5f489d71b76194c61f9559186a38ac34f86ff0b1636da0fbc95b03ed5efea539456af7b1a7c350952eaef3205c05e8bed0d9a130425c977900c15eee40d88170396400abd9c9091dd95ec60c88682af5f00dc86f579b9032205c2719230af1f507c31580bd0b3e2fb49059779ad4e02ca912c819102e01e49129252aeeb205c40c929caebf00d4baec12501495ce61b69738aeab16dc2cf80b2ae631d9c073514f89d2167c7cf8daf0c52453ab94c629256a19b433782b2ae4f04ec41150e5905a4392430c861150d) (q (ReplayFast.packedGroup 6 0x1ec444a895506c20d54b76919f2fe257fc34f95092721043e3b1889515aa1c8c5e481f9240a5a0c087807900f61ec4bf38d6b09c2160469e8f1f11d21fd437a969522a2241444a8f3b0556207c40b89552bd21c9c22390cb1f3a57fc6ce83692fe11c9e162827b04e258a41dd8403026e2ff4bc246f5821e2b542708bc90e4d043e56a86f5021d1c9ebdc872700851bd6391858b2595043e56a86f517925d043918d3b01722f2408780b106d2345a087d68324921c8c69d80b9112a2f244aa95e925fa3d9c199833906de0ddc1068d212d2a0024478858b031e147408788a5027602940bb95770cfd3d9ec008f66a4f738bc61a86fea49302e492495e7066549263918d3b0172492419c820d001204c4b32881901660292924c323086a53f237ac0b915aa5a0c44a8bc912aa57a439187633012162c39396950dea0da41b795ff1ece392419c820d0dee00243f887f5120a0aac1628f3b04e209ec86581310765432e69083cd21961d947e88ab2a1973484a66915a9ecf225439396951de2162c3918763219610d47b350cb9c5e49ec0044f679a4223c40c7817d087e3d9c33f46f5912a02e439396951de2162cb418bc912aa57a43918333066a600437a8c352e16432caac818f086a19fc30792490e2608c2393c91706ee1c9ac04cad50b162f24bf881f9240a22544aa87230ec62e54b4a98090fe223a46ce580983f2481444a8bc912aa1ebc79d980791d63672b41c1f9240a22545e489550e465a0c27084dd300e3484c0497f1301660365ca9694b01723c46ce580981ba598ca8458078e461d8c8a8858b123a06440bd8684ad072f24b4180dd2e83010cbdb56838e4634ec5e48e2f1e3e542402190ea97931d8c10282e3300e5a0c90280e92e82138c19c881d17915a0e44a87631cda0db469083752d2a23c41b996832fe1601e10292f10e46002471782b90b161fd2736c20525e20b8c3918e6d269a05e40048e2f05325824b47850f0fe95ff6475889509ee303c4aa82052ffa03749d69391085657fc1aa8d20affb22544aa833b2fe201141b0937f1a415b96b5296e4a96f241ca5b568b8fe63b843e3531195ee1d9458051118e4223fc98887af2d162fa43f8843f0ac64442a6dcdfb112a536c79d8e7f2bd242847b48af712322be442f97fb8e063ea2a6dce7f2bd222548508f69170e5fc457b9325265a383456a92ed15be194c6d780932ed642543148d60a1ef1c0c87b92f29a0b245c4334b87908a5fdc6eb95e9112a5a545c38af71ed25fec0f7838907063414aff94db265a3ceaa6dcac1112a3da470a9010970f2bdc0798895108220e47738b869a0b2bdc07988952d2a536c77388411a09536e44a96951bae2bdc44a969515f2563c6928b869a0b2bdc71180f307120e2c1bb8ee707062b04ac78b6b29b657fc3ca94b500de404447f8d04aff72254b4a97fb170f2e1c79d57fb95ee22547b496951c4657a49ff962f22ea563c88d57a38ec645440c8891d2f461fec34397f585824ad2bd1c8252bd222544aa858b12e62b543d7871717163cea4b9c973240a22543b18be32d2a162c56a85e71de224748d6947f92aa4464af45151923a38bc8a8947e92e7247444a897310be5a524b9c763123a5e8c275947f2b2a138c56a85990bbe2254a018f6901be5fc4bf98f3b11d617b44b957f388624db2bd1c7631b5e565648e86510caa51fe717800905761fcaa01c4e909d603a4b3180e6a7672cac2f04b8386e62e0a8efd7f1112a477caca9694a3bf5fc406d84e909d61d8c2df91df0caa38bc0049663057202cc3f9866d1fb1477e2df93b29c0f195400440db965617842ee80df01b6415a595c81d165616926edc4e909d65e8a64ece2f0fe92e0e0708b3f269a13a405c4b5d96ba2be43b7893096bb1dac3b2960e92ab0cecbf997f516ba57a45c18e072d2a0d347b482d712aa359c7178c9d13522f6ca9d8331240a002410595090d3e139c78f8d6b0e062b546ed88e926dd376e5ae95e91c0e5a541a68f692fe62e0c64e89a9240a5fd416b89551ace0ceca9d80091c5e2f6c198820b2a121a7c6b58ad509ce3c7c6ed97ed1e75376e38188eb26dd32764aa97f316ba57a47039695069a3da4bfa8b8305ae359c717833b0ec64ec464e8ddb220545ae9b792049bb74d1422e947e993b2474bfa495597062d74af48e072d2a0d347b482d72fea5fcc19d876312aa26a48e58fc50346376c8e589a91f8a068cbfe80e105ae327422e8306993b3b840998c9d0e812556bf98b5d2bd2381cb4a834d1ed25fd45c182d70676359cbfd8907085a3124198916b07d2289ca01939723be2552a01cc490206500a8b5c48108fe040c160916aaff72d7490298071c0e5a5497997fb1e75601e19d97f32fea2d745c18e072d2a57a41a68f6905ae179c56a9103017e60161f493450976545abfdc8eb28154816571876515bd381e5c197f52ff65fca5c1cb5d2fea57a4aff835917065a5256acad50eca2b425aed7f5067629d47038a8d06b22d74b4a4e0794ea5fd4bf98e071ed20d34b4a917505b9381ebfa891d06765fccbfa8e072ab60374902980383324e5ac00c42908560022aadc2d72ab55ff69d889a89c0f381c2c097f32fea0b5c3b197fd216a4c343148eecaffb15c4ac156f580f6477e3da97ec9e2f19cca694e0785ae5fd4bf9833b1c0e359c78b8b1326d6) (ReplayFast.packedGroup 6 0x225c3b182c31d6e2b54b52886c9d6f162c92f486d912a21b4bf882f70bda502a46ec6131d6d225e087931090db247417b810f112a06644369583264a4f5456a805f0582160cb728897180e37b4c0093451ed223741184897821e2b54b7282f7112a2554118486d83322474422810f0ec621b461f82bb085e301ca01486d8ec6043c48e8199112e209417b889510da25547a84c6ba16a4ad2436c86d112a3cec48e81990c6e00fc17b8c6b180d23761a195fe912f1c0c97990f7180e46b42b282a711ba1f1a17bc89511d24864b4a88eb1e760bdc16082bb187e225cbf89325a56a426244bd47f15aa225490c9695021e4c949798955112e5a0aa3fc89524325a544758f3b05ee0aec61f82c111d2433e2c592b50cf90bde44a92192d2a043c99288eb1e7623a43b19359280630fc00481910d0a23a444a92192d2a1d8c08788eb1e764c94a019359001210c461f92f312aa0bdc44b858b15aa1bd490290cf1b5e2f748175403a9a61edc2c587410fe54c9644a92192d2a23ac79d864d2f0a23a43b19325085e534c667858b0c6e194c3398ad5240a4e0460385e70b1e3da45a897f0a64b1d8c44a92192d2a23ac79d82c326b2225c474810f001206442189159090a5fc419d93250b162b542f696e529014c9644a82c324325a543b188eb1e764d64004819111d230fc34242f7912a4864b4a88eb1e7623a43b182f72bd20b0c992842f08624e8e00493598b0652da992c2c318ea107c0c8858929a652dc0044cfd86f20b0c216961b1aca0b5c67e97ed066206449ac42f7912a4864b4a88eb1e7623a43b1821905ee3da421683652fde175c2c497de85ef225490c9695021e086497988eb1e76225c4748e230ec64c949d182d105ee222c2138c5715ee0c4410c96372236162c3ca94d32fd94e8e0878af703de0864979889512aa00fc71193a3240a0c6c37285c529014e8e0f7911f0806446c3ca839aa64b225490c969511d63cec44b9325021e1d9458081ef04324bcc44a8955007e388c18d8e3922361af4a4084030f2a17141cd9204a64b225490c969511d63cec16882f71116109c86792050432043c3b28b0112aa4fecbf892f78bd64dca90cc89b112e225485094db1ed239fcaf4895512e6356e6fc95fe92e70b246ad475da236230c71c41659cfe57a444a90a11ed2043ca6d876516025fc4996932515aa57fc97681c12a9e4812087c895301a1d7444a81651e761ebc0878f691a4223c41a48825282a25ca8efc9051a23222c7188ab3987e237a4b9c9050ec61fcc3f882ab0b063dcc17b888b2a9905963ae8d2111e222540878f69069220943b18e1502ca49a44b9870315aa162c5bc87950fea0aac0a249738eba348441288f1112a043c7b492690e06286c1a485e70bda426c90297f12bd2036c6ed91de82cb1d740878d21112a3da450d875d021e38545bc87951a4222547b4886b11e2250431b803f18220d24804897316ba396c3208165240a5e146888ab32bfe2b542f697f10c2e2cba4b9c75d021e38545bc87951a4222547b4886b11e2250431b803f050e0a4480895ff12e62b5455992050bd62ff4bf894dd2f092ace97b8ffe92e7211490c85e71be64814356884a8ebb22544b987af1e7623ac559875d021e3da43b1891d03224e8c16187fb0b16162456a9219181e0cec1a18487268a57fa90cc5e70bda4814bf886550d5a48629d1c75d2f4544460c8891d0fb6162487449738eba1d8c48e89730fe1432e32c97f295671d743b191508ebb225438187250e4657a44aa8ad50eba209444a909b29023cec2f385ed187e1ab490288372fe11d7644a872512aa1c0c3ae842f15651d7644a872512aa1c0c3ae8ab393c63cea3aec7b30e462b5444a872512aa1c0c412839b240a1bd62f3948085ef2acc3b28aae821f1d8c44a810f09ee432c9d186f51e761d7482c95e912aa59943ae872105ed4166392919f05865bb434f8e568ebb225437a8f3b021e1d74b8595e8a0131db43b48af8979320ec757475d8dea4e8c90290cb021e13dc392919f2dda1a7c2768b9517911bd69d192052196043c3b18895280610b421f843d1a4200243ae96950bce23c480487250dea303a804cd2111e2179c44a90588ebb1c8488888ff20121d72a01d0cb0ec6500ca3f872111fe595c3f8547fa8fe24145f4547f821e4e8c90288952d2a179c77890cb102e467ca3f5403a1964e2a9d1d0cb112a4e8ca01839b1e75500e9d1940301d239242d29772a8074e8cba084e90172043c44a8f4b06720cc4a01833b0e421c94b4a909b2bd14e8eba084eb112a4e8c004843f1e76579cba084eb274600240be97fd041616948fd57fdae8213ac9d1800902fa03a486597fd0df54e8eba090cb112a083421e8f3b27466024af3c8950e4a579c3909694b0131beca0197fd903a177a9d1d7412746348444a843d1e7623b443684030c6e2e5462f9694ae83432c69e85a52e821784bf3cd3d01ce0cbc34f8700af730a640045741a1965bb4af4810f112a0e6c79d970b92aa2e54b324f679a7a49840738f66addb1c9410286feabcf043c44a95e6ad0717b4a405665a1365a52af3d5e912aa426a865ce2f21964814abbc0e924931664bb950cb972a22543d78f3b1c5e043cb4a85e72ff94166af48955191d3d9e37f820d20b12f2669088952d2a1bd479d88ed021e1c9e2f38c0e8deb)))) (q (q (ReplayFast.packedGroup 6 0x210c3e088630702383438188e10c7a1e5457b8e2316d5247ea488cd4912f222c16f9633259d219e2488fac909f48f4bf6463d92022fa22ffc48f15a117360f78e40802b240444580151bb1148661d9669187d0e2e5fe8a8285ef1a7c07342b595362a7c15a8e7f14c22e5454e87091bf20f1c53c42b595362a7c11e801f056a42fc5308a93148e276450a8b95153a0bdc4768aa50c9a4cb454c8a9507162a5c9f7848e89a33fac471448f807a36821c5ce0d265a2e5448b86b117b2194c6fb8daf09de537c222816d07360e263e9868485ef2e5454e8a93148e2e4c39c8a9505ee544455286b129c201ba17bc03d153a276450a8a9727de504c552864d1b422a6215ac2b50e06341215aca9b05ee2a5438382b485ef2a6c17b838114f22a4c00f932d16da2a9217bca610e120ad65ca8a9c847b44ec00f97f7047a1ce48ba8a93265a2a94476891701e6219c1c18b3b1e0508f6bfb8a9b01e6007c54a823d07120e2c1c18a9314c23c0c38a90dc847b5fdc89d801f214a2a4c43188e91bae0b7459d8a7881f72cec00fc89501f62b5400f9695047a5fc415a95d11ed10ad644a801f2d2a043c11e97f1170e20ac0b28d2105ee57fc88982b485ef225400f9695047a5fc407d8ad505171ce4acd4183912a007c0c19694847b03cc07d8ad5112a007cb4a8739021e1d8c14589170b1632ac43387fb0fe208f4a8587c68517225400f969511fe060e07d8c2515a9007e0b28d21021e225441288f1003e43da066c58f0c7a03342e6401f81f62b5439e8895003e3cec3b1858b120a38acbee8051987e433a00fc1651a4223c407d8ad5021e0bdc38192f3003e303c19d836106aa060a00fc2f7021e4bcc38181651a4223c407d8ad50ec6213c00f85990d5a16746ce858b2fe2010476d8fe7236a3d0c25d85ab0ade19fc3fa81950bfd007e42788970e0a2be4386810f25e61c0c0b28d21108a03ec56a8763112a2554bf885eb240a007c0288d0f1ed101462c58eff24ea37cc15c937d054e1fd200fc0fb15aa162c4aa97f10bd648140c28af9108a059469088970ec657fca348e151dfe49d46f98287057208043fa82a70542430420794cd05be0ce400f8051036a039ca1c83b5077a40dc0a69093001d061626d929a80a32094177401fafe203ec57c876b021e28ac4f881651a4223c444b8e231916402440982cd059e06140e2917d16ba24bc028891f12ce1484268801f091d06164a9894b126e257c0c2828aa18323c48d24eff8caa47ea4aac0fb15aa162c57c81651a4223c4020851f096212ec70a837312aa02f4059806103fa0afc8ff4e1582ca043c9ff8d2111e200fc70a8ed892ab03ec56a8edb0082162c45f8165112e043c76a8195234a018470a96a32d9615bc3e34321817e0dfcb55937485ef059469080fb15aa22544f1833b12aa0d841aa873d03075fc4aff8041017e5aac08b92b525ce46e207dc1651a42043c44a84f701f63bc4b4a88f12dca0bdc79d83210b32278c93481831ed10bde27b810f112a03ecb4a96e502ca3484478916b112a13dc08780fb2d2a5b940b28d2111e22fcc48284f7021e225407d96952dca059469088f11de25fc497482f69ab7154c6c942918dca0a4437047bf881e585a1a3c7a32fb10c8627b810f112a03ecb4a96e502ca3484478916a85ef49a47b441ed86d2440a0c1c89501f65a5427b81651a42043c1b083552fe257fc7d98183106903ee27b81651a42225489d81ed240a03ec19082f725fa57fc1e68eff22ee0d1c47f8f3a85ef2eec17b434782ca58c469042f789ee07b4902889501f60c8477f8f69112e57a40f781651a425fc41a3884122760bdc3df83d115f220ac6ad86b12c623cea77fc599021e183c6b0905f2ed6430cbb285dc85ef225407d8f69112e57a40f781651a420c84bf8834710820bdcbc281ed240a44ec80487bf15f21dbc6ad86b11e7623b44b287a30f4224c432089409ab701bcb778c1a8f7f043caf4889501f63da40f6920502ca348444b87652c5e3cec3588ca300dd1ac647f80151116385c3df4321aff2043c5c3889501f63da40b28d2106421ac48ec4321912e043c5c387071c4650740e082b59bae57a207dc1ed240a13dc0878d5b0b3203ec7d98183a1822ca207dc1651a424c24aff81ed240a13dc2cc8d5b05ee44ec44b810f20122254bf88353122e4e146c990c31dfe218c8d580c5064203a419286370ca6194419395e910463cec004803d112620e44768c5d050e0ad40a0862d16ba35840c180a701f50ad603082b5049e5e4c154538580ba16242a990d69dff36bc2488e329ab75fdc98481ed240a13dc087809290db0ddc1b5809283db22540f6978505ef1d8c48b92ff0006217a0f6c89503da3da444b84cf021e388c17b90f32bd10bde2c7889503da3da444b84cf1bae3bfcbf841ed83da4c24aff41eda17e225c27b810f112a57a4ac782f7005e07b4bfb97f1007a21b457c8a2b28263cec3268b9d2f0921b60b28d2119161d940e08a3320290bde08784f72b1e225c267883f1c461b920b2c89502ca3cec436969522760bdc226889729b642843b2876f1ed239fc4fc95e912aa356c988c839059207041114165a6222254436969529b620ac0b25311912a21b48689694a4bf02cc08b52198cca4e1275bc91d05863ada436c82505ee043c44a886d21ef2554b68486d923a) (ReplayFast.packedGroup 6 0x182c2b4800896b304d45ac41fb80f607eca2a4d0fb002002495882011d3932ae0708c8b9dfe3ed486a86510011315e38b8363290130ee1bd8f0897ef17a47754bd7a06e48525dec1b505e52e1e40281d917ee16e41848b6b89723df2402c30b100a0c3a31ac825104e20a45648ac10c6a29f25aec72b1885268626785e91ed925fe2678aba92cf595492387f492c70b5c4bf494b8dea2af2402c81f2f3a3df231ac80507e732441f98634900b16b4402885d97da03041fa85bb0d9612e4be548058b5a20142d9444f8d36113a402c805017e292c06084c1097e12e4ab18f6100c22aec7be8817117a07643c8830711d21c0c19d885d1b8e2b1a402c5ad0b6d18d631a8c9117da0764402830d103e3df44a2c4b90da5201664881d90c6a2fb42d886d32772113a3c7c05f0f1e479a290c805151a297c2908a7924262a1a480c785262d201652f894b15161484543870d14fa50d4478944e8a43252c5458a7d14be1484546940d11e22512290c80512962a2c5228a7d14f22404540910914f61484547890311de2ff2290c88511f614824aacc3f09a124064a58a8b0086291453c8a7d2bde297c0548a8f120225542f68a7f09c65eda4aac79514fa2a3c4778c8f133229fc8198a84900b252c53c8a7d2bde297c541895514f229140678a8b0c9a2a3c53e88ef100a25124aaca831502252c5458a5f14f229f4af78a4512aa391453f495594fa2a0c3268a8f11de4e6a4a5c38d224d240645f890314fa23bc4808b76928b291453e8999150a29e4934969d0e2e17ac53f86ad119d240653e88ef0ffe21ac43a8a8d150629f453c899924d22a1438b905b14fd235e51c91c329a91f062cc85dd0bc2195495f94df098616e22ffcca72f910056af180148b974bb452b4015972a00520b2c061256a19f42a685b2802b1f044808863070238346178df9265a172c0b287950bfe14443db87b50f521f4c61f8009227619f4342860f02de005403794b1003e20acb42962c8f83059448087c11036222c43f88d71c1a25143db87b50e761f243e987d5001219f4342818f032245dc1fc9429042206ac0d18285256925163d781648f8305944808e0d0f82238c15387b50fa658ec00447c182ca1ac63db8c3e8c7b0a9ca5745cb9202059470684378ca61edc3da87d300121a140b7816d1d0e315a0b2c9011a2205946fc9641185e4cb421b865311ca237c8b385dd1bee3a1c5ca94e6886f05944808c2f086e144455182b5086e24040b28c2f0c9a2a5cb208a47265a2a542f48fa727c2221c9f78a9d11be133c2e54437920234440b28c2f265a37e4b2085ff10c60e0419d8437172a01bc5708d1f158510de03782d10dae1a2cb3a84050c7a101436b84368c7b290c8838a68886f0b447ba4165972a2404688806f0bfe38340b28a87086e2b0c39d8966886f2e540b28a871c1a1c0c48088630bfe0e1c53785110d622c143e081831c4638820b2d32d1202218c31e8437172a17fc326868b128a0e1c28886b127fa1f041cd913b12964fbc4aa8a6915ce05946a649558d16203c40a494b94f229fc8eb8a5e928b2404706863d1a2201bc4a28a7914fa1cec6518a5e928b383439d85ff265a2404431833b0c7a10dc5ca8d110c9a0e34288894b128a194c2cc839b17ae258c20180c52a02007c6a695af14c1252e32689011a2201bc4a58863067616342c795390ca62f5c2ee8df7020e414a4a5ca992dc229aa4a2c68b0a2252c478693ef224518f65ca89011a2217fc32689a10c7a383443190191f2e252c21e88e50c6e194c39c806f20320dd45b58703062225544a28b5c96d72b845718ae70eca55a24a2c58f12892d7655f8ce514d5251680c806f128a2b0c4b3cce514dd251680c806f128a45fcb674955950e2a244ea8a1115062ef47818a5f1502123c53f494b987e5fb421f880b9296002221bc9011a2248b431e880b172a17fc480864d0622268421b806f05962a1c54489d514222a0c5468e0d10c640647cb87650e060dd47818a5f184a5b3c4aa843d0736123cab44955987e5fb421f894b24cd210e46f9197187d18f643f91491b76465c00445ff92021934575863d150a17fc4aa896711ca18dc3298adf10c64344b81858f06760e1c5298a9b14da033c4218b5d1f263d1c5684b5dab522bda4b3c5ff1202218c1c38a6d2e062a6c70687030f2a25543e08b9512cd2b560c8800892cf2bdc711911a92ab17fc358c42f0862002461f858308ce37fa2ffc9010d6217fc21e843f187e00247cb894b8b065e7a44bc43d087e1ed400445ff92025bd4358890113422be4188864d15d627c451588972fda23943298adf1c1a218c38183751dce29b44a5820d15ee20fc61285fe9297240444b88e50ca61ac44708f971c1a206c40c97ed00ee0ce494580ed2a5e16dc2dc86292989225e44b87950d6224044d088191c1a1c0c3db87af184a002457b8e2315a23bfcbff489792021ac447195c5187d10de480888b086e4734b898d2f18ae0ddc32c8c3f0cae0a8444b46b18d6200548ef87b528a51ac60378e0d172a1cecb62463d8c7a100c4808863070229b419d8c2f153659045298b95184a2bdc56881ef25da2b7c358912100dd18f64808863070230bc6fc863d11c6222c0378b952d8918f64808c2f153659045298df91582194c56f863d11164424037463d920230bc54d865315be)) (q (ReplayFast.packedGroup 6 0x287432e829517be28ec34e95b52b120efc1e184030816286474191af111e3c425efca3b17be28744788c67972a28da5efc8e917be28dc475977284433b2cbf041e383c62844033806500c60134024804b1fa6583c32e8221044b079408242218382020c03f8221044a0d441ac83570e2a287451b8a0922ea28823c8c7132671078e32e869d043230843c881df03c6068c02f82810f4e4bd437f490d8ee61dec49c47918432308432e89390cba1b2c3bdc69d0f4e39bc3ad854725323f1a14ac29514561a7432e877b121a1e446338ffd0f221dec36688812a52151c6489562921b086432e829514561a743bd8ffd110230843d387588eeb0d8c1a68359141228545088ef907da3d5214ac65d0432144451b88270e260a544748913143a0d7c7a842958d3a1e9c44087750eb21d5c3f987f11e160a542a282c516925eaa3c0ca1106b2421a32ec2190cba55ac3c08a37004e24347f98a1d1cb23e5c9138a108f0355ac32e833b0e321a7410c835f06c60d341ac8a1d1412285450883ed198e3c6c16b83070f02359c6e1972f274e1bb4961556b9476197419d804b009a018c032806700921c64b0782190e4228dc1af8363069a0d6450e8a09142a284416b8d67033220ac34e979d0ec61c8c48e956b272e3c649ea800920ee5cbcab8579d8f7228fc475886b05ae22841df81ec8cbb19743908a36af27020c040840508a11976025804d00c6019403380490e32583c41387032902229447487231442179c512865d2c1628fc4758a3aaee71ee451f5765896216e2baec5eb2e8302fc50453a78d3a1c049d38334ae5f1a74377820b041a02c400485310eae1d6c4478d471336017ca11571b80fe0214282570b8bce1ab2b81cb1329165af235cc5bb094a1ae2b77c6972e3555d64129574adc33dac7a851b185ae46c2b67cf7d00e944de34e9136ad8b064433c9557287d5ace1bd858696b3188c5ac512184ae0eea050c6a30a6a4484050568586f231c2b3ac3611ea159a615e8060983b018495a8c1caccb2cec58944fba17e13eab2bcc650f12551a62bc5ed18ad590675b805312e94ac61b692b0ac7704ec9ba462180261882b1bc1991df6161ab19c0452c113bee2c18ee10ff23b8c77d552585d60d64800834315265ceca925631858658be48e97ceac5b555c3ac56178ca62424b5996168f73221c48487b92a99585e4438909241a457c00455ffad225fb2ae2c9052b8a1f34bb655a9ab5227f2af4cccf0f6a2b544db55e78b065832767cecf02755746482807721961964bf688df087e035aae2c9050ca6237c1cd8bd90b3244ac40b976d0bba16cc0bc85830fbe58346344389920a1edc61f94c50f6a00241c486ce966b27f44de8b34ab5f2bc44788abeab5323c44f0559b90362414329839b087a10fc689938f065e4f12accc90511ca285c9ac85832ad30b0423492b50d05553647088df085e30faa85cb0911e22b12a73d0cb22a1536e44386970f521d62a62c81711c50e2648281910711470639891ac9f7b0dbc2168ccf2382239440d87b51f7952c6b2d95588d7f207435f54af802a28faa3fc7252359514e5108a250bce1b3ca1ac7031721504e1ac834306b6283450a8a09058610b4be75403857624740cc8587090a014c2864fc585ae472c7e28faaa7ff12c451c85b8a7c33ca4038539b95b64cb63858230a5fb011476952ed89f629dc1ac8b10a5cf2a941a68a76a59f3df441152b99aa22e9c0bd80eaa26b22f489a80c117d92ffe2d684bf07e616ec22780c117da2ffc45e52b1840a0902955c3551ea11fbe2d4815b02ae1fbc29a80a4a537038419c8e49041a499c004480daa7620341994d699122185c09a8d68a4cf169477f5213816616e2902c0130d4a416a8f3c27f02ae01828ebc585097a147a8e6d2532eb9465e44782e7104545f616b92b91ef90df62cc837d29de37328b5c2c500be4bd28a4c1cf00c14486a5f8622a1bf02fc5c345c78d3a171a731d05f1ac2041c8614dfb9bf637e404944fb94ee4b2456d8917172a2c1c38784fb185e0b7452e91211bf21664af190f1173a1f042628d14973b162486f44fba5922b6c53b8b95160e1c3c48b8a8f17261cb427d8ae9099e2e7452e8f971a292e765ca8b0715d2133c7318b930e5a2bfc34581c10a222c4c416870f147e281401e8929094a4bfc57a8291173913ee53b8a8f17261cb457f81c10a222c4c4168b95160e4b24aa78b95160e2e4c3968aff0d1629dc0e092c915b61c3c48b8f97154a50746c884fb1a29448e05985b6a033223c37382df1e5204ec12f905b1a024062890caa515d25cbcacc8ae8a1ef064487450df8c52435a86ec175001d434616c8f1104be280c09c50c18382476282dc7590ebe15ac29b50199de640227fac3b51fea4f1c15186faa0130ed421a843300113fae03d80770cd13e4e45f831114fa2a04541890311da2ff27b4c4a51e653d1e7fd93769e13233c25f813b03463352781c0b101493b9e34a90de9cb701c41844e45903e1a8434f80712de5082640e85a50df21bec27582089c2b033c8a94e0d8d3e1a840384dff9076396a35fc6bf0b71368644682df237e36826d8c82b1586444c54e4da18b3622343739041164e04dc805860b213e00249558db09a5f220448684069a43168c2ee85e10caa537a68fc6a9108a3d8c3828233160d2d665ac82550c0e) (q (ReplayFast.packedGroup 6 0x20943c088f1143a243c50883592902175c50481df146e243c508878111e2287403180650096019c024804d016a3eec386896306de078a4b1c1df146e1e044788a1d033223a451f82192bf230fcac193d514423c642c185e7023237cc06f8a24921f077c51b878111e228744748a3f00c6019402580670092013405a8fbb0e1a0864041807f0a0e28541a6959c8baf28dc2f685eb144228942c58bd90ca649cc5cc8ccf02da37ca283c3650a0e175a3c0c1df146e209451f806300ca012c0338049009a02d47dd870d1ea20cec1a6835f06c6285450e8a09120e141e7de9803187d08a616b91e083bf077c7f941e38a0e28520efc1df143a078c114450780c6019402580670092013405a8fbb010601fc19f959c84534cec03180650096019c024804d016a3eec8508a1503de284419f808300fe2884387822883c7077c6fc8a1c83bf077c1ae834514125fdc50a41df97be284432e80b5043256d4ac483bf0786100c50c81df142a102ca5741df85b234ac4b18a2d17ea068c10891a72a5e01ec14e9009076622440a58010816b243c5088507143a02d451b851117be28ea05ac90f1422141c50e8781016a3ff40ef40b5921e28442838a1d0f0202d40efca3b079a23c4ada40b5921e086405a81a703be1c6440f8fad0d96206c4888cbc83bf243c50880b50096019c02680650092018c0f189310432077a283c90f142202d40258067009a0194024806303c624c410c8b95146e141c0efd60f12fa28ec7fe81a703bd141e4878b95146e02d440f82190e32322438b8a212056069c7d681db0d9612cc13c80b9256e141c48e87fa9913243c5088b95146e20a43c080b5103632243c28a3b198e3d42644c719121e28445ca8a3710521e0405a881b103e08647ea81a703b63d4402f88e9198e322451d4cc791d223ac663490f9eaa243c51d8fcb122628727e5c0b505b2286416b8a151eaa23a43c080830102101422b490f972a3d54474890e9f3712c42d94f55972a02d440d8f551f9628ea7aaca37016a206c48788f111d62874663ca3f18cf1ebcaa6490f946e209448787811ea1243e05a82190e061c5c8be8a208f0302d43c08a1105ae28541a28a1d020237e451b4781816a040451b8351143a1e044878f5514751e0605a8101146e0cec7cd410186b20d3450882d7142902d6025804d00c601940338049016a583c5ca8a370e261e046338a3b00960134031806500ce012405a960f172a28dc3898101036a331c7f28e6f143a0d8ca838a08998f012c026806300ca019c024960f0e26209c7a8834d06be0d8c50a8a1d1412331c72c943098cf012c026806300ca019c02480b52c1e2e5451b8713020206d40f18d43126102d605a8c6692af0f34ada44d7836a3f9223bc8e911de23ac50e8a3b0c561e144ab40b5816a288438b8101036a3f9438c81010d2a0cec1ac834d06be0d8c5088a15143a28240ec81d11ace4c347178ced0f0e1be423b86cd0612124405840b5816a135a843cc091f13525c0ed4f09807e231226bc71d0d2a3c2437e40b598ce418c6328695097e138c51284dd0e3a040410c84d7147e2d540d18fad016a04ec2dc44d7a0c6319434a84d71476233c09d81d114220d64c03954b141104060258067009a0194024806303c624c40808a11172a28dc8438a3b12fa28ac5ca8a370e3233547c48717097e2882851d77719893e265ca8a37020228441ac908714761c6434a808300fe278c51f87af1f121bea843c10114222e5451b8ffd86b2012c033804d00ca012403190472c1e07043898fe49fe7144451d4f5597be287419f835721452f7e1e683512b6a197647694ae8203319c5ef865d014e5d0403f808106c6040278dc33b06be0c1c1f68a1c8cbb3c6c50483631eaa19747aa8f1b14120d8c5ef8c0e9eab39bc50e8f5522ae28ea7aace6f143a23a478d8a0906c62f7c0258067009a0194024806311d628fc8658e2f28d64d2475387191762583a78dcf1b143a0d7c737830d077e56d2737c8f11cde28ea78dc37b06152f7e5ef833b069a0d7c1b18a15143a28241858e59aeba3be4512934b14412f7e5ef8e591e36287405f884500ce0194031804d0092012c84289992c1d3c6e5ef975d144a3be451084e3043202fc0218d51174e3c9432a9423257d3be62f697409cb35d7451288e91cb228ec47588f1147e287486587af0ca6459c765cccf275e177272cd75d144a39bc50e83ed060e0dec1b28a090bda18ac510905f09c64ae425894d497bf2f7c72c8a3b061a0fb450e8e6f91de1bac51f4e5991e22874185830d28d60fa423892b521592f7e422808317be1c0c38987171456288434a908526421b3c739837b06d21e147a98a1d142a28ec702cf7314312f7e118865d94760c341df83ed2b6a287214ac01f113d078e14a8a3b043219740f18bdf1cb239bc7028a37104a50c451b8ecb14423c642f68a0906f606646c64ecb946e45f47658a252eba17ac504837b300a440a765c69d24de138c2cc8d512f36527c82b4e6f9cb2078c32e8e6f1c0a28da737ce590cba0a540f18bdf14761a7410c87130e2e28ac510877322fa39cc89b96ef261a28948828a089cb3197414a81e317be28ec34e8a1d1cb228dc412835f1cde28ac3b98f510e2e4f445104e6f9cb228dc50e865d052a078c5ef89989cb3197472c833b10c939660f18015147e) (ReplayFast.packedGroup 6 0x28845198a2f194b1c7c74b963094671c2c267971a88fb06641b687371d26010476a944b01ba475c030815702b211f4004857f1eee57ca3c0c025144a135c05a8a0d0bd6179c5048a212a964b5439b944b2415009603180650096019c024804d09ae02d4506836d1b063eec0ef8a11105204043c08a3b13f628cc652881b004a28fc6cfc8eb10a9329605a8a0d020201fc040833325b24092519c06300ca012c0338049009a135c05a8a0d06da360c7dd8781147627ec6528e5893f7135c05a8a0d080610b4c008a3f11d6469439882c3123a3b843b98a328f03018c032804b00ce012402684d7016a28341b68d831f76077c50881010f06339c4fd8a3f103224c46998d31172213143c08b29141134ce26b80b5141a1c2c51087851d6d135e0ef8a110202019c0328063009a0124025960f09ae32945c880b5141a1c443828a2105c628ba652c1df104202e46cf80b5141a32941958e931442179c6558a24994b077c41080b91b3e0b8405a8a0d1a6632945124d9f941217b451084b11e264ffa652c36d01c232946a290d51ead34ce05a8a0d0bd658c450444d789ae34cc6cf4e59816a283419983310ece03a46f9c2011eae526a6cfc0b5141a0db4b188a090bda17ac5108a250e7a162c0c29731066534ce26b804b009a018c03280670092583c08080b5141a10b4c008a3f1a663eec382858313c628ec6cf86510ae228944dd85e71441367e48e862b0cf934ce0ef80b5141a28d61b680d90d3e212226bc04b009a018c03280670092583c0ef8a11020202d45068b9126e61c445178a21040a46f4978980083bf135c50481df016a2834080807f010234cc5158a35289134ce50481df020201fc040902303be02d4506810100ce0194031804d0092012c9c893731f75348e1b387370ccd077e05a8a0d0202077c50485ed0bd6288451286ad1dfe49d4004937d087a100cc008a3f143a23bcac441df85ae02d45068d2303bd34ae2d191929a4702d450683670bfd343e05a8a0d0e061c443858a2b145e31947734101867600fc05a8a0d020228541a1834f069228445048a1d03320b0c48e973b2d66100c9a283ed0b1228ec3ba8a3f11d6307c3418cc78c6e471a60fc5571b3e3b623bac589123a57e42188c3f00121a0c2ab94b6820304043ba8a0906b60d845088a1d016a2834033806500c60134024804b0586247467e8bf5147e28ec41288eb183e50c43818cbd1f761c1451581d7189a508a65ec7b10fc932263988c4c983f247405a8a0d19fa28fc5fa8a3b11d6209416189bb14420114a1880b5141a1c0c3858cf1145d2fd648e82c3121e0fb40e98d2317bf32440cb8b7f22892e66484842d2ed25fb24b1c2e32f811dd63ba833b0202135c5088355143a20a405a8a0d05862474b9d9801275258da3bac33b09ae28441aa8a1d033202d450688e905865cec2c39413300228fc2c188eb14762d243c592592afe1a0a26bc0b5141a0b5c26b85a3a366072409d44d7816a283416b919282030cec05a8a0d020228741b0834906aa282450a8a1105ae17fc0efca252eba46cc0e481d32c75040619d80b5141a040451281df14425c2c2f68a09195628541a18a111df246e487886292e7d077e05a8a0d03be28541a1834f14225d0c50441df8202289405a8a0d03be135c504804120fd135e08080b5141a0d6c50896cf0d5a307a0efc101144a211405a8a0d0b46136c77f8b290bba2824328835b1be660049be8a1082030cec05a8a0d0b7e17ac2f38a0914425d0c02081991d26284408d8343017a285406e810103be167426b92b51a1e15fcba244d7816a28340208e930332046c05e81010b65077e080952f03fa077c0308e890b0a3c9428f872b1e85077e15e951e820312ec25880612a5e0af40fe951e816b077c51b84d702020d641a6835f06c6284450a8a1d1412258c51280b50bce5d7451081e3b00a07b205ac963144a077c51b84d706c628241af8a1d0676078c01f806300ca012c0338049009a02d47dd81990eea24c46998a21173223a44758a3b24b225d25ccc06300ca012c0338049009a02d47dd81df146e135c1b18a0906b2284438694311a4e209451597c314751dd60ef8a3709ae0d7c50e806300ca012c0338049009a02d47dd870d0eea009c5058a3a8eeb077c51b84d706be28740f188e911d61dd451d496383be28dc26b836314120d3450a83591422040419d81e300c6019402580670092013405a8fbb0e1a08648e58fc503463c6c51d882511d650c40ef8a3709ae0d8c504835f143a0d3450a8359142239647e144d783c6018c032804b00ce012402680b51f76077c51b870d09ae278c51d45d785be4c1a26bc1e303be28dc01f806300ca012c0338049009a02d47dd85d7142256fc7628881143224c43cb84d7143a23bc6d544d783c6012c033804d00ca012403185d7142256fc440893103be28dc05a8fbb2786285438684d7121f0b5c1f694208f0317b42f58a21176e28922ebc1df146e20a417581e300c6019402580670092013405a8fbb0e1a08647a888ef143a009c49893c3142a3f94b6481b519ce1e1440b86cf0e5e288478c945318ae41fc50441e383be28dc3c08a11147e175c51d88f900c6019402580670092013405a8fbb0e1a2dc40f14781947e175c3758a3a8baf28fc03180650096019c024804d016a3eec0ef8a370e1a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ac0108a2100fe021407285e702221412072c025144a1ab455980e50c5628ea515c0211442012c026806300ca019c024960f0e22209c0808a2b14761bd45128ab392ae23ac51f88f1143a3b3c0108a21004a285405a8a0d0ca62f6466f85dd018a1314072862900ea2844b8d85ed18fa2acc50440e581ca16da515c95700422884025804d00c6019403380492c1e1c44413843711d2009408080b5141a18ac37a8a250d5a42042d980e5147e23bc50e82c312622ecc93789bf098626062c493529263160c771867c886f0084510804b009a018c0328067009202d450687312c1e26047dd88270e06255c4748101126228ec47888eb143a28fc16186f5144a194cb0b84372b320e6c88095c50fbe587c2339265279924c60108a2100960134031806500ce012405a8a0d0e62583c4c08fbb0d161c0c4ab88e9004a28ac51f88ef143a18ac0138bb31262160c3cb8b37197628925d9c0b5141a0b0c03180650096019c024804d1f76583c3458a21169618ac013881912621e5c59b8a250b6631a4bac81991bda39bc5a44a2b80c601940258067009201344c08fbb004a28540808d190dd644bc4aa8a171422286472c8a1c930302d43928a0c92af02d450689810e4a255a4fdc6a12425255e0108a210202019c0328063009a012402589572c1e209c4ef4957930227ec5128a2b141202d450680db09d6255c1c286952e760b0c48e955914675adc9924a2b804228844ab89810bda040405a8a0d18f2371c50887030e2200dc7738a2a92af27ec0108a21020228744ab8a090bda1ab463c8dc7142243c46874957930227ec5128025142a1ab44ab840b080a28fc50c865311164a2441b498180422884033806500c60134024804b1f761c2c4c085ed14122ecc50e8a33104a20a44138a3b14225f0c5154bb39766008451089810bda2824b8589fb144a3a8c7e2c65317b2499466780df1d9b160c0044ea3816a28341c28199004a28540808a3f0586161c7378b49261e4d1443b922d1ff139be31490ac9767008451089810bda28240128a151567100c05a8a0d2e7628742058405147e255450c498180c601940258067009201347dd8021130228824fdc0211442019c0328063009a012402585bf0bce27ec7dd870b1d4527ee4fd80211442179c2df8101225a04fe40e813e93f7008451085e70202019c0328063009a012402589fb2c1e209c42a49fb804228842f3810113f62152088c0b5141a13142678111145d27ee0128a15016a28344018825105228ec50897c303ae282419080cf089e03049708bed2e3228ba190c3f30b76130425c8f612f95021e96a88ce80432acc73780b5141a0084517872b004a2854978858b13f6598c717800925021bec04382b9103a28943fa8ecd14120104b6983212c4d2ace4128bb3147527ee05a8a0d004228bc5598a3f1cde27ec48e8fc39eae28724fdc0b5141a00845178ab3147e162c73781011eae28744fd81911e37282442a85eb0d0a19545124ab38b161cac4828ab29cdf02d45068021145e1cac4748f1b147e162c559cb550f5e38ac40b8ab28043008478d8a3f11d2009450a8101016a28344aa8a191cde11f639e858b1c5630fc4dd8eb705861ed400481912d12014c3414021804211f27abc025142a04047ab447d943a009450a810108fa28fc7abc40b2b1111f650e8f571476040423e8d1892ab222c48291df1c621ed44aa4f57804a285408080830102115c7b984030816286451f888b120a38c46ec4bb3816a2ecc5064f55a5aa40325d9c829104e2844515873703ae12fc96a83f30da2220622785ba8043220450c80b5141a2ecc51d83dd122600825d9c0b5141a27ec5048f55020236747a8870514563adc3568789256a40324fdc2c313f5220605a8a0d1eaa220451d82c30e7a04047a8870514563adc5d987631b362842440cb4b004a2854033806500c60134024804b110221fc498945b147d32b639b81d7060e207c6568f7c9eab02d450688251052209c51d8a1114560fb439b93cf03ae12fc22786d09e3723a405a8a0d11de23ac50e8a3b1df33adc0108e978f162d22737ca1d1cde284472cc3c12f2534ce3ca89ba98f72d2c51d4a33804a49a450a49fb870a47fa4c0c10125f1077e0ef8a2492af0404ac4478191de49a226bc8eb1d8a28ea228c12b00c1077e0128a15020201fc0408980804b04040ef8a1110521e0442a8781004a287408080b5141a114451285eb14120dcc26b813b08fa1d9a3c0c025143a23a447788f1147e2dc451d44d7816a28342288a250bd628242f38a2100820dcc0ef8a11105204047a8870309ae28bc10288cf19de091413c81e10d420b8cb3744d78e0602d45068451144a17ac50485e7144201043828c7b145511460128a1d03be040426b8a090bda28842cc92751dfe00242288a1905be10cc8c78a3f11de2844ada8957077e28eca0f88852a3911460128a1d03be2844080808301020f04ada845111de23c42018a3f1a3228ea26bc025143a040405a8a0d06e6038465385a524ce3ecc3298651147e002447795c708fb100cac440258f02077c50881011722018c032804b00ce012402680b5141a135c23e802512c63eec39b836d1a6628ec161891d189a3adc4fd96e8804b1e040128a25016a28341b68a21008a28cc517820526fd11f63c08025144a135c05a8a0d08fa) (ReplayFast.packedGroup 6 0x18ac4f18a0088ef0cec04189e901c20dd464f8297031e195408c86850a1e178a14bc08313d203841ba800908ee26a458b8d45052e5f3a23bd801186a27848e584768cf7020c4f489cd0cf627441b1883713aa5c242f689e50d5a267c4f88e4b11d623bc50089e10c565e9c8a2499fa1e241c45db84bf201a482c9568a010b72183c0ec88eb089e3aa444f4837939a0d8c3869481139a0d8c386808313d217b44f286ad1ea223ac5008bb71d8a27c44ee82cb1d7919ee4e68083005e00c433d89d506b620dc7258c7913e217b44f28737252621f241bc37511d623bc50089e11df2287c4f2467b8dae19ec41b899f1a4e21544f88361097a27824cfc08313d217b44f28d2324ea27c49d88e4b06c2278241bc8eb11de28045fa89e08cf70d9c16b808313d20ccc9be876701d200242d280e709ca39ea2ffc363069a27347d989d886eb24741ba44bd83ae0de416187312332092412084bd279e54fc6569515008a042c60a44bd86f21cc40eb82c3049246649a283eb0f0e2d1436a869919c612f4058804486eb0dd44888a0089af00fc017803109ad0dd61ba89fd104a19ec4ea88e9010627a42ff8e4b106e27c24abc2d7005600b40eb8d23289246cc4f280a7139a17b407e45ff93c227f419d836106be0d244e689d10bfe276241bc67b13aa0dd44fe80830d5a23a47a887030e16279494e84bf089e16e233dc67b120a281233dc67b123a278233dc02f006219ec41b887d93ce27e241bc37513fa0d54414837513fa23a472589f10ee61a5c04189e91ea21c0c385870d12721b3c4f289d10396162c25985a526ae039c77f8c9f001119ee1ba89fd06aa00fc798465d897202e21bac65d002a578c4f8891913c2281441c802f00621af441c802d0e061c244e8886506ea5d8c4ec465d802a281441c95e313e200bc01889d50d7a1c1c38489e5183227421c0ca0304be4c7219ec839002a2812041c02d006220fc1c089ed0b1e197433d8a0501060e044f6858f107e00b401889fd0e161c144f289f1120a0cf43c485d30c6e433a19ec0830e0a27c438689d10e16279419e9013097e4b540ea8f13241519ee1c089ed0b1e20fc01680310cf5020e1c089ed0b1e20fc0168031010627f432ec5d30c76005427d44378cf62812080c1992b06162c4ba8c3f2fbe4ad4217971c810704042f389e5067a20fc01780310d7a1b944f88689097e020c94e410182020e0621b89fd0cba280441b883f005e00c44cf8380906f1c144cf89f08cbb10dc4fe864d140a209447589ff13ca10dc4fe883f005e00c483889f109af1c1435e447786aa275221bcb93067b20fc01780310e060e0419e872d13f90cf6381883f005e00c41c0833d0bce1cbc4f243818d7a27c208bc0bf18c234ac020837f031e3df416b973d022d0cf636b8845000a04064f6858f21fd039640e869b0d32484a05ac359044d020e40e85bf0dae27c47f386d1027606d441f89f103a2072c4ea89d10086020c4fe8cdb23ca0cec7984083805e00ac1ac8bd481031c8cbbb8cd9102e0a645f4407f85ae08149bb83672722480cbde830880cf3c3443e8af280cb097c12b8131024e14ac030406380ee01e480493c6809b16245a4404b8a222bc2024cdfd15cd009690c88368043008451b8049016a283473f89171a0a28748d58381004901260108a37016a1cec5064025942a28440248a3b079a00940108a371fe6008451b80b5141a197473f8a1c809300842888a36804b0cf4ada402180960134031806500ce012403f960f01ca1c14517871114421c0c4138021020202d4506858b010228ec0128a1d123a11f44dd8a3f1c5e1bdc47581911db63c6a012c0811476009450a8101010623c421b8a3f12aa381221bc081147623c47ab40819d8a012c026806300ca019c024807f2c1e039448880b5141a1c445108ef9143a00840f28025142a040401f808081cb03940128a15020210dc50e88ef11e228fc51d80551d8a0efcbc98a18886f039421b8a1908ee28fc0128a1505a223a4025804d00c60194033804900fe583c413802103ca040401f80b5141a11f451086f5185a289223bc0e5086e286401081e5004a2854080803f23b910de21b8955147e23ac63d44379116135c51f40e580960134031806500ce012403f960f104e03920efc91d09061fe40c88ecc81cb04047a840819c82286203fc025142a040405a8a0d0106077c50e80e500fe1e143c38c65147656d47b983cd143228440eb80c11ea501fe0ef80e5143a02d45068731004200940808083010210dc51f8d7100fd10de0ef80e51f8501fe48296252fda30fc3d794c500fe085a0efc0b5141a1cc401080250586247421b8a3f03be4d648d6962523fa1ebc218821703460e220efc0b5141a247421b8a3f08fa288476787892cae255c95a8a092b8a077a21bc0b5141a1cc448e82c3189a044451d8825020211dc43584370f12319495a819712ea288442a89578bda5c2cb2b8a088a0b00fc3ca8c2b136d10de48e80b5141a0b0c0108025142a46b477087fb0f2a47f48888b3d143104463c28b492749039647480b5141a1cc40108025143a23bc4788a3f14761e1476296251caa256cb538216810b12fc96a8f1280ff068c3674021886e255c47480b5141a28ac0108a3f11de11dc50e82c3189900865158021144202d4506807f0e1628bc3d7883080ff)) (q (ReplayFast.packedGroup 6 0xe4a14bc08313ea3f5421b88e9052e09fc95a4437810627d434a87190d9a16ac2d8843709723f540da908b13ca089c500808713c20cf44fe86fd13ba2e344ea95db2e323df498689d12792273237ec08313ea422c04389e1261e247414b4437810e278419e89fd06762e1c4ea835906b6274443e89cc852f020c4fa8fd5036a1c648458695044e280404389e122a24ad40c882c12bb6121c87489d506762e344ee4227844e021c4f089150c560a5c1bac78511790a5e113808713c2339c40c83ef07e2482a113c08713c218ac48a8375052e22f45a4822713a2020c4c089f486eb089c4e8808713c224544f8833d13fa1c4477c89e4852f021c4f089150c5639844ee829713aa0b2c11389d113e627b41ba89d90dfa020c4fa8205010e278419e89fd007e00b401885b318fe16343568beb086d1bf604389e113e2009c4fc87630d1a0cf44fe88271c110dd619e89fd007e00bc016834306350a5e11389d10c56021c4f0808313ea00dc8a24227810e278448a862b1cc227744f8833d13fa00bc015802d0e261bf44e6836306ea27541f688fd140a089c0da932b052d0dd619e89fd06c60dd237ec33d13fa1bf44ea835906e91bf6043950713c10dd64f8833d13fa1c4c8444087867a27f404389d9069200fc017802d238a32dc20589dd12aa2812043c08313ea0dd409d820b067a27f4356881d010e281437e85e716aa279237ec375067a27f42c686ad007e41f21bac33d13fa1bf44e6837506be0d544e889d510230b5c69543758dfa27341ba89e9010e2814226808313ea0cf44fe880d140256a48fb85e713ca233c4ab89d1040a0dcc3958ffb05c60cc2406c8fb2b4e18ac02a91630b6651847b883f68dfb021c502864d13da0dd44f4858f067a27f401f85eb20f90dd60438a05010627d43298bd910964b6c07480092b36239a043c33d13fa23bc04389d106be0dd44f486ad0dfa273440693c913c9203604189f5067a27f4467880c8dfb3bfc4e8808313ea35b44ab80e109d23d2c34a80b906721c649c34375867a27f404389d106be1bf4408833d13fa23bc0168a0d13ca41c41ba4a0d867a32fc4fe46fd810e1bf44e84957867a20344fe46fd867a27f41af88ef0dfa203645289f08dfb0cf44fe85eb139a179c4f2808313ea418caa58c64810f020c4fa833d13fa1bf438f880d139a2e0c4f489570bce021c4f24957810627d437e871f101a27341b9866713aa0cf489489fc901b1bf419e89fd11de0d8440685eb067a27f463c895713a9203619e89fd010627d434a82050e3e590c4f486ad1b0630f419295590bbd1bf619e89fd13e21bf44f28711104e23bc04189f5101a4e4495589d4901b0cf44fe86fd13ca1c4441388ef101a2fcc4e6480d867a27f40708c4f13d11bf619e89fd104e020c4fa82050e560b8c17b86fd09c213745068a11139a0dcc4069509142b1a849014a1193d20cf44fe88ef06c23612506c2f713d2020c4fa82e3067a27f44779391269a27541b989cd0bd631e237ec08313ea1cac102833d13fa23bc37e8d3b0dfe1a7434f879513f221cc50691332f99283604189f5006a38ba17bc08313ea1cac1028ba709c62e7c69d82f694130b0c39297c490fb020c4fa86950e4a0cf44fe8ca513b20d0c4ea81d725bd20de1608c9090232ec44f848018ca6177c012904f0f8a080cb5a46e989c61cac5958b3889af1cac27180da86eb468c4f6433d81062e544fa4297863e2762041c083067a020c1ba82970e06217a14bc0831b961a2caf189f081070dd44fe803f010620044128829104e28044ea89f117fe27943858dca810727f401f8375010627a414b8a050dd2273443e881113f21a4441b8a09141a27441c289d906ea020c4f4802f005a3cc418d89d505a2135c4ee4a0d807e1c346e54a0986de3ef421692191f56206cb834837810627a441b89d1069a0d644ec8d8913a920de04189e906ea20444fc8691007e1b5c41b89d906862754ba184bd2d4a372a41bc0e1106e3ef243ec9e10dd227344fe808313d20a5c5028375005e00b4974895513b2277420291c48dd3020c4f489fd052e281443e803f005e00c496b839b110e1e544fc86910dd121f64fe8a0906ea0a5c50280f3010627a4201887d13b210fc405c43d2432202a43ec9fd06ea0a5c502887d007e00bc016831c94130dd414b8a0510fa00fc017802d1412100c216831d13b1282604189e906ea20444fc8691005e00c41cd87950dd1267e33294929023221c3d4881090fb0d3c1ad836106c627644ea89e119fa274241bd0d5243120469068a1711c1135e44583d705b2453451e9218852f0a5c4ec8837139a0d3c26b89d10e1a204226bc34f09ae27c4017803110221c2c4f2887d01061cc49494811807e00bc01680310dca204418d4837852e276401f86d7005e00b441b870b0e1a1c144f289d113e201044cf831d0806102cb9d89e0933f276419d83432b4a275241bc375005e00b418f89dd106e0cec1a18349069a27544f089d107ae2f4a41bc02d005e0c7c4ee803f13c6316450089d5110a56fa33dc6511f6511de1b98ca6852f19ec14b808313d203841ba8c9f08ee00240c7850f8caa457223bc67b010627a414b847701c2327c1ba850f1ea223bc4f0980105765f3a287c7030e1a5b2c4e84297810627a436b89e50e161ab47da8d6d1dfe194463482970b66) (ReplayFast.packedGroup 6 0x2492497c021125d28b60108b5e9457555c7294a25a9965dc2510c4bb0ab1287631d917f148d28663968c65221528563878b36942357345404a0d950e29bc6d88b04940b0f5c76e4a01ad263ee453649f58eb6152497a410f821e227a4eecb1b0461203e44791430a924812005c1cd256a002a196c07b0f6a160c993400b93ba203c4fa929f0ca623a40e681a303920b6cbb685890b0601841968681032a054c0c58151072a00244c9800a865b0cb4a1b800913fb1edc1cd49f98fee143416249f591d2073464889dd2f4e3b1445e91a9210127c6391979a93b3276458149dd91d2277482481cd256a203c0d181d103920b6c37595bf1032458c28d921f2a7a1e2c45e82ff13e227ce19a94f3066127c64f889f315e22b945508a590cea2c424f9c8ef154a2bfcbf48a7693e3035c56349e193c216ca28dd2b50a3527760e692b5101e23a40d481a303a20694009929f0c9a27745aa90cf0a36162c3438f43187e195c3db854b11c214343c9910109763c9486b810b0b792776407929f039a4ad447481a9034607440e482db002627743d7870109da36dc03c807b0cae498c16286831dfa46e43fb91010335277640781d11de24a7c47481c9036a563c4f889f313ea23c456c8aa313ba2b9a4fad417160625544ec49f38392203c0da81d111d24a7c4f889f913da27cc58489f5160527ce474880f253e27b40e481b503a227c44fc8ccd11e22b645858ae70bce27ca4fcca7311e229d24f9c1d10392563c77881cd256a068c0da89f3290227d657d9593161d27ce16d833b06ba0d7c4e88a5924c646e24f8d58f1de22b1c5648abd1576277454989cd13db1ea48f58ee92fd927762f38b672901203e47481cd034607440e48013002a13ec5ca851125923c644f289ed2ef627748c0880f2b4223b4b4c49ed91d2218c18189e9a56a35824f2d4dd25fe27869c284c293bb2e5c5168f9729e5276655a8ac728a229ca4ead53315692746a1b8330939b2b0c5608a652b262b1228ac73d0a2926063b085690a95258e34f86a124a500c60cc803112e9019e0338bc492af241cafc48e79efa0c1a0c6c18d01be045243ec9071c2e0a5a37ed7e10bc117fe8278114869b3fa427189f70bc21a84827433da5465d8217dc1e328090bde4359796813f078c0cc809f280a3a249a2409f83c6066469680bf280a30ec1f4817b2e7a4dd4078809e810f06647be881b06f60bdcaa681152e660bec04342f79036337c8af973c83c73df441080bf2ec9021e40d890922be121cbdc84808107242432986808063162c9ea9403005f1944703402d833225d2015c33d13fa021c4f0802b005e0bdc01689d9069a0d3c4e89743139900b617b802f067600ac19e89fd010e278404189f5005a27341b189d1006e39b2016c2f705ae078c015833d13fa021c4f0803f005a00c4696908303da27a413f913f13da163c2e742f7805e0cec015808713c20cf44fe808313ea27541ac834306b627444ec89cd0e5601041718963040a46f450a94f083c700bc19d802b010e278419e89fd010627d417b89e90bd627340cc81e313aa0d641a189d113b21cac7498ed505c60814bde92032aa1078e19e89fd05ee27a42f589cd005e00ac04389e1017e5d0c4e8834d13b20b5c0f142f7805e00ac04389e1067a27f42ff89d51a5a27341b1834f13a20bdc4ec402f805e2744015808713c2020c4fa82c3123a10de2c589bb1c5e0644b20822788e61a12017c02f0e0600ac19e89fd010627d438989f10d2a314cbed8c650056021c4f092b527d900be015833d13fa089c5008825010e278404189f513c63d4450288e9005e1c8c2c587af2196205c851402b867a27f41138a01104a021c4f0808313ea2794015843713aa00dc4e887170dfa0cf44fe808313ea00ac04389e1086e275401b89d1044e0cec1b1834d139a276405f82d7210607b47b7961f268a15542de443791ce021c4f0887d13a20b0c04189f50e4a0cf44fe803f086e01146788f30886f020c4fa833d13fa279447384370e2227c404389e110fa274401f8ca51e61239e04389e110fa2744161808313ea1c94175802b067a27f41a1835b13b2273465292b1146a069cb13443793ca0cf44fe822714022094a4089e3086d21f64f2833d13fa089c50088250e2e0d6437ed481213610de2f38a05086e27a22ffc33d13fa0d644e88599010e278419e89fd06860d6c4ec8cab139900be1138a01010e278419e89fd010627d447488eb18ce2812015c9e5067a27f41138a01007e00b4018802b11d62814326843713da27a42c785e70b9d00ae4f2802f067a27f44f88711044e00ac9b789e88057021c4f0802f123a020c4fa85990056064432a86811cde177c6d792b50c5a037c0bc84e90582120c2619253268a470c2dc402b8bfe00ac00445ff8b32020cbf589f48057020c4fa89e5005e021c4f091510e4a27442cc833d13fa27c4388802b006253e42ba85ff0cd616cc25285008bff166419e89fd13e217fc45244378b32021c4f0808313ea432c3298eca852f333c004402f810627d438c82970d2a1b3425c8fd52116279404389e122a210dc030802f027602dc9ba402f836a072c0e889d1005e275205ac0b7024a0572017c33d13fa00bc0158717016910de04389e1032201e448e808313ea1c6434a833d058209fcaed81d5292e121c23998012132))) (q (q (ReplayFast.packedGroup 6 0x4c247c849ad908a012c579822100de42fc53595e315d637e48508a832a462a623eac4151c71088669784fb217e3f945798fc317062a0c11087d5157e3f2c476891716761d8c4d684350866555c00485832b7627e24d6c7d5157e34bc7f28af309f623b45c18a83217e2cec3b189171f960b7c1108ef31f86223c6ba8fe9135a018412b90e109424814bf087ad198526b67f28af309f61f5455f88ed1f8642fc53595e315d634bc5c18a83122e3f9c59d876304423f2c6ba8fe925922b3c0e089ad029a3a3c80582112baa0ddc51b8a509aeb0b7c447827b2c5210040a6900a8fab08841ed930f12360efc5c18a831f863f9457990bf14d6578c5758d7508de1f548b28ec10e423eec15d82110bae2a627ddc1c110560b2419f82ee8fab1f545f14d758eee1624a1f9557032239ba110cb83150642fc53595e315d608843b18d4d1f7508867f28af317062a0c1108fcb1f8635d47f9842304ba31b26bacfe515e62e0c54182211f96245c7e195570f4e10940c88aed09060aac6ba4ff397063f945798a8304423f2c48b8bfb05563eec6bacb83150642fc535822115320cfc7f395e31aea2baa5fdd43f0b06162487b800886a3223c02f82c104ae4814a434221922e42fc5358b8315063f0c4478fe515e634bc27d8221157e23b41a883cd16761d8c5fd8403086a10ccaab80090b061fdc155845297f70b7c48b888f1d060ed41db825704ba59fc7f48211067205ccaab8bfb00113fa639087a70fe508861b88c03084208844234b83a24e0dac1c195e3217e3f0c1be8add153242fc53595e315d62e549648b8315d93f0e7f48a831f8637e455f4fc39fd22a0c5778fe515e613ec4768fc31f753fa67f295e315de2bcc85f8a6b15d60f1c7f3d0bf14d6578c57587091f753f96422804a9a5f13ec89d92af1a5e3cd27e5cabf2bc62bac41590bf14d6444c54c4fc3a17e29acaf18aeb0f2e434c4b28a989f772e545764e93a0be3a4c6b04fb9907a40427bfce0f15dd3dc66f394b12279256616c914a83eb24fc4ac81f49e6f390c79b8ae29eaf063c92681129e971a54ba586ce921b1c644864f31869638e278dc62926891e3e40c881703130174260878f238616ea07fc0fd01fe01a40a181889dfb2d2489c4ee99ffe35445d387230f625e82773d7a727493b8e845811098c30fb46304ecb8e5e5dd275ec78d0f1654f2399c819102e1ccc94e4ea990364a140b7816d06653a8e69582dc871b2f8c1c64e93aece430a73dc07900ee13bc00982169cb3002421990371cb202dc0ab82590765396640d88d718a2509c27749f38f2a2852170c2e113e53956bad90c28aa7154c84a87c09c0f0e0c6d84e05827616ea6fec1c9288907b616b81ec919b0dfc4664dcb827601c42db4d898d3a36226d8c0bf21be4a5c09d4d898f761d825ffc07b00ee59c242ec3050b750fce1f9885d17fd360e2de85b919224ee409d4d718c661e2c25d95868b4720842d14d4587da00dc97288bd103618cc03a413f82761664105813e900b02fc1bf81d7100934b6682813a937313044dc4d0f959a1c3c5704d0583fe574a66dc941154532fe02d970104f22d1265dc7310ccf0d9c3334cadae9e508a5e3c43d178d32ae0fe8e9c994f0304a354c9f8bce17b4573883514b531fe060844f28da0182591c81d164604ea63dc0c5168531861f9913498b31c345334c3d993638bc91e800898771cbc8094c2d89821562615c0bd02b930660bd8cf2982b1a943af4bffaac613042d683f30b652fde6e38a5090bb0fcc2d6885c8c4f189c8574bf58d321a6c0584bb785be2edc00449b98f0e1b524dac9c5136a1e5c4dc4bf383925a125f5ca550bd62b825eaca530bd62b7a5e9d19d04a92f1600f88a0977f38742d94bb7886a575a54fcb0915120d0c54f4bb3820e16e23f7c13500ee224487083b72bae1fbc20046f18b36224425c94bb26c5157e2af867e8ddb22442d481370c1517f640d881923990ebe3b58769125d0c867bf8a73291e2a82092c4eb09d21bc427584e91036206440b86ed1766583438d871f024a039c8278b870b720e5426086c928d5049627486ed1766206c40c80a5075e04942dd814f0bfa04f2092c6ed09d613a4260812506412ece40d881924a605d405246ed89d6205c37646f1902e01c4376c6ed02f205f474346ed801230d414f96de864301840ec84e91036206440b8805061a3d4c190946b04ea0a0cb8c910b2bb21c6c37886ed2a264bd444993c511b60e5482785de824b206c40c8817014a0534092830d0d9258325cfc82d0dbd2e5e182830104912e36540858f15052e0eb408ace96cf01a4497438b87162a02506ca0d15ed2d7e534957d14bd2cf65408a83148a2fdc53f4b3591363532599d30f08fd00860108b348ee300843b8402b805600848bd448f805600842474b2b80564c422aec02100561572111c02b044512a6010802b095106de010802b036d1336015802109992ace0158021177d28fe010971481a300840684647804200ac32344ad804200ac256426f804200ac1374a3b805600848bc459580561652011c02b0042008a51bc02b0042405251ac0212095105e010802b082d18560108614800300ac00049238056248a493c02b124d28be0158021166524fe0158021127d01a6010802b00d124ae0158021125524de01089369267008449949258042) (ReplayFast.packedGroup 6 0x436454c8553152e3e9c50e45538aa63a4a1bed5e3056a2a6c4158721152608541be859d0d463734adc8a9086fb2e54af18721042a245c61289e515320df431b863b1c663c1a1bec2f7217e29845ca8a9d21a6578c54d8a9326461c8410a8917184a2a5443182b510561c245238c5d2b7201bc1be8a97099e17a46ff8ab2a1bf00545524721922e321453c8f8f1526217c39086e6a1a72a4c39d801511da2a9245dc59f0b6e16cc05980bd2ef2130434d88ba969f0b5c5a7507d8d3a37327a4cc65216937269b596670011338ea909710935b22549578f41120a1ea44d64b6b8b06162448e841f268a31cc0b78197186a5d1a041c19901051b460eb8f4916d61b425facbf519c51b9e373873a99fb241415d87cf2fd9141e67e850688cb24142178431187e00242c1867d1b92065c21784310012160c23494b716fe2c1400a8c651de22bdc48287b50ff21c0c5f2842d153a2c0c0cc8a55069e42c4232845f2c3e2f041838a8720fa29bca4089bb0bda2b4a6e4c42f086200242c18c3f1b9142e621784310012117402994b6a163206caa64fe7877e2d0227fc2c121d103fe27f80fe9e8b0b248644d718b16244431586872e1a582c67b8fe7032e28e40308f451ae141f63bc897d160140662c594d3187e433c34282c103224e8a6c1c72f097e162c7cc851f03aa010a5f6cbed017a360a7ccc72f097e162c95a8f5525213b962bc96cb0011398e05d8bf5168937d61c28ee49bc311dc2d24da186ca16242c198012fdd2ebe5d78c909b2f0b0c6f64b35833218ac7378cf726823f9a595c91d0e620b0cb1a91ac9423075480949cd9bc21d6a250ca11002a13ec3738ac32bc6245c8d592c915823e645328abb03822cac4e6891710c60cec96495e305d61284780806e965716342cc859b157a4c041c04a11802a13ec3738ac310d62a4c85f8a65067e578c5608fbb07a62cd45954a0d911e097c7418ef324091b9e17588952bc61b9c50890bf1419284696486e72bc60bac5088917235653d2508d5e32172368400a84fb11da21ac175889516761d8c250881d20311b9e85c95e3002a13ec1758895107242fc48b92c910be218c19d8a111b42365c6fa806f111e0b7c79484a1103a04ec80c825f17ca1f243ef89810c5a482433f44a1911e0b7c7948da1122e3e5c37389e10c5218b495a8d9317ca095c2dc9037077a0eec21a827b2aae12826fac38111da1024165905117fa42c453481c121c9365e48b8a111f2e217c964801509f620e485c95e311da0bac2cc8093270a364c84a86e71b5e01bc31b905094234b2448b8863002a13ec1758215142237d43078e62942342e417582151b2e0e0485f95e3002a13ec476889520fa102c869860f17fa284283ec8ed10d62a6c530899d140e2cec991876d1bea184c83e50d3802a1b7c27d4d97922e217c9a38d9717c9368630b92ff2126166c6d09069139d42e6af1801509f642be00f8b6c8de3185c97f88910b361bc42cf91d5026d1df6447877c8dbf20b404586df014e16342db508988163ee283ec92f1a1b20e4bc38d0d00d141e6b229704a0e31a8434f80b12de5023e0478318a0c720749df504b80be5e02824c0090ca25e7a718c18f01ba046270bc0090b0619449ea4215922e45da109c213042a3a641528e709bf738e453248ff91fe13464458e311c2e4864268483390664862494cc5d0095047608e88468e771444024473997fa2a02149c131076d012ebc38293145d01269648b930e76578c56c804b0e7201245ca8e930c521f042628b0515fa2a8c34590f314e9154e48c8dfb0aa6217a025c0491546578c57e8b95160a1a2c57390bf28b10126af18afd172a2c1400a873914b62c4c48b9309184a46ac9fe94d715b229d48248ae71252129497f804b00925e52824c917235629d4af18afd172a309498494d727fa1ce4aa78b049bc314cc0044dd79bc2392239ccdd72fee42945ca8b9320921ce416e504995460054589883d2c0d40ae14e96faa04b068c10850238d32124c36642db85b646da80ac7872b55264e030934502b2264a38dd5730d2a1c6cae14ffd829a5f820fbc88b2e25000600081f69f97133c7c6c5cf062a1af279ac43122b139e67c68f35157123f62728e789163529ca594577817a3f2a116c36d05c60814116410b915a22c4315815705060184b9a85510cfa05c42aa85b30b3a04ec085939511fa470a085c67d02e2055c03097b3017e042c1fb8f251a2215dc7a14dbd908a4e947fe89110c56162c6de8b7ea02318ac4748b7f11793ff690f8ff3817a2dfa5dac62b1fe623a47fe88bd11722fb440c80bd176a42e27fec8e9277618ac0ab8bed17f212fc2608b491ff6179c57488ef15793fee55d88ef15b53fce4228ff302ae3fec5f6881d0b5e50543664ff3908a3fcc7fdcbb5243e5054bc74ff38c5642aa7f4c4bf01ca4f425e7c1c1179d3f9e83c8b4a9fcb20742db4fcb870a5d227e1c3732a120cd27c8c13b0b6d17162e286bc9aeb13842c0851c8af301041b9857900c247cc258824503fa542492f4245848a09e41234579897615e428f4d2f86e63b525c1c8e915e22afcad788ef15e62dc457a4a378e461ebc0409388935b34449574381802a012a110c6a50701012e110806f217e29acaf18aeb108a012c57989ad157e28dc8f78a82946f42fc4d68abf044201bc5358b9515da)) (q (ReplayFast.packedGroup 6 0x118e48e838115e22f7c08788eb15ea109c57690cb21be1ebc73188252fda0e6c15d80810f723d0490f9480884f24741c08af117be043c4758af50a0e2a6421387950f6e1ea43da8aef142e0024348819118ea5c5c5354427923a0e045788bdf021e23ac57a85071532398c631842708c5325e1c08af117be043c4758af5085e30fc21890df123a42c444a943f0cfa119c31680532c3e0c1a213c38115e22f7c08788eb15ea318c48e8507153207bc53582c31e8224741c08af117be043c4758af50a0e2a640f78a6b08fa2b3c2138aad05a2100c7318825007e0c6406286f517b22b72631c91d07022bc45ef810f11d62bd473188252fda0e6c15d8add1e821ee48148a508f730dec0cc8956821f2f7c731838115e220948468a6b021e318c576446387022bc401f8403084e306c556410fa11a24747738af50a0e2f7c4d6838115e220943dc87af2196325c86f90f7057630fcbf6846308ba11a4183868323ea183c941810ea1ef3b9c57a87af17be3d0483a50df923a160c2c48009268a333c21782bb2a6d42367738af5123a0b0c8468aed0f5e432c63387251d4e205c3fc95e7083d423648e8ee715ea11f45678bdf1cc60e049968af0a0eb0e0457888251cc63d42773cbdf1cc60e045788ee71532278c6d08365123a0e04578870320ea29ac38b870d0e262b3c5768aeb0d2a39ccbbb88cf08565fba83ac38115e20b0c7a08cbd15da12f47d3502d95d61c14576494d87022bc438b870d0e262532773c91d17be26b41c08af1211a1e545bb8e0108062ab41eb90d914d63b9c386902d15da1f3c83a8e2ea1b30b0c1bc847ea05b1c0c1c08af114d61c5c3868713159e2bb48168aeaa11b2f7c731838115e242344f150d38eda2492846c31117be398c1c08af11e820b0c53587170e1a1c4c5678aed15d6027c803d085181d3d06381891d07022bc43fc8ea71cee4d1456796b30e2e01145b58a6a9dcf0e045788bdf1b7b398c4f14c679212319a64bc909103642c464b915f0f8600225efcaf317be243c54c8f4115d60e0457883ed2b7e206c8ab830706f229ac8038ee71b79401e1c097e915e12f7e57981b5004e2bbc7a08aeb0d1a0fb41c08af117be29ac38988270d6a1d8c9d24bdf87da4cfc0e98bde9e8324546304e89817e34ac410937507d22332731c24518822afc19d838115e20bec528834f06c62a645358ca585ae01d43148da1123a42b433e8ca508be1d9c5f7c13b17de372a6c6c1c9060a3e42652c2d700ea0b0c23f830730020724099813b13a50bee0cc8e6f1b1a4d1499f82fb1e3131061c08af106be0d241b08a6b18822a62122c245150515de39e8ee4848b0e04578835b14a20d0c54c835914d60d5455f833b1916398c7a08199048a401c7f58909270109166458add1cc60e045788825048a2bb44ff9585159d09166458add07022bc41028245159e313c3888ca515d509160cc80410e5615dc744824500c1401e1c08af1007e18dc61f8af511923f46201973a991711dc07085a51915398e0cc838115e223a44759381200e2bd2685c2c30b0d061e1c08af114d64414528818706760d646d88a82830f0e045788825030d332e1c08af1104a2b746658a6b06be061e6078f510bce1c340c34ccb87022bc44128add1996398c6078d9d1fa2179c52887891a15398e1c08af106aa0d241b08a83153229440eb8e6328913f461c08af115ba303c2f38acf256a3d52685cfe9159d332e1c08af10e061cbc6278ace85230e0457888f11d8a2bca027c38115e20a4457a8399089a5a841e083551052115442a8f51009e3f443868717129b2bac0c3caed0e3a2b3a027c38115e200fc1488af507321134b508e7920a236ac1e0835502c2114c2ae828d129a257401582af0bd6013c0c3429187022bc41aa8829052224143298c3f15ba21547a885e70e062b3c665858b0572020453588018e1a2bb2148cd0b03020e045788355105221547a88703120a1a142c58acf0e161c5c38885e70bda2bb45358aeb15ba2944148914f0d5a2002685c3c107022bc41aa88291ea21c0c22c82ab19962b741c08af10d5a0bac22689050ca62f642ee92211a16205c54c80e11dfe269461e85830b1640ba665c38115e20d5441488550bce17ac4828acf14a2162c66587f90f6e30fc92880089e1b257415749ad935a3c32803cc3f1f793d0644a8f41211a4aba7d3c70515d53dc61c08af11ea249a41aa836115322a0c52882df1a5531064088a5085cb0b9462048d38b4a1792467ce2f11a51c7638e88ce9e0f38bc9414e93acaa098a629c42909051c7638e84bf2c2a545a38ed2d5097e585438e8cd51d264f5c940869518a612fc63287cd017a4a42197c32f24053a4e25f813b03a23352368c3790da1072e0e5871f247d2dbe3d387f4956705ec8c44a47827616cc2db84bb016e018250ec04104865b540ff800901663d5a4f2c6952f5e2014999499d858611fc63991ad02de38ba07bc0f709591c86412948086fb1c2c5b742f99efa3c42148c725120a0be20fac68b0d7a0a440fa42f98d3a221c7b842b5a1be1cecaf18721056a245c4318c25143a08541be9093111a279417c91be86fb2e5454e95e3122e30943908a1d06fa183c7498a9705ee42fc53090d315362a4c9918a07133a2a643088613200e37fc5b34a1d972a2a74af18917184a2a5415a87211bf2) (q (ReplayFast.packedGroup 6 0x101c1c08af1021e2afc57a88ef0c6e3b1401f8403255a2322203d05115590fce0be8187021e2afc1c08af1187e00bc5148e4d15ea11242b688ef080e2bac22883f3133229aa1f9c3f3021e2afc1c08af115ea23bc7b8445187022bc4389870514d65bb45764407821e2afc1c08af111de3b146658af287e70e045788825104e20a45798aeb150622141f94187830e1ac21f7ca6b021e0e0457887030e2e1c4c3868acf15d62bb42c58785208e568cb024187821e2afc1c08af111de1e5431b803f030e346a1e5c3cd1f720b241e54187821e2afc1c08af111de1e5431b803f030e0fbc4428407021e2afc1c08af111de1e5431b803f17410fbe46883ef12224aba1f7c8d115ea23a43ca863707023c245784187a55a2312087c18707022bc40878a83105224741f787cd0c622bcc731862f0c1e1414af4868315ea11445c54505830e1414358c6b115e914160c383ef0c622bcc317860f135a398c1c08af1021e2a0c41488eb0a0a11447a846318f9a1f3c48e878b16fe2d24318819709061a0c644c2a7116705f42b880088c5f061c1f787cf123a0e04578862f11d62bd43db87b5187e0024af480532d1118be4d683ef0ec60e04578810f150620a444f445187de061c1c08af1032e06446328e2f20590fbe1f78acf1d6e29ac4a6845115e60e04578810f15060fbc5678eb714d60d6448e89e320322bd2228c10f07de2b3c2c5891d0c563bb46b843ef8c5e1144579862b021e2a0c3178aeb116629ac0e0838108a22bcc1f78af1123a20a445e83bf07ba384c55648b399122bb41c08af1021e2a0c459973b143e2942459c62f08a22bcc48e862b117a0f7477e82c3030e0a9c67e88b30a4e116c3ba817d089522ce317845115e6247422f88b299fb18bc2288af3123a061cc0085710c5622f422f852687df24740878a8307022bc41a1835906b62a645358a512c6206641f798012afe149a644c1871c5e0644317845115e631e63158c63a15a3bf2293c91d1d863bf2228c38115e22bac3888e630a4e061c3d7845115d918be48e81870f2a0e04578810f150620a431787170e1629ac57687af141238bc57a8af3032223ac731885516f217b42018c0714a118be1c08af1021e2a0c3178af31dc62bb450f8b3514a11e461618c88818f2d0c06580c7145918be0c3838115e2043c54188291cc6114457687af17162bd2228ce63123a061c0878a8307022bc45c889e3143e179c57a8a5115ba194c3db87b50012285c5ee88e2848b23acb574187848a18bc3c88b2b14d61144579891d021e2a0c1c08af1030e318c576870d18f22b3c64bc58b0e5e1fc2631c2450c5e1e445958a6b08a22bcc48e810f150611341c08af10e3245443f895d10b162bd484e8ace830f09143178791165629ac2288af3123a0e045788c65032e120c67e8af511d6318c38b870d159e2bb434a8fff030e2b72631c38115e211445798245123a18bc3c88c65032e120c67e8dbd15e91e462288af3048a043c5418aeb18c61e4463c8ace8f2326ec3c88a6a97bf40c419c47918c5e11445798e63123a09140878a8307022bc45d8879115ea0e6cbf68add057617ac5ef848298c70e0457887110e262b3c4dd8a6a8c5f11445798245021e2a0c1c08af10c5e162c5678c790e22318c5754c799cc60e045788b9113c6179c57a839b15b9318e0878a8308a22bcc317858b159e2474122838115e21c2c38b8aed14d65cec52885ed18f223acaff8af48c5f0efc48e862f0ec6014c6318aeb11b63192631c45115e6398c48e824507022bc40878a8318c629acb9d82c3137629443fc8acf0bda50d2631c45115e6398c1c08af1021e2a0c3898e7c97bf0664528462f88a22bcc731891d048a0e0457887f10fee1c0c15d97ed0a4f278c57a4451848a118c48e85270c5e114433987e7090518be293891d175e2f7c45e4527923a2d2431785890f161fdc23a868688c724742318b490c5e16243c5868308ea1fda231c91d084e11445bf87e71d4911462c4891d24aa3bf43f68f38884f24745d788bd22c22dfa032c25d04ae01940048527216611421bac9151692375423f81972cd109161c08af1021e2a0c1ba824506860d641ad8af3153229ac528842730010fbe48a8631192218bc1f78e26884f24541618583287e3a5c6cb43758806043c541838115e200fc2138af508c62bcc95788eb06ea160c2c5980108ba2b3c54c8db322de3ad460785e700550dd648e838115e2109c57a846315e60dd480d87f888c70dd448a8463287e2ebc5efcb7f11b7065c3434463809a043c541891507022bc4231858b159e044459a8aeb14a21c443dcc5ed1721118e3178551117911762118e8c884f100c2168431085e30fc0048a9907022bc40878a8318fa03142c193d517b23c521bac29906ea109c2188ecc884f2bd41ba810f15060e0457882c30b161fb43f38a6b159e495438b933915e50dd6234845d053211ac201838115e200fc1618a6b084e18dc61f8af508c6108473c87b915d60dd49ee8af286eb2ebc1ba47b987022bc408787b91505118e2138299187e05f401786690c6e100c2318ff08f731e445798baf0d0d118e57a838115e200fc7628af3255e4f72213c46908d61a12087c38115e22f7c48e810f11d62bd42138aed2196319c86f846311b655a42138aed07022bc45ef810f11d62bd423187af192d) (ReplayFast.packedGroup 6 0x3d4466585ed0e061c2c5ec85990bba29446ed8aec88a30e045788af3104a0a4404289df159d0fce8ce84c10da607441828e048523043c55f838115e20d54228418385222bac0878abf07022bc4477818315320fcc5358cbb1506013c5568ec515e6061c2e18a511f6a332a2e1c10f157e0a44575818315320fcc5358cbb15060e0457888ef009e2ab47628af3010a2b3c2f68c0e87e70a4457581831532043c55f838115e223bc0428acf0e2e0fcc5418bf70a0b0da46d843f387022bc40428acf0e2e043c55f88ef19310a460428acf07022bc43888827021e2afc477829125562a0a1f7c8d71ac10a460428acf07022bc43888827021e2afc4778c411ea1060e1c08af1021e2afc1a488ef010a2b3c0c18af31d8a2444556804f150656fc40b881922c629442f6885510b2209c38183f315d6189c3674183821e2afc1c08af1069223bc0428acf030e060c95a83ef0521101e16d963a87e70e045788711129a2bac0eb8a6a87df0e04578882513c6215438187110e16179c2f68aeb15da167c56e86ad14a20b9c455972485230e045788825021e2afc1a488ef010a2b3c556804f15063d441c08af10e2225343858aeb14d62bb440290068307060c307805b07022bc4412810f157e0d244778085159e0a445758c6513c6215466587030bda3584b53859f01662942148c82513bd060e4d6838115e2043c55f831111de0214567818305220efc1e68a8307de2bac388840687df0b6402d805f18ca07647b28f53089e3202148c38115e2209447788a283070e045788825021e2afc4779790810b043c55f838115e20a4457683f315320d240c18af5030e5c34579810f157e0e0457889e30a0a1c144a6859915d629ac806808518ca170c95a4183830e5c3457989ad0702043cad7858b07de241489590cf0d0a183c33887b70f6a1ea44ed816f298a5f6c0c1889e8ce3061c48286850c1e26b41c0810f2b5e2afc472816f11465e7c1e183cd155a2a0c16c80bf29f64b4c3fb44b3a56a18ba1f7c38115e2209457983ef096518be09d8f9b148d170e39b8a1087e7043c1c0858b17060fcc575872f097e147c2e1894d14d63d5402092b51b061e2480945c3830e5c3483a8af287e7061cb868af31cc60e045788825021e2e0c1488eef15d90a460c3810f157e0e0438e8aeb05225c343918b8315e626b41f98f4f15de5e144f78b3b077e01fc54144079cc60e04578972115d50fce0c3970d15e6398c087838105222e0c38e8aeb07e62bc2148c723030e162cb868af3080e0a4457a89050f5e1fc4867827d0ff1101e1c0810f030e5c3457995af15e22afc54c83490e3a2bac1f9c8a514d50cf62c58905146d0a460878a992efe0a441c0810f2b5e2bc455f83490e3a2bac41381871aa22b7401f88551b3a170c52881172bda2a0a148c10f157e26b41c095af1281061e0878abf07022bc401f863707e60cf456e818715ea3fac47782911cc6101c3178aed0e4619c45758d9d133229445358edb04ce5f34bc54727816601c41cb467187022bc44778cca8c5f0a440878abf030e2bd419e85048b5b04ec7cd8dca8a0b398c1c08af111de278c6658fa6880f0a44731838115e2043c55f818715ea23bc19e8add0e4e2b3a148caf3021e2afc1c08af1030e2bd44778637007e3b142034187867a2b740878abf07022bc448285ad15320d243178a831052061c56785e72902215450d87170e162bcc5358aed0522256a0c3c38115e230fc482858b01022bb49ce8a6b0e1a18bc5418829021e2afc2d68a9906920cf41f981871ea223c457993190a0918be1c08af1021e2afc2d68a990692241461f833d15ba1bac57988252b5e332c6078f5115d6179c3828acf15da162c04045ad920a196461f865707e6043c55f838116e249145c18af3155a013c541937d14d6398c1c08af1104a25347a8450580aa4c5c085941e89670e045788827214e4034575445198822a0a1f7c38115e2209c4148aeb0b5a2a0a19ec33d07022bc43298af5255a043c55f88ef0c6e0fbc4a08a98887b1fcc33887f487df0e04578810f157e194c57a88ef0c6e00fc203843d0e06043c55f838115e2194c57a88ef005e0fcc0c3863705be11442ed83ef1ece223c7bf8aec88a30e0457893cb067229ac106880087df10f43818651005e0fcc0c3838115e2176c1f784511ece09645758aed01ce1c2c3868acf14d6162c2598514887b0cf45798e6307022bc4412865315ea043c62d8abe87df0b7c8048ffd07790cf60878abf07022bc43298af511de00bc1f98911087a0cf454c850515064df44d483ef2a423d42282c10f157e0e04578865315ea23bc282433d821e2afc1c08af10ca62bd4477833d150614160278ec515590cf61c08af1021e2afc488865315ea23bc31b833d128110f64888895021e0e0457888271052166431390a70b662a0c9d291b9270a3d821f9c3f30532061c0878abf07022bc4282865311aa10f456e8a990c5e2bac41388d1159e162c9ce80810fee29ac5768763294a35344788a8314531bac57948d187022bc40c383f30a0a23543298add0c5e2bac413843d1532043c55f83490d631c4437a462f87022bc40878abf087a2a641a48439155a0a8c14c928315da18bc56785e7194629ac39887f30f0a2bccad78c0e8c5f162c39787f88a0b18dc0878abf07022bc401f8af511de))))) (q (q (q (ReplayFast.packedGroup 6 0x85400a84fb214a1cec16c823d056a24847c94215a14a1cec16c82c7047a0ad453e882d09421ca438d8a6515820cfc6a54159911e00a404c83a11e520b6411e90c702ae056405e8151076609741d280090fa22f8c10a43a58ae2159433f41bf813200a4447823d0b3240fc0df83a502560e821d2c5991e26016c02e84b109721244aa387c08743223c1d641bf8742223c2cc903f013200a40df80612f520e941d583ad85ce358c8cb43ab837e018425a92b520bd0e9644780951e521a8c2958662837f0e844478599207e00a412b83a50b6635840df83a9903e0b9c24994be874b00a42cc83a10752223c11e83a521c2207c17394bf1b8a12642f085dd1a422ecc6c343a5805216641d083a907b20f7c447903f047a0e947948dcf01dd0ea612b888f076a0ecc40f82e7297e2d1c24c86fc8743223c2cc809900521d2c90783b317ca0dc602d89c707c50d462ab89d2813302641a882e7103e00a473882570276223c1b883778eae216c2958f1300c10dc61b88099005239c412b963a86e302643a6837106a20b64447823d103e394c05e821486e302641a882e705b200a473882570276223c95a8be3123642942d985b71472216c3f0899686a300a4738809904ae04ec4478f292e4e373c1a883b706ee372c2d9862f1b261444779837112364e7a1bbc09904ae4ad21b8c47108f2218a1a8c09904ae4ad444780291ce25c9c7948107812a3f9204cc0291ce2223c04c8107037f3ca404a83bc820f041c0148e710276223c40f82e70ec2124c2d94107813200a444789c7037e2f94738888f18da1d648ce9305261e207c3518095242902660838099037f155c2a4875a813300a44478107138e02649878be518d9041e0148e711f21026644780612ca200a44478061045e39c411e86a30d2e03ba014c23d037e02640df823d111e00a41d683ab1e52041c09d8137012a04ac0ba861f2e4e373c1d083510eb64b340308281061a03ba1a8c537135615242dd41bf911e00a41d581071e5204dc09d8dcf025602541d683a108ba53243d5933b1cfe2f94b3d83510eb65cac2dd4107911e00a41d58f29075a40fc352859b21ba017482d8f7b111e40fc083859b005243741d5845d029e48243528f29075a2dec4c0855e820f00a41d6888f207e166c1d58f290d4a05d411e861f0a96026600a89ca8053223c1b88029207e1a9412f813900fa026490291430122511c6808545275600240b7867e81330dc4014813900fa097c352888f01320f6c230930f08be280c2a893ab0d050266014837104be1a94009888f047a00544e58f7b0a9501f612f8053101d00a603e888f047a04ec04c81bf1e521a8c1d48029088a187c3b084930932417c78985b91b5e178446b866d020e218a014c511111e06fc79483a90d4600a43b08f7b0ebd00a602481bf013201f41b884030a6200a427d837711d223b461984a114f90dde02789450e7100a621d8439005106fe04c823d027652ec03e80ef8276085496489db211e484a04cc0ef0132118422d886281df11744478f290d4614c41d487611912159448d8442813308f4212845d0276223c173919707761a7412b87550ea2026405290a513d203ba04cc0b72a5e018404c8563256a35ba04ccb81267615f4abd407d911e0b64794807d07ae532409c8099284901f61b8804f037e0124437888f080608f403e881d0276166409c83e121a21e5430f843b09f6399cbc1407d911e0b64794823d207e37346e89425014a05e41bb861f141a095c1cf807c941b223c836875b259a467230fcdb923090dde447875520da46742a485470b750dc6447823d0c9a166c6b4903f06ee11241b8829f20da467429692b286ef166c447845d28fa14cc30f86230c1a4c3c12b8c890776207c9a84371911e166c81f823d0c2e182c29a89db042908f611e916d05be2244506837106ee0dac5088bd721252846506836b047a0ddc4488d690866002450890372125284630b909e941b573c11e82df1122166c41192ff2ce621924f7d5e5141908f600a823c93b704ec891423d847a1cea172c6a505c9052e0a5814f1ac126be2cc82df111e3ca481f80e693331c24a88494d85be35fa11ecb9504791b9e610921d076508f6af190a1094208f49848a84847b42fc35486e7111e013c5ca90a1094213ec1889309259208f453e8a871512334453f8a4511da54445408b8d26011b9e5ca894d133213ec85086e726122a1c48b92c91f2e2cf24d6c8ed1365266635485991c0642849848b95122e4b247cb8093270a364a4a6c917214230bc53e8945972a12824a0c07900ee2eda494cebf00c1249e41c892891ab01bc55a48d189f62c42445cea10ebe1d649e3856b201121f615f828490a339c416c8c4b0ee60fcc3ab80651b2902463528d52811f024404748278416345c2d28be70161200622786c3135d1bae35096fc8ce31a644a24627859e249a2e1ce81209d1146445829087030f5c16c830d06120de40ee4291920e0a4490c87b721f90a46483910f10f9061e1b2885083073a0c7478177029a003a087cde11f6502162c5979e809f043c55f83810522060c57a80851506061c57995af009e255455641878522060c57a931500a90216148818315ea043c55f838115e202144788a28810b0a440c18af5010a2b3c0c3810f157e0e0457886eb15e620942288aeb10aa) (ReplayFast.packedGroup 6 0x53c12a8139055a0022050c64d10ee21a43518535014204bc09a8a2a814321a45e6864d10ee02844e486228143188c58a80a104ae0a0c15383b2856b16a4a3e860b08ba14b429a82e712d50ab65899407255e21a42d485330c96183214ec25d086612ba145caa314b6086c56c85ed174509ce1cd899f047b1edc004415580820dcc2c58c3f1c621a1433e81550aed08be3fc8c3f057e433a10dc003281a32eca0442158f5e1c946218817108506be0018ac714964ccc97b4093800618d4563406f840a0b8c34a97d68093166470182df00920294098800908660ccc19c93cb053a40242ef800300123584b9494ef072d012616f81af28f60ce2014cc0d151d0056835875a800701246fc8b952bc6012448c885f002a185c00a804912323e3c2cd916d043613dc01485b70b66000c83489bf139e440451c4015842a012400a84fb2142510400a84fb0092246c10d84f7005201bc4318f8f21420cec04982b5245a430c20a9042842b013c10d8049042a005427d822f15022e34852863b10c108be00a84fb005201bc16580491f1e428443182b506760e1c20a8f7516bd086e964801509f60124014806f214237e448d90a5056a48b44318a4d082a0e1c5338f31172a2b4a10ac91b009106c6326804e834b0bf49f041458bba30642f04099903e41c2024c02900de005439d804911d205145ca90bf09422b0c532886314fa0cec1b582b51e7a38ea024c029002a13ec5ca8917217e218c19d809926120e0c15a8f3d009200a403782b505a23dd45a18fdd2a71026639d8b950942578c44a802900de4ff453e8ddf005201bc00a84fb0e762e542508a7d08122a1c41c891710c60cec42f8763268e02641c5416b840e00ba04cc02900de1cec438801509f62e545c992c92bc6245c250886300920ad44368f97185e4e1484a8a7d141e36ba024c599005201bc39d8871002a13ec16884151ff100a60248b950e76128448d956102d601241758029013222447ed909281332e5439d804909422f8c3818029013229bc0d28e23003e388457b4099809e2e5439d804909422f8c381801509f60264014823d056a06c42c78ae31f5229a20d8cb950e760124416823d056a0b2404c93ef005244ec68181a5972a1cec02484a10e5a2f8a0b5c0490e762e5485284a08093012411e816b14fa0b640d881a505163a8a0d8c04902d62eec53e41a5809205ac5258a7d172a2b0c04c8abd002a13ec11e8029056a29940f781a5009e163c87d95f115761c2467a8ac0834b01240b58a7d05b222442cd861725fe1bc44118497122e4b244f0416b802a13ec5ca8029047a0ad46fc8a89150e2f8c73f87031f52297a0b0c1a504e501260248145802a1cec47684fa809314440248161028a1aa42268099172a00a411e82b5002a128448b90bf259213ec5a696032aba133c6988a8914e232142e5416181322e5457081450d521134014823d056a144402480150942245c85f84fb10c62a1c6128a6f08160cec642960314aa17a40678bfd009e185c70c92fe828b21140a2801511a1051611e82b5081622fc5ca823d01324fbc014913b118e578ca5a41079a1e29a204ccb95005208f408388ff09f608540b5944d01321c0c5c94099a17e00a447f84fb172a08bc1f2823d056a05ac0d88ac3068a2c043ce879f2aca144408389b5009220ac2cc8215003e5194711913b1ff2079c15695f705aa18dc5c080c5063a1ad4359821b08ae05140b08098836342fc01488ff09f62e5411783e502d6085411e946522760ad43cb81ef158a55e41a2831d1f8206c2117c16b042a00a447f84fb217e08bc16e8ac51332299216ec511009208545ca823d11fe519427d95e1056908be288804902d608545ca823d11fe519427d95651db105ae48c816a842b23a442f87030a22012447f84fb11da23a401490bf172a08f415a95eb02d730940838b95047a3e3c2a9414ba09e4f02083c10700261a6425c814b1c0e584c3968fac8297041c2cc84b90b723c4c34c8a191471041e2cc8b95047a052c8ea8733020e2c9416e816b01d601e40bd81bf89de36ba0b5c5992ead041e2cc814b23aa1ccc5ca823d020e024c8618e5501d5041e0a5869b02d6073c11c8253020e2e5411e96131d320ecc141931e82d705ac0c1c599241505ae2cc814b23aa2e5411e873300b63c4c8618e5501d6056605e89e8829716640a5952f0b6e18b42cc814b2a5e5ea403093f90296413c11e87350e5a0e34432414b8b322e545c085e10ada13bc7f184bf26cd041e2cc8b95020e025481890551e7d041e0a5859923aa2244bf0800f02ee2e02077c0b70bf902662548a2e80fb40ac40483b2805300a404c813b1d1e166c741814d001e05ac03e81830a2219fc340891b01de46742a88545228503be7478e83029a27ba04cc0990052223c11e903f02b206fc17394bb232e02543a883b5020e4ad41ec822f01dd041e447903f02b206fc0839196837f0564014888f1e521a8c1d882150ebe124c0df89c7206906fe0ac888f1e520ec435182150ebe124c16c81bf0b7108564478f2917ca05641d88029111e0dc20acc09900520e840ac874b07660a0c02985b3096a460a0acc88f005202641d08f2902b208542dc84b50752018210ac88f005202641d081591e520b640dfc0a71472223c79481bf01420b6411e82b5042a0e9485f95ee874b)) (q (ReplayFast.packedGroup 6 0xc8600183208e37000c45846fd800654b2378c00313a9008600180208ddb000ca85466380064112330c003252908ce00182328c6b000c67d461f8006487a2fec003210917ee001948c8bd3000cb4a45cd800656322e5c0032541001600180048b4f000ca44457d80063d622afc0032471155e00186608aa7000c81e45518006517a2a5c003290515160018b1e8a23000c77844fb800651c2257c00328dd0e76001839c8953000c95344a180061cfa24fc0032951125e0018f6488f3000ca06446180064faa22dc003282d115e00191e88893000c94f4445800641ca00dc00300350e560018394872f000c1cb4443800629ca21dc003137910e60018ac687cb000c584439180060e421c7c003071d0e4e001839287c7000c55043bb80062c3a1d8c00315ad0eb60018ae48757000c54543a9800629621d2c00316050e360018afa870f000c3a0436b9562392c55742fd84860e140224293827601c46e5908f0b7108860019534837341e437c41af8f52221c482931b11c225540d782fd120a08843d4900f03722b0c00181af0f52221c4828e2905fa088480781b9153a2c0c5828293187e00240b78a1b00062c0c8ae94e88527000c0d787a9120a0bf4110900f03722c0c54e83491562193402788871c522b842c782d105263bc49f5836b0d1248421b5c003035e1ea444389051c520bf45818ccd160a0a4c778800d288e1d8c607889f17d653a430783a48373221c326869d1bce05f461f8c35053e06e4b3584990a9506be00182fd0f52221c4828e2904424fac14986d706d64e4c5a983870b1606bc5508ae5158e2ad44ec9109074229620d7c7a90526088448282fd06d64e4c4438b53070e162c0d787030e0a1fe457e8aaf15362b0415588f106923dca0d7c0030526088448282fd06d64e4c4438b531de206bc55b8a91154e23c493441af8f52088448282fd110e2d4c71481af071a2a5a0d7c7a90526088448282fd08060dac9c9888716a60e1c71481ae874b162c48286870cfa065461f8be50a1906be001858b0dae4fac1d282d107522b040d783a1163a37ea1d4c2d10b161b5c1a483a70b9a441c53a83a114b50e9e4788230874b162c5518a9311e208c44ee838307431cf4b614387910e38a41c3438d95ce2af4478834904610e2e2c786f50bce3f2a1c3c0030c9a013c778800d27d60e2c1c380031de25a941c6894b15750e3600196a51de20e3437a907b15b10e3600193eb16622b9a1c5c00307162a8c5508a93152a2a5cb5288f126dd0e2e00193eb0c9a013c1c596a506922b0455d8abd099e163c2f38f8c8717000c326804f1de200349f5838793aa2b946df8afa8707000c9998aa12e3e2b1a1b8c00315425b8c572436b8f52241432b888711bd0bf648287a9110e553217bcf6b29010ad62c1867c8563000c5728a8b05622bea149c7a9110e2414aa68905110e1a5c3d487730eae0a4c32693370b0626ac15a95c1001210ec93f42b5920a1ea43b98293266e160c44386970eae19342c4849f0a6e5fb41288376855b003445142938ee6536a110c90513d9087e00183a682b7000c3f5414f80063bc4b68400d801a3844326944280cf0b9c14940658eb201943ab400d801a019c4aa92ae818724ac4bd40a1920a1a0a006c8690c9a21dc006813501420b9c09b825f0d4a030c3b08c4b012224f4299845d28f61122061c64d10ee056c00640a190d2193443b800d025e053c5f280c2801b0034326887710d20b9c05083bb0272095c2d48b5881430ab4326887710d20e0c11080030c9a21dc15680a110d60e0c94f88d110d22a3c15a809106e21dcc17b8aff1a3e087a15ac64d10ee0ab405083831de60ad417388690c2e2c9ca3e82fd201600240be817b0fdd0bf6434947d164e16a4326886b151e2b2c173880705ee0bf40308157014a03140bd800904ba0ef420195ec85fb21a4326886b151e2b2c468825705061d6434b8aff1a3e5b6a15ac64d014221ac46882ad10ee21a417e94ab2a820dc41ec862305690bf632682ad10ee21a41eb82208143000c156864d10ee0b9c587838715920bf41b083550692296c5468aa306e202842d48f0285fb000c3268387253e0ab443b886906d608861ef919d07c214b411082fc870f0ab4326887707070f64987852d16f60bf21b5c2ad0c9a21dc173886906d6402c1b885a9014202940ab92152bca0e7c21a89cc8143193443b82ad06e2402c434803500120284a3e437196f63a3c299947a86d72b2454683bf055a193443b82e70ffe2ee4551836b06e22dec299959f0c9a21dc74782e51ad230d21b8c64d10ee0b9c40385a9230e02921b5c0031de62a34587886902ae479c90a8c9900c25794110839f0e0609ec3ac869d0d2e545491c8b0518465a92156c64d10ee0b9c43482ad0a661d3c3a98749077a511c6b48008855b193443b8869055a183430285a904be30540298138855b21a4326887705ce0ab4b2482fd8c461bb216ec36114b90ab612b90e107760a9c141875f103a22cc306400d8c9a21dc43485350b4e2f343058623139215c43518257297e0a0c1d99131054e00320a7c64d10ee21a409785fb029e04dc3518e530c9a21dc0adc1352aad053e2fd864d10ee04d4aab8b7a8143000c326887701420b9c434814f1d822f9409b82ad001209748cd90ef000a0a643f986770fe9053e43b886902b6) (q (ReplayFast.packedGroup 6 0x269623083e3183623524cec385090e055c08a497f986a3c1a04cc695013101be39182d707ea0cd419892f1064a05e434a869f2f7a0024a7f8309086639b4037878b1e390fd6350820b2fad01be1b38f4f00de39b496280610f260fd403f44e1957a10e42f5871d0b16292c28c8041022e147c25d81c7256a01840ca97b5017a34bc33f817b04ce03c415c81e113a9071e28c84e10082162c96582bf143a0a040e387f501663d5c717495b840653f2428d1cb054626a223bc03f14fa19343948f8106b62b0c5258477157a055408780e1107e2b1431b86530c922c5c43c8acb0806528a23bc7291f02193453e835b14960cec2df847715761cf402085190b1646d42b784d91e865a8c2bc92b527e1186e2bc861727e111de394864d158629f4049803f10a2256c23b81af108a2554562800d1c8e2a9a23bca7d06b6292c394864d15863e0423b85e715962f243268ac310a21124565895b11d2179c441861b19fe230488695b1158125ce441859b051d256e2c6858f03621124441828e90a31c2c4284477898a11dc28c897f157921460498c4e907f00bc087438b807e0e2a247c83f091d0dde3518376905f1a5c428433f867e20ba44ac7251339042e0859316912723c44ee484b908a256a333d2e91349135e38f8666869b135c38d432b9fda0d32043c909010d01960488064864b0c94195481d8d3e20723bec651109519a602d877c8be317c4334460b8be2224a007c5f1001d00462f880108a7b17c429e453b8be214ea29bc5f10a6d14fe2f8853e827b17c409e404f8c16013a301c603009d181e303804e9123546c0274137826e013a096c12d009d14be297804e825304a4027412f825e013a09ac135009d14a6294804e8c4b1894027465f8cbe013a327c64f009d192e325804e8c931924027461d8c3a013a30dc61b009d186630c804e8c2f185c02745338a66013a32dc65b009d1496292804e8a6b14d4027452d8a5a013a2d4c5a9009d16862d0804e8b37166c02748839106013a446c891009d2106446804e855b2254156459d912a00345f842239082088a2a7c54f183d0e2e383838a891f1c3c24743778b3a0dda428c88f10a120be417897295171a54ab7488b807e341a43ac88f1115012e43a804a933b0de44ce410b82160152541c0131e9529ce27d9702907320e48c5495b920a256a535cfdf09e1279638d96c6924f21d449346678cce279252cc8751a191e3e1bc8ca489af1e3c23c434d89ae0d32196c9050659021e16b80868ac72474b1b44d38ac6134a528c05d1739291e1b78be081b302e406c428f92220a3a51bc5511cd528ae28896be9453321c1dd4a1ba7e60eea41ec83d1ab9286690c938e942320cc7bc4a0f8ea23452506c5511cd101964478064865f1cc47c5432b86560cba502cc9f0775280e05c8fc293f702e4baf481d903a27ea4f7c3552a49018e76e806293db20e4be949db90ea5e1a1a3c8ef068d06de420966c803b00740db49d9922a4962057c72b015d275639596d4939f017cb4649cd805e526a4e4c429248519963329278938f16fc9f342fb86f60bea47ec6a311f926f62cc8d2c936b1c8c6ba49ab8e563d1a116c72b045926664838fbc93031a7c5d4497b907a47724bcc2d9140911f6483847c92d7166494e4507920a141a4a2c2df201107ee03b81fa927b2424b44484b8b32212a490c3652ab5246e34a8e449233014cacb4917922a3be247fc7b11ad523de34e897891c30d9cbd248b390fe36ea458c9072c350ace02f82b28f7b1a743de48a3911e5942443d277075512661b984988123223c04848778b324152438c7af250521b65ea838c8c6718cc1e2486b9ff60ec2434cbeb07491dfe3bf96ee90cb19545ee486389ee5b92430c69b2dbd217e35088f6908b23e45b8483196fe587a119c1af046520ae34a9718901f5bdc1d64807999a0e923ffcd3907491fbe7d888d48fd750ac1f247e1a9820e323e8d4ab11a11f06a7483a48f5355044684755a6620f923a9cfbf07751d467b188d08e9f2c641f140d781ae10e20b7c16f25dd1d36800844288ef11dc2d28b288c9b3e04394833b0c1a0cec3948f8114fa0d6c52582e31576126455e85e7040a00fc06e93ad276e05f40ba934d2a82208440d8f4f0e4a2cfc262922b1d5e013a171c0411c620b8a306ce2f09390b8e102804105c5126607084770b4a1262302c605009d17963b18e0885c70b8c395934d2c125e3224cc205269a0cdc40f80b909d22ea464485e485131834027415581c211dc2d28fb3165200bc10095c70e920a7c153881f103602e424c8760800b29f43a588f106c229147c0803f0e520cec002815508ee16947d986370ca600bcaa094cb242e346a0aac005150234e453e874b11e211e41b08a451f021ca414494cb02aa188e4ff8a7e85132a0453e874b1a723e04394804f06c2291447889b3151e2a241be8a7f02ab1cf4b65890502a900165448a7d06c2291469c8f810e520cec32694cb05122a04002837d14fd001600280411db6162c8da8e310c96159c2b796a30c46181433f81491dc9127639282052dda20c4621849d103e03623a5ca8d07760d54564474981c20dcc19a4741874a383c1f24733903e1a84106869f0e651cfe34c869b01cd1cee82785e08e6b02e4399c0e70671000e001901c8e4f000c393472d80062a7a394c0032d71) (ReplayFast.packedGroup 6 0x12e448e86950e323f548a8819108e618b495a85b1065e442c16096a71e32121c7ab839288e745440c88077123a1a0434384732b2a1f6c1618db723ea1bfa08fc3e5161e05c41f18763023e13049a2930f11aa24741f281b10b36185c46885b723ce3f541d281b70c6e50f484c8583206e3874302411f923a0ec41f18763023e234458883a50aa2194c61f83ad0f6e474c519455196220e9476783b10aa20ea444c85dd075a2c562c790fa96231c64a734899874a31a43da95988aa32474bef93250b0609fc2d3838911c9047e260811107764d1498788d507c610ec2a8811f0c6e18ec1d68599113203142ef4a33a382110a44cc3ab123a0f8c18f8b4303ca0cec19083410e620b0c51983a8823f10543b4876b11f2362c44c811e961f05c41f187630bd2244498b862b274a3b1446888d50de210545848b351dfa0fb41d4858907560d0488383ad2c422fe4a1e856d005e31a43d98f869613268c40c85f7274919d61d68675075117de31589110b6e029c2fb80bf0ddf29447b045f7877e17dc1c641718ec62a642f4970d1222268c31593a51d8a162c40b881910362fe434385b702ae235425d84b102e2307477e91e703365f7413a827b087202cc22181b30ff61fdc37785ca960702e4393955e95f738941d64af59ada52647da4921a56e591c07489208a930a2430385492c9d0bf616182fd19512bce2a585571bdd2bc63988aec95df1cc444687fb2d161fcc15382a107660ed4097881f19da0cba2b0d1a507c911ae38e908b0e322bac2b0930f1faa2bbc21284231c5e47d4a7e8db71cae11ac3f84aef8e322bac17386950d9a3f5438e8aef29222bc4ba68eb095e31a5495b4aef80f61ec48fa86fa8ac34c3c7ea87190d2a10845ff8a8302c20ecc098812b1c5e59c403096ff0ac232fa576c69b1c792bae34c84b90d992b965fe83ac9003075c64088010da92b8e09b80a495bb36ac46a45c38b4a170c2ef4ad792aa2352567c67100e12b1e3818719158d217640c8817098221747824a3d88420ed42eb8a3d08fe3a54b2f4ac79f520e9255fd23507c52ab616f9117086608341cb8330916f244cac0432b8e460caa32fc65f0cb60022413c2d706d226a442891cb01c239344134625910622dc45a8625169127761ab83a891f321cc46548d38b1e0eb2467c177027922ce8d283a48f3b180c9f1804e8e8b397c70e95550c0d17de1d583e30e520b24a98454587560cec2a28445093a110a08fc8730f3a1e7c3a285f70242047c5b3486788820e6a419c9052fd914862f38bb088832f1c3e1883309d6344cbf388d2820323e45f440998d421a7c16b83692a124d3404c40a993ba02a434f810114fa0eac01f8955120a29ec220821523221ca48ed8a78888327743d782e901521a7c00981010756297c19e8a7f0e2e2afc38c88672dfd0ba64ee80a90d3e004c0808a7d075623c454687af12aa21fc68c884510960ba4404882309361c02054c9dd020229f41d587af12aa241422088f1151a02a48978d19108a22cc4258a810e5225fc19e871b1402233a220c9dd12aa29ec48287af020229f4220833d0e46162c42582150ff22a343948a7905563dca220c90513ba25543d78101075629fc5568a5f0e2e2afc38c88712dfe29ac1cd8e2909d62f1c151844110ca148255fc1012f7e0eaa556c9dd12aa29ec48281af020229f41d5884b042a2a343948a79245a10145568a85156b007ca704aad807e32344384aa18ad214da4eec1af07562a1c4ee8a850e0a1c6c0808a7d155a2a8483d8a8c9543040453e8aa114fe2a1c43f88f91d8a21142c58a7b14f2328c52f873d1c5630fc6da867d184e324402997dc955b0eac0808729108a0012550c3ab150e277454287050e36040453e8aa1151a001483d4aa187562a1c4ee8a8510fe2a849b985e715592a860808aa0955b1ab41474aa1908a1ca24eeca87020229f41d581af13ba2404546800511e22a64b578a7e90fb1a443cc8bac84d31cc415f96a70fe609a40ea887c84d30a841344a9995322a7eaa58c651fd12a666c18f990f1230ea4eec90108f1242638586f4919f1bd453f4101820222c440c8a990cb247ec4848101085a2a6445889dd0862297c1d5881b1ace140c52288cf152e40a45404a99919e2424080842d116227742188a5f152e0eac139800915020aecbe78a450a0640a2467c909020210b445889dd0862297c40b83ab0e2e1c3453f8a8716aa432c75d443186da0b0c6b28ad50909040648483ab0862221c08088cf14be11f453f87110e162a1454387af2bfd233e1d58431110e040448487170e1a29fc543858b010230fc9b64887a4da5cec19044318756221c93681010e0610bc61f925b086224241d581af0f6a160c3fc87f108d20b0c160868314be2f0438b870d14fe233c5434887885e30fc92d8909075606644438a7f0b061a0c85c8d970642297c38b8100910f15fc9324101910e297c54b83ab02025202443ca9707562a645408653153e496c2c193d5148a221ca404a9f88fa29fc54b83ab2e765a0c5224a9988fa29fc54b86f5075504061d58a7912122a6454085eb0bce29140808a7e953306bc54483ab007e0a4432988190bba131471a8a8726da13ac92d4a1d8642242421782b714392a5e23c87830e35287619d8e9b24d9277621689072de927563da935a868b2c6c1f183450885)))) (q (q (ReplayFast.packedGroup 6 0x2ae00e8763123a11bcc0083e50776005c1d287690ed6003431b843b064e002415d962f0ff61fcc1d4858b1b4219ac33987b707620eac23c809527024e5c24188d109f62354221833b077e1c3c43e88cb082e02ac6d4446f8b0615c43f84327874a247403c80770cb2193c32a96eb11a20eb48e08c9707623bac523861e802f247434a9151296206440bd8bdb1c92005c7c486ce802f081400b42b58e321cbc1d2817f99fe0ec2051c91d01460ad4c0040a3923a0f94051817f0c0a06ac00485390322120c34187ed204506ae48e85830ad6458492e417f923a05fc15a800882ff24740c884830a261204341817f0886162c3ed80e9064e0ec494183ad091e0e92051c0a32a4e002409e858322c1028e48e80a3032204a461c40a3923a00242c1916100c2488c8e482c1216a11fc3d8836d1985025648e801d0ec60b7c21088b70bd2025444680a312de211c1da812f03560184160824f04a62fec00485a90ae215ac30141ab88420b7c44680a3076a25bc48e858904220024325867c814722344aa842105be2474987858901460ef409a81ab19ae19242d084b70c060a9429280088357162448e8333067211bc23882a503561a0a3c8c6911429049e48e8790812b1d8c45b801d0bd2049c04a48db875a175e1d885658c3e3baa093c95505be247409397c10e620b0c4e4968a824f4c3c2c4891d024e12dc152802f0cf90a9615d82a50fed12de98785d708f711c48564127a61e16244aa88d1123a0ea41d6858f0c76049c15d94f9189a0e943978b16824f4c3c2c48955123a11ec341819108ea049a23dd30f08420b7c48e81ab08de300c793817b04c71c648a841ab8b1231343fb81330e321f1a051d30f0b120f6421082df123a084413180a303560b8419c847101da05ec341421185760a843fb40a387b2098c01781ab0d0611c42eb4095803a1d8c45b85e908420b7c48e83e5012a211c1da80a305820aec1318e95147a0ce423d817319ae00240178baa8147108448e8483032e064400780110146084204ac01d0ec622dc2f48421123a0f9440c80950906065c0c88211001e0ecc1298259161d0846210891d08fe0db422184830322065c0938211287e1624030824f0552079419386730fe61c6439783a507621a4487a85df0759084603d82df23fa0a8419c83b3002240c2093c91d17f600242b285710cf9025640b801d0ec622dc2f480950776108416f83e508760b0c16082bb096e050451f812703b6098c3678fd507661fb41089161067200bc66b4127896e0aec40b8421075210ec0ce85951632002409383b302c2236c3674b19923a160c8b086371a7e00bc2b883a5075a325c58bd17f076112de04a82c305760b04210891d00c2162425b8b0f0766003c0bb97b0961f205c0b08f04896f205c16f81db04c63f5436983b3042212dc5ef409588420b7c48e836507ae288c638848108fe0c240ec81d103220aec13189590766223400880949477247477087fb08ba3ce2519c5830c961a0a4b7c88d026a193c1db88210c0d0ebe1c9848086830eac48e83e306420d0439882c307523b8422e973a82bf247400f83e508761d8c3ca80030e3245443f987f102be0b042c48a3b00c205041d749538e6224741618191189a43a249bd3450b124f52476cf31088522ce1a083a89103152c230881390fe0a42361c3bb08720f8c4688449234a0f2a0e2c5cb087105c60678cb6803b1d8c58781c5003a1a5438c8fd515d6576c0e880712c7500760e2801d161e1d8c0b882c70de21b0c0ec81d1256a167c6e546c38d7e125c8ce83df07c218a42608f05164622020b8c57d038a1d8c1f18b0f003a10e40b886c311aa101436a8731190220140eb844f075201141c18e4103ca090c15f89e91003441c1d646d58b96110a361c3a508720f8c35f8443068a07bc4aa83a507c6155c88f46bf8e6220020e2c3e50ec60f8c587801d0b260eec3b4876b08721aa421d83ab0e521afc468890512aa23541fc91d9036a3f541d2857d0b96390422181f10e6209a40e289b900c2254c0a089368d7f0f8c1648763081623b487281b51faa22ca2c9c911262e268c31593a51d8a234440b881917f2507c26091a902ae0cbc8238b4508865fec1d2411f8c56339c77e881926f100765878763123a047c00e805d00be1624314920b0cfa15642cf859b0ad214fa00ec3e50ec62c3c08f8da3074a1a440b883b107c604441dd8769003a164c33886d30daa1a6c39886bf2a5e110c9e0943b0759164e13f91e72a2d00760888da307ca0e9448e83b107c600741d480e505f6365c36983ab08f2110c190855123a60eb22a8c2c9036a2d6c4b7401d822203cc00e83ad0b3216e478980a718fe31441d5847927820b241a08bbd0da500766d183b108e64e941dd88030b1a204c2c785910b2606c430b85bb014e007463f83aa803b0d0475982f3036a00747ea8899088511ce87d83a4823f2c3c260891d02e21d8c08f847311a2169c9ac893d0aa2002436487b70fe5169e48e82c105764ad40308c3f032e1a022a8c91d26b224f42d380090712120c78b88e488e711cc1d283b107c60f9445f86c31132154246dc91d05821fb495a88db1e09226648e8d970e620b0c8e080452d160a9412146c3917e130448e86c90d86226416191c1065e5a2c1538ea491330e941f183e50aa3580422144738982) (ReplayFast.packedGroup 6 0x467c91e80090b063fbc3fa46738a7a17a43b18fd482e705cc19c466d8ec6007400b853d0ad617a2312c7190d2a38bc8cf96ff247a3314a4884e7181515ae38c86951532422c575813f1faa02e413f91e7104601844f4974d1f422ffc4fd8205058a002471785830fe914f602380170ec6244445e853d0dde15aa2cbc0091c5e40ea2b5c7631346220c00e8017008e244445e81e91d8a205c40c84f1075a163c42284af11a223542898719208e2a643398da28a270eac16583e510e6144a29ec7631346220c00e8017008e244445e81e91d8a205c40c84f1075a163c42284af11a223541f28873283e02fc8d483ab208e0b2c289c6630e362052278cee90b663bfc0048e2f056a30f4106903b1302278484a88511c9d12de44188b483d301ec2c187b10fee1fc413d87250589011e31581e911a2011c2c18017003a1d8c2f4844909e2000c25b864b0ca2126a278c07b0f621a5438c96f10fea32fc16244b783d2005c22485e911a2011c03d8079003a0f943b183a50006185c95a849b1b5e273426296a70e0634c224dc9b3075907a6023858300f6005c00e8763036224144228c3f0f6a17a4bf687f70fe2325c38c873113f2017c13c86670ce213c429e8572808f005c3b181e90cda19ac31592b50bd212dc24d8047187d126e31b8449093512de38c95a31fa9126e3a088d088d3004c34f84e90b4a128a231c5e3093613ba22fc6770fe50ad634a82b483d3005c00e87630c2e18ac3168629256a17a454c81e91f6a16642ef8daf1dfe1cfc13182b58e3230f2131c4ef18d219c42dc81d9147107de5e389fc83d32a641d883bb08720f941d6815f03d214144d688d1120a07dc5e383f9271609a43d784430f220e920f4c3ad076221e41d481e911a212bc2248ed083d324145e3938b298a1ebc197834d0749057e3ca809500062344051cbc7271502566d194912dfd005e00e8763002e025431592b50bd20b04051962f02be07a454c862d0c5232b42cc85df1b5e3bfc628826320a507a60af8095256a0b0400e80a32c5e18ac2f48a990c5a185c00b83e50ec60eb430f858f0a26234431d82b5096e09fc23186891689057e04a92b505820074051962f0c5617a454c83b10c2e005c48e876313aa160c39a88d1216a0e942b78daf0aca0eb2051c0950c5617a454c83b1003a18b43148cad08f20eac1f283bb256a0b0430b8879123a10ec3b18403085a1084c0088d111aa1cd4770815f05960e9427d87030e621a4447c84430dc207a49de88150c82165c2664095802e247400e876321320ea404a867903221894214980108be11a42c193a5287e17a45b9856b1f3e02e461680a28c4b19e40cb891d002e1d8c31289a319ee20640b246258cf2064448e801722561d8c2f482630c4a36bc33e859f0b0613ba312c3e50ec617a433c819104c60e943488017003a0eb450a85130c4928561d683e50ec617a433c819104c60e943488017003a2754312c62511a1266659b83ac8cf3005c48e8680896f24743fd8ee10cf212da4b7c619115f1874030485d8a3a15bc8da4837808a3b4c03047ed9d6e0114b04968a8ed728541d847358b0624743b187b1175e1fc438c85e888c70eb400b891d003a0f943b1851311a21cd423183ed1b420bec9a283eb07d217a47cc861f0c52422c260885d07621a0c1d28b23032216ec775942f0c0d118e3b183e5003a005c1d6851311a26004231862b256a17a48f8862488c71cd43b183e5003a005c1d6851311a2600448e912b08c63bf42f486250e32368c7ea86739506524413f8a1303b5118ec00891d0b124f6434184630ce61da60c88e2e8e6b005c48e930f07b218a499280948ce7600448e8463169218ac4d187c70b12149c40d82a508e20cc2312c003074a00741f285e915320ec42678b37142a279c381844303ca0db4161973b008a091a289d801123a06c44cc88b126da40641d48431074a0ec41a6c48f0885005e00e8763002e17a41a68b4a896f6004241434d923a206c1a6802f08520aec6b284b71dfa22f42c487fb29f20a941c3833108e225d21a6c8450a26221446a888310360e3448e834d300210c42f88443032205ec604833307561c6c19d82cb03820bbc1df93a4869b0ea444288d5123a160c099857105862ebc2218efd228a22f41a683ab077e07047ca451383320dbc055c9d918c5005e00e8763002e11bc23d8b35015511ee673881b123a00bc21482bb096e3bf445e8589054a11ec19844b78cde22bc241446f99ce205c48e858b0e5e39cc3fd88371df902ae48e8625075a163c6738817108a18dc30f82b524aa11bc36686cf300210c42f8949103225bac69d9086802f247400e83e5002e1c64398872f074a110c78c83b1015601dc21482bb2c5e0ea425b81b104e6123c1d644b7802e1c0c38c83a511a20f947f0801d0776005c381872f0e320e9439884431e3202ac25b84fb11a20ec421482bb2c5e18dc48e8763030e144c33786490852166495a9729292e182c3388b630e69144e0af83e50ed21dac21d809511aa23e4698887d0b32131420b8d610bc2050462844b791a2057c1d883e50d2228541d640ab8762247400e8763187e00bc46883ad015600242c1864b0ae242d477592b5064f3bb430f40ab8c9e3bac30f836f1c61005e48e801d07ca1d8c00b83a508de600405587950f2e10f446882bb1065)) (q (ReplayFast.packedGroup 6 0x2474b9d88c9822a03c60cc891d1cde4c94030817d01e1036e06d8ddb0bbd174626585d08def1c9440e8c9b2c1909261618b7f12261bda046c0410e7a023414082489167013493688b307551f166ed80da8f6f04a430347378f8a5a4208ac2bd050637b2078c05b017a27a49ba811501e204ea2bfc0410e6e15fc76a8f771d551bde1f88df4809b1ca4190833b07c649b402682c30e621bdc55289071e6a08f43c287872dd210bc2b18008847b241c16191ad1dc208f23a3c5330ead1c7e34a8c9a8def0f8c37b8aa311d60c840268729058629e4936833b13de24742c3812708064c3c5bc879523821d8cb9646f7917e0c8439482c307c629e4936833b13de066420085868d9b25bc2d486838a661606325860282b30564905452787b20f6c905404d809a0f8c93683210e520cec68542b78a5a180a026c3e314f220a493683210e520efc0268725153a27bc0cc82b70fa210040068aa311d644940cc81a90c6e04220d4c3e311d606a2200c91d16920fc41ee8b7f216e16247f8850d2a56149a15bd26d0e52066450e8c3f142e160c85c80a08353100c62f404d83522a741f1926d0e520c8415b804d08010ade190872905860f8c53c926d007e0cec0068aa313de066448e8efb0806285c3e888eb0b024f9446441a987c649b4394819907c60c84394833b0d060adc101824125ba06a4443807700f65832341c729123a0f8c93683210e520cec44382c31df6100c00490cb02fa1f4484c858187c600fc4ec805315461fcc47593648a7b21fc63344938e7a0b0c03d8581193a5be2200c913058643e43c58b7f169237d21acc12f009d0bae17583590e990bd64348c0e82d701c48788861049a482a0afc69514261c7ca4886cc808f54ec02340958bc20ce42f1816b0b49011eafe8332803b00743b18017008e025429e851302be0bd41cccfb31532358477f859f0bba4a1427785830cfd0bd61f383a507ca18dc32988d10892383a103c6490ca200bc32a8653153235842d9859f18d22bd42f094d50e7e2d8c103860b28aa074472c415f8ec6007400b8047012a14f428983e5074a1a441d6845b02be18dc54c83b1099e0bd446881b1120a195c61f858f178e1edcb83881b0732110c38786e503ca35dc19c43998e620ae43f942f5874a18dc1f383bb07ca588c21c415f812a116c1f28763003a005c023853d0a260f9c1d2815f11d22414468800305ea110c1d6869115321daa196c69b2e1d0bd646883bb08721d8c56e8731075a10e44d6888d0c062bb4811872682bf02543b1801d002e011c29e851307ce0eec21c8399080223541e188e511a21d0440b815f04d21cc464086cf075611e40da82cb05ea029c9ba415f803a1d8c00b8047012a144c29e83e707760f941cc840111aa23944688741102e0eb421c83c3074a1a44221815f075611e4165844505de06d436787030e5e0ec459b87950e8e4e2c201854082bf110c3a08817075a0e941f286f7076207b43c8815f00f2160c19684930d05239622d843911c7000ca76449380b6066a200c45b07ce0f941d2895511a21124001912b075a0ec426788e31af50e6622d83ad07ce0e941cc88d512aa23440018401099e44ac1d8440191aa0eb41dd843907ca35ec38189ad111a180c303814d09261c9c34d88e500c21004640904a91cb017c13d8ee10a71124e29484931e9a0182471c703075a2a6457583b10e1e110c57689b30e4d225e891861e8e4f223409b860687330eb41f383e5074a1a441cc83f9153232ec8dc83b10886133c3878727112227cc4724891978e05bc2c180a08e83238c44b88428e4f34c446846f79902162c39795db2c090f9e48888b5110622f41f3932f108a234400186f70e4d1cd67d98eff272a1a02393c84511a210e448883e711aa102427d8a990e4e19b47d9859f1c651c9e92b83ac8def2114468843912220f9c46a840909f62f0a2f4c6510ce5144e3b185e91346007400b8047012a17a42898583108a2344001891109f60f9421c888511aa102447c86370cf9144e1c68095074a1d8c00b85e91222011c45e8513003a21143e386e707621c1c468800307ca14f4348867313311b9e2c587f70fe209ec39e82c48a2701dc00e85e90a7a025402380170ec6144c339c911117a42045fc81570cda31a460e858b0a1258aa336d08102ae24442f08b290dde3142289c01d0bd221144688ec511aa1d8c4d18883012a011c27d853d074a0eb42f8858f0c765c3428983b1237245fc1d4453d8ec6005c0238819003a02d40b9809511a2000c2cc849b0b3505ce47488b5089102d640c890524c65c1c5e38dd8812b14f42f48673012a073c09d80170a7a17a4339809503aa1a5438c82790ec6007433c807702c219b402380b500f21c6434a8da309223bfc276858b067a05cc3fa40b58ec6007400b80470a7a17a438c86730d2a19e404a805b2bb607540e796ff0f5e01e46d18e1d00f21a5457580b9006a208c05a86e7014a1814393860b0b9a0cca373c8910262182a05ac64f02ee52c4373860a812b19cc3b1801d002e14f42f486950e3219e403b81610cda011c04a87af1b462a64845813f00c205cc0c58d3b016905ce03c8e1d0dee124405c882302ea10d40b983b282eb182c32786050252488c0ba8338816b2bac05a40958d2a1c6433c807700f2467c16287f50b1655dc04a46799c5e) (q (ReplayFast.packedGroup 6 0x297c5438a89278629e224ac6ef12e618ac38d8739152e16dc2de849526252a5e76286ef245a013405380bd16fe44749d2475fa0d2364c3af4a478c92166c51fd06b0c05240e4818738874718ac1d18911096f162c86b868702a2054c85585b6874718acb0589111d8a4cbc401861f096e10e41f188d113f241741d14803922218ac37785992102294414788030f0a22f40ab91e721ae235c8238a3d8b0640ba401c5990c5616cc4888a3d13c112de377861f147e200c414871b151e29e45228a810f0a2d4431d84b6947f1bbc02688548747166c1d14a3d8922588250ecc99151d28562cd8157029a27f64ec85ba93f30f8c33a88d08c7323bc57f84a10d622ba2265c4cb0c723ab24f9d64d1b11239641088e5027527be3828afe93b3013c72f86069333383477447458f3a1d142d9446988d213a429d85691b5d16062978580928f12542de48cf817e5cda024c2d71e525094a8780e709be012405288cf0bbd1bbe3779163103256fa377c9110dde24feadf88191d7a4e9224ac495137d24d64a188d491cb0c3418481c9072922e67949425061922de88483ac9167129435b486f8b3246e211fc2d7039208fa09eca4d06c22aea02ec82d00ba0b5c6fe85bb096a039c78780a526be04f241dc58f1b4920b62cc813b0b460b860fe82e0888f14a4038433597de018214cc1e508ae1c1c692423f83fa1d9c19a823f02f20a642234345868a2c7421c45d19076190c2e847e1800644341d247d1833239ba3ddc42103325f3c83b8e6f058247e4903477591a21cec3564765805a5fd4be7473b8eca1a3446888290d6a25f4a4081b514ee179c2f582c315b6297439e92008e533cecb32468984160b822ffc3e3117e152c91d88d48a3b138c3d987230b164984b478f5b0412147439d80428a831c0c3928e21088511ee33d85cd253511be1d2846f0c56244423d82c70a822dfc2ff83ab1cc23e0c37845ff85963b1446a4541a28a22dc1d582cb11a911ee1d88b35075224443cb86910a823b143c288d51dfa451445e8589024e0eac221870f06ae2cdc3ea83ad07c611eca1e4541899a1c6c5a5914510323af2266c3b1071a1c1c3cb8743003a1a4459b86b3075a129482f446f874a1d0c00e862b08de4fb45bf446f922e110c8a2846f075635341c64401814e36a21d1c883116a22e414186030c0e2da4a0d439f8a66180a1cec0131d822dec02e8536868725641eb83b3001e22321a0c23f04821cf402243219efa4c0c038431f903e1a943518e5a861f2104a94879d061d0c56420852d0ebd0af640d804f0c0605dc6f5424b911a0f5c3a3919b08ba002409a8d94824304bc47c8ec1026d020e20a8ca0809b013430b83430e520cec19088b31a16066402681b12e761004090930f1fe2239475b83b1123a1f4404183ad049651fc8e083a50fc24434001884111f2130c340864f0b7a00e4059424b8e520cec19088b31a16066402681b12e7610040068403123a1f4404184610f2a232c31b90988243247430c93d914661172026c3210e520b0c1a188b3067601341dd81991a165cec5a48775080101361a1812111aa0134344834311ca22cc19087290676342cb9d8341073e0e8c22e8c290cc501361a1804d07560b240418461105a21bc57d41218686020c1d68729064222cc472804d07560b24230882d10de04843e8863b0b1e10546c588cb11d21e544dd947f129e47041d883a50e061f84267868b0dca0c542e94121858606bc4838f35047a1cc43318afa81071ca41a183ab1166048454b81af08a20a4400b88d5265e21fc1dd83c9114e183c04141218f760c8439482c3009a0d0c47288b306761f442a582bd004e00341dd8313074a342cb9d83bf0bfe1f840c6943f0b12160c98780f311f219242d084ef0bb903ce1d887070d160eac46a84030b7e0b240798123075623544f6843b073a1504090824b099a1d6c3d18537127e12244a38a2d01aa0c7a091c12318dd0636b9d8d0b0586555c3d5863d0caa10940c685e327aa4f648f38e7b0fa609022ffc1990bfd23e642085350d461d5a20dc41b186d17fe39885fe857b239445983210e520cec18982bc8e5b1a846e043138e4a0b0cb9d894f0ac638bc31e9248857b1f44396887306861ca400b804d075622cc1d280030626235415e882d1c020f244748199036e18dc49a8680857b0d0c47288b306421ca41dd8199057a221e200973a86270c8439482c311ca22cc18988e903325cec22e8423101f5ccc5fd43138fa20d0c00183a50e521cb42a587bb07622394026831306820e32189c8730e0e390c18988c68f771ca4459833b00611b8e299845c899b3a2c37186e103e61332366c091233616944ea4669911e14cc33491430d9917fe5758aed016617fa3a3c69d0f761d1a249c7251dc102be057807909250af648a8ded117a0af4648434386421ca447288f90f2a253c47c804d06860c840548a8f11661ca43929271004e003454688eb0332221c48e880f0806317c5fe86370c2e1a02407c8b3101e1ab447c8321009a0d0c0548a8f0e4a49c439e8729058626643ca88e506760664a1f85871cde518403082750eb641a4044905f0cd636ba4eac02f19c12666190873111ca0c8447c8795129e1ca247cc8f9009a0d0c0548a8f151a23ac01f87291dbe221a47cc8e511661ca40cc8c7891cb1ca419088b30676) (ReplayFast.packedGroup 6 0xfde29c860482ab10e41a984450752055422143e78fd205547c043c18b4219242ee43bd8d46280a174c5a116710b4e271968f005e1ba2147c4e30dd2217c3958655005e49bc9d9968f05ce40c407382a1230a0ef20f4c03f069239020b9d00b0011042e32780088187097c033409381861e9202ac5a90e4d00a6b05809302e621fc01488e90dde18ac02a95a72452042c2de969f07ee162c0a9868682e700a447486ef1d8a162c25b862b0ae2417c6b08687017a040c8088b7f1c5a2e6c28487fa812705cc480809282e7024c43f802911d21bbc0f4922902e6116c4228b19009a0f8c406849482e700a443f88e9020205cc16941e98dde00a404982e906aa21fc474922903d221147628b19101a187c46c93732cf107a6049887f005223a491486ef05d20d5408081731632212c4068a010c3e2e420b9d3930f863442049c02910d618ac0f48785274a4c4c04983e50b260f8c2b583e6812700a4315878502e64c4c9d286ef051e024c23b80d70ad62b0c38586f507822af2147c6ef00523b143c293a5077e23bc54787a901c620a41478b070e161bd45748e9f21010f062f48398851f00a476288ef15721bbc5478faf208d07a631586ef0e3607a414783e511a213341d2428f83d21bbc38d80290c5621ac4748863078211dc14793a52626268c06b86f5157a17a439a428f87822b1456581e915861e5c3778029158211dc43588630e3618ac4748b7f0c72206406b86f5157a42041478151149601144f0868700261f7c3f38c572c4e222c53243c1805221ac0f488630dde1c6c76288ef151e1ea457f8ab901c60f0437a8ae9210213c6053953083d31bbc0148ec5265e18ac474862708720eac1c688d111aa339420484430e4a26f43e693a513462c240f48817110613c48cf84af075a1e5492b47cd8e4a26f4326cb7f0c56507c2d98151137e1a1c24887cd1e3d189e377871b00523b14315886b11d2189c9d29313134607a440b88030c9a2b0406b871109e2252a401c0290c4e268c40b88e9274a07a431593130dde1c6c762886b11de2a3c3d48aff161a1c4434686f515d213c42d98803094a2754a0e911721c5189e377871b005218ac43588e90c4e193456087110c72205c40c80d70dea2af477f828f0efa16cc4f084910b2d18e658c90811295189e0148b7f0dde3b1443588ef151e1ea457f8ab919ca29dc04d8639210202f440141c5838a110a166c2cd0c4d1e36583956519611b9e2b385368cf706840004673a1222dea336cce508851886296804f0243048409a955687471c940ff86fe853327642d94029874621141d1862b122200a42cc90811dfe18841478299250a1e1415a85e90d01188684085990c5607e425b92751fe619ca14cc62b005216642d983a31dfe420476289112c161bbc14789e1250a01143108013092228e43438439076223441d5838d11aa0f94336805b19ca4e940f0844305321f7c3f38242851f166414788170c5616cc8408ec512222ca433d80bd092213bc5bf84f127491886377862b005216642d9828f102e0e8c77f90811222278494280450026124451c8687139a19b402d8583274a07842cb87df0fce2794100824280533b14b0583a30c561bbc01489730ae218843c293a52626268c72794610ad6507c45d8817065e0f9c3818f81143a1bbc5878b3110522ed22b8c973122218acb86858b0d0e06540c78b7f0be24e9403d85710dcd18867628973126a18ac3c6881902764c4c58c86208f1b1bbc3c68a8f0f522c7a3c6c9731d8a582c99786ef0f1a0d545928adf16362b32592c02912e61bbc762960b265e1e34a0f80bd16fe4e941df80a70e362c942f38da915511e3653e8a8114f618ec7af4029ac160e8c31586ef096e187c3c68785274a4c4c4d1856b11060f9c3f4802916633034587ca7f15022a1c54bc58f1e4112de488862b096d1e36762878d0b362c3c49ac43911a224d41d6478d8dde3b143158b0f087223441d583ad071a235416583c108122a5c5fe85bb20d21e32593cadb0d622bfa592c6ef2ca51e36762862b0dde220c02790a9134605343c683f6961f1bbc5874b1f95b62bfc58dc71119312c6631590a91c36268a587c7e90e3617da56eca7f0bda29123f4c47706c21fa254bc3ab014e0ea41a995308d8b1b145f64a258d2a380a4a3cf51189e5aa247dc5bb20d2013a1aac35508ed0e8e31583a300aa34d447d8b7f02a6439c31583a31a6a015443f88fb2452386cbd684610dde01344068a25092a0f8a406c62b1a6a251c4064a25874621fc47d92290dde18acbd6871b009a17de30f8854892b0eb41d8861f0752033c0d8858f01520b2443f8da5220e0e942018100874718ac37783a3092a2444762970d0b161a1c0ca818f16fe4e945fc931313460fdc716827504fe12c4a0f81330fee02cc8fe9438892b0e8c2a5862b2c163b144b98f3d092a0f8c46883e511aa2ff41d68c011ac202f45bf93a50b2617da24ac6ef0746013424a8599144a2a3c56d8c990e061c44bc78afe944b0e8c31584951ac202f45bf93a51d8a1bbc8d485991e7a582c997804d152e22ec82387031932289453c4a978dde18ac6b0804d0e362a5c54289df14fd12567628f3d0dde0e8c0268495151e2b6c5748829196512563778ec51222582c026862b092a1e142cf93a526262fe472788bb0e0652f438c8c990e73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf92014c36d0051023606c808d015d03661b680d8805300a402282050c1a10ac9d6422d9e6a08f206cc22d0d3e0362362c91d033241fc9cb883f1e311aee1da8c0519e63a12100c2c3137624741b68901068208040fe91fd005e169493c468d811a3ada326c91d08423adc4dd82c306da33a448c8901126247f2319c2cb15ad02361618385011918c60068d5687a70f4c0e190da8c57003495245ff8b06285a213c0270a2252021f8c70513c50fb64788b3a87bb02a41658955155d04860978be502410ee62d086490b1644ac33f8607123a4192195c58b22561a1c65c802e85d3009c1f183bb218210e2171c9050f5e06bc391858b01021fe43f88c3f04fa2f0433e42498c9216842ef420986e60b8a0c4c3b90e460cac717820882df00cc221411f8c920ba2088c3db11dd0406420891d0f4e1a74391858b1cee459478582bb00c225bc0cb91611466042a055c027001a2b0407d8afc80672474161836d12021832014c2c30e4a33c2006c00d004f009c01489131102044405583ed121e0d9401991730f0a1a5438c81d9117a40544c94033804e00a444080ab022204042578249085638bc0194111804e13ec409845a8203009c014888110fe10b408040ab804e00a4440884502de12ba013c027005224543e18029004e0444013811f0c5600a46738819102e02ac0c440278c62009a019c02907da09246d08429005e109a013c0290e36009c01983ab071a198c01489150c56398446a80ab08860704013801d16962cd440c83a906ae0b2c17990610d7500ce01480270e3602ac5a58033166a205c1ee8a6d15f22bfc52983f102de2a6c9e18af71dd2315c56843f187e20f740558029166a203438d886d29010fc60148b4b102e18ac48a80ab1402519c28643dd815600a459a880d1696206401389150c56398438d83dd07e235840b780a70b6648b42528bcf14e2298c362870325e65e6c50043f187ba02ac0148973004e24543158e610e360fc45348a712d7621ec53143f1815600a459a880d07e105be0148b4b0c5624540b78b7f115a065c5b08687005e1f9c62943f180522cd448a862b1cc20fc452485ff15550fc60148b350c560b2c1f88b7f032e25d430f8bb087e30704014862b122a3f9c45e43dd815600a459a880d1696205c0198027122a18ac730871b151e297c8028a7b148a0fc453c922d07ba10548838a811dd2315c53f43f180522cd452280ab14be20341f885ff15010fc60558a5f0e2600a45a588190c5616cc2528d5f02df18ac0148b4b103216cc6b08cf7166a245445e8efd07e218cc737816511ae11c40b7865126ba31a22ffc5eb176114f6b6284828a1b1c0c9798a011c5e162c85144a1968645a4179446d90f230c21eec739151d0b869798856849300a41b2890f07da244c055818708fe0b0451340ab805202ac12484af0a7a116a124c02905c21e0c12442e1815600a417083dd08da12840198ae888db00a448b9507008a11b2250c3dd0052245c170803308df013438d8b2711a10f76170864d108a582c71184a112e618c40558ae907ba4cbc2c780e310290b8676282e10052245c45f85ff008a11b402680ab0c3e11bc3468adf15022cb4566446d8052244c1f695bf18e643642368b6b03222dfc286898e8d1b25cc31d858f2c164cbc0148917015622fc17085ff0c3e1c6c916881520ce1a34ae545ff8052244c2ff464d80520db416187252e7200a4489864d16921e2cac888b48c9b00a44898fc887bb00a41b683dd084232ba170c02906da11bc16180ab1696009c40b881b1106212448b862b166a5b9c67b86310e362c3c1708ae115a629541ad86f48c6300a41f6893e85c30b84b7388bf03c20d040f28f3729b21e5ca63886b0de917fe0cc88871b2d11be014802707ca21cc05583ad12262d2c40b88851106235431d846f07c6105431883a50e4a351402685ff17a22692318c0ab075a220c31d888511aa00a401381b707c911be0148b4b1036205c013884908dd0dd61d4861f16a102ae40980ab049300a4489873119ba1e148e08a090c6102ae32680291226245c055862b2102166467b85b304920dd45b0816484935dacb1040ab8052066412483850155204e409802890d721ac544463180520b0c48986312d1643e4153858916923ce477e446f805211bc1f24901832210ac242464d8e4a00a448989170c56166432693530b123bf2477c45d090523660f2897a83270db424c804519dd02ee1bd81930176046a45dc4b90259222e4289025239521ae1ad8a5690970b9ca67439f8b42197c1cf48298b323834411439f873e181c09a8008904316843018607011252e20a2c82309d205121bac02906da245401784291392359486a8f0f06ea207c41085db1f092036281874c8d8b1a346d486c50d65200e976835b14ba06649c0883e8fbf18ec56647cdaf7a3f92362c7631f49047e0148ce71032047c362978e8f87318401440d59246252451780d51e891e96866952f139e4b8a39ac657187e2f1c9be472b85ae0d9c03947278f4e4a0a23dc1e5250509be16f847a82cf23bc97d8ab1150e09bc5bb828d02cd1bbe56f94b5136518e632587c68c4f1a7c5c745e986761fa47c0934d01ba18322c9c64f2c5915c650f8a5c8ad73ad41374539a4fa2a12284c1350c9e181a266ca9d15c2265455844b786922a9224ac3451ea1) (ReplayFast.packedGroup 6 0xb8c5008ad1137a179c2f68adf14a6194c06d46f78ca63542353c0270a2202b43538f510e221bdc0d78955003e0034bb788a108fa342237bc0ad0f0628043d789050b160cf40408c67219620cc40b92ea8d4f137405645d98f5e241ca3f44dd804e14447a8871105c62b621fbc027120a1ebc57382cfa4520e6c3be8bd9102e4894b064299804e241439287af0fe610ac3f882b915b2160cbf687110dea00240bc8bd915cd071e01388a514e906f60178dae817318ec77b40ad804e02e457f8511059e009c05680b91626047c57481bd038e17620dec027015a185c05c8aff16261e2c53b871b15961ca4ade40b9815a06f438983f7004e2bf401f851101722b4442a87250bce17b456f8a530f8a092205cc29901710fde38981bd015a1374392859b0f16185c37b888d0a1238bc14c86a70d3a0fdc3de8be506b306e41ac46a7804e144400f88550d4e19243a346a7801a2cec285c6a715750a662cd86170a1238bc39281c70b1605d4325800904060ae4b478cd905320e44123850b26cd1bde3c5803f1a1202e437b8f4f1e7a48b466388410c2e166c3019069269d1bde013800d0a222f1205cc725038e162c05c8f3d198e05d630b859b0cfe41943038605102e2104b228bbe81731c942c592cb0c2e166c1028f4f017205d437b8e2f233e1d147f246f78c9e50a433f4175804e081497887250b164b2c05c8f4f102e2d742d98e2f1c3a05d226ec0270a2202b438984dd004e071c37b8a5b1b0a2b9a14ccf4f0e4a162c965859b0c2e1424717888d0e5a04dc14c4509911a1422389c027001a06f4056878b0e262bf4560876116750f2e20583ca8ec3009c57e801f10821d8c536829b140255d2389c1bd015a1c4a3a3c6170b36223451f410382060422389c0270f16144442b87291ea21c4c44147298ec6007c420829b0d572804118429b8d3a1e9c3ac87230b1610ac3fa829b248d0fde44687a70e8e23e48cd8091021601520dec0ad037a1aac06c87250b36185c48e83f7004e185c43d8ad10a2232cc56f46ab837a02b435546f78e4a3ba46a884e3174e258c4ad865e8d5f14d43b046ab804e1aac30b859b0a221c9406c891d108a1abc1fbc6490efa1ef4937824901b619f4866858907ed1abe42f88548d57009c30b851110f61372270c027154628a47e88316837b02b40de44598cfa426434084e90b12065c2618c510b7906f601386170a221c6c07dca011ea102b63c581bd015a2bfc07d84590b321ef40554459804e2b0401f851115be18ec42a886d08b211be2f38ad088b3009c57e82092f122a6a07dc1bd015a2bfc01387250a2203ec56f86ad24de0b4c56888550bda294c3e8973b01b60bb6261817d0ded03ee013851101f632cc56840fb804e2bf4046980714a502b6013800d037a1e2c056823301f61ca456540fb804e144407d8ae905a60b3e4ef8ada81f7009c0068b130466007c04d851108de517443d40ad804e003443f85111ea21c443e681bd0f1602b42cc82d30f7a03ec55d40ad804e21fc2888f510e2221543e681bd0f1600fc0568acd1576187c2c7863b059e56dc8e38aa90806102c3a783731de90b3e00f86ab1e9e20f43a740ad804e003443f851110aa3d4438187cd037a1e2c2c584e11676009c00687cd0f1614447a8870310fe06f442a84e1079a1d8c00f876f0eda1abc5b782ab11ba11645e58b4105da24cc16780f9015921fe3e681bd004e144442a8f510e221c0c00680270a220b0c48e884510be1664169877d0f7a2284bb783bf08ba120c0c88e2f22a200247539147049e1e4a42fc00d123a227c450860f077e21ec6cb861e8f7b1c9493787a71f8e1ef43969399005e494c2ef48458e4a21123e6c027037a14443e68ac91ea221543888ad9004e00341698ae70c7617ac52d820919b51f3601381bd0a223d4442a871115b21dee0468a5b0bd62b9c169c7250b164b2c42f888105a5167677487cd174d13764ef8ad8837b009c3c584dd15fa2bfc0de859d16da2b022cec7831402009c57e851110fd150e48e8199281e27520dec02715fa26c42888763003e1d0c3c1870314021efc2c58ac1037a1dec2a1859c837b009c5b78ac114da144413581bd058a35e48cd8aae8ef7003446e877089bb13744528a7689bb009c3c5851109ba1dec3c18713140221fc441cb6d14c921fe927871a90272474a81802e8ef7009c50d44dd804e1e2c28887631026215c00f869d1ea21c0c3898a010d561e9c89b8a690b1e20f453086fb1f8e082c26e8d9d14861e14059877b13ea16f242bc0270a221d4c7a84813804e14447a8876314021efe48e87230e36162c80f92b48f17204c54287bf0f061c4453f8027151a047c540878b038f162c2cd87250082071c28f84bb2a911ede32787b68f7f009c3df8a850a22215c7a8871114fe003453e8a79151e2e144814857804e204c5478a85151a144442b8f510e2229fc43f8e0a91032e9c9298e2e90ff183c43dc9750ed226ea43cc58310e7065c0884857804e204c3928a8d108b1d8c00f87a7129d204e54288a514bd1f0e05985bc8f7f2a143c187130e22297c53f8027151a07e41048a810f17367452247858b161c8c4b340d981b200a23c1c02702b51ce648e836f03324e5c5198e3100111c6e391802d28ce010c71789b51cee183615d80088857162c39187f0847b00343df40af878e)) (q (ReplayFast.packedGroup 6 0x36c21b8599215e1d0c0b3814d153a5594164856a886f009c2c58b0708922b84434863b00820e843c685791eee18b49f8441d8bca2a3c20e843701b624749b984f915d20a5c56d8a1f14ba322c6cb973b09ee2a9491683bf080613c22f2c41d0e0a278c14345c186da600474e847e8a8750fc5fd858904ba4c3c636441d886e036c14380ad160e23ac01380ad0a223d4420e82972dcd13f65f2862d032e0f6c4099286886f009c27e80ad050e10dc4758b070e0a2a3c71180db123a00fc288854315b6287c52e8c8b1b2e5cec27b8aa5077e100c55c8c7d018a10049aa45438a1a148625293f689ef247427b41bd85be27240de450d8b1626ec6a0851489fb02b4143843711d62c1c3828b0d0d4e2a3a27cc5eb0bce29743468ada89ef365c3e8930e89eb009c2c589bb1d6e1a3428a85bd0ade440451c84f4886f009c2888eef004e00340568b01160e036c161891d050e00fc2888f510e065b9c73b8795118a18dc920912a883b009c05685111ea22154b73868d10d10a1e01380db086e11241438027083a0a5c56c80ad160a23a45468027143e296c6458d972e762a8c1df8403059213c663e80c509e24d52270c027052e0b0c288836d1916134c1a08089036a2644a688b8889a736bc0178cb92701107601380ad160a2b9c9b98419804e17ac2f38a5b0d1a2b62143c027161602b4589948b086e11244748b050e0a2a3406d851114e6131426983c108320a1c0de4419807e1c1451881e50832131420e80270e0a00fc43e8ad90b163adc28a8763091712947d1441d804e16fc01f870514621a2c4e0892b12d2122c56c8a1f0992296c6458d970fa25cec55183bf261e100c5168ab7011e36a220cc00d004e190446584030832107455b8aa305be33a2245c4f71d6e122c6af44d3804e13140568b050d161c1428894c30b163adc2f28514886f009c0568b0506571c140ad4297923a0cac9858eb6846726eca33955681b7009c05692f3046610dc14b80db11d211244758b0714ee1a2c9b984d315d21ab427084931e322b6c50f8a5d20fe2a9450784fd1b2113863ca955722363bfc55244d38bce17ac56d8a5d0b16561401692b50ef242d43ca9557223605f43b28aa488670e1c1dac91d2aae1fc43f985830c190a5e14b8232829b009c44782df1dfe49d4aab8009201610cc12e83b5135e3ca4779814d049214dcb1e4493923a124a250c637225510de11980ad052e053c4758b0d12fa29da0a7c027029d0a5e05692f313c62a3a119c027015a4bcc5468b0514ea2c4c34580db11d2112411984a1156e0a5c9b9829915b210dc55192bb09f243ca14cc32b256a18a43bc82c105325b148749556852f009c4748b050d1629d45739373052e2a8c164875c8943009c53a869326e62a8c14b8ae70d5a3bfcaab843709270cac9858298886f009c78c8ad920fe5ab214cc58b18d60caa14bc0270bce17ac56c8a5b026756140168765256a60043bc82c1026508ce01380db089223a4a6b80ad004e2c2c5898b0514ea4bcc28893c3154608cc53984c51ada010c52d8c5715b2145c2528a2a8467009c0068b0b16262c149e18aa3291600fc5738a7326e6530c2f585c114b6232c201876481b7009c0a780ad804e144405688e901b62bf454288eb11e22bfc5608c6721963b3c1768227102e14345368ad11722315c2f38a5315be00943298cce81b7009c06d80ad0a2206bc22487a7052e1c944dd8233137a23ac3de8ad90d622b9a14bc02701b602b40d7844911d2089c14b88eb151e29dc56d8f011572148457486ad0efa2ec42f6843714b90a5e05680db035e009c53a88e90a221124589822715b23c6414b85990efa0a6455b8c5714b610de3e884a08533009c5d885ed14b606643e88d5515461df42cc89d500ee1e9c4bd8b4303ca03144c0824902265ed429b80b317ca096c3ad4297804e2b642908ae681b7036c05688e9053223c414b83f78f5e25543758725042a04ec17680d717d2237c4eb8e29187e196471584d324f50bb639287af18ce432c16188170ff2445c7664297815a0a6447880db015223a44aa82972d0e2a9a14bc9552196089c5008b9105da0fdc329877d052d0fde5348f0115550bb62f38a671e022aa214cc0db05da009c05688e9007e14444aa86eb0e4a08541fb85bf0532589c21b8ac91c7e3b240f294ad23220b8c360881c886f2554916872508fa13840f282fc85db009c06d80a9015a14443a9802714ea23a44aa8ab72a86009c3d7822715b21bd4573877d25a20e6a06dc027015a23a4224849311d62a3c2a182c301b61c4421b8ada81b7150c3928b0d0eea1c4c56d8b910bce17b45748a5d24de066460380db0fa20bb2389c2d30d4f1cec5744543961a29dc3a883c689434c3c2a14493804e02b4224803f1626324c25080d91546124c388884d15b20b4c43d808d15ce185c70a8a5a8927009c056844901b22a34474849317221a9c56c85ed14b606641c288c9180d1a9e013877a8927009c1618725129e3adc24987b315b226f45c885e70bda2b9c4ea8a5a8943009c5898a8d015a1124474851129ae1d4c25086b4844f1c8c2c5871b0f7e4ad4141827d0ff238bc0c882268943009c53a87630f7e2b6478c8b9118ae179c52d8ae70d5a06643e8877d20fe275455182bb10a60b242508ab6815b1a9c05680a9004e14446068f510e06) (ReplayFast.packedGroup 6 0x1a2c3e2862b082e28bc3208ca0815724742cc86170c9202ac42086810c0e4aa42ef488191aa21fe78084428bf7163c30d4451877611442fd48639e9e217e00e86b0878f0f1c221485d8756215e6cd83ba90a7380436d897a8d6b18241f144ab85be54344e495fc80fb12ac35a86b3126606ec2538595059a186a033c88f0d3a211c03e870111ee26049cc845d00cd106e46c83e2801b003420d4207801a2bea013c027040d048e006812281e7003407941a9801a06a2361c0270d850636013818c909b003446e460b804e182a3a5c0270e95001601380049073009c76442b1801a0ac210fc027043d086e013821a9067003470f481d804e2f5a40ac02714090a560068294900f00346f147cd804e530a3e2c00d10711ee601392c68f2700346ff4223801a088a3c6c0271771198601386608c6b009c31a478b804e48523bdc00d146d1dd601396e88ec3009c514475d801a36023a9c027100d1d2601395008abf009c2af4747804e55123a2c02728011cee013948a8a23009c2884729804e5282254c02709511c6e01394ea8e27009ca0546ef804e5392376c0271e3911e601384788dc7009c3a94449804e1122360c0271c7d1aee00690ba8d63003459d46a7804e440232dc00d182119660068ff88c430034506461b801a2052300c00d18b917fe00688c48beb003446345ef801a17d22f2c027161515de00688ca8ad7009c55143bb804e0eea2a1c027159114ce0138a8c89f3009c52d44f1804e2c1221bc027162510760138ad88833009c57343ff804e0ffa1fcc02707f10ff601383fc87db009c3c943dd804e2bf21a3c00d113d08ae00688a082b7003445340db804e29d2056c027156d02ae2cc88410456048422e865b01b500ae3b790d28033009c0068019150a2bf401581af003e02ac1f68ac08157009c0068019005606bc0568e2307ba06c401f85110156389456f40ab815a00ac0d78e2300322bdc542803f0b320a443298bd9199e177406284c501561e543da86e113aa40bc23e92f281574e2c9ad840318fa2a6a015c02700322a1457e8aff11d6056c0558027001a00640158adf02b62bf457f88eb015a2bdc01f851113c6279442a96a510da162c28c80410742131403c856d0ace060431d858f0c02174c2bb80c52f6906062cd86171082180a07cc0b31fc900ae013801915fa056c57f88eb150a02ac013800d0b3216fc00c8afd02b651a45608aff11d602b457b8a85007e14444f18855068e08f4b528863005629644b685ef01f2053454d840b21121b6c5bb40f9804e2b0457e8aaf299a0b2c88a80f918a900ae00685990b7e185c32488410056181c09094cc82b7009c00c8afd15fe23ac056818102b61bbc013801915fe02b457b8afd13c64bccb5283cd9d6e4c2c119415b804e247400c8afd15fe23ac0568af702b652d457c89e30e064bccb5289bb1d6e1a342c596eb220206148d28e0f080618dc304912b219e5414314805304ee0cae35d83b3219a3a1a0adc0ad00322bdc0ad92f3052e5a92145c4fd0b323bfcaab809105150a7648e85428517247414c84fd0b323bfc4e683b5053a0e1a0c0c02700322bf457f88eb015a2bdc1438adf03024bccb52868d1b3a294a144c88d0b36048411586e3009d0a1e30b891d07821924340867d213244ac0cb858318d213bc51c85bc8457223c08a8121261e30141db825705ce018429a861d009d056e013801902b50606013815b95fa2bfc475815a82cf009c1954115911a18643bb862081b714cc1444019804e02b406d80a902ce1c1401f8511035e241400c8115003e06041158653245236bc2628c471ea21e54478938b01ae08be5e385830ccd08ae345870526e63d444788abd0a1617ac2c5873d0d66292c1d084a51d2106060d7814f11e21bb44be8a64822b009c00c80db120a02b405481670e0a00fc56481150302194c2cc8bd9245213446d780c510362adc2628cb70d7a2a8c0f28eff0e9202141454181804e241457393730bce17ac56c8a5b0b161cf4020939d10ba08ba08ac02714ea2b240548ce512aa2ada00cc02701b624140d780ad0152059c382803f1d9e00640c082c30456194c6d784c50d7a311c0f287952716566450b91012b8a0d443c985831062045423383408457060423e816726e6187c0cc83852e76255c50b8c3f0b0649920c0c027035e007c767890502ce1c1401f85110302194c6d784c5188e1e549c59599142e0d442c192730b4e0e1c3fc4181aace255401f81b10b1e1a2c3829473001a1a2c70f4019804e036c48280ad0152059c00c847d15b24dcc50f841914b62b9c0cc973b0ca617fc3424019804e036c0d78b0b089a02b405481670e0a22fc01f851114ea535c9b996d111e626244c5892d12a2006457386531b5e131471a96bd15461e549ad4019804e11342f385eb15b2006452d822b005a09ac95a4167804e003458281af003e059c56188071675059e232816708fa5cec56996e70f7229520b3c027035e2c04582897d14dd036e0138511083a112477780da821f555c14e40db804e1074224828701b602b42888a87160e2b0c7a888550e065b9c2c581670c2e0f34324867f0302315497d9565111a043c1dc43cd8c2e162c56188690742192c30d867f2aca060462a4167804e0034056841d089214441438b071ea25b9c381803f15862a1c1e6823d10aa))) (q (q (ReplayFast.packedGroup 6 0x4c3a091c3b3206e358206ac2c90c61031e00c838d0d1614440638f690a19031e00c83bb075634c42628d2503ca0b2c2df838d087614441d8887d099206341f18415018e3a2c0db81230c8203520c6c2c319160db40228daf068200bc3288429207217040f0416fa256162c4dd873d0c6e00bc0c281b7054e1ad2065c019071a0e94468801b00760eec47483ab0196110c0b78f0111aa223c0c683e308420b7c0d4817f26f611d20d4c3bb08863c0446a8f190f76236a0c6c68b1f76226c710417f8b1625d4a33802d2256065c02185f10ada2f9479183d482df23a40b788d509fa0a641c383b50322195421284750d0105be2cc8443071a0e941dd83c9067e35341f187631dfe555c1da8493070d032e00c83a511a2006c01d88e907760b0c06583ad0c7605bc1778be5032e0f6c243848306da0ac40d4416f807600641d6858f071a1a2c1d5851110662352065c01b058623a406584fd01e6117414e9557222211d482640f380f61eac5fd40cb8032006c14b83b105860e94468803b11d20eac1c683bb0876144446a83c902de0f8c06383a90fa20e146f6973b02fe06347f8805301e5031e4bd81f30d1627b416580cb018e28bc25386b31d6600aa0bfc01911aa0eec1d583e3168603141e4829705860e941c681990fa20e1484c973b133a06343288be501e505be00c8599071a0e9434584d31dfe1314aab86e501570794270403b91d200641d5838d077600ec1f280ab078e019e00c8067075a185c2cd83ab05861c9406c887b07c6047446a85091c5e454475387f907da160c13b845d228e002208ec2c90e4a0b0c20a83170632441c0f280c507520bf43e88ded23ce4d52055c019007600741d5838d074a05fc01d80190006019c30b80aa81e31f841d840ed911a019c30b897522563adc27a81970c9612c425d806108ba212a055c019074a0eb4331801d071a14443598b37094a13d41d8406788b20a1a01dc6170b3623a400c83ab071a0eec42080ab028e04041d688d500760e9443f87a70d3a006439280d91e160f8c8aa80ec807700641d588d5075a23a41c6868b00ce3534221823300760ec43bc84cf221a1b9446081e500b20f8c4d080ed87520e14078973a80cf00641c683bb075623543b1887f007700641c6868b07560eb426a82cb11d210ec16182330762133c88686e50f2a230c46081e5287e15d402c83e31686268406880c50752129c664803b0a010166161836d30025f3c1a0833708fe240407692dc803700644688067075a016400c83ab071a0eec1f28511023a18ec4d987950006006c0b788d4823b247400c83ab071a0eec1f2801d0b36185c08e885d11aa1424717816f82de0f1a0efc4211ae505be48e8019075613dc161872501b251fc1d48ea707c60fb46d3930f04ee100c8a381de823b0f941d287e11c1e12841d840598032019c02c88d082032104341405980320eb41d5838d0a22247408e869d0f4e040431d80590036235444788a3256a050422182271e32070486d83bf02de0f8c16481c11ab20bcc25280a70b7905be1d8891d08420b7c3dd88470752335c01e8cb5067105063d3891d05861c94a3f87f910f22f9200dc3ab0776020c8e383e3003605ba02cc7a70d3a24741c683bb0ec621143df844303823c0446a888f23361d5c5fd909105561e9c7fb8058820300641d5838d077604040a388d50792050486d81b50382110c39280d908360bf20a0c38d0776211443f411d80320eac1dd8511023a215c46a8147028218441a3414180320e341d583a5023a05040bfcd4d0885050600c83ad071a0eac48e83a5023a215c46a81470c760eec1e9843b09ee0b0c17783a917ca05040cb83db0c02121c1b683e2828f185c144411d80320e341d283ad089a0eac1dd85110ec61dbc3b681470c76163c145888f02fe0bbc22181c1059a088cb9183e3077e04742f742cd888607041dd843b05920f8c2108475082e0b34426893288eb247495a82c107b214f2177c019075a163c27b8eb7162e0ea20bfc3bb0eda1dbc3b183a50876183c44e8613126605fc22181c1082e0b34177441789120f5434783b087ab2474895858b12ea519c0168f43032e555c0218f2524b905fe1d6858f0c7613dc75b861f02fd0a2e31d83bb0876235424f8eb90c262ff43d08416828f00641c683bb0756185c14488d507921db43b785110eba0eac46a843b028e1852033c01911a2019c00c83ab071a0eec1f2801d0cc60a2c1e3801908b20eac21d838d07760f4c28882d3076201f41ea86ba88b3247430b8649023e0f0422c824885170f94a8883a480cf006446884750b3200641d5891d0156215c46a84fd05161df43de869d0f4e019a145c511071a215c46a83bb07a60e9414583e3068e23541dd843b0c1e184430985f30c020ea22f9c91d0fa24264987881288eb166400c83ab071a0eec3b1891d015617cc3be87bd0d3a1e9c2218f0111aa019e8cd839d00ca228c0178bfb00ce4ad423a86808be700641dd838d01561db43b78763075617cc24f828b07c6247414c83a5071a0eec21d8511109a0ab41df88130c020ea427b9099264a0e1c1608a3a8c0324bc00682c90d16220a24fc49f077517ce1c683a50d160eec3b6876f0876144444e8613005618ac46a828b07c60b240068fbb088613dc1d4861b0be618040658a2e9107032c3e280688c57) (ReplayFast.packedGroup 6 0x12ca087c3bb11a210e41f1810f10bd05be00c83bb075602344318438811b00641c683bb0a222474076884501b20f8c03e88d5028213dc065806707520eb41a380cf0c1e454c43d861e80fb006406c83e3123a023403e83ac81db247422182270e2a0ec2057c0110e06006446883ab071a14441d2868b0e0e1c241d88443015e23a422489bb1d6e1a341d4816f07c60b240b988d5079a03b4b7586a70376081c95a8629035249d422e41bb8586162c0f0867d126217c20b9c3ab05923adc3b189bb0f2a0eec1e484150aee441c31b83ad22560a5c3078d9907c905be75b876313760b0c00c83ab077614441b680d112022354aab83c907ca05bc3078d9882df006406888d513760db416189012aae0f940b78931029b47f402c40af80320e9400888d1075602bc1f1814d0872155c84486db0be9053600c88d100220e9405783e310a623541c6870707621c242218511123a26ec75b868d0f2a05341f280ed2dd61a9c2ff91a5136618dc20183ad03e6433c31481a8829b3adc3b183bb046604c63078346815f0064008838d074a1c1c1d8870908861c0c46883ab0776144405788d501a2154c10f83bb0aa610e41d588d1088602bc46a81c1046a070c09886b081a30b7c32640af8b160eec1e4801b087224744dd8eb706da1e542ff85f50c6e100c48c867c8023004422480190776154c21c88d107560e3421d8511015e1b5c06883e30aae0ba416490890116110c87287250376023c087801d0cc61acc41e848d0cf5043e112908881a302bc00c83bb071a0eac46880110872154c224801b11aa034422186b10ec6007434e87a7111e1d5c451829b20d24ad42de80a71a91034600c801107760eac21c844910c602ba023c2df0b321df41378eff0b9a011c0048733222e0e5a057c019002210e446883ab071a0eec21d83a50d1602bc1d6810f07c6155c1648b9f0b221354068410f80322344008844908760eec1c683ab0872154c00d8173015e0eb41d288d50a22053431d86b1055a184c08742358776183c15641318b16053416f888f0ec608d403c8435156620742de84b1097614dc8a1813b0262029211ac73d0b161d8caab80910fea0afc317410f8056249a07cc37305be223c07c843501ba063c7ce93a10f1605dc03287d70cfd03e64479557021e024400480f90eae08d4834936081f31a8c07c4235911e228c49441c38b161cf402083a10af23ddc9f84149875a0534468863b0892052444792b50c5218d415f877904ae1e543fb875b0eb2160c0a9c6a30a6d05261d6814d0b1e18ec16f83a50776070c1d48b17111e162c86b86870292054c91b83b68387223c0e1823d021e002411a858321da2f9211ec2df086a03740c793a10d0205dc3c54235911e555c00480910b061a1c3fb867d0fe2065411a8569077a394a0e1c58b0a3244ac2b683a0829b166c30b814c82e700641dd84390756070c1c6414d8a1204840808172815f00641d283bb071a0eac46880110872154c224801b11aa166405786b1003a223c0a68e03135e418a0e1cb7507c907062cc8eff2aae043c017949b001236bc2b38b7a81ab166430b888d0c920f047d9860307720222057c449087223441dd843b07c6155c17482c9001a42245cf90e503e2070c057859512be0abc8ad40af8c2e1b7a01dcecd2091006e16584091942456c2fa90e5047a157414681c103863c32008c01911a20eac1c6801b11d200ec00880c7075a035446a80af07c609041138f19053a06643e8828b261e016c16082b3090643a422e8e2f0b062fec3fc876317ca198c2a0429d875a163c31d837485174ad40cc87d1261e0184bda8cc11855090616488d50b1e14440a086630c3502be00c88d1003623a400880d511aa0eac0198421088602bc3d38e7102762532057c38d015e0eea111c42103321f441b7963e81ab006406383ad07560e341dd80d507c621fc046c019075645541d4808d0239035600c83bb07560e34019887e818f00641d5838d0776031c46a80cb088602bc2cc877d01aa11743d384fd0d9a11d48cd802f03e5035622e8eff1c5e002439982bb2076083415484e913d6096407340cb8efa11742cc872501b20b4c27b926f019607cc2ef86290c5a130c62885b881971c94161802f05163362063c01907560e341dd887f00fb00642cc872501b20b4c1f18b4312f603140f285df05fa00bcaca8b7d2c4d004600c83ab071a0eec06583e5078e0064468838d074a006c01d83ab0a2200441d6863b0b1e01f446a80d509ee0f8c1d482df22fe0ec439e864c80fb00641d6858f071a0e9434583ab0a2220ca008c01911a2032c00183e5003a0e341d2868b003600ec47483ab077610ec28880c711aa13dc1d481bd07c60b2400892b50c5218b4135822307623acc03e42238586162c4dd8eb70e7a5bac41881a90806117488f865103ca119c12041a984ee0f64b8e866f06550046862845d218a13dc0f08019037a166416183e5071a0eec0f9802f0caa0a2c3438223032e06a4008902f07dd004600889d307d9004613b94cf00220eca145c5892cc1088e27b81bd03e600bc3438211054a088c091401180220b9a111c2c308e20d040da8d4283e74314340867d032e06442c48009261e0184127832a837b06f421084ab09ca18220f0c4f70b320b0c4dd8eb70e7a44ac498802f08ba0a8409181a986a2)) (q (ReplayFast.packedGroup 6 0xe4410f80d9025e0d640a5412f911a181c301812f2c31087e10195fa8423223438c86950b06192c303908b025e32fc030414b8e321a546329659087904a648e811f111a422c2cd86170482052c512930f0a121174717800916560aec1c9847e823f1c642d0888d0c2e5a5c2d94029807200441128437023e2ba401484491b3a093c52e4029844a047c5748ab9002200e438c847903f2084452e85eb0e3a2b6c62b8a7700522a9406791e303ca04a431b864f1eda1314a7e4211802208cc01c411f844a004401c87190d2a11e408f821f15b629742f6885511d208442244225847a00e41128449002211e4143c24f0bee1c74008424fa116166c30b96570b6e3f54baa80bd229108f601c80110d2a1c6410f85a10c9208f493782492116185c86686070c0a2104b27423d8b423bfc15a421f8b42087a112c23d044a093c056426f8b162474ac2802d0c9e18744b78e2f1e91093e20c801108f21c7420e824109f2315c06d802922aa15aa094c617123a422c34a832f032e28cc38e8695065e1c6488b800902521814b2781b9136e408a120c6170b361c7448e871903324264b2b859f2eaa28cc3278fd509da068ca7e423d91d6089400884790e3a17dc119c6170b36247438c90992cae193c8a8422580221c6448e8210843f48c46ed82488423192430b90991ac249bc12486812a5e065c8e141f98e3224343b995c913363f520f9c2df111a1a5c3b981210cd206ec2e6800921c23a3c4b785a90a1107c6164947483c30f2c54e41bb8f5a45020d5c58b074106a627c8a1f083905ce48e873105862404076414188f2367a00cc0190d0104462998a87021f29fc044c70b13c500e600884790072112404483bb0aa6043c06a801d0455043e1dd84390756185c2cd88d505963f3488a4089807211240088a9908f205040d48089020d040e386870b14cd035630b859b0a121a5c3b9955711f2465a044c88d0c2e2a642cd80d51ac219240b9810f0c0604440ac80892d4e040c2f141a98c2e166c2248a9902a217dc0b9c88d0c2e03543248820828300e42248011153211e40a081070c2e004454c859b08f217dc0a8d65715e25d520a0c0390892185c0088a990b3611e46b08649014e0e64087811115e259f423c84a91a1204d691682f0822331940a89286821f185c2cf86491ac2166cbaa952f1d0e208201cc61700222a642cd8287123a04440a088d511a20e941d883ad099e043c221870f1a620f943b98841020204d484c97550c9e00e209ac8410ee61a5c2218a990762185c2cd83a90c3e38dc25285bb0da640dc61085930c0d043e48e8617021e04d41f183e5036e455431b9099075105060088287153211e40a084f1083a242420c414180220a1c54c8479028223ac0b7cb0715b6242457441118c2e0a24088816e82830a1c0088a9908f20504083416f95323c6448e86170b362234284814b00120aec22e816f23aa5d541c9852708fd05be48e888d0296185c2cd850900120aec439873908420b7c48e8c6502de16242608211283216ea0b7d30f00c2093c4a2414b8c2e166c2c1864b22c2180c63285250355041e7a88855020e1f042f38c588073555c01c4141850e185c008859b08f2050442a41118586049c48e930f15de31940cb8a33022105063988a990c3e05042cf920b2cae5a9c44b4141923a187ca308d96826b1cc409386170b361a5c42080ed0f6e0cba087c2c30e62049c30b8a9906da043c0cc8197106d043e48e8a3330021212076c7730769039644681351282004c2a440d9921a30847e940cb88f22152063c2df0b32223470191d50d321cfc5818ae2815f2a9c558922f14c501f63988c65065e2bb40a540698b32039478995f4808f214c54a40198c1e1d72008c01907560e34008804712aa23540338069087219b403387af120a1c943758215059e1182034c90507760bb443f4067920a116c2be859925d23bfc139842d1015011e0088019071a0eac1dd84af0a96234427d80670872011c46a840922b60aac33685991dfe38bc3be8009041a26040fc872509321cb402280e70486177cb13843c80cf00442a584fb095e07e400c88d1071a247401480ed018d004600c838d07560044033843900d2255446a866d12aa23543d78439120a1c9410a83e31c8232dc0f280c523221bfc5ec88170d3e275c17184ec80d300641dd80670aa600440d78513075624141c68479074a353422180690e0e01f41d84069803200440d78663075618cc48281b108f201a446a84d1040d01a600c83bb00ce154c00881af0a26198c1d5838d08f21acc6d484a5014e01a42de408d920a48a432986671b5e3ed451e407d8e7a162c7158c3f0cfa01a6307815a80cf00640088905071a0eac1dd8067074a5f94176888080cf113400c8011035e144c33183e5075618cc48281b1117e0e3421d84791a9a110c23e801b00ce0ec41f188f50e0e260c4c3806911aa13dc26883a90c3e0eb4067883a80d321f495e8069082620cc18b81f10b29019e00c8011035e0eac28986630c6606c423c861b08a2234a00dc905116210b440d84310f6a2e62008c011003223441d5838d0a2202bc00d88e9089203b406c807d07c6235416481410196198c1038066803702bc0088703003223441d5838d0776023421c855300362354087816f08861c541d8885f0d3a1e9c08288a30416) (q (ReplayFast.packedGroup 6 0x1f601c8047089211e40498ad300fa29542f68854812700e40238449002e11e409a807d0022024c0a1c10f265a050654a840b2112278c36d8ed8821f292c50f8aba8127034c314862d065e1cfc831407d802201a6398859902a201a4314862d097201f2023c01108f2043c0238ae9160e2a644848ada808f006408f810f0022006454c8b0715b62a3c2cc80470126149c95a82c1012a15c2087c1430032005c00884790072043c0f988eb0282254c08341e18322247411187d109fe0a2a0a0c0170072043c0f980190022052c30f8140837f049c632806103aa22620a5c91d044613dc0cc87d11e324c3c145940f0f120b044078008821f0064087811f8caa064448e8e6f0d025fd4874410f80720064008810f09e210742df86ad008e149c04992b50582025408f410f8072006448e8011008e024c80d811281cb121c24184210725025648e81990b0e503c2418009005e486a049c5bf0d5a149c48e90c50b3e3f64004845d05ce13bc15d810d08fe21cc62880950725011e2df891d0e6213dc1618113218a167c7ec887309de235a00cc0170022024c00c83bb075623441d288d505960f240238449087236ac20490e50f46114c5fe826d153229641d6895d055e06e42e54047803223541d582cb074a23440498077002e004448e819100720ec402383ad0c76163c2678eeb0ba6187c0628e6f01ca0b0c4ce814a808f0b2c32a8191123a0e9446880770b323bfc737868107c618b495a87d50582052c2214019802211e400c8449008e02265838f510e162a6456d40478032112423c804709e200e409a4047821e022400c84490126005c00886a908f2367c4f18039008e06e43e0850b0e1610245fe8acc837301e432a8eff01d2118a023c449008e07845614047808e278a00cc09300f2004423c8019160e2a3c54c8adb0e16287ca408a5d0bce2ba4356865501be3bfcb2b85e3154a13bc63485510ce1006600c814282df064448e850e828714cc087ca8700222a6408740198126005c00884790112064448e807715320064278841d152e106435686551cde3bfc340856b0c5a4ad4160814302973194398832f0d2e5a2a0a1c69301b5006654c807911d6367c4f18019020e1f0430f973b0e16214cc008a9480330f240c8891d0caa0062071c6550d090226056801115320222049c01701260eec21d83ab11a2235416583c901c6112421c840920a2276c6d5911521ca3154229826d028615744978611182d038e008801707562a641d882cb074a234407183ad0c76163c2678eeb0ba606e430f80c50c5a066463280e50e622bc49aa8aeb016503962218f1902320dbc3ea83e281c711e400883ab07760f24071860f01ca00740ad40e58c5a319495a891d0d2e555c85a85830cd6002412889f51b5d038e07283ba8127005c01c80e3086e13c420e8a97083211e400880930072038c299814b089223a420e84f102261cc478c873101b602b421b811f20fe04a6349856a82274ad4160862d18ca2bac3fd8ee10cd606fa071c03908f2038c0948a8e81c700e4049801108f205bc58380e315b61c2c1d382312902287c56588e90bce29740cc8ae90d5a4ad4b2b82c104661cc478c8a771aaa5d4455280c51c724f0408984030b62525c3694233a56a01a4b538aeb0ff63b84827866b18d2178a0b7c03902de024a112c62d16890846558870b155105be475860f182e0222023c70b008d022655880891551024e00b84790072024c0b741a1961e2a3a0b7c16f034207ce2788419152e10720d0c8eb0342367c3e089e30372142c828870b0fbd06e630f891d064e160c2f8909883432ac45558a971551024e01c809302222a3a097d6af15b5024e0498449007211e4097814b89e204d6b57841c825f024c01c8d09002e004423c8d61014e04d4069c5990b6613042cf8d61073219440138c690a6e034a049c03908f2024c547853302532a1c1228a7e812711e40498437157203961e484011ac1024e01c80170022024c278841d123a16646b085b30b3e431463484c10a6e034c2f280e5023f287c27c40e58b3e16642788af502a215ac9e180da812700e4475891d002216646b085b3218a31a400482bb012603946cd8c990ec61c0c3f98795054e17fc4cb863718a2178a072cab11492287c55440d38ee6555c3ad825b29a9024e2cc965702b25d5480d96a680732a640084029815a2924c038aaa802f004401c86950e3200a41d588d1002e047c094824f025e0eb421c83a90c9e33ac1f181f30b36039200bc0290756004401c84790126183c33083bb11aa0f240fc801702b5024e01c802907760eac46a88d10126034c008871d00f20b2c38c86950296112421c8dab21ca1e540da891f0df1052e327952681a723542d08eff049231ec1f1409380520eac46a801100721c6423c809301a6183c30e8c6522a21982069c0391c5e00a446880110e321a5406983a903420f8c91e814b0011068623d897a8297004438c86950b06326c32583ad22aa0f8c37d96f103721be4105860509ce04b465f81db1689034e01c824f0021024e71783bb11aa0f2446887190d2a1b5c3549033075a37a41f1841522aa2d0c4bd83a901a609bc22484390ef61b0c32d81a1012500a6008803908f200a408f812908920a1a097c24f0b36185c38e80451c5e04a408f888d0e321a541088009247a) (ReplayFast.packedGroup 6 0x11943168c652b3102de4328e16812300040d78955089a02a40d888bf08f202441dd843b003a23541e4822b02b6184447a801b012e26142218a35075102460088001012202dc0088001085a1ebc34a871910e24db438e96f12dfe596c10596dc816f11e400880010122006c54c8097013b187ca40810314aa2b4c62b8a6e812f10b448387d10b4e5f3a048c42d120e0a442cc881b14223b2c032c1b904e500060088001095e152c27d82b501d202440328248812b1d0c3b84091800212bc27d8039002101e64758096808f38bc6f440198dde005e5fe84188003011c00880190e3a000400b8091071e00d430f844900f100d638e8f190069024600b80010892004400c871d2116011c38c8695137a0cbc31681510c3e01e604e8079075610e41d483ad19d60f8a03cc4490c3e11e4b4e4035806a063c0484035a1161c6434a8e2f1b1e06546328b4500c25a9c13c8cbf0276117cbaa40178002004402380190e321a54041801705be025421a8079072e0fd41998fad097200d203cc0790e3a422c38c8695065e310c102815f0c5a062c19c817b136d0256000801100321a540238083002e2ab438c871d027e253416f861f0892422c71780090df65bc4b7f85830416139c65f8fad1d260184312812b016e1d8c052832507660efc04a409d886e303c468409588f2025411583ba812b11e4b4d40178022006438e80470002020c30f8719027e11248458695002e02541978c4314263d3c31687b10c16524441185bb19aa0b1c05381b508f20bcc42a83aa812b1c6406c860b0219020e38c871d027e1a54b2b8aeb1faa2a0ca8486790166063c9d04001803200448458047002e2474041819101ca02540008953084a4c3c1d740018022005c00c80470106025438e80e50c3e27e400880170032011c04180e5012a000438e861f08f2047442a40018022005c00c804701060254072891d0e3a00041d5809d11a1000610c922d0032011c30f86d708f2032c04b88eb138a2a3c5748adb154a297455c961d019e10441e4901723c6131c0cf8000812b064403c891d0e3a422c38c86950066025454580d90c16082c874846b1f5a1f3ca4886f881cb064448e871d21161c6434a807d03f2182c04a8091137a365ca30832e812301dc38e87191e3202448fa8a8a81231c6434a8b45012205ecbda40ddafaa2aa204ac71900660432041c91d0022006484580470e321a5400b80ed012a0374041930f08d631943168197281e039400487e72cb64582041c0dd0022006438e8047002e025430f871901da182c086808313f204769168479012e23ac089cadb14ee044662b8a5c812f10dc38d80968107011c00b847910aa234446a83ad07c618ec041410d8e3a1a5409f8b63104619747d640dd8022006402380171c5e247484587190d2a0b0c197947f0ff218b40cb85830be24a1a04ec8d5075a04741f1409791d6106427c91070ad5025671787190d2a1be404a856d0be102560cc891d27aa4c94048858312fe525a023c0110032005c02380648127162c27186e92705019638c871f0d2a422c38e859924de019403b86551dfe27542ef8045072205e40b69253039603640488161034e073c41192b513d2018430581570245024638c86951faa089494340658e3249bc38f86951c5e0024b069663222e036403295530c1602440498c650f1202dc4f440938d2a1c64b2a9659222e1becb128fd50fea076c13f86770245024638c871f2cc60194aa986950012596471785992cae10f445540658e321c7cb318e2f24de166434a8097013a27a46b085df0cd632fa023c011003200e648e87190e3e1a548458599007238bc00482b52c1a1bec15d91172c4a595c1c987748073166448e87190d2a064432a86810bbe4ad41128179292d006600b8011003200e41d588d1074a011c22484390116025421c83bb075623441d6858f173e0f8c31d877315320ec40488565086a0b7c44786970892063c06e93a10f1601943ca863481230eb454c83b1111e1a5c3b981bb0126555c00492b501221d5c09d8531112e3baa04ac88f0d2e0e941dd85991c060f8c64186df088618a4316832e8117217c1dd4047802e00e402383ad11a20e9400c801115320ec42b2807d953213dc0a58f1903c1011e00880191532247401c83a511a2166408f8527026a0f940018691008e18b495a8113037e0b04381809501ca19bca3b86e0808f1664293811f123a358486285b30012117426082bb021a21cc4d381228073005c0088479008e01f401c80c501160682062c1f3086d022e22494850892022c3e088548117112442a861f020e022c22489e30e162b3431d8111028205441b980c4822318a431689ad065e1a5ca6340c5827648dc3b3408b95862af454b8aba81131cbc2c581ab0a3201041b9856f23ae5a8c03081950afd01f60238449002211e40448039022201f42cc8eff002200e42df8047028613c45619565153a0b2404590e50632029c4f181b5018a3f6438193c10449050e01c80470892050c08189e30abd050e03e85991dfe00e40238449002201a40a181a8825f0b7c77f80e9086a5b642d2407d808e112423c807d160e00e4097407d8072044401c807d044613c45698233a13629ba111c07d0072011c22484790206515a09ac5990ee6223caab8093012227a49058377016d024e34b95571145))))) (q (q (q (ReplayFast.packedGroup 6 0x141d68001009a0eac0088445088601a41d884cf071a1c1c1dd85530872112446884fb062211e401888d5029208d481080f8806310248288bfd0c6e19143218617030207d48348535033a1f0a008c001009a0cec0088031006a3c6448e8199272e1f44718811b001202f42c1973318ca497201aca99006306640088005005a0eb446884fb0002013419d838d00620ec478c83870fc238c408d83b5017a2f92018c91d0eca561401c84030c6e000c2bb402d8002013419d8031151e14cc54388eb005a20343f482c3123a020c0b981270e6221ac01a91a50806121423f8775032e0ffc75b92fc810700b40028031150229142f58a8f0a6623acb6b8a86805b00c4547853311d600145408a870002013423c802d1f02020c0448622810700040168f8100622a3c29988eb000a2a0402684790a72251c034c1ab0e7a15e431681c2805b00c4547800515022a1c016853311d611e454c8622805b00c45428a8700022a3c29988eb000a2a04026847913fe29fc01680390c1e48ca01cc91d026500c600284fb00020d6c17583550022295452e800106b60bac1aa801109f2293c48e82c3009a0cec475803102e6049c435879706fa469452684030eea3ada01ac421166500c6000835b05d60d5400884f911d6293c48e847914a61c1401887e30c6e18ec30b912a80631f8c69985fe802324741618001009a5cec6cb81993002160cb99868700a650fa002c4fb0002013400283ab11a20044224843902aa022a008c3ab0002013419d891d00620ea41ab84430586240401a83ab00020cec026803107520d5c221891d074a0e3400883b10e0e00e41f28d311a4a13140f2818c80730004026833b00620eac1d48357088600441d883a5071a1c1c03440058002013419d8005123a00c440682c3120200e45438035151e14cc475800106760134018880d150a004456e8d268023162c14b8eb70022080428a855505020fb201cc0010676001448e804d006220341618901007200d601a8731153258cc4e6403980020014026891d10060cec018835b09f223ac52a880d09f6294c34587051a4e00e4526808310d63edc1fd408380020cec0268005006220341ad8a5514a61c14034c91d05862404aab84d3098a02ac35e40398586247427d829713763adc93a850d0f8e0a9c2aa8774800b01341f38355000900c601886c4806b07f4b2e401189b6137cc00860880030044000803500721ebc34a871910e25bfc03484612de22414427842d087e0c8c194833d1b9229aa034c011011a00e601a8067000100d60008011007200d421c80690f5e1a5438c88712dfe079404889550e3a235472083e30106032a048c01100d2023638c869500021ebc64d839b1cca5832034c035000206bc1f280a90c6606c423c83a50d22081c000803900d224143298955013a00e40484069800200d401c8439015224144aa92e911aa0f8c20291ed2bd900d601c8001002201a404687af0d2a1c6443896ff03ca1c7401a80e501961d82072c001007201a4046803512aa004443881e501061b0201ac001120a1ebc00886950e3202dc38e96ff006a187c065967701ad032e48287af016e206c10a884f072e29ac21f8dc8816f2fa4a5888de81071ebcb7f87190d2a24149b8884f067a01f65359667178d00d6000895507f224140d78011010601f41c7803480fb2a6438c89bd00f90236034801108f2023420c84f112122a6420e408d8072000405480111532023405b88f1021e1d4a05bc06900222a64046861f019502360008955016e004454c80690002241401c81af08f20fe4916808d181e23c43a980d9957a242455d408d9532142c3a780dd0f820234478807d0b1a07a47a886d90c3502de0088a9900d200044828039035e11e44aa80b507f201f4046885511e21d4c55e8abb02061bd2046c50b11e2041a03ed65702a209a495a40698002241401c801109a201f403487af10e20e6c0f284410d8101a603e84f10002241426881af0bca194c01c8011153248a40468daf083a15ac6fb84c50e1638d4817806901b501f6000801100fa1ebc34a871910e2326c1cd8e65186901f6000890509a2194c01c807d012202766fb80010ca624140088a99245240bc6d740918002004454c808c80fb00e40008653120a13449748df70022166454c9657245236bc034806d01ae1c0c4494057a45e036a01cc00101520044048803900ae0eb41f1863300fa21c458881e5016e0c6c06783a880fb06c42c783a500fa0ea423981f1076211f4221407d874a06bc1f2809d0762474c221873100f9015e0488001120e004402b82ed1622432c6328197016e0e4c4ab8c3f0012160c3169160816f319c40c9656813b0664483858b005a5614bef80530cae30fc50b898c80fb0b0cb9d83850ac6285c23240578072004423c8a9900ae027402b8011153200e40488001015211e403e922d016e1f04569911914dd02de76796572fbe1f442d393590332241c50b8483077e5184030949707124e2c3358fce80af004454c80390122113400080a9036211e405b861f12aa48b406c8ae1153a2b4c52a858f019e173c8648057019a03fca4040d988f248b406c858f159a287c52740d98c3e52043858acd152a1b7452640b785861cc476789072cae08b201cc01100020a4476589070ca600e46678daf016e40bc3da899f218a) (ReplayFast.packedGroup 6 0x3d639784bf12721cec3fe85e481d3000438684491b8e141427c4057800200a421b80b30a8611240268057095202be63b873b0ef5015e00084f11976015a014c0b3089201340148b0715324e6a014c0b308920134014800115322b4c60785ed14aa20141194029800202cc4128449009a03d401489e30e06377c45487630c1e2bac1968dca8053000407a80e9104a013454880af0f021cc44028211015600a207ac001016603a479e88250892013454994a514ca31dc9ed40e9816601340748001158632ec54c80a9074d03a6000804d1976278c54c8102815f20940598449015d02ce00080b3009a03a4278809715320bec0688419083a13e458a856a81d3013405980e9015903b62d0869710820242074c00109e212f406d8437017a04a2059c0010166013425e8a77104a2a6417d811115b503960008535061d02ce059882511d6000402684bd1532041a068c001123a0b5c1b28da11ede319465684c10c522c8c8b885bb0ab2113c03885230da66004182848108fe0644306402d8002247430b802d01a23194065917103a21a6c2608f05268a0b04142824d01ca160c004864f2495039648e90b50c7219f2065c0010b36185c06880cb18ca01742dd844f01c9017600084c109721b2402e40e58002185c2cd86d30b7631fc03885890a521b1a068c0010c2e166c0cb83eb018205742dd82db1175032e0008c6522162bac34d8dca805b000430b859b0d2e2104797810105f213cc01640bd800236841b282d70b363dbc30b8c65195a13048b88559088e16ea059c00113c61c0c02684bd015202ae000896b089e21da054c10315a61c5c537409d8a52181204bc0010b3243c4905805f195a0fa40ec891d18ca0b0433882851efa3b5ca35816b089e31fc0178b450b62431456a810881233794000405d9efa01c4a35405980020dec6d8404d8a22017422480590099023600088410b36185c0c08535284a16da02cc05d0892144402c8b071dde2bfa02cc00100ba112402c8511011a278c97996e710aa21b40f18d2a811b0174224805907e2278c97996e700020234570405d800201741ee84f10e0a016420c851105f640a427c405d800201744758aff160e1c1402c8ae90a220bec8148a5c80bb000402c805d15be367417d8a5280bb144402e809100b2025c0b384cc812f000402c859b0c2e46e40b382f4812b16b4000409180021e0c3c792f2811b045c6ce8a5481170004420859b0c3214b43ce86b9061501767778b0680b3144402c92f300ba13c4056843701b604a47a8844901132474044405d80020164979851100ba23a422488eb05f629dc52e808918ae2b6c0008aa5160e2bfc34582fb008629dc507911b098a1e5428b84930a410226000859921e23bfc044980108521944862949b02ca18a40e69422811300046d083650b3243c40c397ef00be0d440b282a5005d01760a7805980021664878808300b213c402e88e908920de417d82c300d21e3c044405d82ce0f7202cc0010b3243c4041805d00b223a4224837905f60b0c03480899fe20d041518c35005e05bc73d890a810700040e981c9256a0cd2034c00105860bec1bc8599083e436463a85890c520d446c68191218a50fc8fe834080b3000402e859900d2016487887830e065b9c60e858b04d6017c0c28f7d2d9e34ac79e808313de2c1a041c511010602244d885111152377c3098611012a007a044c3c30e0a2a7452a8855168603d422a408395860fc4560405d8002166402c90f11dfe0d9c02e84490f061c0cb738c1d0b1649d40e9818500125114b66807080bb00041b385991dfe0b5c4e48075005e0024314805d1b5e15ec272943d06410166000859921e2185c32491b900b21e0cb73858b00a617241dc867f00ea473c0cd40598b32185c2d9864911d20162034cab911d60daa02cd0c5078244ac63440538c320f12026c4f11dde0f72002c8410c32197c00240398002222c841403580020b5c42090411e5201c49f4403387b224ea018c253076500b629a8f9e80370b7c2cc8dce802314240808008800b168415b40018002013400286d700221d2c00d83ab0872151422283530f2a1ebc71787b30886115c1d488d1107e4eb4257843529da235200dc00100221d2c0268005067600fc1aa84770bd23e0405482df093a1ea4bbe8a7a80230014000804d00661d34008850313ba0eaa008c001009a0014019891d067606649cb82270fa23c6408d8e31017a38bc00480610b060b0485a868700a6161a002c001009a11e400281b1035e02a4482801106aa1ffc21c863307ca0d4c34883a925d2116c1034011800a02a4000804d0036025c3a682eb13b90016000804d067600b41d5801107520d5c1a9844308720b0c48e800502e6049c39887ed123a31943ba819730023bec2434005805a0eac000801107520d4c21c8357088600141d683a511a213ec1c6868b00620ec430f87e1071a0eb42678707123a00040268eeb0d7a166c30b81e502020162018c3ab00020ea41a98439123a0d5c22182c3075a013423c83cd13761cf406883e50fde0b2c01889310c2e163c8c6403180020cec48e804d058624040a64011805a0eac0008011088a112421c84430062022c39887730d2e2bac57886cf027602cc0ea9374806300b41d58001002211142218005075a2344026838d00d20ec43f0802d074a)) (q (ReplayFast.packedGroup 6 0x21045a7412380020b5c2ea91d0810300a4391858b02461ebc482808108561fe461f827d219d052e00086952bb5050e03d80770be1049e2c587230d3a1e9c5b78fc70f0a59648b541238002049c091858b00521c8c38e92cb1efa050c0a581550d4e057c0218395000e12ec5ab83ec82bf00040ae82810506353a0aec001256a233c0304155800200a409181270286052c0a6860b0e3a007c2c5872325963df42248825029e010c1ca80071236208c2d7815111c9053e000858b0e464b2c7be8449104a053c3fa8e2f02aa0574307880682bb00042248095039a05446a741558002063c22492b5119e19fc0308177185605461df822a829f000405f858b0e464b2c7be94fb256a0b145be8094829b00042c5872325963df42cd861721e202548dc85b3183a07341ca81750976125c8ca864f04f632720a5c0010b161c8c9658f7d0296053414d8b6f0a3609ec13c8496829b00043d3869d0b161c8c965877717ca43c408288ff0a6e4cf20a5c0010b3621048788be50535050e00080290b161c8c9658f7d0e3a048c093813502861e540a492b503a60afc3fa827725a63834801807082931c8c39680948287007c22488250ef653da0a0c0010b161c8c9658f7d1a56166c30b81750b6e43c404a864f1c1a020c60e81ff1c5e06cc15f8277087904d6000858b0e464b2c7be87a70e5a025403892b529f64b4c5b74127824600a407ac00100de0b5c2c5872301ea011c021800721d626d4093860b02664ad42d585b129f64b4c41186f30fe904ce00082d70b161c8c04a86a10416598ca148ab30cfe52c472441298b1644ac86b8687031617c2093c58b0e46185c0ba80950c9e598a037c001040a0d9c03740478002162c39192cb05ae1a7408280470416025409d807113f64ad45f294fb16dd03d6000871d05ae1c8c10480f4824700a408dc91d021d044600089bb0ed24cfa049c72302de024c28e802e821f000411380371d6d040e00082d70f5e2e941b28c4926b6205c9b5817b04ce415a07ac0bf06d20fd468b407f80fe0002043c0010d2a1c7c490406d8c1e0a52028c001017e07b48dc85bd0dda2902026c001017e0dec0cc8087023634ac78c40418452312400080bf19f24fa2014c029009a13c405680f50082036c028806d15321d2427c841d007a17b4278870d0a8606bc2f281b100ca10643e687910f361e640b484ac80db013402884f90082036c07a80290a2201b406ccc57083901b628884f9007e021420c85eb05c1014602684f1008203d401480e30e91010602680f50a8613c401480ad008213e40288731024615ac41c82d101b21074385806d0832397437a406d920a01b206cc4f9010a441c20c405189f214441ee870500a2021406c405187ba1c1428884f920521062020c001100a03d402684f1005206c428883dd01c615ac020841d071603a420c404180020dfc482858b0e7a01049ce96ab00a103d6000804d09e200a40d785e50d22141c2b580f501b6040c54c841d2876025c20c410381b61c3405984f90a2240a407f841881eb000427880b309f212f423e85112d4a0366b41841c809b00a402680f50206043c06c82110152048c0889679007e1c2c5268abb152a05c456641118052013408180d90152048c482870301ea01b63298df700d9043e0008103009a036440280a882072094087811101b2040a091c731000224144708735102e1d02088c001021e03d40268029120a194c04285991b5e01948788df718ca098c9054065920a08bc032406d800216646d790f118ca01b2042c653120a0212087c0f5009a03640878111023a2094a4088930a15047640280008223036407a80e90051043e00085050099043684b800081eb000402684bd01ea041e54c80a881eb209405980d901ea040e30f948081eb025c02640d995320132059c2fb000101364128029035e007c02680b301b21c143a9958b156103660d7801f104a2abc56088f11bbd02ce026882501661d4c7a840b3805201344828825016603d4b68948111e2292c5328c570bd6036207ac0b3005201344828825007e038cb68948111e22a9c5608a651526035c0f79229157a17148f140e98002038c4828653106a36bc6fb8c6881c7000405f80b5210607b413f9374816700a40d7804d120a007c41280b31ea252044788a4b0bd617b406ccabd1576194c042cbd9010a162c0b680e2807724142cc865317b236bc07a8e3302f21394a6f81f7007502ce00088251a56168c8dc881b03c6183c914880711e20362026c0290166013497940b3800200a40748af7016629bc17d80ff10d22ec2074c001005206bc00f882501d24bcca4082fb008603fc30f886d091604060008ecf21e230741f4890720320a042c58517020210bc50b8c3f09b2119c473410180023b3c8788c1d07d2241c80c827d0906162c2d9851f0cde1f249c540ff80023b3c878850705f6241c3298bd919be05941f482c1127a437c13992c101d6119c68b40f98a0e000207ac653073635042ee40e980520134059c0290e4200041bc89071d9e0bec23e90f10c3e011404180690ca6337c5b59479060d02be000837907d2058ca8c928f0475015e85e9410809b11f4b734029805210dc05986ef09e21124026805701ea1074074874900020134059802909e2015c22484370dde03d420e80af01d3000465d80e901b5) (q (ReplayFast.packedGroup 6 0x24c03e80b31b5a03dca4e80df0e0a23ac41287e281bf0b0c48e858b13761cf41e680ef2b2224c433e81430f8d01f606f807c81ef29541a78a9c81df00049a2841f267e3fc41538ad481bf185c2cd80de80fb000425e80b3002e024c6d688eb00e6209403e40df80023adc04a835100265b3a066c03f27bd02b63cd80cd01ee4b82049c78f000101f6b7387e280e7000448e8017067600fc03980891ed64b9c04f819911d63c6408c80df1c2e0aec2438485268a100c2a790ac80f329dc1b18a5c80e7005c19d808900d3000403982c3123a1664878808300d20d047f89515186a004c0c88e6f2d9d01ce00081992e76342c039817d08964d142c49403215901de2d08649123a185c1e0912b218a31a42d94073800224dc685402980023df429a881f10820b0c4e186af0eae334cb08829f0eee1dd43ee8246804b00041bc8072802f01dc03e8025083200a400b88e9007e1ebc03c841d0bce024c077869510e21c64b7f81e50d821ebc05b881b042a213c535843f06463722049c41d0226036c38b842710e2040c105816680f31c7417140258002005c4748077005201f43d786f7083a38a41cd8819004a0494b7f40258a220f743888025290101de000801700fa02b4224843700ee024c2b582d105f601e2049c093002e01f4224807701a2106420e80ef8bce03ba049c017089223a4087802880ef005c03e8449005201dc0af80cb0c16063a03bc077083a024c077c511204e0f72049c0010bda0bec27c40778312024a00bc07d01de04b400b802900ee00fc43881e502aa1b040b3c00110e205cc08197e303a206b46328787194d05560008419083a179c395816681df00a403e801700ee04b420e815501de059e64780da81df00043d7871924c23df4b7f882b0dd61cdc632955301de4e620aac0010f5e5bfc38c85fd1bb62f62096c0290e3a01de03e8029002e13741ee402580021ebc2f6881509f22cbc012890524520e6c3be862900ee205cb6040e7800210642f581ed09f102060008367040a4e4424c8981008a08fc07340198b36055200bc07d086e00a400b808102be04b4305816700fa00a400c818f8002422c38c85990e3e5c9469b853b1f3e3df20b3c41d02e6036c78c87170e32052c845806101762162096c01701020004014807d02be107438c814b0d2a422c2cd8061018218742dd812d0972029416d8a1516fa099464797bb01b50376000815f0e32052c34a908b0b360184060861d0b7612e4052820b05b62df49948860810300a438e801780fa14441ee80dd02ce01f421b80810dde00a407a801702df0004391858b25963df44cc82d303124ae437e4167810200a407a814d82820532040c07d07ba144404080dd93be107206bc7250586064c0b34081800201f41ee8029010200dc0e3408180523adc3df407d800200a404080dd0d2a05bc0c788e9089223c438c87af2dfe02dc06b872b02ee01f4427418f8002037441280290e32052c84580610182063c000822b077e101a0c7c001005203748458719029601843b191bb1fa906368788000825b00048dc85fc814b00047be812d014a593c302965b2f4205ecb38418b877e056a0c3c00116465ac495a85b2830300042cd96b118fe22bc2dd417594ee1c5c56d416f800200a406e815f0e32052c34a908b01964d1403080c105b604ec081860b256a16ec25c92ce820700040b987190d2a241c438810302dd05ce00087190d2a1b420b7c20f00ee437cbbb40bb800202ec2fe40cb8002422c9a287190296018406082db0195057e38c814b121a351c39340dd81ba057c04081731402241401487af104a05bc4788175290105de3d7886682eb2aec28585ed0b32194c7148a4b1f66035a0b9c0010052037437587250f5e057c04089bd02e605844788c0f05264984b338f1f0c3e5244590417380520374412890520f60fda0b8c00118ce205c8658507120e1ebc329839b1f8a333c50c800901d613ac404870082df0204355415f81ba02044128029022628040af8169290105b6201863726d9057e01480dd01fe044e00080370bb103ee000859b0c3e185c8dc40dd81f6112406e801f01022094089815f1bbe058655d87111581044e07d8449046103ee0008081104a058408980fa82d700042cc8b650b660a4c314846882c300040148725058600dc0b5808102c205a4607416180020b0c014872506f202040b6804502c25aac5cb89e882db000401b8379062505ae47487fb292a22520b4c00105f6187a0b3c001197a416207dc0dd003e0204412822b077e03ec0b0c001005200dc48e889482bf2aa43888aae81bb05840af81af0892020441280fb000206bc2248081104a00a439289bd10aa142c30f80dd192a46e20b0c15f035e1124412808101f605840144015800216643d3869d0efa43c477f8be50b2e13a4149825b13ea00520afc001005206bc040882502be059c089c8eb05f6044a0b3c0810052057c355416380020d9416b8f6f0f4e247417d8da10d1253e485a93e904c20184038852b0eb5041600081051e3600043d3891d020a4ad416090b528c619ac9a18292820b00040b085990f4e1a743be8d610b6641a43ad902b020a1c044c0909500e21534826825a82c316643de40e580023df429a80e507d60af2058c0011352472c1058c3501624d7a0afc0010f4e00dcbe841558002) (ReplayFast.packedGroup 6 0x7ceaee800083e3087400041e98b6a00020f1d3fb000107869f4800083b754fc00041d9a88a00020ebd1b9000107567a9800083a7125c00041d1aa2600020e7d3450001073641a800083974ddc00041c9a33a00020e3ca230001070e8d08000837f466400041b39ede00020d6cf2f000106ae68b8000835339d400041a79b2a00020d1cbdb000106861b280008183030400040bf817e00020cfc2d7000106661808000832f0c34000418b861200020b4c2d90001059e1ef800082c70f84000415d87ae00020acc2ff0001053e181800082730764000412d839a000207bc1d7000102be0e4800081530de4000409f86ce000202bc369000100fe00b8955002e015c07b80ad007e10dc04f81f3002e043402b403f8002027c00b82d900ae02bc01f80a901ef000434a87192bb602fc845919d080d00fe0008825002e0b6402b80af007e112407b8494824f000416c888f0d2e084caee8f10821b000405f88350b32056426093f881ef00042828056815f00041bf81d717ea043204fca9f00ad00464b7801080ff11247a84057807e112402b807f07ba059c0e3407f80ae144401f844900fe280404f8494815b000430b859b2371027e03f8057007e112400083691402005c16c80bf210607b468b81b51b8609fc8ce92b526ea16f47ec8819094a41a42aa8c15003e282c35b846e80ff015c01f807f163a144422496d1000202fc02b803f00fe005c16c8723013e4ad49698127003e053a04fc001017e0b6446791b91fca46747a988191b863fd203fc0170083000484181ed04fe0f840ae40118002223416c812100820042039c4492da1015e000801705b234aa027c5890cfd0136000888d05b20874090804112de00462d4804f002214b45e940418002048412f81390d4a46743bb8314807f00049fd80178002005c19d8041009a338c1c18163007d01465678000807f00fc0268041002e150c1b084f8807f01cc0d78017008201340cc87550706338c0d8833b007e014402b813d0e22282c47488f1042a292c561817d157a163c88684cb099e02b202bc00100a2005c026804100e60e0c67189ab03221c1450588e90e6a162c86793f505065f72028c017008201341c18ce3067601440be861e80a3000400b8041009a0e0c671833b105a01cc0c689050b1629440418c1d266a5f72026c001002e01040288b1d0a0a0132028c001100a0136000804d002e010458e82d700e60cec05f908303da345c0e68a270f720ff49b489d10bf2014461f9638809b000405f85a31a5601349ba85b70b72206c7be8dc511990136000807f002e01040d0801f0a2202fc2d193750b6e2334307818a808300040398057002e01042838f6a80830164000805700e6010404f804c8083010400040578002005c02b84d70979015e03981130a2205a40398017035e04b407b80b1293a1c140cb847d1d9e011405792b500ae01cc0d88017069e29341c58a4e832f000400b8073120e0cec148859910363dbc03a805f0ca605920b4c0010a0e01ca0b1c1d72892348cad687470ce20304022807119560ff20a8c0010c521c744e385851e4a02542cf8f4303a250f4995412d9d12000203fc811000101ce00b812d00fe01cc2248f3d033e00fc58e838303421c940008d2b017e168c7be85b909224d9478f412d800201fc00b812d000201fc03980170e4a0b0c48e80b31b5a02c44758151008a2dac01b87fa82a305cc422851102a20442070c511052902c62b5834f09f101fe00b807f067601cc05880990286338a04cc00105ae1c94037820526ee4e44a16920302f249ec04c928c8163000403f82d700e6005c19d808119c63eac42891cb285a393410585a501c22f9c0584081800201bc9bb9391010250b431e407f800201cc00b808900fe046c06882fb02d2280403c80d711d61d1208bcbe502c501fe00082d70e4a081442482c30fca32f4b76807f25e2394431340cd800208143f292f10199035e06d836309f10336000803701ad01ce00b8073032e3cf40cf80cd000206840cf8383163a112401f8d2b0b46201405f811710363df48dc93752dce16e446684a51b8a3b643f583fb2969033600b8b1d070606840008d2b0b4620d47be84910bba18dc06641a18a860d242b5419f896e2b2a0cbc073002e0cec0cb8ce3032b067c0a1c00105ae02fc0f690830a0a345c376827f0f72068c9ba806100a2166c0ca858b066219fc0a18e4c833f000442880e1005e2e020cbc00105ae01cc00b81970a860d8469584f8832f000416b8073002e34ac65d8191032e1c140ccca5306c22b020cbc07304361124a188001002e0cec0be882d05ae086c224818d031e020c3078f5d060d064e16e8aca832329541b08ac28313000441682d71a5606220c7c001105a0b5c695861f031306342d68c1d010607f415f834082fb000441682d71a563bfc8788083060e0ff415f834103fa37ca0b3c54306be036a039c01700e602cc27c8363069e036c049856a80fb555c5f287f680e7000400b807d00e604b617d8f6a80e701f40398825002e02cc03c88eb025a005c03e80b3008601cc19d8155800236840aa92b50c520fa4bf79423236260040e685b12e8a01c20aac001123a44ac04a80131e863c949a29433236104b605487e28233000430b859b012a16cc2db84bb2865042e325810a80fb00040398017097a)))) (q (q (ReplayFast.packedGroup 6 0x3de2cd80170342071c07b920a810f00c404388eb0892005c0d48a77007e29744128a9918ae2b6a043c231006200fc00b80d91ed60344671402582ba1c640a5908b00c2030412081c702d2009434a9553010e27dc749812502560812093c169004a223c34a890d0e321dcc3d3902b1272092c3ab86ff1d8e216c3734123911a186429486028243005c0d081c701ee060a087c599031a060a07bc05f0272070a06cc0f70e620a7c4dc8c65018b03040ea40518b32063411280510272060a03fc2af0b7500ce00b81a9024e005c0c7888f02ba00fc11981a10842211c8128cd7066d00460088167111e05a40909121002100c600b8955007e00c427c803300fd02e620181cb0f1900ce05c8031007e13e4288803301b6046c06c40b9802e02e44aa803f006213e403fc54306c2144403f40b9802e25540878031017210dc0d28729007e0694021808903420554062410f806200fc27c85110362043c091419382ba166c30b8073111a09a413d81370b021172087c031017206c421b873b002e223427883dd034a036c0de93d303de15aa05cc03f006213e400b8169111e06bc21b804d021e05644b880b90ad5043e01881af007e13e4288810f02471124b3a8542821f00c402681af086e005c447803f09f206940de856b01e602e605c841880f30a946b04031832600c4288807911d223ac224803f14ba043c0198adb18ae29da039c88d02d20954085860680a7166c446809f048e380c10c8619039100062cd8017111a00fc03982610552048c5d380530d3e07240004159802e05a444789710d3a00fc143825f04161a244f982e502b2251203cc0790a2200fc10781de848f166c446809104c2099c34f813713f9083e03c80310a2200fc00b8169041e01143f182358e4a26f4937818d0512020c0ff86a10e5a2df44bb8243005e4ad43ec87db0cf908be094853f032e08e43e580c1183a01842d78558841f00fc037944e83bf338c7a8414782d2223c4b8869d050e19cc69e413d8d3a1e9c45192b5012a26d41ce404d802e013408a40798062144401f811b0fc600c40198511007e0224b7040738b3205a444682a9054a098434f8137055500ce00b815d006e24741374031832600c401f813d00e604f401f8744806304f4288803f03be051c019803f027a010c00b807911d629742f585ed0d5a2ba456d8521031a307408f815d0a2e16e426d84df00e21174007803080f304f4288803f00f2187c7a8803f00860cec0aa8f6a80f304f4288803f041e01e47a8420f827a00fc0448f6b13c501ce4758072828f04f4288803f028e083c6719480841f051c00b888d027a144401f81bd05ed051e09e8511007e051c0efcce300fd07061dc8a46828f166c00b888d007e01dc30b891d031a187c8958c1d012a042c1298423049d01ce53b8aff00f22ec2019c03f027a14440198ce300e5045644781690b36045409081c9041e370c14d4049a082012479482888067005c447813d0a2200fc0de8f6b01e600cca4040f389fa0702061c15d111e08bc21280c28067005c447803f02d2187c0a3891d02fe4ad41608779006603cc22e41c1823e10cc48e8298837b05740ef8dc3046506ee447827d012a018412b875e831f223c211825d049d04f60c981a5027a1124288803f289d04f60d28449027a005c04f81e9256a063c38941a5802e06460b48190827b04f40c9c955002d04f600b8169027a11240c8c0a9046a06cc041413d8a2200fc09e81a5289e027c01f801702d23d440c98755032234946e991a4834b04f4288803f002e0704a27413d827a00fc00b8235036a069471181bd0f0635f4a4e41a5802e05a403a8777037504f600f813d035e0694224413d803e1d8c288803f002e07c43c1833b048e06941c1819104f20d8452789ff042e04f213cc03f14962af42f58712848f00fc00b81bb03820e0a10bd2b50311069600f801703e2223c1348235034a09e20ddc599002e07c4447803f02d2057405482c304d201d413c82970526380c0dd84b50a56128c10b88fd09b61174022827b1e5a091a026c04d002d09b605f826d00be04e40ea426d84da4ad413f428582d208ea036c0bf1ac21664142806c855f186430e81d502720182155c88d03ee25bc2cd88fa840310d410042a982d222342cd882280031e9400042a78e6a0002152c82900010a8e395800085430d0c000429f8d7e0002125c24b00010a7663f800080930124000429b9172000214bc31f00010a4e1908000851b209c000428b90de0002144c29300010a1e7888000850b41f400041a5834a0002141c82f00010a0663b800084ff0fcc000427d97de000213dd0d9000109e61c0800084df2254000426d880e0002135cda1000109a65f9800084cf38340004125824a0002130cb650001096e656800084a32334000424f92b20002126c6fd000109168d8800084830b6c000423f9976000211ec4bd0001002e0058000847734ac0004235ad0a0002119d32b000108be4bc8000845b1dfc000422b8b460002114c44f000107b60f68000844f5fbc0004225970e0002111c91b000101c60388000843b420c000421b9efa000210ccdf1000108468858000841f41b40004037806e0002104c5fd000101d603a8000840f5e640004205ab660002100d38d000107f6a7d800083f34b4c00041f7939e00020fad6ab0001) (ReplayFast.packedGroup 6 0xbc1d6800d001e11241d2838d11a2004430b83e500062bcc000809f031244341d8402f800a00041c688d1001e11241d2802f08864c8c5038053007200340b48599031a00fc1f189650f2a000c760805d049a01c435188a2807f00041d288d100920f9401f804f0c82383a027c005000e184c3088925145e18fc70740498b3205a44478048805f000401c800d001e11241d288d1005e155c2b081f100b900be2cc818d0106027c09781e9242e070c0cd92b5005e013a02ec599256a06342d98be500c2151c8a181ba80a700042df800d02d2003c2248439074a0e3434588d10022014c1f284030aae103c2068e0f0c8e156c3e289e70e120794221809f066100e6006800f00ba00042218169071a23441d280ad017e1664145803926ea18a41f1816703f207544b28dc30f2a000c63688750eb6272c0a9405d850a0032029c001074a00442b0400d8002003c224843911a22354204800d075a2ff4029400d800201741d2800f0872003422188d500c6005a034d4e10009018e0008439071a2344224851100c6198400380052646281c309861114b224ba031c84100990176000800d11aa003c02e80570329017600081c4801b0004007843911aa2344204844900a62b940008007000a014c288800f0872235446883c308920e941c684fb00ba0f8c00680631bbe190431f8a2f0056184c156406380022344224862080bb027c0be40538002003c21c88d5002e112446884fb20a218dc046404d8c2e0702014c0bf045608ec0eb93751036086c2dc8dc504a1005e000800511a213ec471400f80020e941c6800f009a0644221870911a202cc1d48029075a163c31d805307c643ec1d880170b1605a448e888f02fe3ca495a862d01860b0403e402980020e941c684430e1203cc044802907c9013600088d5001e234405983a9006a0eb42c7863b009a110c02983e30de201aa029c001074a02cc02183ad075206840aa8b16809b000400788d1006a0eb431d858f0166024c1b880df0c3d00d600080b3075223541d288d101120f8c378841511da02240548068801f000448e838d11a20e94007888d0022064c1f28443037a2afa014cfa907c5003e00080770c2e247446883a511aa00d41f1800f07ca06dc00083ad071a234431b912b01e1003e000807711a200d41f183ad0166185c2cd83a5071a1a2c42081ad012a0ec402287072876110c054800f103e00a4072877701dd00d60008077075a0e3408c83b10fc2024c2cd8034807f038400240179f520f92007c00101520e3428880750eee022a003c001087500161dd8001802e25540038001001e001400b871d01b2107438b80da800f000421b80070892003c00280170dc60f7405c8711083a00fc5fe841913e20a3a01fc001000e003c00286e307ba1c440a0841c800f00040078005002e001c0d480db0e2e1c7420e40078002005c007815d000a1b8c1ee871102221072000c03f002e05a40078007000a000438e908b03921c0c012824103160cec1048825027637746cf8174800f005c4aa8006803f1a7c09b400780020014500803f0086003c381801702d2014c00f83950b16001c96584bb0392070c0c580c10b5e01c40968c1c803f000401f804d003e00143a888eb1402010c412800f136a493c099405380020014500811b001d013600080051402003c01f8043002e04f40264001802e036400b8955104a0694224805d00020a54007801702d2223c4b88062800300040d2800f000a1c0c00b816900de014c0b7858b259601fc043862d256a020c0cb826700e207fc11c408780fe0014381800f0b164b2c0d2803f002e05a404a81490d4202bc0ff87b1045d01fe0d2800f007e005c0e4816702c612ec5288629010616f43178149033207fc3ec888880bb00040d28449104a003c01f801702d2017402282350c3e5a740d284490002017400b8169001e00fc0228005046a187c0b0809b0396100c5fe8c0f06c2293a031c03f0c3e069400781592d39017630781a5001e0014381803f002e1674029858b012a052496586a1015e07fc3d8853f047204a43e58a21018a0182029c135001d00060d2803f002e003c026805300021124412805d01f65a7202ec1a50282003a019c88d02d209540d38c130c0d003e0078005002e036408340318b3601fa012c0c104523194108400f802e25540128511007e112400780312d3a001401f886d0e0a21a2018c0052dce00c4979400f800a5b9c9798703002e1664018858b031a061460e808300be07a40ea807104a6003c40b943903f649d411b80090a3e16c48e7400f802e094c0b3803f02d2592c03190cd001e0922018c017013e07a410b4025800a5b9c979801702d2081c13480a9027606cc60e4005802e2554043803f006200141048033016201740198031000a005c0d4815d02d21c6484581270296018401280c108d609040cb86cb02763caa019c0870062001401f82090546035c019805d88922162019c0050062005c0d084212116089a002c03f010e13e4002854306c211240188a991b8e1072002c0870062005c0d48437000a1ca400b81a90ee600cc1098187021e07cc02e822c800b00c40438437007e005c0d480050086057427881c70242096c20c80e702a23bac20e4005810e00c400b81a9086e03dc3948017111a1dcc0c78033073e001415785b10301)) (q (ReplayFast.packedGroup 6 0x11244688029026e00ca016c0030e4a185c2cd858100120ae4101821f048653f40a784910b7500a6002859b0392471c31b812300a9005e000800d11a2001c1d48003123a046c00b8029075a187c31d858f005a2d441f1402d82ba001c00180cd03421084119868908fe0b040ee40298006046c006800701121df42cc811f08ba00240c6801f05120964150401f89d2537c2f040198b3205ac03c8d5b1045005e001800d02ba166c30b8073111a166c1548261003d003e2cd888d00320aa4130824704ce1a7c30c861d026e07dc030400d8002234400383a911aa00342218017087211241ae802907c61bc445b800107c6003c21c40298002234446a8017087211240018029075a00b44a18018805b0004002802b956a0e32014c001071a000c00b80f5089210e446a8015003a01a200bc001001a110c46a88d1000e0ea400b83e30de210541a58801002e000c08d891d000e1664014802b0c160984144869f028900ae2cc818d0006046c5f281048053192430b82491ac25f1c3404017801a001c001819f034202240d982230d1204ec0f0809100e2005c08b860a802f09ac0018617002e10a4c00810b0f62139c2978572802f068404481a3044e335c945817b0139003600088d5000e0ea400b8439001a0f8c45b801b80061c9400382d324de011410d8234802f000c39282c3019a00dc48e894f0ff61624077400d8006027c0408098800f001c4aa8001000e06bc33181b10a22000c17180e30de200341d684610bf500363298599051607342ee86292ea5001e00080b308720e344688449000e110c056800d002e0f8c00d8027a76a0eb200dc005001a02cc224851100da000a00bc001017e000c02081ed043a08041d881c9036a38bc38a8629028e16f400e88b2801b0004056800701661124468843911aa102400683e30de20d14572800f8812166432c400d800e02cc0018057051a050a003c001000a02cc2248511045600a40eb801d0261000e000801707c6003c54c83b1000606c400683ad0b1e0e9400390fb0751001e000801707c6003c001800708720e944aa811d11aa328c221401780020e9400683ad001e2a641d88003036206bc1f280e3047e0d341d4400f800200341d6845b000e10e400783a9002e0f8c1c180cf196e23544aa8002802f001400085110006001c21c81af003a255446a83c302b6000400181af016a003c1d481b1001a0eb41f283a50c1e005c221801b091e0ec200dc003120a001c2c5818d21ad005e0008003035e25540078905000e0f941d2809f054e06243a083b1008a005c0da81db03b2055c4488ea907fa4e2c05087d303e9005e0008005071a1c1c6a1400f800200142888003000e10e40d7801d01c6255411088d504560f0c0ad860f03ad00360078003120a1344329800715321664087800d00ca016c3c48daf1bee098a007c001071a00040018007074a06bc1f2869100ce003404283b10e0e00ea006c003120a194c2cc818d02ca48a42688007017e219407486650b86074461a8272800f000400181b1074a001c07c83e3001a0eb42c7800100b22a641d490fb0761003604b80078002000c07c83e30362001c1d6858f071a14441d281af07ca1a4400e80b30752003422180430e1243ec1d88e09020100360008007075a000c07c83e30752033c0d8858f08b60e9423e83b10c3e3692003c0030522206c40c890701fe194c03a818d00be0592001c001001a234400b84490036000c24d80070036005c00780d902d21664087805f02ce1e2409c81d503a60a742d880270731006e00080170892003c00380d90886003446883a50d2e1dcc9e883b10e1e006c1d6863b00561e54837826d075100ae00083ad0d2e228c95a89610505006e007800701b21dcc00b810d0036084c1ca81f300a1005e000800f000e003446883a503c62a6404b88da801f000446a88d109f6003c00b8439089236aa00bc001001a001c46883a5006a0eb454c80590bad003e00088d5001a2344001800f087211242048ae500022344001800f000e0a043b986970f2a0034087805f027219c410d802b03a609d43ad92f5002d00ae0038773021e04e4338821b1fae017c34b93d1001a06e406985b1032e09d44fa875b002f2a846d7400f8002001c00683a5006a0eb42c780010d2e1dcc9e883b100b203441d490fb07c50036000800f001a0eb400383a501b2110c00b802b07ca1a443b5872f097e0094018402b8022003e00088d111aa003c21c844909f636ac00bc00111a200341d68007074a1e5400186970ee60a04420875727a2110c29683b103021c3c26784a5015a0ea430f8e36801f001c0068a990059003600088d1000e0034007801100060f9422480d9018e2bca007c001001a10e446a80170002003421c88d5000e0a0407686d4801b0004003823d0886234427d83a5017a01641f183a903de003446a80d507ca000c7218ac70e1e02ac1d8400d8002001c11e844306960e940f788d109f64772003c001005e003400783a509f600041d688d1089226cc0008511071a23442248439000a0f3c3d087a3000e0d1c15683d10055001e00280070c2618444928001075a18ec025402b8002001400383ad00561e4c517400d80020034446802f075a003c22483a5071a23440568039022a0f94aef80010c2e166c30390650fc249ac1d840398002) (q (ReplayFast.packedGroup 5 0x18943b986cb03aa182a004c00500061c640a592b5021e001c8458061004a1c7434a859b015a002400585bb097202940df8d050729002e00180050022057a004c003000a1a5438c871d027e067c411888d01b9001e0008003000a422c38c814b00c2009438e81730196073c78c8241048a02ec08183e311a201640878674800b00040018007075200243d7800507c6003437584430696002c21c895511aa1bc42029107075a2f641cd817901d50036000800507c6002400187af000e0ea400584390706255446a86f1080a441c1d686f717b20e6ca7182888017000400283e3001206c400383a900065f9408986f108860d2c0b8811b075a187c2c7910702da0dc2002c009035e000c3d7895501f2003400280130d42082c69e8b551b6e13b403d89051086003c005943904ca09dc13887f6800b00040028009036200341d681af12aa235400380f908720f0c00e83e507520e342888003001e23a410a8443067a0ec430f8715002a122400b80a70032032400d815b000a184c30880228037350c0024017802a0024007800311d208540cf87af002e4ad40fe81f90fee19ac2c180a2803300f469440179086205c09d819f035616ec248870120760c8cbf64015801203e4007800311d2085419e8288801f0004002800901f210e40d7895500562352006c00902ee000a004c00111a2005c21c8449001e00241f18027000200540ce8013002e00242ab80070706152c1f1800f089210e400688d1071a1444001859902de006c2e383b108860f9400e871508da196457989db05aa1e7c01084a71e650056000801700120f8c007844908722344013813b0012005c003800302de0a24274801f0caa36ba004c001001e005c22488d1000e000c0148009075a187c00a89611bad00560008005071a000c00b8449001a04ec4a683e5248200041c688d1001a005c224800f00120eb401483b10006001c30f801508861c5409d894d07ca007400c83a9234603240008489071a1c540008005003a0f941c68511188a184c30880231a850066038800102760e342888f690b7500564b081ca801300040148003001e005c0068169000e00543be85991dfe00642e6818d1c5e002440b819b041a40ec91e89810672176c14481092ada04b495a40298002001400b8449000e0e34001806f008e010c4da83e5248204ca007c001002e112421c800d11a2001c1d4838d00062234007804d07c6152c1c18557075a033c0a683b1008a187c0148443007a1c5407e831d03ce34742e88793011e07ac01040298006003c0a6859b0c2e1424717888d005a00a405783a32ada42442b68602805300042ab854b0b36) (ReplayFast.packedGroup 2 0x3000a1a5438c908b0296018400087af120a02dc40c818c8003000400280030e32052c08783ad0012001c21c88d10892002c9da83e28017002400280030e32052c95a810f000e422c03080250e3a1a5409f80910b7612e47d0820b13f6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453518 : (runProg 6 (evenMask 217) (s2453518,get4 s2453518 0) p2453518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h106 h108 h112 h120 h122 h123 h181
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2453518 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2916 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z3975,Z929,Z929⟩,Z1533,Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3136 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z4053,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1636,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R Z553 u140 140),(R u112 Z3296 112),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1307,Z4153,Z1307,Z1307⟩,(R Z1822 u164 164),(R Z2646 u123 123)⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1416,(R u120 Z2043 120),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z972 u148 148),Z3991,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1561,(R u106 Z2361 106)⟩,⟨⟨(R u65 Z411 65),(R Z3180 u190 190),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4074,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1685 65),(R u121 Z2529 121)⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,Z1351,Z1864,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z806 1),Z3911,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,(R u121 Z2102 121),Z2823⟩⟩,⟨⟨⟨Z187,(R u57 Z3014 57),Z187,Z187⟩,⟨Z999,Z4014,Z999,Z999⟩,Z1581,Z2398⟩,⟨⟨(R u106 Z466 106),Z3219,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u120 Z1204 120),Z4095,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u106 Z1736 106),Z2573⟩,⟨⟨Z633,Z3386,Z633,Z633⟩,Z1378,(R u6 Z1918 6),Z2697⟩,⟨⟨Z860,Z3935,Z860,Z860⟩,Z1482,Z2175,Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4033,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1617,Z2422⟩,⟨⟨Z510,(R Z3259 u123 123),Z510,Z510⟩,⟨(R u121 Z1257 121),Z4126,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1778,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z694 7),Z3551,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1394,(R u71 Z1991 71),Z2752⟩,⟨⟨Z896,Z3953,Z896,Z896⟩,Z1513,(R (R Z2220 u108 108) u123 123),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2920 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z3979,Z937,Z937⟩,Z1538,Z2326⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3143 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4058,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1640,Z2488⟩,⟨⟨Z558,(R u112 Z3300 112),Z558,Z558⟩,⟨(R Z1318 u122 122),Z4159,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1828,Z2651⟩,⟨⟨(R Z763 u48 48),Z3891,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1420,(R u120 (R u112 Z2051 112) 120),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z88,(R u57 Z2950 57),Z88,Z88⟩,⟨(R Z976 u148 148),Z3998,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1565,(R u112 (R u106 Z2366 106) 112)⟩,⟨⟨Z424,(R Z3184 u190 190),Z424,Z424⟩,⟨Z1158,Z4078,Z1158,Z1158⟩,Z1699,Z2541⟩,⟨⟨Z610,Z3325,Z610,Z610⟩,Z1359,Z1883,Z2682⟩,⟨⟨(R u65 Z828 65),Z3916,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1465,(R u121 Z2109 121),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3058,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1585,(R u112 Z2409 112)⟩,⟨⟨Z478,(R Z3234 u191 191),Z478,Z478⟩,⟨(R u57 Z1220 57),Z4100,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1749,Z2583⟩,⟨⟨(R u70 Z661 70),Z3424,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u70 Z1940 70),Z2729⟩,⟨⟨Z873,Z3941,Z873,Z873⟩,Z1488,Z2183,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3105,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z4038,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1621,Z2434⟩,⟨⟨Z519,Z3264,Z519,Z519⟩,⟨Z1263,Z4131,Z1263,Z1263⟩,Z1786,(R Z2620 u179 179)⟩,⟨⟨(R Z709 u143 143),Z3651,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1404,(R u71 Z1999 71),Z2761⟩,⟨⟨Z902,Z3959,Z902,Z902⟩,Z1518,Z2232,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z3983,Z947,Z947⟩,Z1545,Z2337⟩,⟨⟨(R u1 Z376 1),(R u121 Z3150 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4063,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1670 65),(R u57 Z2499 57)⟩,⟨⟨Z574,(R u120 (R u112 Z3304 112) 120),Z574,Z574⟩,⟨Z1322,Z4166,Z1322,Z1322⟩,Z1837,Z2661⟩,⟨⟨(R u112 Z775 112),Z3898,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1424,(R u57 Z2078 57),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3000 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z4004,Z982,Z982⟩,Z1570,(R u112 Z2371 112)⟩,⟨⟨Z450,Z3199,Z450,Z450⟩,⟨(R Z1187 u56 56),Z4084,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u106 Z1721 106),Z2560⟩,⟨⟨Z618,Z3373,Z618,Z618⟩,(R Z1370 u123 123),Z1890,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z837 65),Z3925,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1471,(R u106 Z2161 106),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3073 u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,(R Z1608 u160 160),(R u112 Z2413 112)⟩,⟨⟨Z490,Z3245,Z490,Z490⟩,⟨(R u57 Z1229 57),Z4106,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1758,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R u70 Z1947 70),Z2739⟩,⟨⟨Z880,Z3945,Z880,Z880⟩,Z1497,(R Z2195 u171 171),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3112 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z4043,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1625,(R u112 Z2469 112)⟩,⟨⟨Z526,Z3277,Z526,Z526⟩,⟨(R Z1292 u154 154),Z4137,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1796,Z2630⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1408,(R u71 Z2004 71),(R Z2776 u56 56)⟩,⟨⟨Z913,Z3965,Z913,Z913⟩,Z1523,Z2276,(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2940 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3987,Z951,Z951⟩,Z1550,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z403 65),Z3172,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1144 71),Z4068,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1679 65),(R u121 Z2522 121)⟩,⟨⟨(R Z578 u108 108),(R u120 Z3308 120),(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1345 u155 155),Z1848,(R u120 Z2674 120)⟩,⟨⟨(R u112 Z784 112),Z3906,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1428,(R u121 (R u106 Z2093 106) 121),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3010 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z4010,Z986,Z986⟩,Z1575,Z2393⟩,⟨⟨(R u106 Z457 106),(R Z3207 u122 122),(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u120 Z1196 120),Z4089,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u106 Z1727 106),(R Z2565 u178 178)⟩,⟨⟨(R Z627 u69 69),Z3380,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1374 u123 123),(R Z1901 u69 69),(R u120 Z2690 120)⟩,⟨⟨Z849,Z3929,Z849,Z849⟩,Z1478,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2843⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3077 u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4029,Z1041,Z1041⟩,(R Z1613 u160 160),(R u112 Z2418 112)⟩,⟨⟨Z503,Z3252,Z503,Z503⟩,⟨(R u121 Z1249 121),Z4111,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1773,Z2598⟩,⟨⟨(R u70 Z677 70),Z3501,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,Z1952,Z2748⟩,⟨⟨Z889,Z3949,Z889,Z889⟩,Z1509,Z2211,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3122 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4048,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1629,(R u112 Z2476 112)⟩,⟨⟨Z540,(R u120 Z3292 120),Z540,Z540⟩,⟨Z1298,Z4148,Z1298,Z1298⟩,Z1801,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3824,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1412,Z2038,(R u120 Z2783 120)⟩,⟨⟨Z924,Z3969,Z924,Z924⟩,Z1529,Z2304,(R u120 Z2910 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2917 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z3976,Z931,Z931⟩,Z1534,Z2323⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3137 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1637,(R u112 Z2485 112)⟩,⟨⟨Z554,Z3297,Z554,Z554⟩,⟨Z1309,Z4155,Z1309,Z1309⟩,(R Z1823 u164 164),Z2647⟩,⟨⟨Z745,Z3887,Z745,Z745⟩,Z1417,(R u120 (R u112 Z2045 112) 120),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u148 148),Z3992,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1562,(R u106 Z2362 106)⟩,⟨⟨(R u65 Z412 65),(R Z3181 u190 190),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),Z4075,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1687,(R u121 Z2531 121)⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,Z1353,Z1879,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1458,(R u121 Z2104 121),Z2824⟩⟩,⟨⟨⟨Z188,(R u57 Z3015 57),Z188,Z188⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1582,Z2399⟩,⟨⟨Z468,Z3220,Z468,Z468⟩,⟨(R u120 Z1207 120),Z4096,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1742,Z2577⟩,⟨⟨(R u6 Z644 6),Z3388,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1379,(R u6 Z1925 6),Z2700⟩,⟨⟨Z863,Z3936,Z863,Z863⟩,Z1485,Z2177,Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1618,Z2424⟩,⟨⟨Z512,(R Z3260 u123 123),Z512,Z512⟩,⟨(R u121 Z1258 121),Z4127,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1780,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z695 7),Z3610,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R u71 Z1993 71),Z2753⟩,⟨⟨Z897,Z3954,Z897,Z897⟩,Z1514,(R (R Z2221 u108 108) u123 123),(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2922 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,Z3980,Z939,Z939⟩,Z1541,Z2327⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3144 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1644 1),(R u57 Z2490 57)⟩,⟨⟨Z564,(R u120 Z3301 120),Z564,Z564⟩,⟨(R Z1319 u122 122),Z4160,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1829,Z2655⟩,⟨⟨(R u112 Z769 112),Z3892,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1421,(R u120 (R u112 Z2054 112) 120),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2951 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u148 148),Z4001,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1566,(R u112 (R u106 Z2367 106) 112)⟩,⟨⟨Z433,Z3192,Z433,Z433⟩,⟨Z1163,Z4080,Z1163,Z1163⟩,Z1705,Z2542⟩,⟨⟨Z612,Z3328,Z612,Z612⟩,Z1360,Z1884,Z2683⟩,⟨⟨(R u65 Z830 65),Z3920,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1466,(R u106 Z2148 106),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3059,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4019,Z1004,Z1004⟩,Z1586,(R u112 Z2410 112)⟩,⟨⟨Z480,(R Z3237 u191 191),Z480,Z480⟩,⟨(R u57 Z1223 57),Z4101,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1751,Z2586⟩,⟨⟨(R u70 Z664 70),Z3425,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u70 Z1941 70),Z2730⟩,⟨⟨Z875,Z3942,Z875,Z875⟩,Z1492,(R Z2191 u171 171),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z3106 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,Z1622,(R u112 Z2463 112)⟩,⟨⟨Z521,Z3265,Z521,Z521⟩,⟨Z1269,Z4133,Z1269,Z1269⟩,Z1789,Z2623⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1405,(R u71 Z2000 71),Z2762⟩,⟨⟨Z903,Z3960,Z903,Z903⟩,Z1519,Z2233,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z948,Z3984,Z948,Z948⟩,Z1546,Z2339⟩,⟨⟨(R u65 Z396 65),Z3155,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4064,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨(R Z575 u108 108),(R u120 Z3305 120),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1327,Z4167,Z1327,Z1327⟩,Z1841,Z2662⟩,⟨⟨Z777,Z3901,Z777,Z777⟩,Z1425,(R u57 Z2080 57),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3001 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z4005,Z983,Z983⟩,Z1571,(R u106 Z2372 106)⟩,⟨⟨(R u106 Z451 106),Z3204,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1191,Z4085,Z1191,Z1191⟩,Z1722,(R Z2562 u178 178)⟩,⟨⟨Z619,Z3375,Z619,Z619⟩,(R Z1371 u123 123),Z1892,Z2687⟩,⟨⟨Z840,Z3926,Z840,Z840⟩,Z1475,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3074 u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4025,Z1035,Z1035⟩,(R Z1609 u160 160),(R u112 Z2414 112)⟩,⟨⟨Z493,Z3246,Z493,Z493⟩,⟨(R u57 Z1231 57),Z4107,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1760,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3495,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u70 Z1949 70),Z2742⟩,⟨⟨Z882,Z3946,Z882,Z882⟩,Z1499,(R Z2196 u171 171),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3116 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4045,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1626,(R u112 Z2470 112)⟩,⟨⟨Z527,(R (R Z3288 u48 48) u56 56),Z527,Z527⟩,⟨(R Z1293 u154 154),Z4138,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1797,Z2632⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1409,Z2005,(R u120 Z2780 120)⟩,⟨⟨Z916,Z3966,Z916,Z916⟩,Z1525,Z2277,(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2941 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z3988,Z952,Z952⟩,Z1552,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z405 65),Z3173,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4070,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1681 65),(R u121 Z2523 121)⟩,⟨⟨(R Z579 u108 108),(R u112 Z3309 112),(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1346 u155 155),(R Z1849 u108 108),Z2675⟩,⟨⟨Z786,Z3908,Z786,Z786⟩,(R Z1450 u157 157),(R u121 (R u106 Z2096 106) 121),Z2819⟩⟩,⟨⟨⟨Z141,(R u57 Z3011 57),Z141,Z141⟩,⟨Z992,Z4011,Z992,Z992⟩,Z1576,Z2394⟩,⟨⟨Z459,(R Z3209 u122 122),Z459,Z459⟩,⟨(R u120 Z1198 120),Z4090,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u106 Z1730 106),(R Z2566 u178 178)⟩,⟨⟨(R Z628 u69 69),Z3382,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R Z1902 u69 69),(R u120 Z2691 120)⟩,⟨⟨Z854,Z3930,Z854,Z854⟩,Z1479,(R (R u106 Z2168 106) u122 122),Z2844⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3078 u188 188),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4030,Z1043,Z1043⟩,Z1614,Z2419⟩,⟨⟨Z504,Z3253,Z504,Z504⟩,⟨(R u121 Z1251 121),Z4112,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1774,Z2601⟩,⟨⟨(R u70 Z679 70),Z3505,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u7 Z1976 7),Z2749⟩,⟨⟨Z892,Z3950,Z892,Z892⟩,Z1510,Z2214,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3123 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1630,(R u112 Z2477 112)⟩,⟨⟨(R Z548 u140 140),(R u112 Z3293 112),(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1301,Z4150,Z1301,Z1301⟩,Z1803,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3825,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1413,(R u112 Z2039 112),Z2784⟩,⟨⟨Z925,Z3970,Z925,Z925⟩,Z1530,Z2311,(R u120 Z2911 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2918 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z3977,Z933,Z933⟩,Z1535,Z2324⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3138 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,Z1638,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z555,(R u120 (R u112 Z3298 112) 120),Z555,Z555⟩,⟨Z1312,Z4156,Z1312,Z1312⟩,(R Z1824 u164 164),Z2649⟩,⟨⟨Z751,Z3888,Z751,Z751⟩,Z1418,(R u112 Z2048 112),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2947 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z974 u148 148),Z3995,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1563,Z2363⟩,⟨⟨Z417,(R Z3182 u190 190),Z417,Z417⟩,⟨(R u71 Z1155 71),Z4076,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1693,(R u121 Z2532 121)⟩,⟨⟨Z607,Z3320,Z607,Z607⟩,Z1354,Z1880,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z824 65),Z3913,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1460,(R u121 Z2106 121),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z189,Z3052,Z189,Z189⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,Z1583,Z2401⟩,⟨⟨Z474,(R Z3232 u191 191),Z474,Z474⟩,⟨Z1210,Z4097,Z1210,Z1210⟩,Z1746,Z2579⟩,⟨⟨(R u6 Z647 6),Z3390,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1380,(R u70 Z1935 70),Z2703⟩,⟨⟨Z868,Z3937,Z868,Z868⟩,Z1486,Z2179,Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z4035,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1619,Z2425⟩,⟨⟨Z513,(R Z3262 u123 123),Z513,Z513⟩,⟨(R u121 Z1260 121),Z4129,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1783,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z704 7),Z3613,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1402,(R u71 Z1994 71),Z2758⟩,⟨⟨Z898,Z3955,Z898,Z898⟩,Z1516,(R Z2222 u123 123),(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2925 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z3981,Z942,Z942⟩,Z1543,Z2328⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3148 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1649 1),(R u57 Z2493 57)⟩,⟨⟨Z565,(R u112 Z3302 112),Z565,Z565⟩,⟨(R Z1320 u122 122),Z4161,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1831,Z2656⟩,⟨⟨Z771,Z3896,Z771,Z771⟩,Z1422,Z2064,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2953 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,Z4002,Z980,Z980⟩,Z1567,(R u112 (R u106 Z2368 106) 112)⟩,⟨⟨(R Z443 u42 42),Z3193,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1174,Z4081,Z1174,Z1174⟩,(R Z1719 u42 42),Z2545⟩,⟨⟨Z613,Z3357,Z613,Z613⟩,Z1362,Z1886,(R u120 Z2684 120)⟩,⟨⟨(R u65 Z832 65),Z3921,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1468,(R u106 Z2150 106),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3069,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1031,Z4020,Z1031,Z1031⟩,Z1587,(R u112 Z2411 112)⟩,⟨⟨Z481,Z3240,Z481,Z481⟩,⟨(R u57 Z1225 57),Z4103,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1752,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3469,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u70 Z1944 70),Z2736⟩,⟨⟨Z876,Z3943,Z876,Z876⟩,Z1494,(R Z2193 u171 171),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z3110 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1623,(R u112 Z2464 112)⟩,⟨⟨Z522,Z3268,Z522,Z522⟩,⟨(R Z1290 u154 154),Z4134,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1794,Z2626⟩,⟨⟨(R u71 Z717 71),Z3725,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1406,(R u71 Z2002 71),Z2770⟩,⟨⟨Z905,Z3961,Z905,Z905⟩,Z1520,Z2243,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u57 Z2929 57) u185 185),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,Z3985,Z949,Z949⟩,Z1547,(R (R Z2351 u42 42) u48 48)⟩,⟨⟨(R u65 Z399 65),Z3158,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4065,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1675 65),(R u121 Z2516 121)⟩,⟨⟨(R Z576 u108 108),(R u112 Z3306 112),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1330,(R Z1846 u108 108),Z2663⟩,⟨⟨(R u112 Z778 112),Z3902,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1426,(R u57 Z2081 57),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3002 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,Z4006,Z984,Z984⟩,Z1572,(R u106 Z2374 106)⟩,⟨⟨Z453,(R Z3205 u122 122),Z453,Z453⟩,⟨(R u120 Z1193 120),Z4087,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u106 Z1724 106),(R Z2563 u178 178)⟩,⟨⟨Z622,Z3376,Z622,Z622⟩,(R Z1372 u123 123),Z1895,Z2688⟩,⟨⟨Z845,Z3927,Z845,Z845⟩,Z1476,(R (R u106 Z2165 106) u108 108),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3075 u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4026,Z1037,Z1037⟩,(R Z1610 u160 160),(R u112 Z2415 112)⟩,⟨⟨Z496,Z3247,Z496,Z496⟩,⟨(R u57 Z1232 57),Z4108,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1763,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3498,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1388,(R u70 Z1950 70),Z2745⟩,⟨⟨Z884,Z3947,Z884,Z884⟩,Z1500,Z2207,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3117 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z4046,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1627,(R u112 Z2471 112)⟩,⟨⟨Z534,(R (R Z3289 u48 48) u56 56),Z534,Z534⟩,⟨(R Z1294 u154 154),Z4139,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1798,Z2636⟩,⟨⟨(R u71 Z726 71),Z3817,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1410,Z2011,(R u120 Z2781 120)⟩,⟨⟨Z919,Z3967,Z919,Z919⟩,Z1526,(R Z2299 u173 173),(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z3989,Z953,Z953⟩,Z1553,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z408 65),Z3178,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1148 71),Z4071,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1682 65),(R u121 Z2525 121)⟩,⟨⟨Z580,(R u120 (R u112 Z3310 112) 120),Z580,Z580⟩,(R Z1347 u155 155),(R Z1850 u108 108),Z2676⟩,⟨⟨Z792,Z3909,Z792,Z792⟩,(R Z1451 u157 157),(R u121 (R u106 Z2098 106) 121),Z2820⟩⟩,⟨⟨⟨Z161,(R u57 Z3012 57),Z161,Z161⟩,⟨Z994,Z4012,Z994,Z994⟩,Z1578,Z2395⟩,⟨⟨(R u106 Z460 106),(R Z3210 u122 122),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1200,Z4092,Z1200,Z1200⟩,Z1731,(R Z2567 u178 178)⟩,⟨⟨(R Z630 u69 69),Z3384,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1376,(R Z1903 u69 69),(R u120 Z2692 120)⟩,⟨⟨Z856,Z3933,Z856,Z856⟩,Z1480,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2845⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3096,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4031,Z1045,Z1045⟩,Z1615,Z2420⟩,⟨⟨Z506,Z3257,Z506,Z506⟩,⟨(R u121 Z1252 121),Z4123,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1775,Z2604⟩,⟨⟨Z682,Z3545,Z682,Z682⟩,Z1392,(R u7 Z1978 7),Z2750⟩,⟨⟨Z894,Z3951,Z894,Z894⟩,Z1511,(R (R Z2217 u108 108) u123 123),(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3124 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4050,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1634,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R Z551 u140 140),Z3294,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1303,Z4151,Z1303,Z1303⟩,Z1808,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1414,(R u120 Z2040 120),Z2785⟩,⟨⟨Z926,Z3973,Z926,Z926⟩,Z1531,Z2312,(R u57 Z2914 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2919 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z3978,Z935,Z935⟩,Z1537,Z2325⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3142 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,Z1639,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z556,(R u120 Z3299 120),Z556,Z556⟩,⟨(R Z1317 u122 122),Z4157,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1826,Z2650⟩,⟨⟨(R Z761 u48 48),Z3889,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1419,(R u120 Z2049 120),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2948 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z975 u148 148),Z3996,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1564,Z2365⟩,⟨⟨Z421,(R Z3183 u190 190),Z421,Z421⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1696,Z2537⟩,⟨⟨Z609,Z3321,Z609,Z609⟩,Z1356,Z1881,Z2681⟩,⟨⟨(R u65 Z826 65),Z3914,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1462,(R u121 Z2107 121),(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z190,Z3057,Z190,Z190⟩,⟨Z1002,Z4017,Z1002,Z1002⟩,Z1584,(R Z2404 u48 48)⟩,⟨⟨Z477,(R Z3233 u191 191),Z477,Z477⟩,⟨Z1216,Z4099,Z1216,Z1216⟩,Z1748,Z2580⟩,⟨⟨(R u6 Z651 6),Z3415,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1381,(R u70 Z1938 70),Z2704⟩,⟨⟨Z872,Z3938,Z872,Z872⟩,Z1487,Z2181,Z2858⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3104 u108 108) u122 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),Z4036,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1620,Z2427⟩,⟨⟨Z516,(R Z3263 u123 123),Z516,Z516⟩,⟨(R u121 Z1261 121),Z4130,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1784,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z706 7),Z3641,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1403,(R u71 Z1997 71),Z2760⟩,⟨⟨Z900,Z3956,Z900,Z900⟩,Z1517,Z2231,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,Z3982,Z945,Z945⟩,Z1544,Z2329⟩,⟨⟨(R u1 Z370 1),(R u121 Z3149 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z4062,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1661 u161 161),(R u57 Z2496 57)⟩,⟨⟨Z567,Z3303,Z567,Z567⟩,⟨(R Z1321 u122 122),Z4165,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1832,Z2657⟩,⟨⟨(R u112 Z772 112),Z3897,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1423,(R u57 Z2076 57),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2955 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z4003,Z981,Z981⟩,Z1569,(R u112 Z2369 112)⟩,⟨⟨Z448,Z3194,Z448,Z448⟩,⟨(R Z1186 u56 56),Z4083,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1720,Z2554⟩,⟨⟨Z616,Z3372,Z616,Z616⟩,Z1365,Z1889,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z834 65),Z3922,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1470,(R u106 Z2152 106),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3072,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z4022,Z1032,Z1032⟩,Z1607,(R u112 Z2412 112)⟩,⟨⟨Z484,Z3241,Z484,Z484⟩,⟨(R u57 Z1226 57),Z4104,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1754,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3488,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R u70 Z1946 70),Z2738⟩,⟨⟨Z878,Z3944,Z878,Z878⟩,Z1496,(R Z2194 u171 171),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z3111 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4042,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1624,(R u112 Z2465 112)⟩,⟨⟨Z525,Z3271,Z525,Z525⟩,⟨(R Z1291 u154 154),Z4135,(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1795,Z2627⟩,⟨⟨(R u71 Z720 71),Z3746,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1407,(R u71 Z2003 71),Z2771⟩,⟨⟨Z907,Z3962,Z907,Z907⟩,Z1522,(R (R Z2245 u42 42) u48 48),(R u120 Z2905 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2939 121),Z35,Z35⟩,⟨Z950,Z3986,Z950,Z950⟩,Z1549,(R u112 (R u106 Z2356 106) 112)⟩,⟨⟨(R u65 Z402 65),Z3169,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1142 71),Z4067,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1676 65),(R u121 Z2519 121)⟩,⟨⟨(R Z577 u108 108),(R u120 (R u112 Z3307 112) 120),(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1344 u155 155),(R Z1847 u108 108),Z2667⟩,⟨⟨(R u112 Z781 112),Z3904,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1427,(R u57 Z2083 57),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3003 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z985,Z4009,Z985,Z985⟩,Z1573,Z2382⟩,⟨⟨(R u106 Z454 106),(R Z3206 u122 122),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1194,Z4088,Z1194,Z1194⟩,Z1725,(R Z2564 u178 178)⟩,⟨⟨Z625,Z3378,Z625,Z625⟩,(R Z1373 u123 123),(R Z1900 u69 69),Z2689⟩,⟨⟨Z847,Z3928,Z847,Z847⟩,Z1477,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3076 u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z4027,Z1039,Z1039⟩,(R Z1612 u160 160),(R u112 Z2416 112)⟩,⟨⟨Z501,Z3251,Z501,Z501⟩,⟨(R u121 Z1246 121),Z4110,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1768,Z2594⟩,⟨⟨(R u70 Z676 70),Z3500,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u70 Z1951 70),Z2747⟩,⟨⟨Z886,Z3948,Z886,Z886⟩,Z1508,Z2209,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3118 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4047,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1628,(R u112 Z2475 112)⟩,⟨⟨Z535,Z3291,Z535,Z535⟩,⟨(R Z1295 u154 154),Z4147,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1799,Z2639⟩,⟨⟨(R u71 Z727 71),Z3823,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1411,(R (R Z2035 u48 48) u56 56),(R u120 Z2782 120)⟩,⟨⟨Z921,Z3968,Z921,Z921⟩,Z1528,(R Z2300 u173 173),(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z958,Z3990,Z958,Z958⟩,Z1555,(R u106 Z2360 106)⟩,⟨⟨(R u65 Z409 65),(R Z3179 u190 190),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1150 71),Z4072,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1684 65),(R u121 Z2528 121)⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,(R Z1348 u155 155),(R Z1851 u108 108),Z2677⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,(R u121 (R u106 Z2100 106) 121),Z2821⟩⟩,⟨⟨⟨Z163,(R u57 Z3013 57),Z163,Z163⟩,⟨Z998,Z4013,Z998,Z998⟩,Z1579,Z2396⟩,⟨⟨(R u106 Z463 106),Z3211,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u120 Z1202 120),Z4093,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u106 Z1733 106),Z2570⟩,⟨⟨(R Z632 u69 69),Z3385,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1377,(R Z1904 u69 69),Z2693⟩,⟨⟨Z858,Z3934,Z858,Z858⟩,Z1481,Z2170,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,Z1616,Z2421⟩,⟨⟨Z507,(R Z3258 u123 123),Z507,Z507⟩,⟨(R u121 Z1255 121),Z4125,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1777,Z2607⟩,⟨⟨Z686,Z3547,Z686,Z686⟩,Z1393,(R u71 Z1988 71),Z2751⟩,⟨⟨Z895,Z3952,Z895,Z895⟩,Z1512,(R (R Z2219 u108 108) u123 123),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3132 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4051,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1635,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R Z552 u140 140),(R u120 Z3295 120),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1306,Z4152,Z1306,Z1306⟩,Z1809,(R Z2645 u123 123)⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,Z1415,(R u112 Z2042 112),Z2786⟩,⟨⟨Z928,Z3974,Z928,Z928⟩,Z1532,Z2315,(R u57 Z2915 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453518 ok2453518)
