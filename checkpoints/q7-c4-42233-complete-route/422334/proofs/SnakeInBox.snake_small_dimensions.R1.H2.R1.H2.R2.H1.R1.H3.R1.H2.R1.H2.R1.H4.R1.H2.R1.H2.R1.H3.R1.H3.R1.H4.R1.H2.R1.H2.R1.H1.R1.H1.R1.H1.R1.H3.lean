import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1812795 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 3825655861) (lf 68725718556749) (lf 3375413)) (node (lf 1253401) (lf 1144019321196298414) (lf 15504007363) (lf 3449251)) (node (lf 12013854883) (lf 5436448837) (lf 140203907735759) (lf 117660227125306)) (node (lf 4228243495) (lf 972894631594852500) (lf 8255266875) (lf 4228243495))) (node (node (lf 1433759) (lf 12416622745) (lf 9298167940976811344076) (lf 3350935)) (node (lf 50031738740763) (lf 46734143692867) (lf 62129454243881) (lf 119856968712216)) (node (lf 127004935774371) (lf 7449862223) (lf 132507192074449) (lf 139651399532616)) (node (lf 132503030849709) (lf 999917328870719638) (lf 140203706269886) (lf 132503030849709))) (node (node (lf 29138736029715) (lf 4094124077) (lf 140202833862863) (lf 3359063)) (node (lf 14832378013) (lf 127008023044291) (lf 1071986469458690218) (lf 1376296)) (node (lf 89464347826477860678582280) (lf 132506252353743) (lf 1007667) (lf 138552827412566)) (node (lf 12550856883) (lf 14564384921) (lf 3326211) (lf 12550856883))) (node (node (lf 30238247673875) (lf 1135011022027194524) (lf 123710025179345) (lf 3457383)) (node (lf 8191210140627843104918) (lf 8560262142083443769540) (lf 1135037413930401964) (lf 138550545711156)) (node (lf 129205167055019) (lf 14430150867) (lf 7986798647) (lf 1966192)) (node (lf 828761849185206420) (lf 121510733439179) (lf 3326223) (lf 828761849185206420)))) (node (node (node (lf 13020446866) (lf 3825655833) (lf 139103322218715) (lf 3506485)) (node (lf 101715094462613) (lf 11806195463340117327904) (lf 1053968771877191842) (lf 3416479)) (node (lf 29139809902627) (lf 13758980293) (lf 140203773485231) (lf 128655343566906)) (node (lf 16040468655) (lf 52232641372183) (lf 139104127525053) (lf 16040468655))) (node (node (lf 1543675923) (lf 94905178124558541550665770) (lf 1826911) (lf 3547567)) (node (lf 120409073901723) (lf 112163609419970) (lf 132506789404841) (lf 128653061865496)) (node (lf 100617059360931) (lf 16040730831) (lf 1085498367919587504) (lf 1736788)) (node (lf 131953275011240) (lf 48934106603545) (lf 1040509) (lf 131953275011240))) (node (node (lf 46731190542357) (lf 68723570860077) (lf 140202699612367) (lf 3490135)) (node (lf 1302559) (lf 1035945575865442498) (lf 1941613) (lf 138549740404776)) (node (lf 8560118009301034123428) (lf 132506252353737) (lf 111830139851395718072385586) (lf 126458467762266)) (node (lf 6863008549520194945170) (lf 15101272265) (lf 3514795) (lf 6863008549520194945170))) (node (node (lf 47832447000599) (lf 8523341883) (lf 1013431976714764496) (lf 3441003)) (node (lf 6509830169) (lf 58829979623499) (lf 69826572574823) (lf 116560447045686)) (node (lf 3020251173) (lf 14430134419) (lf 1900728) (lf 131956831289446)) (node (lf 93696104730989123407855654) (lf 999920078253867162) (lf 3375385) (lf 93696104730989123407855654)))) (node (node (node (lf 11275534473) (lf 31339638497305) (lf 121510733455517) (lf 3424567)) (node (lf 119309428007061) (lf 15235326147) (lf 108203214755541699262988326) (lf 3441023)) (node (lf 98967322140834) (lf 14832771277) (lf 9372026984762366017710) (lf 117661166649416)) (node (lf 12819226791) (lf 103367511432038939215052822) (lf 139104060407996) (lf 12819226791))) (node (node (lf 12013707411) (lf 103916399583387) (lf 52232909938767) (lf 3490121)) (node (lf 1286173) (lf 47833655337027) (lf 16175145129) (lf 98967321215016)) (node (lf 819750800968704162) (lf 14966972615) (lf 1085497268139327664) (lf 138552693194836)) (node (lf 3557187603) (lf 53332287332425) (lf 8389533793) (lf 3557187603))) (node (node (lf 117110136283283) (lf 103916399665325) (lf 9371954918371161194702) (lf 3440987)) (node (lf 12819112095) (lf 99135754527527676485877768) (lf 68726792478765) (lf 109963242962996)) (node (lf 58827831894059) (lf 5839167571) (lf 15168323762) (lf 139652607492186)) (node (lf 93091568007182266614972436) (lf 8265118743802991411352) (lf 3227913) (lf 93091568007182266614972436))) (node (node (lf 100615985504407) (lf 105015911309487) (lf 1013430876934635680) (lf 3482023)) (node (lf 88521290514584) (lf 129207314784459) (lf 110621361578709332567638062) (lf 1490998)) (node (lf 11879686309) (lf 1744981) (lf 15571026104) (lf 138554169589866)) (node (lf 101717107957911) (lf 1810525) (lf 3162395) (lf 101717107957911)))) (node (node (node (lf 1679517) (lf 12416639157) (lf 139103322218701) (lf 3359035)) (node (lf 7969822186296669536392) (lf 14161633475) (lf 1071984270166769830) (lf 102264782405656)) (node (lf 56628003282983) (lf 15906611405) (lf 1974385) (lf 126457259802696)) (node (lf 3288719401) (lf 999917878962176198) (lf 140203773386943) (lf 3288719401))) (node (node (lf 12013756563) (lf 846779546229620890) (lf 123710025195727) (lf 3391829)) (node (lf 12684861595) (lf 56630687948871) (lf 109412288176133265261609002) (lf 116559507521576)) (node (lf 1035927981531652258) (lf 53331750395977) (lf 958547) (lf 1753174)) (node (lf 12282405043) (lf 123709622509781) (lf 3162371) (lf 12282405043))) (node (node (lf 810733705035423890) (lf 139100906021021) (lf 9371950412022486253726) (lf 3514795)) (node (lf 14966579355) (lf 128107668906183) (lf 139104127639725) (lf 123157382692916)) (node (lf 102815948431523) (lf 6107619411) (lf 8523800679) (lf 138553498501216)) (node (lf 103916265447573) (lf 104575551798932480008470554) (lf 3326221) (lf 103916265447573))) (node (node (lf 819742003801809042) (lf 140200551866527) (lf 6913024035) (lf 3473779)) (node (lf 11208532131) (lf 981897982156300482) (lf 132507192090799) (lf 138550679928886)) (node (lf 15906218149) (lf 102762974708232082422267924) (lf 8523833451) (lf 139654889193596)) (node (lf 855785096552530070) (lf 68725718605909) (lf 3457321) (lf 855785096552530070))))) (node (node (node (node (lf 1335443) (lf 31339772813353) (lf 105181121531399715726917660) (lf 3391797)) (node (lf 84628054252200188107210772) (lf 1144019321196298398) (lf 15504007331) (lf 3187075)) (node (lf 12013887651) (lf 6241787981) (lf 140203907735727) (lf 119859250413626)) (node (lf 11879702699) (lf 990909030104334484) (lf 8255135803) (lf 11879702699))) (node (node (lf 1695903) (lf 12416524441) (lf 8265136760400524181660) (lf 3408193)) (node (lf 50031738707987) (lf 46734412128323) (lf 57731273269289) (lf 123155503644696)) (node (lf 100617059377319) (lf 14027448523) (lf 132507057856721) (lf 117661971955796)) (node (lf 132503030849705) (lf 1777753) (lf 140203706269886) (lf 132503030849705))) (node (node (lf 46730922074131) (lf 8389107771) (lf 140202833862815) (lf 3408215)) (node (lf 12684861589) (lf 127008023109831) (lf 1071986469458493610) (lf 126455112319016)) (node (lf 89464347826477860678565896) (lf 123709085556937) (lf 811091) (lf 139652339056726)) (node (lf 12282388627) (lf 15101272277) (lf 3350935) (lf 12282388627))) (node (node (lf 47830433718291) (lf 1564735) (lf 123710025179297) (lf 3506535)) (node (lf 1318945) (lf 8560226109437932765320) (lf 1957999) (lf 139650057355316)) (node (lf 129205167022243) (lf 14698586323) (lf 7986667575) (lf 2064508)) (node (lf 846776247694688404) (lf 122610245066907) (lf 3490067) (lf 846776247694688404)))) (node (node (node (lf 40134926082057) (lf 31339772715033) (lf 123709890977949) (lf 3522869)) (node (lf 101715631349911) (lf 5033730115) (lf 1892455) (lf 3359103)) (node (lf 29140078370853) (lf 14832738507) (lf 140203773452495) (lf 138550948364346)) (node (lf 11745452199) (lf 103367511432038939215151174) (lf 16980476124) (lf 11745452199))) (node (node (lf 82814444134824463330082835) (lf 94905178124558541550665754) (lf 53332690034775) (lf 3342661)) (node (lf 120409073868947) (lf 116561924366530) (lf 15638257865) (lf 131951596797976)) (node (lf 127005338427555) (lf 13893198023) (lf 8892402629997261095088) (lf 126458065109076)) (node (lf 1466419) (lf 53332287348809) (lf 8523751521) (lf 1466419))) (node (node (lf 46732801155093) (lf 4094074925) (lf 140202699612319) (lf 3539287)) (node (lf 86441664369572614550798358) (lf 1646665) (lf 62129722712141) (lf 139649252048936)) (node (lf 8560081976655523119240) (lf 1008921229322191048) (lf 1859795) (lf 128657491050586)) (node (lf 1482805) (lf 123709622395033) (lf 3547567) (lf 1482805))) (node (node (lf 47832446984211) (lf 4228309023) (lf 1013431976714764448) (lf 3457387)) (node (lf 10625756950164884652056) (lf 58829979639883) (lf 62129856897103) (lf 117659958689846)) (node (lf 11611234469) (lf 14698569923) (lf 1769656) (lf 138553901154406)) (node (lf 93696104730989123407855638) (lf 999920078253801626) (lf 3408153) (lf 93696104730989123407855638)))) (node (node (node (lf 13423149193) (lf 3825541145) (lf 139103053766861) (lf 3473719)) (node (lf 101715631349897) (lf 13624729795) (lf 1071984270166999238) (lf 92369177608216)) (node (lf 98967590600869) (lf 15906513101) (lf 8855513644349823500462) (lf 119860189937736)) (node (lf 16040452263) (lf 122610110881991) (lf 139104060407996) (lf 16040452263))) (node (node (lf 14161191059) (lf 855787295844221098) (lf 69825364451415) (lf 3244369)) (node (lf 6241361947) (lf 47834058006599) (lf 15638012073) (lf 100066832859176)) (node (lf 1035923583082487970) (lf 16040714439) (lf 974965) (lf 139652204838996)) (node (lf 3959873587) (lf 53332287332377) (lf 1024113) (lf 3959873587))) (node (node (lf 99516339658901) (lf 103916399665309) (lf 8265145767599913156766) (lf 3342685)) (node (lf 14966595743) (lf 128106595147973) (lf 139104396091627) (lf 116560312827956)) (node (lf 58827831861283) (lf 6107603027) (lf 8389566549) (lf 1835104)) (node (lf 103916265447603) (lf 1794139) (lf 3178765) (lf 103916265447603))) (node (node (lf 118209782161559) (lf 105015911309471) (lf 1859683) (lf 3359091)) (node (lf 123156108116120) (lf 120410416439491) (lf 132507192090855) (lf 126456051843126)) (node (lf 12685025453) (lf 102762974726248130400632900) (lf 8523849851) (lf 139653681234026)) (node (lf 105015777091751) (lf 53332555817045) (lf 3408159) (lf 105015777091751)))) (node (node (node (lf 1679533) (lf 12416639145) (lf 139103322218653) (lf 3391803)) (node (lf 7969822190145161560200) (lf 15235375299) (lf 1071983720075411622) (lf 109961363914776)) (node (lf 56628540153895) (lf 1695823) (lf 132507192107241) (lf 128656283091016)) (node (lf 3288703017) (lf 999917878962176150) (lf 17114710238) (lf 3288703017))) (node (node (lf 14161240211) (lf 855786745484361882) (lf 140202833862875) (lf 3424597)) (node (lf 14832345243) (lf 127007083520195) (lf 131407546245323) (lf 117659019165736)) (node (lf 1384489) (lf 12396716465226540220488) (lf 958515) (lf 126458199326806)) (node (lf 12550840499) (lf 14564384981) (lf 3195139) (lf 12550840499))) (node (node (lf 954848893111279762) (lf 139100905971885) (lf 1843297) (lf 3342691)) (node (lf 12819095703) (lf 128107132035269) (lf 139104396091597) (lf 1474612)) (node (lf 129204227498147) (lf 5839151171) (lf 8523800663) (lf 139653010145376)) (node (lf 101716973625493) (lf 104576584825608357357961242) (lf 3162383) (lf 101716973625493))) (node (node (lf 963857191877664914) (lf 140200551833775) (lf 7181459523) (lf 3506547)) (node (lf 11476967587) (lf 1053955576194228418) (lf 140203907735783) (lf 139650191573046)) (node (lf 15906349229) (lf 102762974726248130400518164) (lf 8523833435) (lf 15906349229)) (node (lf 828762948696850582) (lf 51133398294557) (lf 3522857) (lf 828762948696850582))))) (node (node (node (node (lf 1597587) (lf 31339772813337) (lf 123709890978005) (lf 3424565)) (node (lf 84628054252200188107210760) (lf 1144019320927797406) (lf 15772442819) (lf 3219847)) (node (lf 8338730055520019054755) (lf 6241755205) (lf 140203773485287) (lf 123157785346106)) (node (lf 11879702695) (lf 990910679573102740) (lf 2072701) (lf 11879702695))) (node (node (lf 1695919) (lf 833265998702641304) (lf 9298167940976811344028) (lf 3440961)) (node (lf 10404224882845128286226) (lf 46734412161093) (lf 62129453998121) (lf 1245208)) (node (lf 127005338443943) (lf 14027448519) (lf 132506789224625) (lf 119860995244116)) (node (lf 132503030833321) (lf 53332287348821) (lf 8523849841) (lf 132503030833321))) (node (node (lf 46732801122323) (lf 33539064504349) (lf 122610245099727) (lf 3424599)) (node (lf 14832345237) (lf 963883583378350274) (lf 1062978719843958954) (lf 128654135607336)) (node (lf 128104447402149) (lf 132505178579145) (lf 811059) (lf 123159932829786)) (node (lf 12550824099) (lf 14564368585) (lf 3416479) (lf 12550824099))) (node (node (lf 30238650343447) (lf 4228341815) (lf 123709890961617) (lf 3539303)) (node (lf 2214846489) (lf 8560262142083443769480) (lf 62129856929895) (lf 102266795671606)) (node (lf 1053937981860438178) (lf 14698602707) (lf 15638143161) (lf 2080894)) (node (lf 846777897163456660) (lf 122610245001371) (lf 3178773) (lf 846777897163456660)))) (node (node (node (lf 145140367032329) (lf 3825639465) (lf 121510733455565) (lf 3359031)) (node (lf 119309428007063) (lf 13356277955) (lf 108203214782563847118798918) (lf 3383707)) (node (lf 99517413531813) (lf 15906480331) (lf 140203773452463) (lf 139650460008506)) (node (lf 12819226795) (lf 103367511432038939215151126) (lf 16980476092) (lf 12819226795))) (node (node (lf 10134659219) (lf 105016045559963) (lf 69825498701915) (lf 3408201)) (node (lf 837756402579759250) (lf 116561924391109) (lf 15638257833) (lf 138548666662936)) (node (lf 127005875298467) (lf 14966972619) (lf 1085498367919390896) (lf 128657088397396)) (node (lf 3691421747) (lf 53332287348761) (lf 1040497) (lf 3691421747))) (node (node (lf 46732801187861) (lf 4094074909) (lf 140202699579599) (lf 3359067)) (node (lf 10805829787) (lf 99135754527527676485877828) (lf 62129722712109) (lf 100067638165556)) (node (lf 1400875) (lf 1080978823360118984) (lf 1859763) (lf 131956025983066)) (node (lf 93091568025198314593337380) (lf 15101272217) (lf 3383707) (lf 93091568025198314593337380))) (node (node (lf 47832447049751) (lf 8523341879) (lf 1013431976714698912) (lf 3162479)) (node (lf 123705863954585) (lf 58829979607107) (lf 69826438324327) (lf 119858981978166)) (node (lf 12684992683) (lf 14698569875) (lf 15571026104) (lf 139653412798566)) (node (lf 93696104703966975552176150) (lf 990912328639266970) (lf 3490073) (lf 93696104703966975552176150)))) (node (node (node (lf 147339658756124) (lf 101717107974313) (lf 139103053766813) (lf 3506487)) (node (lf 6789122479188201341064) (lf 14161600707) (lf 1071984270166999206) (lf 98966247473176)) (node (lf 1368103) (lf 14832738501) (lf 9372026984762365821102) (lf 123158724870216)) (node (lf 16040583343) (lf 122609976631447) (lf 2089087) (lf 16040583343))) (node (node (lf 10403111059) (lf 855787295844221082) (lf 52232909938719) (lf 3342673)) (node (lf 10805813403) (lf 56630687899719) (lf 1080992019110232232) (lf 102265856147496)) (node (lf 1035927981128999074) (lf 16040845519) (lf 1007733) (lf 119861129461846)) (node (lf 3959840803) (lf 48933972287513) (lf 1024097) (lf 3959840803))) (node (node (lf 117108525703317) (lf 139100906021045) (lf 9371954918371161194654) (lf 3408225)) (node (lf 10671579287) (lf 119311039013063) (lf 132507057873069) (lf 117659824472116)) (node (lf 10994736874783114616866) (lf 5704933443) (lf 8389566517) (lf 126458870415456)) (node (lf 101716973740197) (lf 52232909840411) (lf 3195149) (lf 101716973740197))) (node (node (lf 118209782145171) (lf 140200551866551) (lf 7181492323) (lf 3391859)) (node (lf 2885984291) (lf 129207314800843) (lf 140203907735787) (lf 128655075131446)) (node (lf 15906250925) (lf 102762089264516544363790356) (lf 8389615723) (lf 138554572243056)) (node (lf 105015777091735) (lf 53332555816989) (lf 3211553) (lf 105015777091735)))) (node (node (node (lf 13691617436) (lf 12416639129) (lf 139103053717709) (lf 3440955)) (node (lf 1269787) (lf 8338874188302428700867) (lf 1908841) (lf 116558433779736)) (node (lf 56628540137507) (lf 5436465227) (lf 132507192107217) (lf 131954818023496)) (node (lf 7583703081) (lf 972895731106496662) (lf 17114710206) (lf 7583703081))) (node (node (lf 7748434236364146507923) (lf 1548349) (lf 123710025195679) (lf 3490133)) (node (lf 10805813397) (lf 118211393151171) (lf 129207851638955) (lf 119858042454056)) (node (lf 22542605918217) (lf 12396716473473078771788) (lf 1007715) (lf 128657222615126)) (node (lf 12148170915) (lf 15101272279) (lf 3219847) (lf 12148170915))) (node (node (lf 954862087519248530) (lf 139100905971869) (lf 106389051217826615441096736) (lf 3359079)) (node (lf 14966579351) (lf 128107668971721) (lf 139104396091565) (lf 128654940913716)) (node (lf 129205167038635) (lf 5839151123) (lf 8523800631) (lf 1884262)) (node (lf 846777897163571364) (lf 122610379350219) (lf 3211535) (lf 846777897163571364))) (node (node (lf 963870386017198226) (lf 140200551833759) (lf 13060772241828601151522) (lf 3539315)) (node (lf 15235063971) (lf 1053962173398221003) (lf 132507192058063) (lf 109963645616186)) (node (lf 8707709976289488486564) (lf 990910679573217476) (lf 8523833403) (lf 8707709976289488486564)) (node (lf 855784546461073558) (lf 68725718605901) (lf 3244331) (lf 855784546461073558))))) (node (node (node (node (lf 1597603) (lf 3825655849) (lf 123709890977997) (lf 3473717)) (node (lf 84628054252200188107194376) (lf 4228259873) (lf 15772442787) (lf 3391869)) (node (lf 1351717) (lf 14027432139) (lf 140203773485263) (lf 1523770)) (node (lf 12819243183) (lf 1761367) (lf 114852565098911132447113276) (lf 12819243183))) (node (node (lf 13825851550) (lf 1531963) (lf 9298167940976408625308) (lf 3522881)) (node (lf 120409073885339) (lf 1459208065542299714) (lf 16175145191) (lf 126454038577176)) (node (lf 127005875314855) (lf 14966989007) (lf 1085498367919587536) (lf 123159530176596)) (node (lf 97318457409704) (lf 48934106603593) (lf 8523849825) (lf 97318457409704))) (node (node (lf 29139004497941) (lf 68723570860085) (lf 140202699612375) (lf 3473751)) (node (lf 14832607389) (lf 1035941177416278210) (lf 1071985919098699946) (lf 131952670539816)) (node (lf 101716705222793) (lf 132506252353741) (lf 679987) (lf 1785946)) (node (lf 12550824083) (lf 14564368537) (lf 3482023) (lf 12550824083))) (node (node (lf 47830836387863) (lf 4228341791) (lf 123709890961569) (lf 3391851)) (node (lf 2214830105) (lf 8560262142083443753096) (lf 69826572574827) (lf 109963377180726)) (node (lf 1053944579064430763) (lf 14430134467) (lf 1900760) (lf 128658296356966)) (node (lf 1499191) (lf 999920078253867210) (lf 3277079) (lf 1499191)))) (node (node (node (lf 110512261243017) (lf 3825639449) (lf 139103053766869) (lf 3408183)) (node (lf 101715631349909) (lf 13624713411) (lf 108203214782563847118798886) (lf 3408255)) (node (lf 94569275629730) (lf 14027432133) (lf 9372026984762366017742) (lf 116561655005256)) (node (lf 16040452267) (lf 103367511405016791359471638) (lf 16980345020) (lf 16040452267))) (node (node (lf 10403094675) (lf 103916399648923) (lf 69825498701911) (lf 3457353)) (node (lf 981871590655615122) (lf 1630279) (lf 16175145161) (lf 139648178307096)) (node (lf 127005875364007) (lf 16040714443) (lf 1085498367650955440) (lf 131955623329876)) (node (lf 3959857203) (lf 48934106505241) (lf 1040481) (lf 3959857203))) (node (node (lf 10182836931263069331474) (lf 8389107765) (lf 140202699579551) (lf 3391835)) (node (lf 10805829783) (lf 99135754527523827993837576) (lf 68726792478797) (lf 102266661453876)) (node (lf 58827831877675) (lf 1728595) (lf 1728691) (lf 138553095848026)) (node (lf 93091568025198314593337364) (lf 14564270233) (lf 3178761) (lf 93091568025198314593337364))) (node (node (lf 10256632915856673923090) (lf 69823216705591) (lf 1013431976446263456) (lf 3285391)) (node (lf 123705863938201) (lf 120410282221763) (lf 61030076833839) (lf 123157516910646)) (node (lf 15906218155) (lf 8043744303020015894674) (lf 15571026104) (lf 131957099724906)) (node (lf 93696104730989123407757334) (lf 999919527894007962) (lf 3522841) (lf 93696104730989123407757334)))) (node (node (node (lf 1417373) (lf 101717107974297) (lf 139103322218709) (lf 3522871)) (node (lf 7969714099905612644488) (lf 15235342531) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 56627600613411) (lf 15906480325) (lf 9372022478413690945710) (lf 1638472)) (node (lf 8781505959783715651750) (lf 122609976533143) (lf 115457101795695841518534718) (lf 8781505959783715651750))) (node (node (lf 14161207443) (lf 855787295844155546) (lf 123710025195735) (lf 3375445)) (node (lf 10537361557) (lf 56630687883331) (lf 109412288176133265261609034) (lf 109962437656616)) (node (lf 1035927981531660455) (lf 53331750412361) (lf 958563) (lf 123159664394326)) (node (lf 3959840787) (lf 53332287234073) (lf 925793) (lf 3959840787))) (node (node (lf 117110136316053) (lf 139100906021037) (lf 9371954918370892693662) (lf 3440993)) (node (lf 12819095707) (lf 128107132035271) (lf 139104127639757) (lf 119858847760436)) (node (lf 102816082665643) (lf 5704933395) (lf 7852433461) (lf 131956428636256)) (node (lf 103916265447589) (lf 104576584825608357357961290) (lf 3244301) (lf 103916265447589))) (node (node (lf 118209782210711) (lf 140200551866543) (lf 6913024067) (lf 3424627)) (node (lf 6644129827) (lf 129207314768067) (lf 132507192090831) (lf 131953610063926)) (node (lf 12684992677) (lf 102762974726248130400632852) (lf 8389615675) (lf 139654083887216)) (node (lf 855785096552530086) (lf 51133398294605) (lf 3375401) (lf 855785096552530086)))) (node (node (node (lf 148439304618014) (lf 12416622761) (lf 139103053717661) (lf 3522875)) (node (lf 50031738724379) (lf 1613893) (lf 62129454243913) (lf 117657945423896)) (node (lf 56628540203047) (lf 7449731147) (lf 132507192107185) (lf 138551887888456)) (node (lf 11216124826914795126824) (lf 999917878962077846) (lf 17114579134) (lf 11216124826914795126824))) (node (node (lf 1220629) (lf 4094124085) (lf 140202833862871) (lf 3539285)) (node (lf 12684894365) (lf 127007486173379) (lf 1071986469458690250) (lf 123156577386536)) (node (lf 89464347826474012186542088) (lf 132505178595529) (lf 1007699) (lf 131955757547606)) (node (lf 12148170899) (lf 14564384969) (lf 3227907) (lf 12148170899))) (node (node (lf 1237015) (lf 851282596235411612) (lf 123710025212121) (lf 3408231)) (node (lf 14966841503) (lf 119311039013001) (lf 1080994218401956012) (lf 131953475846196)) (node (lf 102816082649251) (lf 6107586627) (lf 7986798679) (lf 1917034)) (node (lf 846777897163571348) (lf 122610379350171) (lf 3260687) (lf 846777897163571348))) (node (node (lf 963870386419851410) (lf 860289795624386718) (lf 15772475619) (lf 3252619)) (node (lf 11476983971) (lf 5436448843) (lf 132507192058031) (lf 116560715481146)) (node (lf 1433647) (lf 990910679573217428) (lf 8255266907) (lf 1433647)) (node (lf 1515577) (lf 53332555767837) (lf 3211569) (lf 1515577))))))
set_option maxRecDepth 524288 in
private def p1812795 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f84253859d089e0e4c3f184988f7b216c26984f50b1a16743d687bc90d7140c431c2770b39216e22687aa8347068c281852e907316142c684d30fc2159c258851b0b361674223844d089e2024013826304f620e23dcc3bf0be116163de85030a0213d42c287b9088e0d94209859f004e035c06d83ef07421f5e14982fa8f73161406387bd0a02140c27d87b90036009c227859f01a2036c16b87b708451ee62c280c70396097a337c44f004d16163de85010a061f5c2c2858b02f6136c28d866f0ad2159c0ff83c110b6218c3dc486584fa167a42dc44706ca0fa405c801c8faf06bc0d688648f73161442d84f509f608f4378875d0e8e1a943af8561009611d43dc87d7039d219e28e88668f7b166c2ce843f089a113c43585690ace0f041df87bd043609fc0c3886f8a5214bc26d834a8f7b072c3de822490d716742cd844d089e10fc22384a7095e12c443487bd04c609fc0c3852d0b12134c42e886b1073179c41c886d835e06b437248398eba1d7c39486f10e8e1b042b0811b08ea1ee4100883890d70d841dd837e90d3148c433c34b0622162a432c86510c3009c3d6886090cb1b94431c02704fa2186227859e909321241d04837800a001c423429987d20fac14c82fa8d0b02e41f646838ac61a1441b88308bb71a0c2ed485f851e0bea42ec0c30fb5216e337850309ea13ec3ae875f0e5211d42c5851b0fb6159c12c80b907460eec1e283c30e0e1ce438b87530b0206bc2af82b510ba206c1a783590e8e1e641f4481b8a9220dc1c5466f89f6138c29985370a7214ec3b1858b0b1e146c42d85570eba19bc39485670ad21f6c1e383c507860e8c0ff825901721a9438b87530e0e0ad442e838b109a192425186590d82185410d881b0de12176214842b10161d1a42dc58f0b1621662f086da8cdf1ce43b1858b0b1e146c3ed856704ba0eec336c6db0bcf155c39445df8d0619b2037c01f00de177c33785e6909b157c42648578f4a07a242ac1ad0f3918ee340863a90a707042a846178c52185a25ec4bd0475214601c80ac909f13ec2cd484d87161234425c7a30c8d21261638005000e0a5c423c1c90aa11f261b083988c7b18f43e481ce908b01a4104883104da20ec0f5436f8006001c1b747a983d61ea40f44627800a02ac3134843837608d2420c4e508ea123232ec1ad03991836306865d03d2123c13184e30b3912262448550907f0f043fb41d18096074241ec11b091d171608d8549091e171433a46118d02184241dc6490cb21852048c091011a00f241cc1e90cea1a2430744898006001424448378c861a2433a47f18fe22092418c563106120d60ce81409067155c408483180d20e32416c82d039d20be1a88372905b1904300482b86da02b2414c21b03f5209e10f8568904b0d441bb4823825a125a410c4090b1d189e17d83ee8b97172c313481f836607aa40ec4ed091d206e034826503d5206625385688bd3183434685e88d0b16040d98548808f039c02380828b771a142dd45bd8b7a007a40bc06903d920560d681ea9027011c0e747d980961f622e9c5d3002920461a8880f80960dda406c2b507150bb602581ce82a7053c0a983db07ae027c05182ed05d216e2405c36307d120262c7858d083e1f6a3fcc4ff02561252161c2c30ff1138618c801d08361382403c493092e13fc09848058ea6200e1de873890030c5415547ff89fe14ba3c5c4150f151ff619783230a5d0cfe280833f0a5d0f2e1e5846e8f6b13fc3da47fb834614ba317c6710c5d1fe627e84928fef08842b547f5844215a23f9c4f50b35191634086448fe31e4c1c546418d1a19022f0c25d04b617822fbc2b50919178626d801c8b87007c2e185e0827f17dc09f47ef851a0b1a3f6c0ab047517ee2e585fa8fb7136c3ed47eb838209d411a47e9866614ba3f3c44d0fcb142c2cd47cd8b3a1f342cf47e38322009a3f0c4a70acd1f7e2ab87b88fbb08642b546038d12180a3edc4dd003917b632c85ec8be312bc2b3437b8d0617c21bac3750a720dea3ecc35106f1181e0dc821903f117e6303813f0b8f171c2fc47d78c021a3433947d589f61672343c6890d0d1f4e1de856685af0ef421f846f07360e7c1b383250ace0b5c16347d18f0618022e2c5c50cbd1f3e1b083b9087e0e6a305c5cb0c151f362278503004d17262e4863c8f9718f43e4c6590c1118e634486388d171a343454619888e0e822e6c5cd0c3118c62e4863086430ae41c5832109191f1e1c587c58b2e1f0e32286810d211f062af835908620ae41c547bf84fa1ef613d80268f7706e410c81fa8f7315fc1a985488f630c2c3d847b786c20eec1cd47b386661eca090c121095a125a3dac4fd004d1ece0ca80268f630c342c547af82ae08da3d6c27904ee009a3d5c5010b351ea6036806b0f411e9e0f4848f0f4b184c3d1c6710cc11e8608e811f0eff1dfc000479f81560fa23cec06903d51e6e08d81e88f271e4c320479988961e5e22480268f2b171431c83768f27173431b479187da1e3e1b6878d86d600223c5c41300391e2612c84d68f0f096412b801c8bbb07140e380088bab1304263817b061a0072178c2f1003916f62ee80150b7a17523c2c4e5091d16e600080150b721a0c2e947838d1a183226bc4d909ae00723c0c55f09191dfe00f85bb0d0a17723bec5dd003d1dee1b383690011) (q (ReplayFast.packedGroup 6 0xad423a85c6905b155c1a883a9009620b4418432187520c82454c5630f39203625582c48f270e941a888310f26203a231c32d07d903ce07980f108c603442cf47818abe20322e3c4e50f010a1e08d847703da01ac2df4141823601a42af82b50946002c22786470c96171c2f786170282021414381ee85cf12bc17348a784b6097400e48a384ae096445148a58c2e1522451c41f003a0c5c2c548a1851e103c2c7858b04ae096418b801c86f30d441d4804b0c7a0de244fc28d059122761a48470908708d40b6823a9047210c11c818d1045224620b858b0b1e05ec448801d0626034e234847101a603c2448c0bf0186224243ac47f10e9226e10c81f68f97155c12383f9039e1f2c1bb489981aa01e21adc481090600220c0c1eb030207b2158c35b05620e3a0d8c0410362073a3c2c4750f09225e1ce83310fdd22562918470912710cc39c43db86a60f6a176c20f05d9224620b838508e211ac193830f0ace0b6c1a6488f82f6097a166c2a50599223620b836106fd222e1a981af008a028c015488988ea04fa443c11b0cf9221610882ec85a70a3416982a8866f0cdc1f3481386da070c2a843f587ea027c1ed433781b20fb2122c1af048a204a159c33705660b42084c1090b711dfe1b283c10efd1df63d185d68547007c151877c86af012404342a38ba60a8c2dd435586aa0d5c2dd48838afa1d92440c3510e8521fe13286fa8337007c0cd85d2904b18f4412487d87822122151c35505460dca43dc3cf103921e61aa847b0bc521de1a8838c8d0b06bc1228677809a073a306c58f0b1618341f4461389ae1632147c40f0b1e162c0bd83630c260a3c061801d0f620fb40178676851f05ec1b1840f06fe0e0c1e2831705520074147868490eb13cc249480f8766203a439c42d0e8d21c61dd85668eff01cc1cd435f86be04fa08bc119022e1dfa33cc11b0cf121be30e865102a608a2211c0c7084521a64348727074e1c52434c3a507561c3a433c2b51099217e19982c490b3129c3ae4857878e212610e856a908b028c2dc481d8956159a315c7530e7210ac3a342a7854e0004315468d8eca156c39c4689843a15a2340c6d708561b5233fc67f0d021d1421987368d0310b421787348cff1d6c3a1842b0ea119f60d981e88913058c244467b8256126a33cc4750ab2207233bc0d901591156010845688a3115401184508ce7037403d45418a7e15041c6883b03d9196e35080690dd919661c080c506f9014600181bf00a1193e378821d0d490146028862183c2077c0bb810e802b188400a40018c4200022dfc67f0b7d174633f85d08bc71a042f1413f8d1204fa326c6890c9d186e344861a8bb31a342ec46298d1a193230fc6290c3d17be31485ee8057196401546498cb219222a4c67d0a9117ce33d85488bc719dc2a445d98ce615222ebc6790a9111f632d847c819717cc065402b8bc600aa00ac5d9002917062eb80148003170400045bf8b7e00023d4c5610f51054e2c08152891b157c24643218ac6211201dc55f064100e601c803a8c4f0db4313444f8ac6113a023c20f008d1fe624187f88243120c09043098612217a41cc0c7084e098600d82608ce30cd4193852e8cd714a419485308ccf19c4335400f801e026a302c6810c09176e3448666803f176c00f482382de05923efc43f0b3d1f5e29483130a5d16ee2dd80008ae30f3c2b847cd80d21a723d3c3650aa112363d3848c8f7b0d6439247a78a860e3a244c23b046602e42ea403b80761222137c1b304de08aa3bdc77b0aba158c3a1477b8dd6156c37d46758eda156c39d46618032005c26f461386c6103c2c7880b0c1b0f9c0bd80b90f620072141c0db01be1eda140c28300420a022c2c4831045113e03483af071d107e20f841d00390d9e20c841b00390b5e00c801b04bd09060f081dd0186016a0e9c3130695059e10381b304ca07a209bc4b1104d02c642d87cd10b61ee409b8503030e166c21f886f096204dc0c385030b3610fc42d87b910de10a413d817f0f5a098c3de858510e202c209fc6750a9102c624e88690e8e1bc43ae87070d8214b43ed81b3040e158408d858309a6216405881e90ebe163c404860f0c2611d41f887290d1219c41a9861b0c9e19841ed815307ae123c0508229063e0ba412085bc826f216c3d682630b0a21c43dc8027089e09f406880db0b361fcc16b84e310ce074c1b382c7073e0f043ef8137093a1bc43ae875f0e0e1a9436082130366158408d84750f4d04de43885850fbe04dc2a7854b10b6009c22787f30f7215a40ff82250fae1374378875d0e2e1d7c38386a50d82059c3bd81b30ac2046c00584750946041430681070d1a04fa3efc4b10ad2087c36d47d78b1a14c412d81a683a7113c2cd84e301b61fcc13e885b0f5a098c43887b910920e6c1d083c1055e0b1c14b855103561f7c2c681d30ad212c435286c104261f5a3efc4e30a3615a40ff821f0faf1bc43ae87170ebe1b042b084750946046c42b848c8f7b216c22383650b3e166c3f98503004e035c06d83e907de0e8420987d68b0b21c442d87b90396161422383650b3e166c3d68503004e09f406d88488b0b216c3e688710f7a216c3d688390b0a0e8c1dd83c10b1e0fc43ae87470ebe1c1c2f387290d4a0d4c23a81af00960ddc31b868d0ce61f7c2b087bf0de121c642d84fb109e) (ReplayFast.packedGroup 6 0x1db415a835108ea1394426497f837207840fd497d835e08fc115497b804a09fa498c9310ec525e63b189778b521d92184c30907cd0e463b087170de21d7c3ae873907221a924bac439004d25ce1d8873692e31e3c1f680ab00111e1608d878492df25bc2be85790e1125be38685810ee5258e017896292db187c2a4430f85b60c3c156496b849e1b6a4b3c9670df615843b6439180d20e424a9c393058904160e2819102be04122d2c279004d15d63b287630b4a254a2b9c5750ae525a60ca818d098115ce2b9877892cf15642ae86f29297252c3b1496581be035c1f54963816e02b22d3c7630eca169c3a9410182021542247c475091d258639783510e7d257e39684750e55254638083510dfd19d64a886750e8515ce2b985790ee125763af84ed0eb9256e10f81dc92b3120c2a849578ed20ad438e46758ab219d24aac75f08ea1d724a9c5a90eed15d62b985750ee525462af8674929f1d8c4a6c5b30ec1252e2a98728929325244a5869d075a1c9a4a5c3a507521a8a4a4c7370e460ecc34f4845908a158c2b0873a908b1bac2af86f289df0464277848e83ef11d40fb425b84b613742c6446386c6118c18483ec905f20bc1b983530e690f2e1a483ca8b47027c42241c38386009c09785a2928f0fcc40749458a06167232cc27d004d01661c0865900b1250e1608008928309c4139802686af0c2c17e40e781ce0d5a49fc52f0a4e05d40d341238372085409145898482016c192c017021d0c0e19282c4859b0c0c16641df90d61674280802680a716240ef80530fb50bc61f483e7014e0bc249ec7f50fee0f3c25a4011843a086c008493b87761f2249bc4170b1d1c0e2c0857f0e05178640485e1126d24e61e285f0926f16342c5841d114d24d62c785e10b15217e24a885f092d24ce286859c9263155436d44f789ee13e401340af847208cc06b80ae8823134c261440d8822103400e492f86b210ac3c0492d914e16340bc81e29257167441681fc925311ac237831106990da621f87df0b3609e43d98399073e0da403c41e582f605e40f2461989ae130201ac32f06ca0fbc30c83e7017600d2493c02d00f124960c981309247104c20a88a70c25097612e858a9097046c251849087230ad41d7855f0b8e212c1c8492186560a4c17c45a380ea07f206ac50d0b4500d606a8034817b02f4078489f913e051e0a38010801f088c007491f869a11a248ec35106a61b5422386d692370ef41cc4919827e1a3c2cb49178d9e06cc366491586160bea467c201041a1aca42ac0db04fd210600b8426806b00d405647a98b3e21542cd41f78efa2102091c12303ed0ae6025820f119d0ade1a883a51036152415c82b70c2e1ea2461c27b1185113622688d18a0e166a461c5090b3917a60ca8512810708041d281ad00d2012c07488a90bd2020a3e8c7d11151215606d87b2905b064c01345c5894217120a0c3af028114460d6882c8a1f081442a44258a1e009428844218842006421245c58ac217120a0c20702811f2e0d787ca8c7b155c31e43798aae0de23c9c5570f2520b6102882c8a83158c2a041d18aae0742459c55d116521562b1885490ef0ea443b410b841a042a407c557101d0fd62c183f485670eac15948858aae22122e3c49f0b8d049627f8124911b154c461455b8ab62342342c5570d0919ee241867a84df15f413743b987722232481c32b1205226601a889891a700d446949138aaa093c32ec2010cb9050e00582130285244607c8496921f070413a81f68bf3155c00585f903a104ce0dc824103c2000c099490d86de1542485c04b040a073a484c101026122de45b8664903f03ec087461986ca18622ffc265103d067e2ff819e83db06b40f6489f85ce227c172489b8372226a483c36510a5241607c810e92070a4c163490189a6162a246c2b5091910062a98401054b0a941b948ff80be181a47ec28501fe08ea47dc36b0aa11e7e1b6879e83c307840168240852f0a5c163486786a2219a47cc0ab07d90a4614882a88f3b04fc307879c91ef12c447ac21b0ad104ce0fd813303f123ce002805a84a70944129801c90670ea441948f1875e219a477c319018e0072265c4a908360d9c3ed82570b1912a62c7858b04b21f6a12ec4d704ba163a174c5370a6a132c17484b6824b12a40928494901706f40df800888c70d8c231880a806f00dc33948ed835a08040f448eb8a9e07dc0fd80db00f523a6061805891cf1b7c2db86d8910f1cec3808561110d23960f080330481238e06380bb046d238618b82a891bf02e405640af817602ba46ec1df03c6087c08748db80d2020a46cc4af11af0f242b348d587922072469c0d500f5147628e846c90ef019c21a887691a30d64219838c919f03a404148cd86b210ac1c648cb8a0e11242d148c990960e3a099c191026516e615085b8918f15d444448c5875220c2461c35307f20dda085c24b02160732460c195050922fe0b08277047522f60b2823880db158c0d6820104d601b40f541098216042233bc557049a19da03fc0cf00fd22ee2bf84750be5204625882248c7b012c1d4863d102122e61b183828fa31f440e748b78c2e07b2455c8ab0c291f2e1a987ca916b0ad422747cb80961f2a2e2c4e508ea1712181c301060620ba459c26d03d122c622087aa915f0f04456c2230ad522ae324844e8b8f))) (q (q (ReplayFast.packedGroup 6 0x9062da8752816f06e41b6836b11d6276c120405b805e02dc02d440d844615b216ec05d0ad1085625186c080bb278414789e105ba085402e84091042162c0bd840d04be25ec05c84ba80bb0174258851a90031cdc31e86a280bb017428dc0ad0ec112ee2cd858b09760faa056c5b70ea5025e01c881e812b20041b580ac80bb08544f082dd0b36167c0ca84af01621fcc3d580130a36104c20a87bf04fe215406880d7103e017404a8565012d02562b5809507a1207e002836d13b20fba10ac2dd13c2167c2cd8981080617a419781dd0826207c453893d042a279a49ec9e105ba2604201859b0b3e17a419781dd103e24f44f389ed843204ca0eec59f0b1619840ee481f88261e2c45381790b1916ae05c80bf05320fac191846c85bb278440f85ab081220842c5840d02f60b5c12f84df017202fc1f5846d05ea0b741a645ab8b5627b4258876093db27b4257876093db278425a89cb10421024206858a93971d944cfc5af0ea5259639985af0e4d207e4f081e513021d5a0f2c4091042162c453830d0626267c4e541dd92ca207a018c17903ca00c40ee49eb8b5a1d924c0c25b0f1624d2018c03100b51aee42286bb0f4a26023bec77d0bed27264e486ac93d31ccc3a1863d0d5d279e2cf859b05e617a24f2c59f0b36230c283865886fb0d8c20283c306f905c60b8817303c527864f0876293c70f243ee49e180ae253241ec21106f1015e41e87f312f1014602b8221078e01424efc3cd0fed27761e6884893b703e4004483d907a25e24aec00500f113b638d84ed0e4122e64ae8764907b12c424e859f05b219e42cd84e30a06009c13e88450eba255438388b91079271e385871f0d92271c37c48b98cca185c45c43e186c6103c30640358b36167c01a85e883ef06bc2ab81f681371e2c1f084d90135276619782fa93af1bdc0b386c693ab1cf445486a892f710242cd833312f60db4410859f11be27542f4497b8b3610244bd49d5865e0faa4bdc3e7065e17a42cf42f3804625ea056c023000a0bcc05683ee93a7099445449d18dde1ba4366880f0d2d0cce01180210a2500d61998034939f167c4e6c1950cb1272e00c8319103d2726398874110661b824e3c2b5138b059c3d2884a938709e4004816b86da05aa4dac0d104fd205e18583ee88231cac4da8816848f15dc12343dd831a10441ee89009167160445949c184ea167a4dfc717137b1d7439487730e7126ee01180250a0209fc2d0451b8b36146c2c542d986ca111c3c486790b3e140c16c8026924706cc11542d9888e036c06b82d907dd22e636081670de10b6616c82bc874309dc1d080088f13111c2cd407f881e0d8c2c7858b04aa229c18b830d00fe22e2329c4d7082a1e242c744039246097200ac0150ca6100a206c523081a1f6a4dcc18d046922ce0d785d8905718dc419481f87ce20ac1f546358c1e07a2231c40f101224042c587db10ba02e423188b88b87071c2a8448986c60df2206c0bf08d90e8624381c5091105ae0e3840c819b05ac40f40b5819a02d4078433d804610f414c42d987420b641cd43018b8618d41804247848e06bc1144301859e0b44180833c90830bec47c467988921eaa235c2570f15109e08d8679035a1e9445940a786d60fa41f380a705de0072206c0ab0f3e210c11a83ef081a102c063830b084d0b7623682dd08d5102e203840a857b240c1d04159803621020abc36507de02ac0ac815700120af44dbc36b004e02a41f7473b84d221fa35dc6bb0e761cf4375811b091d26d635c811b0dd10ab625582ac936710242ba4315862a0ab237ec6fd0d6e1c640b386e68f5f063c0c5849a8a23095c3d743378b220fb419b8551045e237a0bec72f0e7e1bdc28886aa822308bc088817c93631c5c39483b50d49205e37488170d3926be1328706935b094c119477386a21e02272c77309c926ae2bc87648b571d942d58752907b1bc441e86c0897b15341f284bc82c707140b149a9815208ea4d3c331066a126a0b1c163047525ce0dd855090d302a421e83ea88ab009422a44e589ca1cca2d8c7630ec216c43a9471190d21c444b98722934b078c0ee822100b5059e08d81669347090c12786ce93430cc4163412986da04a243fc87f0e1922064408732933f10f41f580cd08d908560dc821503b9214605c88508d4f1cec41886a6933b1cf441886a88253009c094800892eb1c0437582651301258e37387810de504a62a7812903f9245e0ce86c090db009c33d80088fb31d0439886e10fb21ab2262c43d12e9056e13686e48137121c0ad84c480ff0f9c03f83ec813321b448b407f81b2258a028c09b00a201fc04c499b84d21c1a4ccc40510011d9e4a2802689cf266427484e70ecd26663b484ed0edd04460dd8110917b09c40e088bc8f2f09dc3cb4111838a04424cbc7410dc21be428786ac930b06ec4c2475b87ba166425f47578eb616bc2d687568eb71d6c2db87768817102c00e499581be11143f18027032a126a4c9c0c5018e078a4c8c70100d21a624c7c7710e3e1d043b585c70ee926360ca859a93171cbc2db87269313090c3984097812e08924c3c58d114e211a4c2c25303c50cb6013832d11f30db447c45558aaa1cc42ab86e08aab15542a986d293070e841cc83c111311dce3b9873293031bac44386ba8ee71c841d3874289cb1dcc39087770e86) (ReplayFast.packedGroup 6 0xbd439084ed04d2165a2efc3c91139174e00880350a7f10ec4bc44f1895e1c5a1aac5a90e810ace17686ae85570bb43524035802200d44e5851b034b069442a41d38a5e074c29441a588e6255427a890109a61d6c2ce4035806a1d7201cc3ed0072237a01ac93d006a146a0cfc20f0d2d05fe25988f4806b1c1c01a89ca827b0aac3a1403580221ca40bf814906921ce421483510e2216542ab81af0a3208fc3a989bf0e2e1b043218647056a128c10686390c0604fc31787a3109a0b342488035021607342c085d3023204f42ef82b309e105fe0088241035e1ca4224844b0ec614640e581a50e6e009c34f823f02fe140c4a2820f01d20bb4131827b07ba180430186eb0e5a1cf43c185cd0c46221c29f88ed04520a2408e814f06aa067a0d2c44b089210a44a481af047e0694257866a834b0d440d781cb0ad2069411285f9047e155c0d786a513b61d7a0d2c56903fe23dc0d2872d04c61d9a335c9bf0d4a190c30182ec8cbb180432082f4834b240426984f50f160694294434989620d220a4c4af029107260028007039118362da87148bf3230c01345f78b6a1a8a26bc5b50e6d12862ab890a850f11e414343a1835a135a05bc365016d0b0616083a086d712841b5450584b60d9c49a414b8966052a0c6c5050b3610ec23f84410b3a037c3f1849b004e06342638969061a248215bc563056d16ae2bf886e850f158c14345718abe1df22aac55f138d145e2aa87d8859b0e9c16644f9842217e2277c3c3112100d61d2803489af155c3e844bb8ac22712213c20d084d122600d892c87ff06ec41142ed8aae0bb21d0c48113290dae2b0878482530dac094439588ea13ba196c55f0bed0c862b0884a85730ecc15c42f5874e1dca171c50907410b7e196879e82cf15840b342bd81be1e5a14cc353128d08be1d5892e8447089c39d41fd881e12220f2c33112a5026e1178850806f0e5401b409382f623ba01ac557009a0ffc412401180ba024c01a809b002210240f288210b160b5c26b80b9017e159c1f5846d07920bd41a641dd844215c20bbc23f0cb9052e1118570828f1a9c37941398e461a7416e86e882030c3426f409b8126004404bc40903ca20842c5817b05ae16ac12f407b93d61d82008c0110eae00d6008809300ba260401a84d3120216341f8840903ba08f43dc807b0d1215a40ff80970e0a16bc3864097812a06bc15e407b920210240ee81491202134c2c6878b130210240ee81730a5213e429881770ad2159c11282df029604e404d8487020100d60498981006a1024410858b05ae1f6c05f80b908da0d0414c40358126017401a83650f72077430640358022024c02e80350ad207fc3448981028e0fc420984150f161f6c2c6823d02e614a43358517012e00840ca819300f607f40d582bd92ca02544f485af100100d6049805d006a0af40a481dc857b162c306858f0fb6136c1b580b90ad20fac14c822313b20094191893e83bb104c20a878b0fb616340b9808282930f3c2b340358126260402e803506ca1ee42b4860d044a104c20a878b034a1f6c041c5310cd60d2a01ac09313020264008805d03ba1cec4c0814707e210543c587db0b1a08f40b98177010614a43358517032605240ff8965006a0252155c5af0e6d051e2c5860d0b1e1f6c26d836b017215a42b382ab07d60a641e887fd06560c8c0a382e283bb1bfc382870112a21c3434c86e5085e0c82041c095119e020c13489e8812b1b642d786e281072594467803593d21cb42d783510e6d004615e89e50126167c2cd82bd04fa1ecc02e856900221a242b38083006a25ec2f483d106520b8c2cd832f03ba105404a42bd8126020c2cd859f032a0af413f80d70976102428d42bd93ce020e049859b0b3e065433c87bf04fe020c06884090a3a162a041c09313021fcc058805d0ad207fc2cd859f032a098c04c827f01ae0af41a789d301061cb63368955108a1cb437486cd0d2e1bd43e6c23f13b51cb633689550e5a261c36a86950dba1f34454498792aa08fc4c3823f0e7a1a7c4edc8b30c020bb24c3c7d10d491cb639186d30d3a261c39649d38cda088c38386f112aa0264422875f0b021d742a4861702ce1b02041c6ff0e0a1c04367869901061b924c3c50f0f9b1604452444d8f9a1c8a15ec6790fe618341f78413082a025c17d87db000e0a6c4c340358b3600d42cf844d0a120af24ccc59b0b3e19e428182bc915722ac251849f0d8d22ae38e84a10d6d005618280148fa3012c10287d0801f0f3c007489f879a10322b7c3cd044215ba442c20104121a521e5c2a1022d0d26111856885cf099434b40938ec6024c4a642e5843215a216ec1b30412274a049c85500ba1f4c383875d05ba024c10c82430aee086c0f3894b0e52193c39c86db0d82157c1a881af110a18041a485d881271c1c3ae8577108a252c42a82dd0e5207fc02e86f10e7209940d9835105ca0b9c11180930d821c5c15a89c5069316a44aa87f30ec90b9e0ff873906a20b9435283a900d222a43078615027e19244aa838f0fe60ad444f871685cb0f241e687170d4a0ad445588a881270d241e5846901260b9c172828d1331227e1a4846f08d2030420580f10046008444f85310a5e135428b493d8abe1ce2475c707035e1b6a42ac2410ec5207e0d988a502cd0af61b283bf004e035c06d82bd07dd)) (q (ReplayFast.packedGroup 6 0x57625384f310ea057417880a706ca08c20aec15d09aa1302118c56707920b12116c943123500563bc86f904da00520d4c5b10251065e05581970f3d067e00c8260832f205c313415781161f8c3d9849482570db42e141298eae0f742d3412187ce0fa4054808b05260022089c1c512b1044615b86da820b125409580ff1352009a069c49b10da03fc4d4408b892e20b42494035858a04840044011865e0cac249400f806a003c21d8011016e00d4007843b00220bdc4a74073910a067a01cc4b1113d003e01a800f086e004417b8575086e0d941de839b12361ee42b3856b0a7e240c258840b07de055c01c8399011611bc1a085230a4a0a5c0888550807310dc1b2891b0f72240c1f783bd120e01cc14b80b5068211ba007c035001e00d401c83c90be2034a080c8c102520a12069c03501a615d420482550b1d034e01c80350202034c17185750812163c2c5857d04ae1e1c116830d02260fb42a581050f1d034e12c810104c600e401a845b07a6034c0bfc015026b05fc4b5813482ff1ccc3a186fb0dc61abc12783a0802b1d0439887790df21b84356817f0a1e0ea4126824b0c1e18e44e480150a2d040601c80350202194a09ac7390de21ca4352826d07421b6a080c5750c46009412c803500720f24204858f0b1613a40a582570f0e109408081a906860c5c1188197026a001c16482e1093a1d9432e85ad0aa919762d686f68ca7034c2ba417f84da05fa311c0350afa15d2171c3c905c5096601a803913ba253c069c3c90812163c12c87870686034a2bec4c505ed13b60e387ec807300d401c800e842b085438b423182be08c43c844158e721c5c3ae86f1082a1b0210ac2150eb9121e469823a88c311942b34039807200d42658978872314bc1a6c4610acd029e20580a6867b0d1c232833c82ff1d0439886e107421ab2094c1870a5d00de01b8128807300d40bf800f801e00e20bfc0351366188c214834d02fe00d41c883b7879a22b42be434d89d215d20bfc575069a188c214865309ce255401a843d0872163c2c589dd04b21e1c186831311f2034c33983a3076e1294243817f09da12f6433875c890f16b438e43b78382086c20187e303f10d360e080350c4610e41a68941076e12f424389708ca71db43908777093e13921dbc0350c4610e40e0885310260d341f183b68c4716c401a44a1835a1282178c40b05e10ede4a083b68b630bdc2ba44478e821dac38f86ad0d92050437c43b782c6002217bc40910420bdc12c878706261ec4236846910d20f340784035806a272c22383b705b226642b343b7806a272c22380110b62111c2cd84e90b3e103413a85e90f660cbc1db41d1840a07422fcc7050dde059c35f45e7937208e22a0c5310a4e06240d343b786ca260c1f743b3876e1c3c1d9869a876f0ec41db869c87330d941cc839b120615022efc7070ba71bc40b386c08b4b1c1439386a30db208fc17644a591561da436184a50e3116461f7891507d1041e08389ec8afb12d42b34577840220522aac7690dbe1b1c213876e866f0cdc2c882ef0f0d150644c83ee8a7f0d941cc890307cd12ce259856689d3194c17b407387820d943bf8073120e111414b839c89af103401344c78d2219144df446b86a21fc220ac2b506410ace013844b0b3d05860b088cb0566009a209c84302c9103622582790b3d100e0e08828806b00d428d42f78b1611ac2c6416182c2071c05588be856702a40b1802108960acc4e142e389661032159c2f7136d0586284816105c6121417b84c6806b00d415983dd8952104c20a87870fb61632159c2b30b4d0d3624288fa856f06b437842b3806a02de4358679016e06962258026816f21ac2d2859e80731c1c3ae86db002210ec33a84290e5206944c084090b16163c12e8661114e25bc189876509ce00e41598738807310242c788a70f620974008843d0432277405b80388567088c2cb86910c8a0bd438b83c90fee034a0d2c53f002100d601a800f034a1b6c4a7840312a906960d286db130225e20d2c1a5002100d63ae80350e0d09a6224844b04d100d60078729006a146a091c27b0245081e10f84b30ad1025635286f1106201ee41d82dc806b00d42d38981012900d600884290892112c01a89810daa1b6448e80270cda0e944a2850302fa098c1ee80990d9a1b742c08683056e1a5410383490d6100d6008844b089210a401a813704d22114159894b00f50ace09b87390d821bc438b82b5097509a6013817d84f6251203dc149095e25242b481ff02fa1d043ac86c90df21ab40d9826500f505f62bb84d706a216d435f881f0ddd030e2aa874080f7046c0348541056d00d636c85b50dc1003e0088035001e10ec29f840900f624044aa400f8eba1c1c0088035087610e421485d30812162c2c7817b047a06bc33a81cb05ae097c05f80c304d2177c007834d08e20e8c1e684e902fa15f4390865d056513a63a1817f8b5a1cfa0bec557035e19d41a8881b056a255c2d68720801f220c00788810b5a2582007c5df0aae06bc2ec8549027e180430b868f001e05f40bf89dd044613a44eb417f835e0aaa0bec1af05661b2c4ee81670df5003e0d7800f02fe0acc111817d09d313a42cb45df8e6613b62d6872e84d310242c781cb0b1605ec12f80bf035e19d426985e712de1ca42ef873906a217cc09f86490d1e) (ReplayFast.packedGroup 6 0x78c4c28251068e1502126c4fb0a0a25e2125c4fd127d09060ec87bc814f029c3ff4057882e015a11dc6ef085a1bb211bc5af0ddd00161dd8059000a008a03cc5790af61d2a011c3bb06c2225c3db400587760d84002802301ba1fbc49d4005924e01e41bf8005083a0aa2118c4b110e101661b0838100b200b400287b713420e72116c0690ac60eb4466421789b20d9a0abc3af02ad0836394874707e61d4a104c3b30e2a0ed435141fd8a9a153c14e41f388a6008422b41e5861e0a74183832305f907661a983510e6907162c5831308e1070e194833508dd06a61a98750834b16342c581a18832229a0abc49f02ad049e107824f07f218f2010c021024e10ec007884f0ec216cc0d0418983121cba0d0c12708760084007809b031a025c3b1419f918e18d209ac69909421b3a096c4cf09a21702095c98d0fbd049e010812d026a003c093812a826b112c432412d8042003c093819f0a36129c3f0884f09f604d4225812d0b3a1f8c0c387ff05aa12620cfc0210135065e2568826831316cc3984183932626920bfc649071d05d630d897c82d717e43aa41598f561962038c1b900e205620b1c9af0de105863d2836a8253163c094858a807300e436d415f81d2082446d415d85760a7201cc6f1135e00e20acc21703f1055e15a8069089e0ac424685430a8e0d742758491115209ac3d041298cc2223a02bc8a30b1d008601083c5103a015a03fc7a91275008603f8057004204a425384fb026a159a094c021025104d6093859b0b3a112c13f8191026a055a010c02100ae02a43cc4135893212040f2402180ae008409384d6825f12b42b4407f80ae01fc22584490257009c05bc27b126501fe02b8127139e166a02ec20d0d25015e02b805d09d2058403f82bd0b3501fe28387ac80bb04a402b87f30876118c42a405780ae11241f08679129d015e03f80570a2606942cd4057816e04ac02e83c70ace118c03f81a500ad04ae16c887080bb01fc02e865904d2167a02ec07f09ae0172061c1050a8e050202ec07f06c604b402e8137056609fc2cc80d707de164400280070536211a02ec07f025a138c231893902560d8c4aa82150186009c225859f00ba098c06b856907de16440ff829b0d761d742a881ab0de218342fb85b5020a1afa096c59b0b3a112c13f407f825601fc231893910d6140c0be89450f12061c0e984b112aa0904061c0c30ed504ae1b1840506fa10ec184407f80fe167413b812880ff01fc1e3894f114207f203fc195031e04ac4a78363081e01fc2c788a111d20e0a095c4ed02530a3c4a7412788921f92090c105056a150c2274105856a157c08d820b00d222dc190410185ba1ab206ac5890c4102ae38086ff12a21b94462869881370044206809a806b00d436d409b8022026c224800f004e02a628688628137003c008802101171f94013402184ee035200ac7e50f5900460078011002a1204241847f011602a406f802081170404045809b07ba003c253801508fe120c240854d002202ac222835b004e09c40e140ab88ae11540048331064e0cd405582df093203fc0ac8127034e22f4049852a8203022c007809b094e00542408011086e10e446b84c5058a13fc09784988117040404d83dd001e129c00a847f090612042a6854b00220d6c05580d3004a13fc22a85e7020a048424c87e3011504861cb8393007a07642b64105833e20e44204101801e004404d84a7069a10e40808105004e13b40c187fe820b003c1ad80148137026c3ab40d3850a03fa04dc0110872003c00a854d06b602ac01385e70aea10243c387b111f1022e0c584ec80430084090407d819a08e200ac011001e005425383dd011601f43fc809b004d01f60078011002a01f41ee809b887a169a03ec4a70116055c04d8009004e01f4276409b894e022c0028027025213fc053839081170cc419a8492802b004400780150256022c00381c512b21e9c1f1812d0042037c0b18515020a2034069408b82561e342ba80150022022c21e87568117003c008812b0aa2022c00480270136115c4a182c10f5e057428882370f1604d43c3415d801e04ac1ef83e5066e0a7418b82ac813710244108787013604d617783ec81170024094808b08120a4c410809b07d904b6013815f0476055c0ca84ab058a19ea094c4571286022a090c5dd01ff104c11d40a78312061424a407d8316063c24a40158022003c01289a706620cd424984ad002a15444298908802b0094011854f0f1e0f8c09688fc8023003c09480110352129c2b4847f090612042a58015094e0bdc0118025001213f41a0816b127e0a140f981f5080500560cb835a802304a400780150352129c27e8341002214bc2938175081611b423483eb079a02d201cc7390de2143c35240358e52044415540158252003c0d484a702ba00540018007038a1fe401380a90b220d942b4856707920f3419e8035058a125c2c280ff047208ec068822508da101c12940158252003c0d484a702ba1e3c0cb8009014e048401c89b70526005201cc4a7034211843ff40158462003c0d484a70f1e04a40ae8197024208b417b897308b60f4c249808b092e13fc054817f038224242b3803908ce005403e80e104c604d20bfc45b046a098c1398131007205fa118c00f0352129c3c7812902ba065c0908009014e05cc04984610a61)))) (q (q (ReplayFast.packedGroup 6 0x1bc429d8537026e1fdc36086a5020a1ce40bfc5af02f302c43b2415f92961414336414f8b16108c2c641458a6e14d4266814f097103ce22080f281ff23543ef83bd087e036c0c187e7024603fa09ec2e513c612d2091c7df077a10fc13e856b0b3607d43d9839e821b1f7433640f38886009a052c2c506061fa204dc17f0be5021e0d988a50cf901ce10487b9129101b61c5838f0856196a030c787083a12a2020c4ad09620104030806584ba068407d4061870e0f0c00781d9079a0e8c023c387108a1d8438b875d0d4a1d7c37882b50b8e01a4464404187860f3410f83a3037200fc02381e1028a0102023c4ad070e0f0c01f86750372003c2588003043e0e8c30381fb04c605144ad88a7083209744b7876509ce011c263859680830e1c256800f03b212c424e8003043e25fc44d87bb021a098c02f836704ba25bc0208765008f10cc3a34041870e19d4272838d09ce1f1201fc4b1043e00c422084430246009a018c1a5079a166c2cf89cd0a0e0ca433080f308da024c20c8030801b1d4c020809b07e2108400181790a36062c0ec84b111ee146409d80471292018437686cd0d2e00fc4e8804b00e603a42b386370c7e18e41e886290bde1954165806d010e117400681810de901861f8809b0842000c4a48227110a057c39a86d50d3e0a640d6804b01d218dc31f813d0c5217bc30585670572021c33b83d100c20194165806d001a1cf42e7857f06f602941ed415f8136108400188851292076428c83f102be1a5436b85af00d208b407486e30c86192c32285670c9a17bc32b83d1010a1174165806d001a1b740c0c5d10afe18cc1eb82ff05d60cea0afc3f10f261a92036c4d309ea163429383450f0d011e1a4851a8083026c1f88421000605e428d818b03b212c447b813b044e1b4c39286e906921c8c2b18201035a1c9c4a4869d089a20c407486430c9619142b3864d0bde185c32b83d102be0214023806d030211741658041001a173c1bd801f014a0c741ec418b8162272a0c2c36f12b1060e3f387ad0b3e24cc3374179813610840bc87270e4a10b421587330e4602c44c541798852026c210800307e205e42cd89c10b3e065413c80270a161eac283862b115e060c1a987450b6e1d320c1c1830b92239c2ab80ad0e9a1bdc3b4876f035a158445d418391ce1d4c40785b70d5505e604d80b282eb06b40e841718eda1bec36581670e19010e2a98353076a22341b984010092010c2dc416f88ee0d7a0a0c36708d209742c5831309bd03de2a788e481671d9443987528063198401884de800314f4182822b045202cc07b82a7000216fc3c085c1029e11f2098c02f0d4a0ea439c412d8cfe2524017412b843200ba090c43f0b41043e1ac85708203009c22088d081ff26d449440fb8b1e106c30940f9839619b401e85d90c02039611f82ab0e51031626185d50a5a0a6c1a082f8812b24041b384d30b1a05b420484f511620252057c6110bbd02562c584c10986106424282f8805f1ce404a870680230bcc2ce83350b3d000e12a858f000602bc010840f0021000e12a858d0b1e0c640dd8003002e184c00e83ff005e122200bc017018a2372057c2550b1a163c18c81bb015e05bc20f801d0306031407d88dc81b710fc09540cb8afe2222031c58301420394133843500ce05d4065402b835e0d640518063008206c401586088187030c2a1814081b30a842df812c81af046c10181ad00d2048441d81ec81ab24dc20b817b0b1502d60e980b5127d034e4928496819b105c1dc88e90b2502d61a5801b034d00b630380f90c4200b406a409d89020a34403407d804a272a02dc1bb095209542c687db132602ec03e403f8b5e1bea012c505094e0b944138025000e12044bc84a709f612540988191014e0d342d0403d910200840ec4025894e159c1e488270fa6009401e803f0906244201fc4a705ca209c3e985670792009401e803f09f6138c2b481db03aa075c066887507860e8c2b7810f100e006c0b8817908e6152c4ec85310a0a0d34232894b0ae60f9c02d80d3013a02d4080870681a708e411980d71181016e131823302b500fe2498499090604c4482818502f214a2012c2c506060094125403d894e159c1e183a3104e0b943e9856f10ea088c403854b0a9a14140f7809b04821dec2b9818b09c613f427f805b01fe034c13180db001200f401f80b50e8e094431b868b04ae1d9205ac77b0dd21c8c399844d0e4a156c3e1825680b7016c05a81e3049e024c28e80d908b1062e24c8131030a06440c587d71359090625384fb10d604c424c41ef894e0b9428281ef09f6166c2ce84990886064413f41ef894e0b944138223100e11cc43a856707861f4c2b7894b013a1c1c4c4810184861be43bc874106a2040204ec707094e1f4c4138567078621d417286f10eca15bc2b481ff03de02744a588070a9611cc080824d093204c401281850ffe0d342c881d984820764391424d89fa13fc39481d9004e10f42c8410192de1dec0d985490c2e04041aa41ef8de2056c3bd81ef022a125c2398765129625bc3bd824d0c1e0d5412c813904de06cc1a8896c820316a4080424d8c3609bc3834223894e120c126849282b721fc111815a83df15cc0f7860f0c36248c38342598b521c2a0f7c67d132207ba12bc59708660d52129c65b0e6909464468762849f) (q (ReplayFast.packedGroup 6 0x1ac201bc6890072006c3ed80070b1e02e425484db09a6025c21e800f098a0d3421c8037014e0fb424082fa8073159c1e1899f001a001c49a85690036159c1e3822503ce0f0c1e283bb08c6137426987470c561ce43b2864f0e2e0d640be81a7013a02d427184fb12aa0854478875c801b00344e580390ace001c254801b09a60ef41e181d9012e10f40078439069a1ed43fd80268073001c2c784a911ee159c1a48935047a017c1de83c30071017e003858f095223dc1a48567126a08f402f83bf078a00e601c8601006900e63c1803880bf006c3ed80070b1e12a447b800d02b60a04269896f0ace15a40ff8349126a026405f80b9047a01e41e88765046e1574049847312aa0b0c0928027006a18043c181eb03d2017c08a80e10726125a049c01f01321524305803480f3001c25488f7001a159c1d1834908c608c433f802e801b159c1d1856903fe0d240038935095223dc00d87db0b1e02fc42e823d09b6134c2648021016201e4006893901260d3c05b409387062384148883680f301e428e859a80f303cc1a681a280db251400bc0f30b3d00362ca80b1007a007c010808300220264052808d09c613ec4aa88450a9217cc30586170c92005c09c800d04c60b9c2cf82ed08521b5441886cc801b0264041801f0a92182c2d28617001a0fcc36b86ed04a615da00bc6e5026a1bfa006c0990106007c2a4860b0b4a17cc32485c90c2e178c33486510e72274403681eb0712024a003c01b09ba134c270841f000e147c03c80b10b3a166c046818703e6069c00688f70021001e00d84dd083e1e2c26984e10ad2001c1a4800d0436005c0c581d90259005e00d84d309ba1e2c20f84e1000e003404180170ad2086c04c83490ace0e8c0ff801f07e213242ca80b1013a00f4052808d09c613ec4aa8845027e15242eb85e30be6183c321860b0c3e199c32885c90b4a27440498429021a167c13181eb13aa094c4c884b707aa25f2049c083015626742ff84b902a6094a046c59d01be166a003c0170ad2006c0038079016202340a48092814b009c0f985030b35024e26e841f0b2a134c4aa87db01761e2c04982250fd6020c048c75d0db61c1c39c855f035e03e2046c079013a02c400380170ace15a400d84dd083e134c27080930fb60f4410e81d30a06009c37880b1083e1b6c3c581ad0e52165401e808d0b3e09e43158090811b10a406f808d0121027633887aa812321144aa801f010604fc30786430e721bf417a875c811b02ec47182350206059203cc01b09a6137427089ca800f006c26984dd000e1a242b3841f09c201e41e889cb00fb05f427d884f067e009c06f859c80f302c43b2804f8b5e0e1c4024007802e15a400d87db018202ec26e841f0f16134c27082250ace0e8c2b4801f078221ec04681d9000e15342a781ab009e044c0e3804100120abc15f81d309c613ec3da867f0ef6114407082630eca01f403c891880fb14f43e38738800f01f400384810aa20a54020407d814a01f42a584830122002203ec55106de0102027c54d0392029442f84930326242200bc567074615a40ff801b09ba107c3c584d309c2024c1f887db09b6086400181370fea013c2ca80b1002200f41e8801705fa15342a781bd037e002403e809d02b901f6041895500f9020e38187090b061d2a03ec8450356007c2a485f30c2e1724324816b12ea1044417806d053e0abc0fe404f80fa020c027899f0e1a06cc37d408381061ca41a985af0e89020e0d48732809f259c4aa896f02b6007c2a486170ea605c4041842d0476013c3a4408392ce25544b7801f0a92185c0b885e30d22056c45c8596802f264c00b80fd121901964498746803b02bc3ae401b8b1616340638567003600740b9853108ca020c1e2814f0042272a00dc0c70036106420e83110a82003409b825e803324a400c80c1123d01060698492807f0204075401f929619b401f8065015a007a01fc75f007e1c5c336894b003e010405640b78c5600ba020c2070d82000c38389e311aa1bc43ae816102cd00fe336894b003e16dc3a981a5007e085c12e403f8cda1ca400f85ad0eca16dc3a989df129603ec39c83a70596146429c875f0082011c17287dd007e04f2020c729003e16b43b2894b0b6e1d4c02084290b36138c2cf80210e8e03ec39c8431086a19b40d284c913be1a941d380030e0e14dc29a81970fca1b044e6800b04261bc416e860f0c2a176c2f6814509720ba407381510b79010633689df12961ca407d8739074e0b2c001801f0a3214e4095856b0ad2010425a8131016e0466079803081f703ec3b285ad003d03ee00f80fb0de2048c05640fb803e252c336815f01f6000c28c81e7002204643a987df087e17a42cd415f8a3203fc05640fb8cda252c1c3801f0a3204643a98805034a10fc0a0817b01f504662db801e821b1b54340842f00421b8a027c79b0d79007e3b08729129619b44c0815f0ea6007c25787b90e7218ac02781dd0d49013e1d280030a7202040958568803f252c0af875302fe1ca44a5866d026e1b04086815f0ea61c5c1d88981041a000c38387470aae14e429b85330a6a1ce41e8862b010208843fa8819093a1d744de8867056a190c32386390c9a1e8c1ed83d707ea124405080a3063e046400f81170bca0a2c0278374821b057c3a98717129619b408687e10eba) (ReplayFast.packedGroup 6 0x197c024407390d6216c430406d90d603cc2cd406787861f82024c3950091014e029804e80cb10fc03f87ce80930ebc15a83590abe18b4321838f0f82019c180401d80920072030c58103ed01762b0819e80b30e1c02c4033800203fa004c0330011016e35e83f90d710166422814712c60e343c080690d35014e461827d02010146027827904ee0402027c59f0b3a14240794039921e09d42cf859d08861104416402f805e00844d5875e802b00542cf402f807200bc3a540398afe1d7a01bc14b076d00be2bf87468027004c011c0d11251007607383fb0f2a17aa00cc01900ba1a5200cc20f04261ac2009c929003203c2007c567102215aa006c6970d2a05dc34c400589de0006002801d001a02c400087dd07760ef44b24001801e0014006887d003a000425784a70e520eec1b0856b00b2008c0f88078801f0074007400d803a0034007c02f0e510036383801d0e52003c3a38001094e1d7400084b1094e003403b85e10e72001442b849d056a004c0be8809047a00dc01c80a5063614043d5859d0852098c02787810c86191c325864d0c5e172c35286db0d821d4c005821100c603a41fa82d105120ce40cc819a809f0ebc352403982fa00dc15a808d04fa138c27a859f12aa10a442688f107561a8a01bc8b10cb201b2009c001094e003403b8739000a215c24e87650866267c20b890112aa1a9445c88f0800b000425787170072000425884af002600140298051006e00bc027800f094e1b0438386f100ca1ce43158765056a02544aa84ba80a700141b08060809f21640004005800a178401cc01d0e51001600e8001095e129c25886db0d821c5c3ae87290de21a94002856101ae1ce200ec371003e00340078001095e129c258801d016201dc029804f010e141401c404f803a05f4044801d02fa014c027807701620dc40068001095e129c21480f307a21f7403a873880a7013c03b801d01620dc400084af094e12c424e84cb00b601cc1e880970e7215ac11289c104ea10a42ce84e30979013e00e80b1000212c402984cb00b6013c01b84290b3e1eac13c80a480a701dc00e80b106e2007c006800f000212bc2538053010e277438880970eba02742698083127a024a04ec00f0b1a0b5c0a7409381261ce204bc00f0002129c23989551202134c27a84bf0616053a049c17d06e2007c3ae82b50126138c2cd842911d6206a049c49d10ce10a4044c1590b3d021e058800d001e0004253849d006e0264214859b0fe6138c4aa80830e7201f62b8875c80a700740588371001a003c00084af094e12c44ef8053007318ac01c407789e20002038c265010d014e12d89350442277c058800f000212c40dc817d00a6069c0a783110a5a140405289cd00e1013e4e0821d038209d40fc80dd03bd007600084af0e2e00743b285af0a0a1d4a00ec371003e00340078001095e129c00e807710fa1d9436d87470eba267c4d886a50af61564265804b0e0e06bc02786010c1217642e4895506ee0fc44804077801e1d1c3b280770996267a03bc001094e00740068739086601d44ee89ca80eb1d741d383710f02190c30186db0e0e013e0d780e4803b003c01b8747003a224c3b2401d8002129c3ae8001093a12c4253800f0e8e00dc214896706e2007c00686db02221b0437880b30eca080c08d84cb077a15ec1368427003a1c1c2b5875f0c3a08fc0438225120208a4239841b029a186429084f701da11ba006c00f000e013c42b8001095e129c00683bb0fba0164011807500ee01f420b83b9019a02f444a407d933e05e400640799012154416b8290801b003c006404f869e003c0278061001b003439c4061878e000441f856b006e10a43db87c901120dfc1c0841d05a5013e00084af094e12c4007804f0e721784002404f8a8e150c1ac87130d7a1a8437681050e9100de0078001094e12c424e80370162259c36d86c10de21d1c3ae87650236109c2bd826d11da1d7c308890109a61a442c685af0b2e031c3a984e306ce10640b68173018900de00084af0e2e00dc017800f0002129c25886c10e0e1ce437887470eba174c15a8615097619244aa822f1202105c3a940378e5200042578717006e12a41f88001095e132c388801f094e2114258849d0db6044436087390de21d744df8203056a190c323864b08d618e4301862f0f46185c02682cd0216105414385c080731ca438387390e2e1d741d385d310761e0201bc001094e12bc25887290e2e1ce41d386c10e0e1bc44df875d1076059a007c001094e118c007402f80c2202200dc739005e00361ac8746800f1d1c1a987288003000446c899f001a001c49a85690036159c00083cf044a0efc01c84a909ba134c3b2802102fa020c0d3807d12aa0242000c0390ace15a4006801b000e24d425484d3000200dc1e683c1043a00f43b28099003e00840088083014a023427d8955108a175c3d18414806f08940bc83d10eca22c4036817d0cb100062b3804f0b2a159c00083cd1395000603c856903fe001c2c7823d126a003400d84d30072165400f8567074612a4112875f03ce00dc0ec86db0e8e1ca4383873900ca193c38b868d035e00ac07283790c7a180415085cd0c82000445940378072159c1e8800d000e24d42b4801b044a12a42698097001e00dc262834d030e1ffa03cc0070952266a02fc6b5035e))) (q (q (ReplayFast.packedGroup 6 0x1804360803700150066017858300a21c1a006c0070de2000c088800d002a01443ae89550ac2178a006c6110c0a18ec4a68763000e000c36d86f1040204440048707047e073c0e6800b115a1b042e9875d031a2354019875f02521c5c39c83f1082e158c3948045009a21e41d382a50211002e00180050069001e0108747000e0d6403287388007000c3b1894d0016098c0018763001215ac10f86c103fe1f7437889df0d4a00843f088d90eba1c5c08d80c30e7201cc033843f0e0e007c00387f3036601743af400b8b3e03cc0018763128a2532001c0090fba277c01080050006001c394800b0fbe00342cf400b93be00143948021000e000c00487dd0016065406d859b001b10a4098400b800600243ee8011034a00044ef80f30b36004c0a088d509b2144a004c0210b2a116c1d183bd07860f341e4801f007a0034131802d0e0e00640c6802f003a065c01480250e2e201437886a50d82002c0d9856300d2082c0f5802b0c2a11cc2f68649010a113c41880e3055e10a402087e50062159400440258086006400e8025001a0f0c13d82190231010e00c801d004a253a018c54f10160794236831506ae0a72004c5510c4203dc004832511e500a60de8184803b0064006801d04f609f4079808a803b00b404c8019031a00bc383800d04c616541de83c3007a008400e812f0e8e00a437880310416081435840318e7201a400f875f115200ac30786150db611ec31c86030e521b04419824502ea222c1fb81088057158c3ce401d805a00341e183cd08b600a440281ff003a1c1a014c3cd0d490076378809904c622a430786db0c0608fc01a4019900600b4383800d0b2a0ef41e1803d003e0f241e68021008e014c13d802f01e600a4000859b09c6006410d856900621274094804307e2007436d8955035e01f200ec69b0da206bc11f820f0c790066006804704f603cc014859b09c6000413e80270636014c017802d0e0e16541de83c3007a007c1e483cd0746008409e84a500861d742af80190d361c6c3688475035e1f3200cc0190092151423a84770e961aa436286dd001608fc031802b107a007431e8117060a042427c40498032157c15a832d0ae2198c33281af036e017c31886490bf61a5436f86d700160b3c43b83cb1069010e00f872b0e1e1c944af86d3035e043a014c00d008e09ec13e802700a600bc01687070b2a0ef41e1803d07920f34010845b00b2010c28c83410a0224fc24e87630e521a9438b801f0eba1d1c3af86c10abe00a402440438e0e165401e8021094a0624021876b0e3e1ab43b88775131e1b242af82b500c219940ce86e10bf6041c0a14043805e007c02d804b0abe010c2d9874d0d5600a43b7405b8b6612943b4874d0d561c743b786c70abe012202cc8f7129d012e3b585b30ed1011e1de802d0e0e16541e1803d07920f3438b875d0de21a9415a807b089d00b61e48015077a003413c8277004e03cc2cd850100a2116c1e183cd0b2a00f413a83a3008e2012006c3bd07860f241e683a3009e200c00680150b3a005c2cf833301e611040c7803b0059010e2d9871c80770704243892a805b165401e8046801b00b42d9800c805b003428c87071006013c2ca83bd078600f400f83c90746008403b802d0abe00ec4c787710e9e1c7c32f866301960ad432481af03660e3c37088ff0df100ee006804f077a0f341d180210b3a167c21480f308be064c00d8519113604a2016c0770eb90036006876080530fe431c8687019606d4021824909a2161a006c04f0ebe00343ea875c801b00043838803009e00bc2ca83bd078600f400f83c9079a0e8c010845b0916157c23a800d03ce016401681ff0432016c0d788b3047e18040e7804b0052128c01d871e8053007c014806b0e3d012e350804b0e4901ae00f802900771c3c093869a805311d42af85d70f460e542f98649007604fc15a87810092026c21a802900dd016e2af801f0dae1b8436986950da20fe44d184a3009218e434380cb0b0e06d42688042805b122c401855f08ea116c1de83c3079a0f24027802f001a016409d87070b2a00f40108569093a016c01686da80b711d42af801f035e04fc3a386a500921c5a02cc0010e0e200c1e68595077a0f0c01e802100b223dc000801f0d921ae4349805b00d622cc415406b8d6200b6099889b037200b202cc21904361ac4364805f0d7a1ae40938692801b11d42af848b00021c1c2ca803d003e0e8c010807f010e17642f98549010618dc30086490c2e187c0ff856500b210a42d085030a02009c0648089001a1a4c45a86b6801b157c0008707003e209c09c807104ca0b742ff811f023a265c34a86a1001a01ac123868507f21f040b482a281131be434b86ed0dd21acc3e588270d99021e3838099036604dc35940838abe122c2f9864900b210a42d084e30ad2127425885710d6d01fe23a855f091600043838595007a007c03f86f1023606cc2f985d70c921e8c02c84290b42138c2b4849d091d01fe3838595007a00840ff813b0916111c23a855f003e090c03c86e70d2e1bb437484a3001601241fc801d0c721a1c065882f0b0e06dc0da80d880f3046c038401790d6005a03bc933002d005600a80a901e501d61e484b28093002c02440678786159c49c806700e61f3c21f89bb12760b1c4ae8283019e0484290846e8093) (ReplayFast.packedGroup 4 0xe00380091092001c2cf87df00ee03cc0be800700a6255400580210e8e00640018595129a02440028762801709d401c89c10b3a1f7c10e844301e611040c7803a800f001c005801700da14043d6400b82c61c1c001800700021d8c4b589310db61bc4100811100421d1c00c800908b6159c00787e1096202043ae86c10ac2174c30786110d0e180c30d816f0c4a244c085824712fa03d42d1809f0142028c1fe85bb0b7e161c2fa85fd099e03ac0aa81990511001e0018009129a1d8c2b38007003e001449b841701aa002c094825f031a03bc02a83b708e20b6c1c2400b882e24dc00280090ad6015c3c38385011e0712003c0070ec2000c36d86f104020444010874700320024005801500a21d743af85610b8a032c360860f0c86197c01b80750d4a0da438b81570e71002e0108747003200344a68763000e000c08886db00121c1c0b18011047e002c3af812907e216ac214859f0b3606542f4827f11aa008a005c70700421d1c00c800d0c3a000c36d816312fa028c050809f047e1894004856b0ec21bc4100845b031a1d74005847708f216ec2fa8013122e089401f828880270634027894d0ec600440048021006e01d40028013136210a421f801a80171bc43ae856100061b6c11f894d0ec6001c100811100421d1c00c85d900f2)) (q (ReplayFast.packedGroup 1 0x25da000c5b70b6a0002002c0030eca16b4000c76100021d8a001c007000609ec079859b000e000c13d827d004e03cc00481c3065211a406089dd01e1) (ReplayFast.packedGroup 0 0x43a980050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1812795 : (runProg 6 (evenMask 217) (s1812795,get4 s1812795 0) p1812795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h60 h64 h96 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u32 := (R (R (R Z4095 u50 50) u96 96) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1812795 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1376 32),Z2346,Z3563⟩,⟨Z527,(R Z1582 u96 96),(R u121 Z2528 121),Z3861⟩,⟨(R u65 Z832 65),(R u6 Z1918 6),Z2840,Z4080⟩,⟨(R u7 Z1127 7),(R Z2167 u122 122),(R u57 Z3123 57),(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z311 71),(R u124 Z1417 124),Z2376,Z3613⟩,⟨Z596,Z1695,Z2654,Z4023⟩,⟨Z928,(R u7 Z1978 7),Z2891,Z4112⟩,⟨Z1193,(R Z2222 u123 123),(R (R Z3262 u123 123) u128 128),Z1193⟩⟩,⟨⟨Z424,(R u32 Z1483 32),Z2416,Z3716⟩,⟨(R u70 Z674 70),Z1786,(R Z2748 u125 125),(R (R Z4041 u50 50) u114 114)⟩,⟨Z976,Z2045,(R u57 Z2925 57),Z4130⟩,⟨(R u121 Z1255 121),(R u124 Z2259 124),Z3327,(R u121 Z1255 121)⟩⟩,⟨⟨Z477,(R Z1533 u96 96),Z2466,Z3789⟩,⟨Z735,Z1846,(R Z2804 u114 114),Z4061⟩,⟨Z1045,(R u121 Z2093 121),(R u57 Z3014 57),(R (R Z4149 u50 50) u114 114)⟩,⟨(R Z1319 u122 122),Z2307,Z3390,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u32 Z1381 32),Z2358,Z3569⟩,⟨Z556,(R u32 Z1608 32),(R Z2537 u114 114),Z3875⟩,⟨Z847,(R u70 Z1938 70),Z2847,Z4085⟩,⟨(R u71 Z1146 71),Z2188,Z3204,(R u71 Z1146 71)⟩⟩,⟨⟨(R u1 Z370 1),Z1450,Z2382,Z3620⟩,⟨Z622,(R (R Z1742 u66 66) u114 114),Z2680,Z4027⟩,⟨Z935,(R u71 Z1994 71),(R Z2907 u128 128),(R (R Z4116 u50 50) u114 114)⟩,⟨(R (R Z1215 u72 72) u96 96),Z2227,(R u64 (R u32 Z3268 32) 64),(R (R Z1215 u72 72) u96 96)⟩⟩,⟨⟨Z434,Z1490,Z2422,Z3722⟩,⟨Z686,(R Z1798 u67 67),Z2753,Z4046⟩,⟨Z999,Z2054,(R u57 Z2929 57),Z4134⟩,⟨Z1263,(R u124 Z2266 124),Z3337,Z1263⟩⟩,⟨⟨Z484,(R u32 Z1538 32),(R Z2482 u128 128),Z3805⟩,⟨(R u32 Z758 32),Z1860,Z2811,Z4066⟩,⟨(R u6 Z1063 6),(R u121 Z2106 121),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4154⟩,⟨Z1344,(R Z2325 u125 125),Z3432,Z1344⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1389,Z2362,Z3575⟩,⟨Z569,(R u65 Z1676 65),Z2618,Z3883⟩,⟨(R (R Z895 u66 66) u114 114),(R u70 Z1946 70),Z2854,Z4103⟩,⟨(R u71 Z1153 71),Z2195,(R (R Z3209 u122 122) u125 125),(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z402 65),Z1462,Z2393,Z3658⟩,⟨Z633,Z1748,(R u124 Z2691 124),Z4032⟩,⟨(R Z945 u67 67),(R u71 Z2002 71),(R Z2911 u128 128),Z4121⟩,⟨(R u57 Z1226 57),Z2234,(R u64 Z3278 64),(R u57 Z1226 57)⟩⟩,⟨⟨Z457,Z1512,Z2429,Z3737⟩,⟨(R u71 Z720 71),Z1824,Z2762,Z4051⟩,⟨Z1019,(R u57 Z2067 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4139⟩,⟨Z1293,Z2271,Z3353,Z1293⟩⟩,⟨⟨Z506,Z1571,(R Z2487 u128 128),Z3830⟩,⟨(R (R Z786 u72 72) u96 96),Z1886,Z2830,(R (R Z4070 u50 50) u114 114)⟩,⟨(R u70 Z1095 70),Z2117,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4160⟩,⟨Z1351,Z2329,Z3441,Z1351⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u124 Z1405 124),Z2369,Z3589⟩,⟨Z577,(R u65 Z1684 65),(R Z2645 u123 123),Z4018⟩,⟨Z905,(R u70 Z1951 70),Z2859,Z4107⟩,⟨(R u32 Z1168 32),(R Z2217 u123 123),Z3257,(R u32 Z1168 32)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1479 u125 125),Z2410,Z3708⟩,⟨(R u70 Z667 70),Z1763,Z2722,Z4037⟩,⟨(R Z950 u67 67),Z2022,(R u57 Z2917 57),(R (R Z4125 u50 50) u114 114)⟩,⟨(R u121 Z1246 121),Z2250,Z3317,(R u121 Z1246 121)⟩⟩,⟨⟨(R Z468 u66 66),Z1517,Z2434,Z3763⟩,⟨(R u71 Z727 71),Z1833,Z2788,Z4055⟩,⟨Z1035,(R u57 Z2076 57),(R u57 Z3010 57),Z4145⟩,⟨Z1307,Z2298,Z3380,Z1307⟩⟩,⟨⟨(R Z521 u67 67),Z1576,(R u57 Z2503 57),Z3839⟩,⟨(R u65 Z821 65),(R Z1900 u69 69),Z2836,Z4075⟩,⟨(R u70 Z1102 70),Z2141,(R u57 Z3116 57),Z4167⟩,⟨(R Z1371 u123 123),Z2335,Z3512,(R Z1371 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1377,Z2353,Z3564⟩,⟨Z550,(R Z1583 u96 96),(R u121 Z2529 121),Z3866⟩,⟨(R u65 Z835 65),(R u6 Z1920 6),Z2841,Z4081⟩,⟨(R u71 Z1139 71),(R Z2168 u122 122),(R u57 Z3124 57),(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u124 Z1421 124),Z2377,Z3615⟩,⟨Z599,Z1698,Z2657,Z4024⟩,⟨Z929,(R u71 Z1988 71),Z2897,Z4113⟩,⟨Z1196,Z2223,(R (R Z3263 u123 123) u125 125),Z1196⟩⟩,⟨⟨Z425,(R u32 Z1485 32),Z2418,Z3718⟩,⟨(R u70 Z676 70),Z1789,(R Z2750 u125 125),Z4042⟩,⟨Z977,Z2048,(R u57 Z2926 57),Z4131⟩,⟨(R u121 Z1258 121),(R u124 Z2261 124),Z3328,(R u121 Z1258 121)⟩⟩,⟨⟨Z478,Z1534,Z2468,Z3791⟩,⟨Z739,Z1848,Z2806,Z4062⟩,⟨Z1048,(R u121 Z2096 121),(R u57 Z3015 57),(R (R Z4151 u50 50) u114 114)⟩,⟨(R Z1320 u122 122),Z2315,Z3408,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨Z161,Z1383,Z2359,Z3570⟩,⟨Z559,(R u1 Z1647 1),Z2594,Z3880⟩,⟨Z856,(R u70 Z1940 70),Z2849,Z4088⟩,⟨(R u71 Z1148 71),Z2191,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z1148 71)⟩⟩,⟨⟨Z391,Z1451,Z2383,Z3641⟩,⟨Z625,(R (R Z1744 u66 66) u114 114),(R u124 Z2681 124),Z4028⟩,⟨Z937,(R u71 Z1997 71),Z2908,Z4117⟩,⟨Z1216,Z2228,(R u64 Z3272 64),Z1216⟩⟩,⟨⟨Z437,(R u32 Z1492 32),Z2424,Z3724⟩,⟨Z709,Z1799,Z2756,Z4047⟩,⟨Z1000,(R Z2059 u72 72),(R u121 Z2942 121),Z4135⟩,⟨Z1269,Z2267,Z3339,Z1269⟩⟩,⟨⟨Z490,(R u32 Z1540 32),(R Z2484 u128 128),Z3806⟩,⟨(R Z761 u8 8),Z1866,Z2812,Z4067⟩,⟨(R u70 Z1089 70),(R u121 Z2107 121),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4156⟩,⟨Z1345,(R Z2326 u125 125),Z3433,Z1345⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u32 Z1392 32),Z2363,Z3577⟩,⟨Z570,(R u65 Z1679 65),(R Z2641 u123 123),Z4015⟩,⟨(R (R Z897 u66 66) u114 114),(R u70 Z1947 70),Z2855,Z4104⟩,⟨(R u71 Z1155 71),Z2201,(R (R Z3210 u122 122) u128 128),(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z403 65),(R Z1476 u125 125),Z2394,Z3691⟩,⟨(R u6 Z642 6),Z1751,(R u124 Z2693 124),Z4033⟩,⟨(R Z947 u67 67),(R u71 Z2003 71),(R u57 Z2914 57),Z4122⟩,⟨(R u57 Z1229 57),Z2236,(R u64 (R u32 Z3279 32) 64),(R u57 Z1229 57)⟩⟩,⟨⟨Z459,Z1513,Z2430,Z3749⟩,⟨(R u71 Z721 71),Z1828,Z2781,Z4052⟩,⟨Z1022,(R u57 Z2070 57),(R u57 Z2952 57),(R (R Z4140 u50 50) u114 114)⟩,⟨Z1296,Z2276,Z3372,Z1296⟩⟩,⟨⟨Z510,Z1572,Z2488,Z3833⟩,⟨(R (R Z791 u72 72) u96 96),Z1889,Z2833,Z4071⟩,⟨(R u70 Z1097 70),Z2138,(R u57 Z3106 57),Z4161⟩,⟨Z1353,Z2330,Z3462,Z1353⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u124 Z1410 124),Z2371,Z3591⟩,⟨Z579,(R u65 Z1685 65),(R Z2646 u123 123),Z4020⟩,⟨Z907,Z1958,Z2886,Z4108⟩,⟨(R u32 Z1174 32),(R Z2219 u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u32 Z1174 32)⟩⟩,⟨⟨(R u65 Z412 65),(R Z1480 u125 125),Z2411,Z3710⟩,⟨(R u70 Z668 70),Z1775,Z2729,Z4038⟩,⟨Z951,(R Z2034 u8 8),(R u57 Z2918 57),Z4126⟩,⟨(R u121 Z1249 121),(R u124 Z2252 124),Z3319,(R u121 Z1249 121)⟩⟩,⟨⟨(R Z469 u66 66),Z1525,Z2435,Z3774⟩,⟨(R u71 Z729 71),Z1837,Z2793,(R (R Z4056 u50 50) u114 114)⟩,⟨Z1037,(R u57 Z2078 57),(R u57 Z3011 57),Z4146⟩,⟨Z1309,Z2299,Z3382,Z1309⟩⟩,⟨⟨(R Z522 u67 67),Z1578,(R u57 Z2505 57),Z3840⟩,⟨(R u65 Z824 65),(R Z1901 u69 69),Z2837,Z4076⟩,⟨(R u70 Z1103 70),Z2143,(R u57 Z3117 57),(R u70 Z1103 70)⟩,⟨(R Z1372 u123 123),Z2336,Z3515,(R Z1372 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1378,Z2356,Z3566⟩,⟨Z552,(R Z1585 u96 96),(R u121 Z2531 121),Z3868⟩,⟨Z840,(R u6 Z1923 6),Z2843,Z4082⟩,⟨(R u71 Z1142 71),(R Z2169 u122 122),Z3158,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1422 u96 96),Z2378,Z3616⟩,⟨(R Z601 u5 5),Z1704,Z2666,(R (R Z4025 u50 50) u114 114)⟩,⟨Z931,(R u71 Z1991 71),Z2904,Z4114⟩,⟨Z1202,Z2224,(R u64 Z3266 64),Z1202⟩⟩,⟨⟨Z431,Z1487,Z2419,Z3719⟩,⟨(R u70 Z677 70),(R Z1794 u67 67),(R Z2751 u125 125),Z4043⟩,⟨Z981,Z2049,(R u57 Z2927 57),Z4132⟩,⟨(R u121 Z1260 121),(R u124 Z2263 124),Z3331,(R u121 Z1260 121)⟩⟩,⟨⟨Z480,(R u32 Z1535 32),Z2472,Z3792⟩,⟨(R u32 Z745 32),Z1850,Z2807,Z4063⟩,⟨(R Z1053 u69 69),(R u121 Z2102 121),(R u124 Z3098 124),(R (R Z4152 u50 50) u114 114)⟩,⟨(R Z1321 u122 122),Z2317,Z3412,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u32 Z1386 32),Z2360,Z3572⟩,⟨Z563,(R u65 Z1670 65),Z2615,Z3881⟩,⟨Z882,(R u70 Z1941 70),Z2850,Z4089⟩,⟨(R u71 Z1150 71),Z2193,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z1150 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1457,Z2385,Z3653⟩,⟨(R Z627 u69 69),(R (R Z1745 u66 66) u114 114),(R u124 Z2682 124),Z4030⟩,⟨Z939,(R u71 Z1999 71),(R Z2909 u128 128),Z4118⟩,⟨(R u57 Z1220 57),Z2230,(R u64 (R u32 Z3273 32) 64),(R u57 Z1220 57)⟩⟩,⟨⟨Z440,(R u32 Z1493 32),Z2425,Z3733⟩,⟨(R u71 Z714 71),Z1820,Z2757,Z4048⟩,⟨Z1004,(R Z2060 u72 72),(R u121 Z2943 121),Z4136⟩,⟨Z1291,(R u124 Z2268 124),Z3341,Z1291⟩⟩,⟨⟨Z493,(R u32 Z1541 32),(R Z2485 u128 128),Z3818⟩,⟨Z772,Z1869,Z2817,Z4068⟩,⟨(R u70 Z1091 70),(R u121 Z2109 121),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4157⟩,⟨Z1346,(R Z2327 u125 125),Z3437,Z1346⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1403,Z2365,Z3578⟩,⟨Z574,(R u65 Z1681 65),(R Z2642 u123 123),Z4016⟩,⟨Z898,(R u70 Z1949 70),Z2856,Z4105⟩,⟨(R u71 Z1156 71),Z2209,Z3211,(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1477 u125 125),Z2395,Z3696⟩,⟨(R u70 Z661 70),Z1754,(R Z2696 u114 114),Z4034⟩,⟨(R Z948 u67 67),(R u71 Z2004 71),(R u57 Z2915 57),Z4123⟩,⟨(R u57 Z1234 57),Z2238,(R u64 (R u32 Z3280 32) 64),(R u57 Z1234 57)⟩⟩,⟨⟨Z460,Z1514,Z2431,Z3759⟩,⟨(R u71 Z723 71),Z1830,Z2783,Z4053⟩,⟨(R Z1027 u5 5),(R u57 Z2072 57),(R u57 Z2953 57),Z4141⟩,⟨Z1297,Z2291,Z3373,Z1297⟩⟩,⟨⟨Z516,Z1573,(R u57 Z2499 57),Z3835⟩,⟨(R u1 Z798 1),Z1892,Z2834,Z4072⟩,⟨(R u70 Z1099 70),Z2139,(R u57 Z3110 57),Z4163⟩,⟨Z1354,Z2333,Z3470,Z1354⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u124 Z1411 124),Z2372,Z3593⟩,⟨Z580,Z1687,Z2647,Z4021⟩,⟨Z913,(R u7 Z1962 7),Z2888,Z4109⟩,⟨(R u32 Z1181 32),(R Z2220 u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u32 Z1181 32)⟩⟩,⟨⟨Z417,Z1481,Z2412,Z3713⟩,⟨(R u70 Z670 70),Z1783,Z2745,Z4039⟩,⟨Z954,(R Z2035 u8 8),(R u57 Z2923 57),Z4127⟩,⟨(R u121 Z1251 121),(R u124 Z2255 124),Z3320,(R u121 Z1251 121)⟩⟩,⟨⟨(R Z472 u66 66),Z1526,Z2457,Z3784⟩,⟨(R u71 Z730 71),Z1842,Z2794,Z4058⟩,⟨Z1039,(R u57 Z2080 57),(R u57 Z3012 57),(R (R Z4147 u50 50) u114 114)⟩,⟨(R Z1317 u122 122),Z2304,Z3384,(R Z1317 u122 122)⟩⟩,⟨⟨(R Z524 u67 67),Z1579,(R Z2511 u50 50),Z3841⟩,⟨(R u65 Z828 65),(R Z1902 u69 69),Z2838,Z4078⟩,⟨Z1105,(R Z2164 u122 122),(R u57 Z3118 57),Z1105⟩,⟨(R Z1374 u123 123),Z2337,Z3521,(R Z1374 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u32 Z1380 32),Z2357,Z3568⟩,⟨Z553,(R u32 Z1595 32),(R u121 Z2532 121),Z3874⟩,⟨Z845,(R u70 Z1935 70),Z2846,(R (R Z4083 u50 50) u114 114)⟩,⟨(R u71 Z1144 71),Z2170,Z3183,(R u71 Z1144 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1428,Z2381,Z3619⟩,⟨Z616,(R (R Z1716 u2 2) u50 50),(R u124 Z2678 124),Z4026⟩,⟨Z933,(R u71 Z1993 71),(R Z2906 u128 128),Z4115⟩,⟨(R (R Z1210 u72 72) u96 96),Z2225,(R u64 Z3267 64),(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z433,Z1488,Z2420,Z3721⟩,⟨(R u70 Z679 70),(R Z1795 u67 67),(R Z2752 u125 125),Z4044⟩,⟨Z994,Z2051,(R u57 Z2928 57),(R (R Z4133 u50 50) u114 114)⟩,⟨(R u121 Z1261 121),(R u124 Z2265 124),Z3335,(R u121 Z1261 121)⟩⟩,⟨⟨Z481,(R u32 Z1537 32),Z2474,Z3803⟩,⟨(R u32 Z751 32),Z1851,Z2808,Z4065⟩,⟨(R Z1054 u69 69),(R u121 Z2104 121),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4153⟩,⟨Z1322,(R Z2323 u125 125),Z3427,Z1322⟩⟩⟩,⟨⟨⟨Z187,(R u32 Z1387 32),Z2361,Z3574⟩,⟨Z565,(R u65 Z1673 65),Z2616,Z3882⟩,⟨(R (R Z894 u66 66) u114 114),(R u70 Z1944 70),Z2853,Z4102⟩,⟨(R u71 Z1152 71),Z2194,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1460,Z2388,Z3656⟩,⟨(R Z628 u69 69),Z1746,(R u124 Z2690 124),Z4031⟩,⟨Z942,(R u71 Z2000 71),(R Z2910 u128 128),Z4119⟩,⟨(R u57 Z1223 57),Z2232,(R u64 (R u32 Z3274 32) 64),(R u57 Z1223 57)⟩⟩,⟨⟨(R Z442 u2 2),(R u32 Z1494 32),Z2427,Z3735⟩,⟨(R u71 Z717 71),Z1823,Z2761,Z4049⟩,⟨Z1013,Z2064,(R u121 Z2944 121),Z4138⟩,⟨Z1292,(R u124 Z2269 124),Z3351,Z1292⟩⟩,⟨⟨(R Z495 u3 3),Z1547,(R Z2486 u128 128),Z3823⟩,⟨Z778,Z1883,Z2819,Z4069⟩,⟨(R u70 Z1093 70),Z2112,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4158⟩,⟨Z1347,(R Z2328 u125 125),Z3439,Z1347⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1404,Z2367,Z3579⟩,⟨Z575,(R u65 Z1682 65),(R Z2644 u123 123),Z4017⟩,⟨Z902,(R u70 Z1950 70),Z2858,(R (R Z4106 u50 50) u114 114)⟩,⟨Z1158,Z2214,Z3237,Z1158⟩⟩,⟨⟨(R u65 Z409 65),(R Z1478 u125 125),Z2409,Z3707⟩,⟨(R u70 Z664 70),Z1760,Z2721,Z4036⟩,⟨(R Z949 u67 67),Z2016,(R u57 Z2916 57),Z4124⟩,⟨(R u57 Z1235 57),Z2241,(R u64 (R u32 Z3284 32) 64),(R u57 Z1235 57)⟩⟩,⟨⟨Z463,Z1516,Z2433,Z3760⟩,⟨(R u71 Z726 71),Z1831,Z2787,Z4054⟩,⟨Z1032,(R u57 Z2074 57),(R u57 Z2956 57),Z4143⟩,⟨Z1306,Z2297,Z3375,Z1306⟩⟩,⟨⟨Z519,Z1575,(R u57 Z2502 57),Z3837⟩,⟨(R u1 Z811 1),Z1895,Z2835,Z4073⟩,⟨(R u70 Z1100 70),Z2140,(R u57 Z3112 57),Z4164⟩,⟨(R Z1370 u123 123),Z2334,Z3508,(R Z1370 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u124 Z1416 124),Z2374,Z3596⟩,⟨Z590,Z1693,Z2653,Z4022⟩,⟨Z916,(R u7 Z1974 7),Z2889,Z4111⟩,⟨(R Z1186 u8 8),(R Z2221 u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z1186 u8 8)⟩⟩,⟨⟨Z421,(R u32 Z1482 32),Z2414,Z3715⟩,⟨(R u70 Z673 70),Z1784,(R Z2747 u125 125),Z4040⟩,⟨Z975,Z2043,(R u57 Z2924 57),Z4128⟩,⟨(R u121 Z1252 121),(R u124 Z2257 124),Z3321,(R u121 Z1252 121)⟩⟩,⟨⟨Z474,(R Z1528 u96 96),Z2462,Z3786⟩,⟨(R u71 Z732 71),Z1843,(R Z2802 u114 114),Z4059⟩,⟨Z1041,(R u57 Z2081 57),(R u57 Z3013 57),(R (R Z4148 u50 50) u114 114)⟩,⟨(R Z1318 u122 122),Z2306,Z3386,(R Z1318 u122 122)⟩⟩,⟨⟨(R Z526 u67 67),(R Z1581 u96 96),(R u121 Z2525 121),Z3854⟩,⟨(R u65 Z830 65),(R u6 Z1909 6),Z2839,Z4079⟩,⟨Z1110,(R Z2166 u122 122),(R u57 Z3122 57),Z1110⟩,⟨Z1375,Z2342,Z3546,Z1375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1812795 ok1812795)
