import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2227995 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (lf 169328817668149) (lf 14832738507) (lf 128108474212521)) (node (node (lf 14161207443) (lf 1523857) (lf 14161207443) (lf 14161207443)) (lf 101717107875993) (lf 1540282755446259734) (lf 16980549845)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 106115691372719) (lf 139103322218709) (lf 141304358985919)) (node (node (lf 125905692598437) (lf 125359358771296) (lf 125905692598437) (lf 125905692598437)) (lf 125907840311491) (lf 195720318353509) (lf 3391797))) (node (node (node (lf 1188972293469110281) (lf 3539325) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 9002857885867424759956) (lf 14966989007) (lf 8389501005)) (node (node (lf 117110136283283) (lf 15436226662) (lf 117110136283283) (lf 117110136283283)) (lf 9150449853405433495704) (lf 1794139) (lf 2039929)) (node (node (lf 4093878293) (lf 1523798) (lf 4093878293) (lf 4093878293)) (lf 9371810785588483047582) (lf 53332690034719) (lf 141304358969537)) (node (lf 1333122667527872520) (lf 127007083520195) (lf 9003074085041039229124) (lf 3211591))) (node (node (node (lf 1417373) (lf 15301910628) (lf 1417373) (lf 1417373)) (lf 855785096552530070) (lf 6510223433) (lf 140203773452495)) (node (node (lf 100615985488019) (lf 123155503644696) (lf 100615985488019) (lf 100615985488019)) (lf 68723570810909) (lf 8191345281055680184474) (lf 1153058409375531192)) (node (node (lf 4228112411) (lf 138551351017536) (lf 4228112411) (lf 4228112411)) (lf 141300197728441) (lf 1144036915530023070) (lf 3514795)) (node (lf 11879686309) (lf 110514274869385) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 927837191354318982) (lf 14630838362) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953542169) (lf 186923151433748) (lf 2056437)) (node (node (lf 119309428007063) (lf 126455112319016) (lf 119309428007063) (lf 119309428007063)) (lf 139100905971885) (lf 53332555767837) (lf 139105067180253)) (node (node (lf 53328528793625) (lf 136353669906516) (lf 53328528793625) (lf 53328528793625)) (lf 15235342531) (lf 141302345474265) (lf 3227925)) (node (lf 97318524526761) (lf 1486237360290627659) (lf 7047258153) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 1387141674337476628) (lf 15906513101) (lf 1049465172316979368)) (node (node (lf 1220629) (lf 13422960712) (lf 1220629) (lf 1220629)) (lf 106115288703129) (lf 136903762026697) (lf 16443416757)) (node (node (lf 120407194820755) (lf 116560447045686) (lf 120407194820755) (lf 120407194820755)) (lf 140200686117023) (lf 139103053717709) (lf 140204578824415)) (node (node (lf 1026915284316102788) (lf 139653010145376) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125908377215173) (lf 130307766132963) (lf 3522869))) (node (node (node (lf 6198790635083801870468) (lf 1187973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1499191) (lf 16040714443) (lf 138554371768492)) (node (node (lf 117110136348821) (lf 16912621692) (lf 117110136348821) (lf 117110136348821)) (lf 103916399648923) (lf 1558296054712582170) (lf 141303956283577)) (node (node (lf 12684861595) (lf 15436562534) (lf 12684861595) (lf 12684861595)) (lf 11806208975238779568176) (lf 52232909938767) (lf 141304224555201)) (node (lf 97318121824421) (lf 1035941177416278150) (lf 9003074083391570215076) (lf 3457353))) (node (node (node (lf 253969) (lf 17046741118) (lf 253969) (lf 253969)) (lf 1515577) (lf 941365585509941392) (lf 131407076245678)) (node (node (lf 819742003734659206) (lf 138548666662936) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115557187741) (lf 9224371956382669815962) (lf 17114816731)) (node (node (lf 10805829783) (lf 119860189937736) (lf 10805829783) (lf 10805829783)) (lf 7121298999747529801888) (lf 1585320401457348688) (lf 3227913)) (node (lf 15906218149) (lf 128107668906181) (lf 1071984270166769830) (lf 3391835))) (node (node (node (lf 401425) (lf 16644104312) (lf 401425) (lf 401425)) (lf 66524279119897) (lf 117112149942421) (lf 2056419)) (node (node (lf 101715094446217) (lf 100067638165556) (lf 101715094446217) (lf 101715094446217)) (lf 9298023808194401697948) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 53330676293661) (lf 15033172054) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 9445746397716005191888) (lf 3424537)) (node (lf 797232803100295312) (lf 113263389532354) (lf 8121032777) (lf 3408231)))) (node (node (node (node (lf 1351813) (lf 3539321) (lf 1351813) (lf 1351813)) (lf 103915996995733) (lf 8707854109071898132676) (lf 199018987487306)) (node (node (lf 46732801187861) (lf 1187926) (lf 46732801187861) (lf 46732801187861)) (lf 136901614280857) (lf 123709622395033) (lf 991319)) (node (node (lf 981871590655615122) (lf 125356540198966) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866543) (lf 9298167940976811344028) (lf 1153061709118554302)) (node (node (lf 127005338443943) (lf 139653278580836) (lf 127005338443943) (lf 127005338443943)) (lf 8412670170696942895236) (lf 125909316706469) (lf 3408193))) (node (node (node (lf 630801) (lf 12214902838) (lf 630801) (lf 630801)) (lf 105015777091751) (lf 8781650092566125297862) (lf 1135037413527748780)) (node (node (lf 7822230220957885309060) (lf 98966247473176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9224227824150620029082) (lf 122610379350171) (lf 141303956185305)) (node (node (lf 14832378013) (lf 109964048269376) (lf 14832378013) (lf 14832378013)) (lf 106115691421881) (lf 140202833862875) (lf 1157564758855778496)) (node (lf 101716168335497) (lf 44535120437257) (lf 131407277777123) (lf 3342667))) (node (node (node (lf 1433745) (lf 11275395112) (lf 1433745) (lf 1433745)) (lf 66524279136309) (lf 14698586323) (lf 7449747505)) (node (node (lf 10330428896601853558792) (lf 12483625000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 139100906021045) (lf 68725987057755) (lf 208915598770268)) (node (node (lf 12819095707) (lf 136352864600136) (lf 12819095707) (lf 12819095707)) (lf 9445602264933327044768) (lf 1585320401457250336) (lf 3260685)) (node (lf 12819243183) (lf 7969930299079227113608) (lf 57731273498697) (lf 3408225))) (node (node (node (lf 1450129) (lf 10201735192) (lf 1450129) (lf 1450129)) (lf 66524279021593) (lf 134705007206597) (lf 1859763)) (node (node (lf 6789122479188201341064) (lf 116560312827956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1564735) (lf 139103322218715) (lf 139104127525053)) (node (node (lf 106113677910169) (lf 16912449622) (lf 106113677910169) (lf 106113677910169)) (lf 55531042086981) (lf 9445746397715736690848) (lf 3244315)) (node (lf 12550840499) (lf 5167996997) (lf 136904835916005) (lf 3441003)))) (node (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (lf 101716973625493) (lf 6375989319) (lf 893005)) (node (node (lf 99516071190675) (lf 15033573472) (lf 99516071190675) (lf 99516071190675)) (lf 136901614182553) (lf 1008925627771322520) (lf 1040439)) (node (node (lf 1946378261) (lf 139650191573046) (lf 1946378261) (lf 1946378261)) (lf 7084410014100092207262) (lf 1826911) (lf 141304359002361)) (node (node (lf 1035923583082487942) (lf 138555109113976) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630687899719) (lf 134705812644037) (lf 3522881))) (node (node (node (lf 1679505) (lf 14228168788) (lf 1679505) (lf 1679505)) (lf 105015642841239) (lf 6510223439) (lf 909391)) (node (node (lf 1252030385236410391) (lf 109961363914776) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1548349) (lf 122610245066907) (lf 1153058410180968664)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (lf 141300197744825) (lf 140202699612367) (lf 3350935)) (node (lf 8560081976655523119240) (lf 12101532530700077006856) (lf 131407277777063) (lf 3424597))) (node (node (node (lf 1695879) (lf 12886007872) (lf 1695879) (lf 1695879)) (lf 31339772715033) (lf 14698569875) (lf 13577299093589848621104)) (node (node (lf 119307280507029) (lf 11274993704) (lf 119307280507029) (lf 119307280507029)) (lf 106115557138589) (lf 51133398294557) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 119860995244116) (lf 14966841503) (lf 14966841503)) (lf 14161584323) (lf 123710025179345) (lf 3211535)) (node (lf 16040583343) (lf 8560262142083443753096) (lf 7047274537) (lf 3514795))) (node (node (node (lf 12013707411) (lf 12080783412) (lf 12013707411) (lf 12013707411)) (lf 136901614297269) (lf 9003002018649834406036) (lf 16712114405)) (node (node (lf 7969822190145161576584) (lf 125356405981236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115691405495) (lf 121510733455517) (lf 9445872513899808129212)) (node (node (lf 8264866511433774596240) (lf 126458467762266) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 112713432342723) (lf 15504007363) (lf 3424553)) (node (lf 12550824083) (lf 7315497029) (lf 136904835915945) (lf 3408241))))) (node (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (lf 1387141674337476628) (lf 15906480331) (lf 136904835670185)) (node (node (lf 12013756563) (lf 12885426193) (lf 12013756563) (lf 12013756563)) (lf 136901614297257) (lf 123709622493385) (lf 16980549813)) (node (node (lf 120407060603027) (lf 12483739702) (lf 120407060603027) (lf 120407060603027)) (lf 106115691372703) (lf 123709890928797) (lf 141304358887647)) (node (node (lf 125906229469349) (lf 126458870415456) (lf 125906229469349) (lf 125906229469349)) (lf 125908377182403) (lf 1603340847951945796) (lf 3424565))) (node (node (node (lf 1188989885655154697) (lf 3383707) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 9002839869819446395028) (lf 16040730831) (lf 139104127590605)) (node (node (lf 99516339658901) (lf 16643981329) (lf 99516339658901) (lf 99516339658901)) (lf 9150449853405299277976) (lf 52233044189259) (lf 206716307046456)) (node (node (lf 6241624093) (lf 14631256154) (lf 6241624093) (lf 6241624093)) (lf 9371806279240076607646) (lf 53332690001999) (lf 141304358772929)) (node (lf 1333122668064743432) (lf 127007486189767) (lf 9003074085041039229092) (lf 3227975))) (node (node (node (lf 1679517) (lf 15436128358) (lf 1679517) (lf 1679517)) (lf 828762948696850582) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 711652314142883974) (lf 125354526933016) (lf 711652314142883974) (lf 711652314142883974)) (lf 1423205656265465884) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 6375596055) (lf 139650862661696) (lf 6375596055) (lf 6375596055)) (lf 141300197728433) (lf 1843297) (lf 3547567)) (node (lf 12685025453) (lf 128107668906183) (lf 1071984270166999238) (lf 3424599))) (node (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (lf 66524816023605) (lf 186922681532436) (lf 2007267)) (node (node (lf 88520954912905) (lf 136350717116456) (lf 88520954912905) (lf 88520954912905)) (lf 139100905971869) (lf 68725987057741) (lf 141304224719085)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 14161633475) (lf 141302345474257) (lf 3277077)) (node (lf 106114751783085) (lf 120410416455883) (lf 66527500738633) (lf 3457381)))) (node (node (node (node (lf 106662426886276) (lf 3449251) (lf 106662426886276) (lf 106662426886276)) (lf 103916265447603) (lf 14832738501) (lf 1117020816129196200)) (node (node (lf 29139004497941) (lf 14227767313) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184565) (lf 119311307448473) (lf 9298276040562678857908)) (node (node (lf 120409073901723) (lf 12214517814) (lf 120409073901723) (lf 120409073901723)) (lf 105015911309487) (lf 139103053717661) (lf 140204578693311)) (node (node (lf 1026919682362613892) (lf 126459138850916) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 125908377247941) (lf 128108474425541) (lf 3424567))) (node (node (node (lf 7379382255801213173892) (lf 10201636888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1396149973103861782) (lf 14966972615) (lf 130307430383788)) (node (node (lf 6641530511650192507012) (lf 17046683665) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015911276699) (lf 122610379350227) (lf 136905641238745)) (node (node (lf 14832345243) (lf 16644522104) (lf 14832345243) (lf 14832345243)) (lf 11806208975238779568160) (lf 69825364451415) (lf 141303956119745)) (node (lf 101716168335525) (lf 1035941177349128326) (lf 9003074085041038983332) (lf 3490121))) (node (node (node (lf 647185) (lf 1105937) (lf 647185) (lf 647185)) (lf 35737953558581) (lf 1008921229322190992) (lf 139654017433774)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (lf 139101174472891) (lf 1810525) (lf 17114816699)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (lf 9445602264933595545776) (lf 12986944728738600452128) (lf 3178765)) (node (lf 15906349229) (lf 119310502109321) (lf 1071983720075411622) (lf 3277149))) (node (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 35737953443865) (lf 121510599237829) (lf 2056403)) (node (node (lf 119307280490633) (lf 12483723316) (lf 119307280490633) (lf 119307280490633)) (lf 9298023808194401632412) (lf 105180088500219139439820828) (lf 141304224653501)) (node (node (lf 53330676293657) (lf 15301640278) (lf 53330676293657) (lf 53330676293657)) (lf 46734412161093) (lf 8302034753247350751392) (lf 3473689)) (node (lf 864788446912544912) (lf 119860593524939) (lf 8121032745) (lf 3424615)))) (node (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (lf 99517816152213) (lf 1695823) (lf 1941613)) (node (node (lf 1243022086335823893) (lf 14630469649) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 106115288604825) (lf 136904298930329) (lf 991287)) (node (node (lf 981886983952629915) (lf 126456051843126) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551866527) (lf 9298167940976811278492) (lf 1153061709118423230)) (node (node (lf 127005875314855) (lf 136354877866086) (lf 127005875314855) (lf 127005875314855)) (lf 8412670172895966150788) (lf 134706081112293) (lf 3440961))) (node (node (node (lf 147339658625040) (lf 1523845) (lf 147339658625040) (lf 147339658625040)) (lf 105015777091735) (lf 1712209) (lf 1957999)) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (lf 1126004373065261210) (lf 121510733439131) (lf 141303956185273)) (node (node (lf 12684861589) (lf 116561118134336) (lf 12684861589) (lf 12684861589)) (lf 141300197744829) (lf 123710025195679) (lf 1157563659344150720)) (node (lf 128105521160359) (lf 12101532530700077023300) (lf 128108608643271) (lf 3178833))) (node (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 35737953558569) (lf 14295916739) (lf 7315726417)) (node (node (lf 10330428900450345598984) (lf 105564391079976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139100906021037) (lf 53332555816989) (lf 208915598770236)) (node (node (lf 14966579355) (lf 138551887888456) (lf 14966579355) (lf 14966579355)) (lf 9445602263833815416992) (lf 1585320401323032608) (lf 3293453)) (node (lf 16040468655) (lf 8560226109437932765320) (lf 57731273498665) (lf 3440993))) (node (node (node (lf 1712273) (lf 11274616849) (lf 1712273) (lf 1712273)) (lf 106115288719541) (lf 121510330671253) (lf 1728691)) (node (node (lf 7969714099905612644488) (lf 12080300084) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356211743) (lf 123709890977949) (lf 9445872513900345131228)) (node (node (lf 123705863954585) (lf 17046683734) (lf 123705863954585) (lf 123705863954585)) (lf 1459212463857270853) (lf 9445746396616225063072) (lf 3277089)) (node (lf 12148170899) (lf 5436448837) (lf 128108608659657) (lf 3457387)))) (node (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (lf 103915996881045) (lf 7449862223) (lf 8389501029)) (node (node (lf 117108257235091) (lf 15301640209) (lf 117108257235091) (lf 117108257235091)) (lf 7084382990303170461848) (lf 1117015867454554264) (lf 843863)) (node (node (lf 4093878299) (lf 12886425664) (lf 4093878299) (lf 4093878299)) (lf 9371810785588751548590) (lf 53332690034775) (lf 141304359002337)) (node (node (lf 1035927981531652230) (lf 139654620758136) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1468229558850879559) (lf 128108474179749) (lf 3547567))) (node (node (node (lf 1286277) (lf 1089622) (lf 1286277) (lf 1286277)) (lf 100617327796375) (lf 53331750395977) (lf 8523735143)) (node (node (lf 87421443301523) (lf 116558433779736) (lf 87421443301523) (lf 87421443301523)) (lf 35738221977629) (lf 122610245001371) (lf 1153058410180968632)) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (lf 141300197744817) (lf 140202699612319) (lf 3416479)) (node (lf 8560118005452542083208) (lf 114912455614661) (lf 128108608413863) (lf 3473749))) (node (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 66524279136297) (lf 1744981) (lf 1657385143260282928)) (node (node (lf 119307817394327) (lf 119858042454056) (lf 119307817394327) (lf 119307817394327)) (lf 139101174472885) (lf 68725718605901) (lf 1711436585126035516)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15235326147) (lf 141302345490649) (lf 3244303)) (node (lf 1071961176731410598) (lf 1663051) (lf 66527500754985) (lf 3539297))) (node (node (node (lf 14161191059) (lf 12214255633) (lf 14161191059) (lf 14161191059)) (lf 106115288719529) (lf 9002984002601856041108) (lf 16712114389)) (node (node (lf 7969822190145161560200) (lf 126455917625396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115691405487) (lf 139103053766861) (lf 9335178535360133824700)) (node (node (lf 8265006124671624773776) (lf 136354072559706) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 117111478853827) (lf 126459139875010) (lf 3457321)) (node (lf 837769598330101906) (lf 7315628109) (lf 128108608430249) (lf 3441009))))) (node (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 169328549208084) (lf 14027432133) (lf 1117020816129425608)) (node (node (lf 14161240211) (lf 12886089792) (lf 14161240211) (lf 14161240211)) (lf 136901614297241) (lf 136904298930389) (lf 16443547861)) (node (node (lf 120409073885339) (lf 105565330604086) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117047) (lf 139103322218701) (lf 141304358887615)) (node (node (lf 125906229502117) (lf 136354475212896) (lf 125906229502117) (lf 125906229502117)) (lf 117111747322053) (lf 195720049893444) (lf 3473717))) (node (node (node (lf 1188989886728896521) (lf 1106053) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 9002857884217955877012) (lf 13893198023) (lf 139104127590573)) (node (node (lf 117108525703317) (lf 16644186232) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559987) (lf 1558297154291458122) (lf 141303956283625)) (node (node (lf 10805813403) (lf 15033909344) (lf 10805813403) (lf 10805813403)) (lf 1581121) (lf 69825498701911) (lf 141304224751841)) (node (lf 10920940896786848227336) (lf 127007486173379) (lf 8707908163813707907236) (lf 3408201))) (node (node (node (lf 1679533) (lf 16644087928) (lf 1679533) (lf 1679533)) (lf 855785096552431766) (lf 123709085573321) (lf 139654017630414)) (node (node (lf 819738705199775878) (lf 126454038577176) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115557187765) (lf 9224371956933029609626) (lf 16980599003)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 141300197728417) (lf 53332690051153) (lf 3178761)) (node (lf 15906250925) (lf 128106595147913) (lf 1071984270166999206) (lf 3490135))) (node (node (node (lf 139273) (lf 15301927012) (lf 139273) (lf 139273)) (lf 31339638497305) (lf 1531274456545656852) (lf 2007251)) (node (node (lf 101715631349909) (lf 138549740404776) (lf 101715631349909) (lf 101715631349909)) (lf 7084401006900703232156) (lf 68725987057693) (lf 141304224719069)) (node (node (lf 35736342732825) (lf 139652204838996) (lf 35736342732825) (lf 35736342732825)) (lf 15235375299) (lf 141302345474209) (lf 3211543)) (node (lf 106114751783081) (lf 120410282221763) (lf 66527500738601) (lf 3506533)))) (node (node (node (node (lf 1122437) (lf 3473785) (lf 1122437) (lf 1122437)) (lf 101716973740197) (lf 15906480325) (lf 1117020815994978472)) (node (node (lf 46731190542357) (lf 14228267092) (lf 46731190542357) (lf 46731190542357)) (lf 101716973658265) (lf 136903762026649) (lf 1040505)) (node (node (lf 120409073868947) (lf 119858981978166) (lf 120409073868947) (lf 120409073868947)) (lf 105015911309471) (lf 9298167940976811344076) (lf 140203773386943)) (node (node (lf 1026919682631049348) (lf 136354743648356) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 7822338331541218279556) (lf 128108474425509) (lf 3309885))) (node (node (node (lf 7379454313395251101828) (lf 11275378728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 105015777091763) (lf 16040714439) (lf 138554371571884)) (node (node (lf 7822122132367603810436) (lf 17046839422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855787295844221082) (lf 122610379350219) (lf 136905641238713)) (node (node (lf 10805813397) (lf 16912957564) (lf 10805813397) (lf 10805813397)) (lf 11806208975238511067168) (lf 52232909938719) (lf 1157564759124410560)) (node (lf 92919941079177) (lf 1646665) (lf 1892455) (lf 3539273))) (node (node (node (lf 148439304486928) (lf 1187975) (lf 148439304486928) (lf 148439304486928)) (lf 31339772813353) (lf 1008921229322158224) (lf 7449976881)) (node (node (lf 18143619768341) (lf 98967321215016) (lf 18143619768341) (lf 18143619768341)) (lf 103916399665325) (lf 53332555817045) (lf 16846119099)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (lf 9445602264933595545760) (lf 1585320401457348640) (lf 3195149)) (node (lf 1062952877965025444) (lf 128106595131529) (lf 1908841) (lf 3318163))) (node (node (node (lf 1187977) (lf 17046757502) (lf 1187977) (lf 1187977)) (lf 66524816023593) (lf 121510599237781) (lf 2056371)) (node (node (lf 119309428007061) (lf 105565196386356) (lf 119309428007061) (lf 119309428007061)) (lf 9298010295745849426076) (lf 123709890978005) (lf 141304224522429)) (node (node (lf 87045020344130017658339344) (lf 15435874390) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55530505183301) (lf 9445746397716005191840) (lf 3490073)) (node (lf 864788446912512144) (lf 119860593516738) (lf 7047028777) (lf 3359083)))) (node (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (lf 103916265447589) (lf 6376005711) (lf 893029)) (node (node (lf 1243039680132513813) (lf 14630920282) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 136902151184553) (lf 136903761928345) (lf 1040487)) (node (node (lf 981886983818403986) (lf 136351656640566) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551833775) (lf 9298154428528259072156) (lf 1153061708313116862)) (node (node (lf 127005875364007) (lf 138553901154406) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172896167501956) (lf 130307766132933) (lf 3473729))) (node (node (node (lf 1286289) (lf 12885991488) (lf 1286289) (lf 1286289)) (lf 101717107859607) (lf 53331750412361) (lf 909415)) (node (node (lf 30238650343447) (lf 12483493912) (lf 30238650343447) (lf 30238650343447)) (lf 1126003273486450842) (lf 138003542139083) (lf 141303956054201)) (node (node (lf 14832345237) (lf 12885606464) (lf 14832345237) (lf 14832345237)) (lf 106115691389105) (lf 140202833862863) (lf 3187075)) (node (lf 6789194545579406164104) (lf 12101532526851584983048) (lf 128108608643239) (lf 3375445))) (node (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (lf 35737953558553) (lf 14295916691) (lf 1657385143260479568)) (node (node (lf 10330428900450345582600) (lf 109962437656616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139100906021021) (lf 51133398294605) (lf 208915598639164)) (node (node (lf 12819095703) (lf 139651399532616) (lf 12819095703) (lf 12819095703)) (lf 13356277955) (lf 123710025212121) (lf 3326221)) (node (lf 12819226791) (lf 8560262138234951729288) (lf 8121032807) (lf 3473761))) (node (node (node (lf 10134659219) (lf 11275477032) (lf 10134659219) (lf 10134659219)) (lf 101717107974313) (lf 9003002018649834406084) (lf 1126034062429536434)) (node (node (lf 7969822190145161576596) (lf 119858847760436) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823350956087) (lf 121510733455565) (lf 9445872513900345131196)) (node (node (lf 123708011454617) (lf 123159932829786) (lf 123708011454617) (lf 123708011454617)) (lf 1459221259950293061) (lf 15504023779) (lf 3375401)) (node (lf 12550856883) (lf 6241787981) (lf 128108608659625) (lf 3285391)))) (node (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 6936804533563976614036) (lf 14027448523) (lf 8389501029)) (node (node (lf 99516339626131) (lf 15302008932) (lf 99516339626131) (lf 99516339626131)) (lf 9150449853405433594024) (lf 1117012018828214424) (lf 843831)) (node (node (lf 2214830101) (lf 13423296584) (lf 2214830101) (lf 2214830101)) (lf 9371810785588751548574) (lf 53332690034767) (lf 141304359002305)) (node (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (lf 1468229559387799623) (lf 134706081079493) (lf 3178821))) (node (node (node (lf 1417349) (lf 14630821978) (lf 1417349) (lf 1417349)) (lf 105015642742935) (lf 5436448841) (lf 7449927759)) (node (node (lf 100615582834835) (lf 10201251864) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311925) (lf 138003676356763) (lf 1153058410180837560)) (node (node (lf 4228128799) (lf 126456722931776) (lf 4228128799) (lf 4228128799)) (lf 141300197744801) (lf 1008928926708908190) (lf 3449251)) (node (lf 8560118009301034123400) (lf 119310502125765) (lf 131407143526567) (lf 3490133))) (node (node (node (lf 1695903) (lf 14228185172) (lf 1695903) (lf 1695903)) (lf 66524279136281) (lf 51132995510293) (lf 1657385142991847472)) (node (node (lf 101715094462601) (lf 123156577386536) (lf 101715094462601) (lf 101715094462601)) (lf 139101174472877) (lf 68725718605853) (lf 141304224768221)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 13624729795) (lf 123710025179297) (lf 3260687)) (node (lf 1450033) (lf 6107537483) (lf 8121032805) (lf 3375461))) (node (node (node (lf 10403111059) (lf 12215001142) (lf 10403111059) (lf 10403111059)) (lf 106115288719513) (lf 9003002017000365523092) (lf 16712114357)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (lf 106115691405471) (lf 139103053766813) (lf 9445872510601273245884)) (node (node (lf 8265006124671490523280) (lf 138553095848026) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 125907571876035) (lf 1876069) (lf 3506473)) (node (lf 1482805) (lf 14027432139) (lf 136904835899593) (lf 3457393))))) (node (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (lf 169328817643540) (lf 14832771277) (lf 1117020816129425576)) (node (node (lf 7748434236364146507923) (lf 13422362641) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288703145) (lf 123709622493337) (lf 16443547829)) (node (node (lf 102815008776339) (lf 109963377180726) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117039) (lf 139103322218653) (lf 141304358756543)) (node (node (lf 810742502202318980) (lf 138553498501216) (lf 810742502202318980) (lf 810742502202318980)) (lf 125907840344261) (lf 195720318328900) (lf 3506485))) (node (node (node (lf 110512261243017) (lf 1089553) (lf 110512261243017) (lf 110512261243017)) (lf 9002857885867424645268) (lf 14966972619) (lf 138554371768524)) (node (node (lf 117110136316053) (lf 16912449553) (lf 117110136316053) (lf 117110136316053)) (lf 105016045559963) (lf 1558297154291458074) (lf 141303956283609)) (node (node (lf 10537361557) (lf 15302344804) (lf 10537361557) (lf 10537361557)) (lf 35738222010417) (lf 53332690001951) (lf 141304224751809)) (node (lf 10920940896786848227336) (lf 927851487757353094) (lf 9003056068993060733092) (lf 3424585))) (node (node (node (lf 918828892453732484) (lf 16912523388) (lf 918828892453732484) (lf 918828892453732484)) (lf 855784546461073558) (lf 123709085556937) (lf 139654017630382)) (node (node (lf 819742003801809030) (lf 136349643374616) (lf 819742003801809030) (lf 819742003801809030)) (lf 106115557187757) (lf 9224362949183415074970) (lf 16980598971)) (node (node (lf 10805829787) (lf 13422477384) (lf 10805829787) (lf 10805829787)) (lf 141300197695649) (lf 53332689952801) (lf 3211529)) (node (lf 12684992677) (lf 128107132035269) (lf 1044962122311188646) (lf 3359067))) (node (node (node (lf 270353) (lf 15436144742) (lf 270353) (lf 270353)) (lf 66524279119913) (lf 119311307530437) (lf 2007219)) (node (node (lf 119307817394325) (lf 139649252048936) (lf 119307817394325) (lf 119307817394325)) (lf 9298023808194401697964) (lf 68725718556749) (lf 141304224719037)) (node (node (lf 53328528777241) (lf 14630469718) (lf 53328528777241) (lf 53328528777241)) (lf 8338874188302428700867) (lf 141302345441441) (lf 3408153)) (node (lf 106114751766697) (lf 120410416439491) (lf 57731139051561) (lf 3539301)))) (node (node (node (node (lf 1220741) (lf 3506553) (lf 1220741) (lf 1220741)) (lf 101716973740181) (lf 15906611405) (lf 7449976907)) (node (node (lf 46732801155093) (lf 704529) (lf 46732801155093) (lf 46732801155093)) (lf 136901614280873) (lf 136904298930377) (lf 991335)) (node (node (lf 837756402579759250) (lf 123157516910646) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866551) (lf 8265136760400524181660) (lf 1153061709118554334)) (node (node (lf 100617059377319) (lf 138553766936676) (lf 100617059377319) (lf 100617059377319)) (lf 8412634141899923931268) (lf 130307497681093) (lf 3350935))) (node (node (node (lf 237585) (lf 12080685108) (lf 237585) (lf 237585)) (lf 101717107957927) (lf 16040845519) (lf 1135037413527748780)) (node (node (lf 7822230220957683957892) (lf 92369177608216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1126004373065261234) (lf 138003676373211) (lf 136905641107641)) (node (node (lf 12684894365) (lf 17047175294) (lf 12684894365) (lf 12684894365)) (lf 11806208974138999439392) (lf 123710025195727) (lf 1157564759124213952)) (node (lf 128104447402149) (lf 57729259987013) (lf 1612349146718330950) (lf 3162443))) (node (node (node (lf 1302673) (lf 10201653272) (lf 1302673) (lf 1302673)) (lf 31339772813337) (lf 1008921229187940496) (lf 7449944145)) (node (node (lf 10330428900450345598996) (lf 100066832859176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916399665309) (lf 53332555817037) (lf 2072701)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 9445602264933595480224) (lf 12986944728738600452128) (lf 3244301)) (node (lf 11879702695) (lf 8560262142083443769540) (lf 7047274597) (lf 3375457))) (node (node (node (lf 1319057) (lf 10200743953) (lf 1319057) (lf 1319057)) (lf 66524816023577) (lf 119311307415701) (lf 1859795)) (node (node (lf 101715631349897) (lf 109963242962996) (lf 101715631349897) (lf 101715631349897)) (lf 9298023808193998979228) (lf 123709890977997) (lf 139104664395965)) (node (node (lf 87046200935750735069642768) (lf 16643981398) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55531042054213) (lf 9445746397716005126304) (lf 3522841)) (node (lf 12282405043) (lf 1679437) (lf 66527500509225) (lf 3391851)))) (node (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (lf 103916265447573) (lf 7449747535) (lf 1024109)) (node (node (lf 86321931657363) (lf 15033171985) (lf 86321931657363) (lf 86321931657363)) (lf 136902151184537) (lf 1117015867454554312) (lf 1040471)) (node (node (lf 2214830107) (lf 138550679928886) (lf 2214830107) (lf 2214830107)) (lf 140200551833759) (lf 9298167940976408625308) (lf 1148555359906676926)) (node (node (lf 819750800968704134) (lf 139653412798566) (lf 819750800968704134) (lf 819750800968704134)) (lf 1630279) (lf 130307766132901) (lf 3506497))) (node (node (node (lf 1417361) (lf 13422862408) (lf 1417361) (lf 1417361)) (lf 105015642841255) (lf 5436465225) (lf 1040495)) (node (node (lf 47832447000599) (lf 105563317338136) (lf 47832447000599) (lf 47832447000599)) (lf 1126004372998078618) (lf 121510733373595) (lf 136904835801273)) (node (node (lf 14832607389) (lf 119859653066816) (lf 14832607389) (lf 14832607389)) (lf 106115691389089) (lf 140202833862815) (lf 3219847)) (node (lf 8560118009301034123428) (lf 12101532530700077023240) (lf 131407277777095) (lf 3391829))) (node (node (node (lf 1433735) (lf 1523847) (lf 1433735) (lf 1433735)) (lf 66524816023607) (lf 14698569923) (lf 1657385143260479536)) (node (node (lf 101715094462613) (lf 116559507521576) (lf 101715094462613) (lf 101715094462613)) (lf 106115557138605) (lf 68725718605909) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 14227783764) (lf 14966579351) (lf 14966579351)) (lf 13624713411) (lf 141302345490653) (lf 3162383)) (node (lf 16040452263) (lf 8560262142083443769480) (lf 7047274569) (lf 3490145))) (node (node (node (lf 10403094675) (lf 12080021521) (lf 10403094675) (lf 10403094675)) (lf 101717107974297) (lf 8117540287063797563540) (lf 16980582645)) (node (node (lf 7969822186296669536392) (lf 123157382692916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823350956063) (lf 139103053766869) (lf 9445872513900345000124)) (node (node (lf 7084274890716363292816) (lf 125358956118106) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1459221260487196741) (lf 15369789635) (lf 3408169)) (node (lf 12282388627) (lf 6241755205) (lf 136904835915977) (lf 3375473)))) (node (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 9002857885867424759972) (lf 14027448519) (lf 7315693645)) (node (node (lf 117108525670547) (lf 15435874321) (lf 117108525670547) (lf 117108525670547)) (lf 9150418326558640242840) (lf 1117015867454455960) (lf 712759)) (node (node (lf 6241394717) (lf 14228602964) (lf 6241394717) (lf 6241394717)) (lf 9371810785588751483038) (lf 69825498701915) (lf 141304358969569)) (node (lf 1333122668064800809) (lf 113812943986883) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 1679493) (lf 15033475168) (lf 1679493) (lf 1679493)) (lf 855785096552530086) (lf 6510223437) (lf 8523735143)) (node (node (lf 100615985504407) (lf 119856968712216) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311901) (lf 9224371956933029675210) (lf 1121530463204868280)) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (lf 106115557171361) (lf 1144037465621381278) (lf 3482023)) (node (lf 8560118009301034107016) (lf 128106595147973) (lf 127008828350631) (lf 3539285))) (node (node (node (lf 1695919) (lf 1106006) (lf 1695919) (lf 1695919)) (lf 35737953542185) (lf 186923151433796) (lf 1657384043480219696)) (node (node (lf 119307280507017) (lf 125355600674856) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472861) (lf 68725987057749) (lf 141304224768189)) (node (node (lf 35736342749209) (lf 126458065109076) (lf 35736342749209) (lf 35736342749209)) (lf 14161600707) (lf 141302345490641) (lf 3326223)) (node (lf 4362477609) (lf 6107553867) (lf 7047258185) (lf 3391845))) (node (node (node (lf 12013723795) (lf 1523729) (lf 12013723795) (lf 12013723795)) (lf 136902151184567) (lf 9003002018649834291348) (lf 16980549861)) (node (node (lf 155033153011739) (lf 138550545711156) (lf 155033153011739) (lf 155033153011739)) (lf 140200686117051) (lf 123709890928845) (lf 2089087)) (node (node (lf 99517413531813) (lf 139652607492186) (lf 99517413531813) (lf 99517413531813)) (lf 117111747289283) (lf 1603340847951945796) (lf 3522857)) (node (lf 1387141674337476628) (lf 13758980293) (lf 136904835899561) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2227995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4e2ee8ad995b21a8a5a8c62b0de92d3e36284f10ded2d265a28b48969b05ac5384b4b8c561bea5a4cb2d019615f45668039006e00d4414862b0df611b405880ad03e601dc15a8880968f0fa42644b458d8e22025a1c6c30de52cb656588910c2a2cb259ec57b0ce92cb60448b2d167222623a1c7430f312cb615c8b3d01962d042a182b9167a15f45668039006e2d0c596849908da18ac37986c3167d2d0e5668b430b021f8c39f87850d760ae40448249042e07fc43c4b43959a173401a88290bbe222424480b1042e1aea5a0c719167f1a5c4564b3d811222a430d8b3911321b64446848911122c7c40d873d0fc22cee2ef85808db3137c36c84609673123c2428889111a2cde1b78a150b0d1b6652d86d8966b1b2c38849a993521f82599c07100de1a7c34b887d115a0c143908350966309e40f7821e965f110432a4b2d8bee2cae4488b298d362282593c4410cbd2c962ee86a29647186c36c4b2189960da423e4b1f8c361b4a58ec1f300152c6e27286d096330b444404b1783e2220258ac2b9043d2c4e38c86f296230c3c4404a0394061da2587c6150bba15fa586c16b065d1d363a6804c96171c3c37984f70a792c1614781be95a701c4037826304a22b4c4424afb811e118a566cacd15f6221433b88a50cfe22742ee867f113a2c2434188790cee2c144524b09900e1cec3ef8b078c2a1602582c2630d452bee5668afb16070b2c4404b018e9600ca57dcafb15992bf6047820495f72bec33b8afc95ff1a4c43e4afd914a1a3456288ac95f719dc452807100de0d3c38e8ade959b2b34446867b15952b7e34688ac959b2b3456f4af990362bde39e8783040526ae4d5880895eb1cec40b8af38c2e1b42578c2ff069d2bbe0de819310f92bb60c98aa895bf2b7c44c88a909be227430d8ac9114a19f443c86d110361cf43dc87e115d622242ef8ae495d712544388ae9811e1182573c5fb04e221d2572c36f0afd2b8e15e820295c31a444524adf91522b24452867b0cfa19e42478493111a21e444e888910e2186c56ec36f0bbe023c56dca150afd2b664038ad78e761f7c2c04ad58c361602569cac710f92b4640f8a1908c12b3e44e8acd8cf22b2e4528ac98d222242563c30506a12b1617f888095870af436a4ac1811e080a55fc57f13561f8255ec5df15770dbc55cc57f1426117a55bcab3156b281c2c04ab3811e099410242e986ae0ffc1c942e785d201041734ab188a2130a557c27b155b064c0de4a1d85be2872555c409080a1682554c27b047d2a965528aa78a0a188c3794aa594661bcc37a850714392a8e387871306122772550c40f008e141c3174a9f88160e3254ec9471537123c4b44a9988160e4a54bca9711aa17844a64a978bda177c46f4a9592d6173c4b64a9185ba188c3128a90952715d42d34a919386011c547c2df0ded0b7637986f505ba270e27e89c2951b0c14361871295170b6c1104a898746170a543c37d0b4d2a160f381be8f531ffc3d44a838c261682540c51b0a9929fe3518a0b100d29f60e3804694f719f414886bc94f319f414886ba94ef184c32d4a75940e07fa3e1c80b0f851f0641187c094e7077c0d3475f83e20b1410f4739809a1ce43af4a7188821542537c7bf0f1207fa524ca49077129b63db88190fa129ae52787a694d309e435f4a67821a0ada532c2db0ded1dfe3a1877e8ef3202c3bc42098412297652e86d494c728544f64a618712168252fc305144129764d4878294b726a43dc4a3b85f228ea52cc1930b8928fe0fa830f147d295e2c28a55948e1dda529c6410e1d29460ea8060949f1cf43e94a4d84f219f435e4a4b8cfa0a2c35e478190321e02524c7a5148f20643ef476d8fb21db2522c73d1011290e3018a08948307c451fc6cb056128f616882b0947707d41204a39843616a251bc38b008d28d60f7827904811dee39f877a946718940234a318bf228be14a86ba945b201c515c819102d28a639586b8944f0a2c35d4a258d960bfc4dc4a238d8a130a510c1ef04e6090250fc45109da130a3c4c7430f11287616e8046943720643c0820494331d043de4a178e4e1af250ac46314271f8c3ff87ba94230814507c7bd0fb21e1a506c7a5141720643db4a098cfa0a3c35f4a0793921e12502c8091407202c3fd4a018cee1c9c4ffc27f0d7527f638e86f293f709fc35e49f987120f624fbc7ab0ef927d62f886b88f571d043d547a389121ae23adc75b100a1e8a4f9c2db06a527c60f78279048527be205804693db0dbc2c249eb8e3e124c35e49d5880227523d7c7af10261e724f4c5a70b4610341c649dd885a27724f3c643085a01824f2c67d0ce9278e30d861093c3186c4d9861113bf20543f6c8230fd927760ec806093b71b9c15749d98c6a260a4ebc667055d275620186f293a719cc15484c293a3230404788f6939f022423049cd826e0ac24e5c10d0985272639f87e2938f0dbc22f49c588b2115c00549c389f6011a4e0c1f900151d6638c87128e9b1d6439bc0330e6e1d324dfc73b0f0208024dec5dd0b0126ee34086fa937307c416282b0936f19c44d349b58c3a26ce15e86d293630dbc4a5439f873e26be1f38366935b1d6402649ab8da226a639e881a934f064c2e349a5814e11ea4d1c1830b4d26861318904933f094412b88ec8bab17544c685cf132517562ee85d51315) (ReplayFast.packedGroup 6 0x7d40f8887d10f22f0e12582bd173e1b6a5e0cba50d962f041574ba3896604345d18674978322945dfc1f515fd2ede1b4845e8b6f16842db8366974b00dc01a86ed174a07d40f8887d05de1c845bd4ba5974a2ec638f8aca975f213441489c4974b1bb436580e1007200d428b851308a21c5c33a8a671747014c0288b790c912dee34988a481c3132c027884d0a3203845d18ac9114a19ec5d88885176a21f45df827903de2ee45bd85570e0e226451a8bb701861f44050873b0442205c5d74b7b976a21f45df81ef1592229413c8bb11746038433d8ba500a6013c01b8035149a1214236853d04421b242588b7b05d52efe5da887d17622e8c5d28037006a0bbc4408bbd83ea0c3c5ddc6cb055d2ee6037806d052212345cd4bb780de01b42a4854d088205ac444887109120a445cd4bb58d3e22425d9c6170cad2ec64488ba3159222945d68b64975f0ae45d288a909961b525d6c72100e201bc1828bab84fe0d425d4ca3f11012e9e0fa82b6974b0384029804f09ee140429e4ba381c2014c027853f09da15025d0c6d5173f20843c48200973b07c41584b9b814e03ea5ccc54d172f1b545caca2b0fa12e4e35f827f0e5d2b1e038806f0e3a2b1a5c3c089170d1d063a087d697230bc45c7c6570c661c425c6c0a104492e2e0f882ae85430a7405382a09713044415b4b8786d211ea5c2cb7d0ce91d6e3ad804c970711042a4478b90161e2a3f5c80b0fd52dde1008a0713d92dce038806f0492095c4f9888481c3224459f8039006a038428b85310a2903860708acd16e503865bb80e08e7f1cfc44e4b818be22ca23a0cb270e8220025bfc0371052061a5bbc8910d3e2dae43e8b6783ea2202070cb6716ee013c0298b6b0a7a12c40708b7296fb00242bd4ac5958a1c42070c67511222234027884d1592229438c8b2b0aea2de444e8735064e021c39f86bb01c221c4063808f04f221e239fc5cd0e7d1ede3db873b0fa215325bdc30f056d2de642688290af2002a5b5c8910aaa2daa5bbc053009e00e401a84af0a2a1b0c2a04b7391222dae5b58ae0949f293c4044b6b80a6013c01c803516d6155c29f87190a2d2dae4488b6b007200d435e86770a2e14542988b3e96d72dac448888d099601bc036824916de21e45bb887101e602245b9888c96ef2dbc43c808f08c21ef43a087870d3e21f41418ab310e92dd600f8a7296e728442304b7182d615325b5c88d0996014c027884d007200d40598b73113214fc28b8ac9114a1c6433b8b6b0d7a21e45b8824910e2031c047827f08c222143db816b0e761d9c0674b7391222b842ab8b6b16ce2244027884d007200d45b880c7018607dc34b869b115a228429885150d8619dc35c86750d7a16c4119871096e301bc036803510522db405e8285015e03ea5b6cb6511212dae037806d009e21345b58ac9114a2934063829101f52dae448804f109a01d40648a4d15c12d9e4488053009e12ac2a08b6d16ce19cc3358b69056222025b4c69f162221f25b3c4ab007200d428785550a2a013c02985410e361994446889109962d9c4388b6b05722da443c8b6f8d221a7c452827910f92da60478461141e2da25b6c04f006a02140884b6b8d7a2b825b4c24904052d9e448806f00da013c4268b6916ce03cc07d808101920a145704b69912229ec5704b67806a20a403d80ae96cb1a7c43e4b57962e19d2585c1df0cad1f8e039806f0e3e123c2b788890996271a39fcb3f161622a430d85810fc21cf440d873f11121224247888d0fbf226426f86d08e7f2c2c454861b0b021f8c39f87bb0d6201cc03787df111a0dbc22f84cb09be135c44c8895163714c42b747df8d6222a430d85810fc21cf440d87df0e761fe43e8848d090a21c444c8b1b0da2138c2688b5711292c2e58387e30e7e1eec36186b10afa2b3401c80370c561bcc2658b0b1132123c2428889138e2232585c6c3159a1ac401b857d007218ac37984cb0fbe1cec3e88b0b111a122427b8889112a2d8e2208b5b8a361522585c4cb0fc61cfc3dd86b70e6a15f456680371052117c1b788890c062bac43c8b170312088a193cb5b161612544388b3f16c61c64454861b064d2d8e59f8b5b16161224446848f113215f45668039006e18542c087e30e7e1eec23084cb09be22a45b0c6c316bf18ac3794b5d80e201b45ac4b5b8b9a01c4036869f0d3621f445085e110ea2d661418aac96ab11640874b4989ee12fa585cb0b11112ce6154810e96172ce44468485113215f401c80370bbe18ac30a84410b021f7c39d87f9167e1854242848d10e22b34029804f064e19545a086c30c662c2a596c28304851cd6044873510e22cb44468acb092a222459cc36f08c61eec39f87e30c2a161a596c48d15951cd60448b2d0c2a2d244548b55114a1cd4193474b851e1aea39acb3911321d2c26f87348e971b4440d873d0f72118439ac88d0912177c44443279672226445485810fbe1f8439d873d0ece1f443fc881b163e1b4409184df09c613444468895091222245ab806308822c9c32a86390c6e00cc456874b0e421cd4442875702d60c9c02680cf028615425abc0630882195431986390c6e00cc456874b0d921cd438787570a3201340b0855096ab2d5456f4aef80e201b4124825d15dd2d562ee807100de16043ef873b100e1a8c349824904de21f444283050691)) (q (ReplayFast.packedGroup 6 0x319e30184950d81319603b8127015d318e15c82ae8e9f19f43af462989a21b422d5c74f0065009631480248b4b169433185aa98c3100c3164c5f8cf21afa62ec1830d0e1d7a62dc2b906952f1e0fc8bc698b3051c092817898af1b3415b4c558cf217fc35d4c538d2a2592628c1f504f628ec6288961111a217411f818f18a625940c9869512bd314e36587210e221c4c217815700c1314613d81f5047e064c347895e989f195c626c6d30eaf28ac3fc4745870e1682314c04d0eae1d12313c627008a18a25c2c0851709312e0c9823e989317845854c479882311634c8c438d3e25ca620c90b187f1a5c48c4c3d920630ee34f892098731a44349890a986f265c61ac69712d930ce02180410c5530c622884f70dee2ac418ec4bf039604a44ea804686370c7402d831a985f142c2848046985b141428380469857010c02282e49853110431a85d70c2e1952613c223043e04cc0564c258d921b344974c2392fe1b2c49149e993d2004c2d34a5180322942610c3110e21307e1b78c08983b0c5c3894c1b982a160260cc86900c1305e26184c506c60fa2433c129098d204e43388430015068e52a81a28eaf204c3ab4c15940e0802609c35707d130464bd84891291303e007801308f9303638b870f05fe1cca605c8910e762b82569c8130eae0132563c71d04922b4c563887c9813117c509858496f70c3c1234b6f8b9e0dbc1d98a0d08bd2c7638c8bdc95d7206440b8be493f3077c32f49c58b9e15fa10cc2190b4d1cee448873b16512136414884d16391f8e24489f88f7b18741b787b98da2296c22f473f90161ee239dc79909961cec2e685f10bee227444486150e7e13dc55d888c8e7f185426587bd11511cee39f87e30e760384039806f006a00e42b886b90cf6145a39dc73f0fc622444e2888d0cf61cec59f49c58e7e1f8c01c8891006a116c5e785168fc7224433b8b410d711cfe01c805301c21e6439f866f0cd22de45e088808f7b177c5f5473f91221cfc3de87e3159a1cec57747e38f7a2b3401b80390d7618b457787990d9222a40708037006a20a4426803915d6223428b848f0fc622742d085a3071a27141aa81870356171a3f1c48f11122dec50987e295d7132c23584890b42222444e89f395e626a45bd47e190161f823dec8911682224439f8acd0d762dbc3de49c5841a271433a47bd8996038444887990d8a13c444c84f7111a1cfc4f9889d159a1aec12488790f7a1bd43098c0910e212640478a1115d5302601b8829092a0a5c14c8889110a21d42f681df164e1fec40587b908be0da40c385a68f7b09243cc84f7111a132c15c86f10b420da422f87bd0fb21e1c10049f3959a1aec01b80390afa0c9c30a862b0dea27cc43c808f10e2125414c8889152e2aea4f9c051009e09e416889f306321c4c59f473f8be21cfa603c35d07d11da64058768980b1c8435e4c0385361afa600c80b0f4d2ffe050822097fb17745834bfb809e00d45fcc083021d2fd6414884d00152fce2ba8bf183de1a1c33a4ae58c3a2b925e9c829109a1a1c58e867485270a4c1a44bc780fa0ac25b4c16b0aa51e66070807300de00d401c8b690f32143c28a8bc717a622b45e5c68d11491e663cc8aca96a307ec33a479997e2140444c8bcb16d203845f98799115a01440298bdd0d021b0c38986bd0d72192431985cd05e21b0c44e8037007217dc444862b0882185437a82b9066222145fa865517aa1e523cccbf1168a2fc4280889917e62f2c5b484cb0d021e6444286bd04fe2fda3ccc8950a3e2d4415c879917ef1a6443e4bf584920cac194816b03be21c414c88748f331af41248285050621c443a816b03be0cbc3cc879b0fb615325a8c03700722d425f9cbcd17e322445b480350072144c070807300de2f3c2b84bef945a26d25f6ca450d452fae3688be990362f9e40587e10b0128b651686a297cb186c3684be3803e068a5f0c5f10b892f2e070807316d201bc01a80391796144c2b88bdf91222f3e3488697114a1c7c456473b8e7622024fcc5fd13f12f2e5e58aca93f301cc03689f897972f2c0708bcf0be222845ed8bd917bb1b0c3874bdb8e322f6634a88ac97af19745eac7ff0ff92f4e3928570979f2da45e74bd18d2a22825e7c67f0d722f3638c8aee97972da456488a50cfe0144029864b0c921c644fa4bc980a2014c2ba8648978f1c6c2b84b6996d222425e2c575030617d42d34bb194de11825bdc5df160d2da65b48b3e93e701c4037828b13e52da65bd8561007200d434888a5090a145436180e116d21c4a5d2c2b90de92dce2fa85a095a709245698b7310f12dee01a80390a26038456488a511222dec59f4ba38d6e0d425bdc6c30e321c4c5b4889095df22b4546c6971121293e0b5854d149e1a8a4e0c27115de21d23ebc71d15191cf63ec87d68e7700e401a873b1762144a39dcba3061e21f439d871f16f51cee4548ba3061e21f417f888505e21b2c07084cb109a00e401a88291132145c2288ba50cea27040f882ab10f2132415e824b06ae1b5440b881b0e761cf43c887830656080c0b5808910e211ec2468b7a974b2e8c187887d0d9600d401c851708a203840298039174a2f06004810d168d2e965bc869d11412e8e36580e1007200d45d28bc10e321c8438f88a90e2e22142898517178a19c45d182b0978b185c22884cb0cea) (q (ReplayFast.packedGroup 6 0x10ea69bc9a90da510d621a85509a6b09fc33d86bc9a67123445e4d318ce21712697c685071211d2696c38308e930c634086c509ee1bcc37b845118620c72695c6c50dee1bd431289c29a5312546924d2780ca01a40d342dd8d8a0b72232c36f08c934962fe86b8951f1b1427e8a8e9a4712546744d219992195268fc14d069d347600380050031346600f83b898630b7c50e89d5081a131c68c847c863b1b1437b86f3063a130a433c6770d8a13dc37b86f3039611446078c3110ce188c02381290266131c23e8d1b884e304a433c6770d8a13dc37b86f3039611446078c3110ce04cc02389d5098e346603b8cb090cf072c228867709ee303c362847908fa1224206838f008e0d5c4334d17838e061a503ca070409283e50784649a2b023c5088ae89a2717c45494d118bce27b2687c93b0be224f2645c4411915343644f874c970f291c3c08585170e0812267c4cf087710ec2a44d0b8b4e16840e481869a13077c1944d0783be216a682c4411a01340e536845e9a0317c42fe894e8ee31d843b84cff885a0e9a67ec5750be2170a67dc1df164d33e6229838306cd33de2ba85a099eb19c41204cf38b9a1602678c48d19df0a1435e4ced81660902670c67b091a3382675c7610b5533a62fb86b899cf01ac033855099cb287437a4ce3930225ac28d8976912b225400380050f89338614b86bc99bf259466ec69712ad336e34b896699b3264466bc69712d5335614286ba99a727541b3840d08161bca668c8f50a3623ca12dccd104b6099c4744cd1919a0944467452b99a2334c4ba852b12d1334e28f852512cd33464c489730a3625fa667c98509a225ea666c42108560f5a665c5e111a5332621f84390e99331e41486931095331634480a905b20882661c153022133064c484d112fd32fe0a68178997b0e2c2d44cbb8bca293a65cc157018d32de210844c995f32bc65ac61b132132ce31a86109963054c0874caf8afe264239ac735113932b630d857e99571a644814ca98afe1f62653c441003e0eda652c011001e088a651c05900aa14fa650c1570185327e2bc85c2993b17842f5898c805b01b40164c9b9936233c12a88ae993709ac12988b2993322fc05b890c992f11ec09a8474992b07cc22a867498371f14268883c90db1a240f9886c9783010c0874aa5803600642e54a3d91620a14474486d814221ae111822110d3071c0c448658cf61224431c5f70d7d218612f820090bf19ec244885d8bfa1afa42dc16b04d60cba42cc92509a2248a42bc5d3183521563948aa490a71b345e0400b9076002a428c83910ad213e41a8854909720c44294847908e214241ec83f109d20a6422884a904721244114819906e2062402c82f10091fd641587f48fb321043ec47c9905a1f223e3c8330f8d1f1641e87c4904b1b1c51e4061905201823c7c8270f1d00560068014805b00340164029801a00a2015c00d0055008e0328022804301940104061904a0182003c00700c1001600280608017217c005485790ba002a42ac8590015214e42a800a90a321ac005484f90c6002a425c8690015208e436800a9033216c005480590a6002a3fac84f00151f66432800a8f93214400547c790ae002a3e2c86100151e3e425800a80af015c005405580aa002a00dc01b0015006600c800a802b0054005405980b2002a00bc017001500ce3c78032809b1fd402647518fea1d423b0c8050ec11d2640287488f3720643e4476f90461f1a3aec79b0edd1d563ec87c4809b1d7402640338eaa00ca3a8c75100652dde2f38b769927174455d45b78af216da5c2c08317092b962eb8ae4978311645e04aa380362a8a633c29918cd29963418a64947b07c451e4c698ba616024f3c01b13cd05b6033816c82df019c0b7444380d6110a4e9c66d13a531963938c688e9f0a2c3a74c5d850e31725e2c68717892a7e0098a9e96bb17e45ae4a9980262a62226c07308990eae00d83aa874f006c1d343a980360ea21c8c013072100b600a802c889f01cc227444b80e6112a224c073089102ae00780aa815b003c05640af801e02ba0f4c07103d107b603881ec82ef01bc0bb4029802a00a20bec06f02f900ae00a802a82f301bc0bc49dd80362772061c0170185031e00b80c6818b005c06241978032065a064c01701910e36009838c8163003c05841eb80e207aa0bdc06f02f5066e00c819a833300640cc439380260e4a1c7c013071d0e560098394831b00440c64189802206220c5c0110315061e008818698b301bc62c4c25801e3192609c3ff1825308e6128c2285d3004c1744c5f8bfe317a648c1f51895323e0b582610655323609b8517190b01141774c5198a20be448482ff190931a6363867718d1322e31b86549913017432547ff82a60ada3f9c7ff0fe528be3308a2e90170a5462a478390161e0a643c1f905611fbe40c87ee990b1a644b24c83824a0d32640c9610d22255a63fc153056131f634186f486ef0ddc1dc42c189ca0b0436a480981160b0410147cd9012202c40d8c7a8ea700cc3e6875298f7185c3694c7989a225623fec7fd0ffe1f523d3c80b0f4e0eda63bc44118ed318e15c8c4e989b313432a48179032205c63186d298ef187463ac65518e72f9c3fd4a918cfe2a42638c4d115e531466288c6f921231b634f8956954b19fc5524c6b8112080a634c2cb0de9) (ReplayFast.packedGroup 6 0x91c31680b3194a20c400180010d4620344078bd50eda195c32a81df08661104427883f1cb609f439488050fea007c06980d102ba023c1a78d8f194215ba661c01300221a3c42185750b52375433a8e5f1065045633588331c8a004c008868f108615d42d48dd5022a19d466187171ae1045601e803b007e000472f81150d8a18b272fc03d007e1b1c3164be38d1e210c0088013152617cc41b8003000215d42d48e370f920fe45f14cc38076000425c8cc297c7000400186131062329401e803f0c5a1a8c4068bd50ef6397c4278e610caa110441f872917c60c146b8c68d10912f8e15c8831000600046b88be30fe9398641886330c6e212418286c30e3a1c4272fc831000600040ef8b270cae1f1c41f86330c6e2124187871b16693976418830f1065396e4188dd5001e00441398222994b375412482671949396651d88329c6f000c0008e371caf1a3c4094e558c6a195a71bc013002238da729c8331baa003c00886831ca30b441124e4f89ae1b52726c4d708c1392e0ef84410cb91ffe365800300022cd438987ff00c2374a3ffc6cb1baa1ffa724c311055d391e08582b69c8b375415b474986220ada010c7490041018632080609c871e445158ac29c8307641904e3f8d8e1bea71ec149019138ce2fc86be9c53004c0078e329bf3092c6db4c1b857a023c26f8bb0981f20fc0018001181e306a21ac523086929be0478a6f15d1365636386f69b2700ec009800f007e11ec6c984510a251e362fb8df88ea7124c6ca45db832e172a1fcc013002217342ed8e2885870b0c3c6875307f2161271dc6810026003c27b8e3988a211f271bc5f51525365614b8d949c6b000c0008493091e1fd441b836f1b6935ce33b8003000221442428d729c67364c33284769b2b003c0068d949c63124c6ca4c0f8006000426f8c0f08a22142717cb35106538b619b856c9c570a5c4f54e299526210a708ce110ded389e26f8af29bcb016c6f24ca5994a20ba712c2c5055d388e0e981e89c431c6c5ee43f587e60fd422f4e1f823a118270ec19103ca076a70dc5310e25018632180609c3311042a94e17909607d43e34c0f8006000426584df181e214270ac8291c271a440054e11859620ca707c15902a60aca706c72b1495382e3d587969c131dec0cf4e07807a00340088e05837606fc0e781ea9c070a6435e4e018b9a1cac41a8dff8c3a37f65f489b29bf7080c3c1881b0da537e634a88129bef0dbc56d4df58bc2077c5f38793065137ce6748dd29be303ec07b814902f537be009800d007e351e1ea8d4707b11ede0b587b715d137b61b78deb88be37a650587d11705379e34e88129bcb01743244de38e42213a6f0c2ff0e421c4a6efcb8315ea1f426eacdd51061377630186be9bb718744204dd99092375e34b883a9bab07d44194dd38d36204a6e8c427098d373e007800d02e202fc078483190761a7c4184dcd82a20c626e5c1f10f8d37260be81770aba052c3894dc7829a05ea6e2c6890522029c110462f808601043174dc386be107c1d54dc185c20b8c02349ef8dea1bcc17082e313dd29f637a86f30b4604dc53e4dbf85a60b5461780471b7b10343794dbb90ce13dc37b86f305a60b5420680469b7313345744db7857a08026dac08f14de118a6d9c355075536c605b88ca9b5f34ec15b4dad8cf611fa6d5c6870306168a6d4c1df0bd619726c8c66f1b2215fa6d3c5e10c6e36962bf8da3989235fe52387f882cb0afc0b2832e867f140433d86f30dee072c6bf8047081215a42b9833f1b4305340bb4d7f825e04cc6bf437387e20dca6cfc899000a20f26cec3170185366e13c823e8ebf187463941458e6e0512144c2890ebd10663208716828b10640a289ac9b33064c14181ba946f11e423d8137146d165e2cb859b0821365e00380169b2b05d407d4d93801e004c23f4d35890a34d26c8c36908e9363e280850509e21e6441c8a1d126536360ba827d01f5362e2ee88de9b131cac6704d859106226c6c2887a9b0f1cac4fd4d858e5619e44fd4d83838607a26c0c8150ede1292560c261158135fe33b87250a0211fc2b9856d0842101435c83c7089135f61df8355071d35ee22884ed08f135e62f08b069aef141c37b47b38e56123c33b8d2488871ecc2214d7580d601a432e4a338c4628ca6b8c17504fa0d326b6cd711ad935ce00780131072140423f4d7180de01cc07085729adf1fe432a4d6d80de01cc2b84a91907622444b386c5152135ae30a857e89ab135422f4d6984ce097c49f4d49890613b42288d2e887711045c1843b0aa213946a44d67972a1b426b2c3890d0a16826b1c26b02d60cb26b0c35707fe0e3a6afcd3b08f929862f98a609abb2e542a94d5b87320eca3a4c7490b5535661978d578e861f6a0b7c68108a213dc23c404d809a05ba6aac08901ed354e24a885c9aa3110446a4d4f8cf2168c2d485fd07193536228852a9a97173435f4cc980d6332242ec67910b9218e24a88628f9f1dbc3e744cf8aa2133c6a4c1610e99351e20f844a9a8b122469747738ee612fa6a1c45903ee19d26a0c4411706047c2a84d3f9a76131a3b9c153098d05b60b6804d809a1dca69ec1950b9534ee093807701550e7600f839d076d33c643c8005000e201263cc4df18f129862ba8a608f9719ec67844eb89d61d443e54d39903e1cf42a6443b89c6)))) (q (q (ReplayFast.packedGroup 6 0x17446b8884300c2022c161884700761de470a80010006214400988411cd235cc3e485e116ea206424485f71bdd00f60a780c280771f4c00080030ba2214404582c3108e38ec3e28681001a20b415c87c70d8e00ec6b9883b107e146c0b5854d099638a435a86f68077000400180cb0ba2214416188470d8e206c3408e3b064a07f44188d71108600340098dd5007a00ec01f82a30326159431586f50e620c3c51f8247029e04422b2c681002600f401f8565169520b63c980010006174404582c3108e35c44218e67000600047348d730f92341c41f42c38026210415e82c310362c7a161c0db148a35c44218061002621040018001164a211473487c9040b17845f3408b8002000c009884110620034030884f04fe09ec41487c90bca1a8c4038781040201840018001001a20c4427827f1052004c420827b0f92179435188070f02081404582c2904f1a0433a42c380c2000c000800d1062213c13f88290026210413d87c90bca1a8c4038a47104e20b416180130b022102416c06100060004006883104fe20a4009884104f61f242f286a3100e291c06d85808ea70dbc50a8d108ba3023c03085d1040a1e144e480131af221022e8c82d00060004418800d050638522b2c0030002132c2808e6081b7004c6ed400f8d1e20a2006c00f1bae21240018001001a15947338003000220c46ea8305047e1c8406d85f70332075c59a87c681b71c846ea8831060a090400080db0d7619846ec45659baa20c40078dd710920c14120800d00021594422860317c6319c5178dd88acb3994007400d80060004733800d106e003c0308831000600042e8875310a2159471786b1106a20e472c8831007a0004061823d00b605240f48350907320c46ea8001047e090c18180c2906b000c0008dce8ea720fc00988410002000c2e6836f0ea61f2441a87e51432117c26584cd09be1f1442386c50cee1c9c7084835802634444204753802621041b7883f0002000c7348813088235ac009884106de000400187e50f56398c1d945d18002000c7358805106e20c43a9872b0fea34d441c808f140e20c43958d351072004c7368840801b20dc41a88450002000c0078e75108e004c420800d1062375401e85d110861f1c17c8a3b047e06540f48a710e5620fc572867b10722c2626f89f295cb0004001800f1cea211c4188013108200343e38a3b05f200f42e888431baa08fc0ca81e914e21cac60789f294e300043608351029234222e8c003000220c46ea85ad1b1e1a543e3884905f22cd4008ccc3047d00360098841106200340018001002239a40df881303ba17446c786bb145e19dc33d88471072187434a8ae51092291c18287f9171d20d641b8061002621042f1883396121a8a007c0030002003c73347ff82d6033a007c013108229c441c883500c2000c0008e6b100a003c41f87ff108e19dc39286bd0d76124c24785cd0fea20dc41d808f06de118c3dd877b1c311ffe007883f0002000c7358805106a004c42088331c02381c3ff85e10f9120ce030883514e220e4007883f0002000c7358805057a004c4208e350002000c73588050d8217343ffc0131bfe2102007c001000639ac4028013108229c441c88350a86375c4248e5b1056003c24a883b106e0dbc3ff8847057a137c22f873f10362c8a3ffc8330e3220c418787fe9cb7375c4248001000639ac402883114e220e441a80611baa032c72e82411836211c38c8e5a9ce3126435e4e5b8d8637666508712801f00ec007800d1be1364e2fb83d294e3376400180011ce215943fa883b0cf6396c402883500c239ec41f816b1b26211c38c8e3b0d7a1aec3e284890a3620dc73f87d314e139fe2e6800300021de470cc69b108639a45ba87c89b2720fc33d801310821b3c15e8c0f1b26122441b8e19163d39f61878b349c3305ac40f873d1c3139ee33d84850e3e1af273bc2f70e9939c600180011ccf399c4144e619586211a72dcdd5001e004434482229b1f1c846c74e2f8cf620c44fd87271b25159633d88310076003c00687cb091a03ec07b8e29029215946c9872702f5373e7348e5a80c3376400080030492399c4228e6b100a018441a825f04c220b44158e71106200ec007800d062e373c11e80f11cee03da6e7c03d001a004473040618492399c4228831060a1c8473d8dcf10761a6c42180611c5d39ee4188249060a00040018e6b100a1fd41328e711059036e4188dd5060a0904390803d0d761b0433080db0e22388c1a84e7989be117a73bc49302f539d633b8e738e4e1aea738c0030002375412488311896396a737c6610e2539b62e689ec9cd7375400780110cfa088a734c831001a00446ccc5f91b31399e00180011c2539964188dd50d1e1a344218849060a312a731c3990015398608a81b49cbf10a41f440138006000400986791c2904560e881ea8027045442280131cbd344e0ea81988027004c0088d129cbf000c0008e5b9ae2204a722c285018538de36187109b1f1a544244d718d3620ea684c0db0185330e0eb8198994b077c15e8c4e97c71c8470348118da60fe65158790822b04541788be30006000471b87c9194a0fe441886a310221d0c3468849060a342441a41159986004c008868f108615d42d48613152617cc41b8003000220c471b87c907f2375401e803f022a18cc2dc8e23047e) (q (ReplayFast.packedGroup 6 0x399444c872b110a077c6528c4f162a21e25afc73b0cde19a433186b91ada22645af85750b1217f42c588a10de6222423a88a9111a399661484df17932bd43fc4b5f8cc61cec334803700722f245af88a89cc711047314bc9979222b431b889d1ada226433186b90b9a1cec33780390c3a1a54450857919d20e3c444847508822234731c6551afe27b2649c4df19252f266b688990cc61ae439d866f0cd2398c4548e650aea2f242fe858b11421c3c44484750a3230a4446880109be39a639e8b829ccb399473188a91ada226433186bd04921ae4735887905160a3c148888510ea21c40ef816b1cfe17dc7344e7f90ea227430e85cd0ce2198c01b8889003e2c9c3fd882d0ed2022406a4e6b913a399473188a90cc61af412486b90b9a39aa736c35b071d39ae30e88810b021f9c3c48af11ccf36dc4424af180e201bc5784e659cc6198c35e86b90cd200dc01a8e650e2216c44508e6905de2eb47334e69914209e4733c69d10f939964548d6d1132198c35e873b0cde00dc01a82f106622214177828f0522085c43a887108f2077c4468d6309be2bd43c84e638cc61ae439d8669006e00e437985890c5539861ad883e97ef0d4417f82ec969700dc2ba8c0b0cd2198c15c803917ee2d2c4544bf78ce219a415c82bd110a220415782ff05f22fdc4564e5d81e611e404080c89cb701c40368193050206f272cc2bd1bf5394e07d80f900ea032271dc45508a62fd271ac689014e11e2717c3d71b660f62714c2f91c52049c1564e2985f209cc1108661055d386614186ba97170b445c54e178c2a1842709c695125d38461218d13048137fe111821f026637fa703c1f1043e380616682cf008d37fe0e580469be707e44254def8bf228226edc28f052200a2644c1d919120c8a6ecc40f026e011a6ebc1f11b75375625f84c10d9a051c092810e9ba30b4c37a4dcf86121c4a6e5c71d0d86370e32183070e2137063908a309b7f21f400280071095089e2bb884a843b089c333821c9b77029c34482209b2f170c1d0801a9b1f028405481109ae711446e88ab09ae302446888d3594da1182695c081194134764388007000a1fd2688c16909c21532684c3d91b860f52672c1330155328e34d88f298631c4c6508246985f17fc4f7c037007218aa000c00113dd30b60008dba984f00046df4c0f800237025f1c0011b2d28ce0008a3294fb000453e4a37800228da19fc001067d0c76000831c971f000469542dd80020b72591c0011a392c6e0008c3080af000402b40558002015200bc001002d016600080588033000400c401b8002006a552c00115492b960008c2e954300046164a1d8002309a503c0011541215600088549387000450e483b8002270a023c001008d1f16039806f16350bd63ce837481c319b433984c701c21322108c13702560aca007c0010032006c3388a070b8e204c17a82110912003a108c0010032006c3388a070b8e204c3e2866d0cce084437b883b10521c6450ac695104520ee0008019003619c450385c71cad084633987c50cce20ec572883f08fa0bd409982110156123470a4a0785ea2b943e2883b0cda19cc3338e1509121234358883f0dee11f40998a06907f10341c742f580022b943e2883b0cda19cc333801b002a11e423a800b081a0e3c17a8a150dee2c8c1eb883f0002015400b80150e4e1c94359817b01f2372c05542f5800220ec33986670f8a11d42068ae5071e0da423c87d90c2619b400d8015014a04cc3fa86f716460f5c5c787e70e86384c41487270e321c94301884f104620f43e481df05ea358a5c7c5cd0afd2c8e000805908961c9470a4ae580021f1441d86730cce19c400c801b00162b94591847495cb00043e286731c2620a4005883b17ea28cc31286670ce2006400d8057002a2b9423e8b238b2a171c6e94ae58cda199c338846f015204cc37b87270d6a1ac40f581bd1a152b6624580aa94e30da42bf4a15839619cc333862b18660e1423a847d0916281e10880aa8f8b002c3e2883f8d2220a23e2c83b0dd21f1440c800b0cce12246f947c5800220ec5fa8c2f0c4a1f64280883d09ee1f1426586130bbe002c28d8001088219c400c801b0a921f545ea869b107e195241dce1500160004503850b00aa14045fa850914e205ec427883d00b2112c27b87c5099619b433380170036005428d8a15103220ec24483d70c061f240ef80f30fea05ac135854d0fb61d0c1978d6305720bd437a8719104529c6000866d0cce1c9c6724a158002281c27b87c50a0220f428d84cb0ce2006400d844117061f545ea869b1026171c2e585cd0be218cc32a86150fb1281e33686670de6385438c884990461a5c0054845838607aa421c00119452106094810e85eb0bd470b483f902618cc2e5483b826a143c239846d07a120e634182db066e04c409686f7106f19b41104835825a0d3a418c13102f120be0958110905b0884112828f031120ae29285488ba31c6c5a14565857a1b6a161c27b05f2324206dc30504f60912045c0b7019d018624786b88077123c6744013811e1d4a006c25f16ed000e3958d34800300040018013108220c4006803b10560a043e482851052018401fc5e5106500ee01d882f1ca600fc01d882f0002000c006883100c209e44148013108209d43e485e515b100fe000800301b6211a01dc0010006) (ReplayFast.packedGroup 6 0x22642c683ad0bbe110441988a5158a221403188750bf2185409088a9158e223433d87350b8618cc63a473580a60e9c22983550e692b1e1b7814589be16ca090c833114a15f46058a8d115a00dc01c86770e322d82031c4e9113205ac220806304d6007c0ef8e9b034a1df43bd876d0f561e5406a8d19076e216c6b1812106da0512562c833114a177c54688ad175a21f47518ac510ea007c56288750347068c5834ac5951a22b42be807100da00dc2fc82951b8206fc33e818c906713a444c84410bbe2a3445688330d862bfc4428ac70e3a1a8c4068bd50c2a19543198ac495ff185457f84e9113211040b585df04de1a8c407873d0aa2146454688ad10661b0c4068bd50caa18cc5888716906713a444c86a10882177c54688ad00a2013c02988a90c3a20cc442873302d609bc351880d101e2f5439e86550aa6154431984d10a322254754c6c90e1d20ce2be86a1075a20cc3068a8d115a01c403680370d2621f40c9830504f62bb40da81ef031920ce2ef89c110652d0e33b8b429d4f0c145544ea5849209c4137826910ea221443c830503de312a573cea5114a2b9c75283ab11493a962c68a8d115a2eb45ae85f7110a21d42e28e9383be178431986151d253a8e12a824f04b20974442887910ea229433e8dc09d43338452580aa9d3f00240554b03910a1c9c038806f160609fc5b64b0396060d4a74ec3d706aa0e4a74dc5e7003e09ac0b581df0882154474587d29d33098460d4e9788a222526cdc1ef1b353a562688be49d2731cc32b4e91975e19d2573cae7138135b60448203014e21e25e7c4a30c211bf630b89b289d322445e786fd111a35b4448848515c10afe15f84e90da9139e273836b08bd12e625c82b69d1f01bc036803501f603e403a80ae97bf0a1435f46fd97be1bf25d4c19904891bf637e8d6d1122124c57047e98c362b5a3e2c3050e251bf644888710dfa22a4039806f00a2013c0298bdf1ada2a3445686910d361a7c45288a110fa1cec247856f0f8a222428c87e9112a3a3c3da873f0ede206c5d44e8f88be2ba41b78879113a19f413c8e8d8be21aea5d4c4a71c9e03f415c8ba89d171de40d34e898c2e22a2743c61719493a1622c810d0d9a130a741c5ed1d03007c73fc26b14e539ae1b485a095071b441b48a8297f7296c7264b918b1a130c33a81f117f52b7e0418bf4959b02b411246fd8dfa1c94452871b15bd1bf637e8aca934f17d44d347b9840233c23cccb9106511bf637e87991ada19dc242848f0926224443887b90d861bdc59482b90d8619dc2c68acd1cd622742f8820b0d7539ae01b8b37807215f43154acd911a22243098051009e014c678808f159a2cdc44e4acd911a014c028804f19e219dc2c685f10d76092456685a706d236d2566c5f1112219dc2cf8acd16cb2d745b24acd8b1a342a105c2150416169c4f489ef86b219d23dccd6d091e19dc37e807300de1e642b7804f00a615045a789ef0d8a224433b858d00a2014c3258b810d36228467e85c5074e1aec22b83550cea169c10581ab16fd1bf637e87991ada2b342e846fd8f3235b437e86c5159a1bca37ec79900e601bc2b7804f00a6150237cc6fd0cc21be23ccc4f10f310eae3dc8b2486c30d841d54bdb8e361bda5e8c247036609025bcc4f70f312d7e4528b4b8d1e2282589c10d05692afe338827b048129d604d849e8fd728b436847358e6a11d23f4c051009e014c26f84d7113214c444a458d8b1a2b2a3dcc807148e2ff22d9c61d157d16be30b87b88b1b16342d7889c8b1b15f42c6807300e201b401c85b30b9a173c2ef85e11142222443a849509122244438888d17b20f4c19385bf011e06f414788788e6b1cd423e45b3912216cc43c857d0b1a1cec33886690cc600dc01c862b0e6a20b415c8b3f160e272440e8b1f162622a22d9cb070afa163439d80390b661fa444687eb111212544488871011e0c9a3f5c0390e7616342be85b30fd222343f28a190cd2198c01b836f0fd621c424988911132117c26f88a9167e18ac58947eb80721cec2c6857d0b661fa4446836f0fca286457d47e98cde198c2448e6d08f916ce2be87350b1b1cec337866300e601c40368051009e00dc02980390b1a223423a847906b602242d7889d071e16cc5bc85f710ca02841eb824919e206342df8b4b037221d42f08a75160d16ce2d7889d1142173c01c866f0cc61cec2c6888d08ea0d6c1c7836916be185431a8695115a1c8438c8885115232b44e48a47103a1fe44da8c4910f2290c43a45af8aea2caa2c6c58d113a2d7c5e885af1112177c1b7857f139220742d988991cc618dc45687191c4e22a22d9cb5f0b1a22745e885af111216cc45085df06de15fc4e4881d0e4a1cac38f88a9110a22b46d389b310ea37bc43c45b38fd6177c6498e63115218ec38c88ac8b5f2f4401c845b0b1a2f6444e807300da0f641e885cd0c0616cc1cb887511422b5c3f486350b5d2f661ad839293db177c4f64bd18b1a185444e458d8aea22845af858d0fd7226438f8bd88b230434263458d97a222a43318b5f0b1a1afc2ba88a10c6a01cc038806d00a2137c7328af31112206c1ec83d70fd616441cb85af10ea0a0c0cd81b88b5f17642d74bd196be1c64456857517a116362ba88a10b1a2f6c454458d8bfe21d42fe88890b1a1acc2e68575114218d433886630c2e))) (q (ReplayFast.packedGroup 6 0xbb4452826704a2098c347887510fa221445085f5155d0bb60298051009e33c43d3888d09d2226426f888110e20bb4574488180a601440278cf11102221412f824b112221d443e869b16ba2282103c05300a2013c67887a7111a13a444c84df040e22941768ae910e208e440d87831cce220614b87df96662242176c7a7111a13a444c84df04771cfc40d86d084731e9c44684e90fbd081e3d3888d09d222640298051009e33c426f803f113a1634368881b0e7e291434986a310fa1a3c2e68ae908be228443883691cb6342a037c06f114a2efc440406f97ea2c5c10384e911321e9c44684df007e22742c68051009e014c6788b7f00de21c404782390476169c1b48a0f00de21c43d3888d00a601440278b6b19e108ee01f889d0bfa17c44448abb114108e63c18b6a80df014c028804f19e21e9c44684e91132137c367806f110a159440d8783160901be01a80af00e201bc0368037052e03c411d823903ea0bb41a44b058f4e081c0298051009e33c443a8b6710fa093411d82971ccd08ee01a80af00de01b40278b2a840f1e9c44684e91132137c01a803f113a01c4037806d00a2013c02985ff160a33c40578207110a0a540de86d110361e0c5b5887104762fda5b5cafd049e2daa103c05300a2013c5828cf1007e22742ff87a7111a13a444c82bd1366206c3c1820704920a6460d8870840f01c4037806d037a081c100808f049621c443e823b847603c25fbc035160a02bc037806d009e0a64595c0c901e11e9e3d38b2a97eb07e44404b618cea1b2c4404b578bfe1a145ab4b05807e22742ff807100da2c1258cc28d04451e9e3d38b190012114c5b08aca96332c643d38bf503262db25fac03f113a17d42c68053074e171a5dcc1f917e92c160c18b0496c300fc44e86850e762d8423e838317e92d8601f889d0d0a00d45b0848d08de2f140554b61807e22742fa8035157a282414c80aa96af123459bc2990d7d2c6601f889d0fc62b2a573c6cb0ce91e9e56588750f4e00fc44e87e30bda22223d3c7a715952ad615e8cf090671cdc31c89ac8f4f21d401f889d0b1a01443d388a10be22b9c1cb85c7032e00fc44e87e3111220cc4388aef175a22141358ab495cf21d43d388a1007e22742f8889109d222643f18889106621c400f858d00a211041db8c010ff627e432a88850c6617140cb8bad167d1e9e44884e9113200fc44e87e3111220cc438801f073211043d38abb8ff62aea55ec5f10d7d2aee2748c2911312ad627488990882007c0ef89f91d161fea419c05300a2013c5dc8cf1091a00fc44e87e311121cec2748899088220cc4428aef151b1c846704833807e227434282bd04be27e43fd87f90f0628ac2b28ae71ada11e201fc6151632206c55a8b1910361f845658abb0cf62a3445688330e3222a455e8615007e21c414c8cf30d7d2c660298051009e00fc4388acb15762ee46788a8d115a20cc39088850e3226d44544abb95962a3445688330e3222a42748899111a137c55d8b11939220745f24abb95962aec33e8a8d115a20cc38c88a9157a00fc43882910d7e17345834abb951a22b456588330e3222a42748899111a137c55e8721110a185401f887100a2013c0298cf11d1e159414c881b156b081443a483380a601440278abb19e22c44454861515961cec01f8871157a2c6433d87cb19c21ae435e8833110a173412482bd156a35b258ccb1111522b2c55e805300a2013c55d8cf10c2a00fc43884e91132223474784df052e0a6444288750aca17845f44abd8c2a2b2c01f887109d222642468495111a222426f8abc95772c444548615159600fc43884e911322ee453c8a7b111a173424a84df15762222588c037151a22b43618acb0e7619dc59b86f295ff19dc37948798d060b4437d483380de01b40278e5c8f73065c2e243ab80e201bc01b803517ee0d4a031c2f3065500fe57f83ab1152186c2748899007e228403189c90d1e229440e8a8d115a014402780530f720ae436884df09a22b9c44688950cf620cc67882bd10f22212419c6c90b1a2d5a3dcc3ab1152186c69b8062875700fc4508b11151a22b43618c0b15fe018c3f3878900a2013c02986770de61bdc15c83ab0f722a344568aff0d86302c33b883295ff00fc4508a8d115a2bfc38c8b118d1e229257fc063139220743f38789007e228454688ad00a2013c02988a90d1e2294390888515fe33c41308db695ff2204365858d0cfa2c5c33a8af315cf13a444c8051009e014c26f84d11d2e223256fc2ff0e212b162e78ad49383180c1ec487995e22202419cb190ded0eae38c867704921aec1d5888504d630bc43a43ab80a2013c0298bad05b621f41278cf0864f1b0c38e8a6480e7173c2c04063807e22842e78b06807f018c444803f114a01cc2fd887504e22c944038a4717fa2292090c369161d01ce01f88a513820eaa01fc12100c6222401f807301120c9c43c867d0afa2db439ac1ef04f221aa193c03f111a023c031888900e6229413483aa80e715f4039806d007217dc44883271d3a0f6201fc06311122a344568735114a2db45738ea5032600fc43a4735951a22b433d8063111217dc24486b90e3222a4039806d07b20dec1b48c0b09d222642c68051009e014c609812110ea17842d984d1112a1b2422884c715be19d2090cb5d16d9018e2be8c0b09d2) (q (ReplayFast.packedGroup 6 0x1d4e187892c8dcf2a242c646af806a19044f380510b8d13a601a81930bf213a21d5c6910d3e08e439d83aa89d329644f385c687571a4434f823903fe1a6c4c9899909d21a0c47e867f0cce08fc0708d69075500f603e803c89d300d433386611b960c1438e87d7048208fc38881570c822c8a0ffc6910d3e08e433386610d3613a44cc867f0d021a0c4c6896111fa07fc4a886af05721b9c070806f12560c3c1588247029e2f1c06146e78cfe1a0c47e824912560c3c1d541ff8d2209240ff86e70e770c3c49546e78d2219fc34188fd075726343338661193a2c1c3f3878904020ae4157892a83ff00d4348869b1326199c330866311c603842fd85c70b8a279c18b83ab048e1b9c0a781fe8d5f0924348836f16ee36d403788c68b1b00d40028007154913a601a86910d3e08e4331869b0cf219ec33b82790d520a0c35786ad050a263c4b1899511fe239446480291566023c3c387531432254c231836907aa0eac18b823113ce17121d5c0350cce1984389871113ce17040ab82468473245c33b891483ff0ac449540e191c6064c4c9406f850a0a04029c8d90d22238a028c03514a100fe4ce80378d2e25c201ac239006a222401f889d006e17f42f98b5e809f38244064037806e014c028804f01c233c45b6806f04c60984452858d10e101be4488b3f1592229403788a90e321b0c2748899006e00fc44e806f11522b24452805300a2013c0708cf1006a22243f1888d16da1634438808f0e761aec37b8283057221d40ff81df0f021e4442d40718eba1efa037c03700a6014402780e119e213a444c806f057a184c1d5888d09be01c443e859d94ba00e2038c06f0c260eac446807110e21634452859d10ea396c5a5458d806a222401f889d08cf0a146a94071806e014c028804f01c233c42748e99113100de4428ac9114a014c028804f01c233c401b807110e2093c43e8bad15dd01c601b8249007e227401a88891592354c452403780a6014402780e119e200fc44e803511122b2445287e3111a17f433c888509d222642c68037052e21c40478071115201bc26f86130b420da45078afc80e32b2458188a480db0b2c6ca403780da00fc44e803511122b2445285fd0cf2221401b8e73115100de070803f113a00d444485fd0cf2163401b806f0c26119a036c891167e2b244528885052a00fc44e8679175a370401f889d006a2224300807100da01440cd81bc8b3b01bc30980e1033a00fc44e858d006e119e0c385a2875700d4444803f113a16346b240e181c22214565828b0fbd0bb6044822081c32db44488ae103de00fc44e8687006a222427488990e761f8c2fe8279111a1aec6a9889110e205ac07087d30e7e0bb45a088a885db00fc44e84e91132163403784df0c2639ac22f40e1807e227434384e911321634028804f00a603842a684df099a22a444a86c51d21038601f889d0d0e13a444c8525160a22b201cc24b040100d601a8b45115222040374035807e2274450803907061a141d582ed0b1a00dc01a8af116f226ec71d884c8073119c45684e911321104450803f113a223407080390cf22f2a070c36915e213a444c8051009e014c362859d112900e64508039075a0e341ab8359001213a444c888d08ce22b41d582ed08820da42c68051009e014c2ce8895159e22a45258675009e00d459c80e0949713a437d86f50e761cc22cec51f099a340c2a4446787562b3c4548acb0d8600fc44e873b0e3227f21d5cacb006e00e43168bcd0e7600dc01c862d007e227445085950b3a0bb42c6803515de1b0c35c86bb0dee0eac1c18467109b19d45e98bb905c90eae4508053182600fc44e85950b3a13a444c82ed06d20eb42c68051009e00dc01a8039111a0e34105835905ca19d415482a5098e1c4c44a8519099a37aa176caef007e22745658679114216341d5800906b22d845d6873b006e00e4426862d064e0bb40fd484d807e227433c873b14950eae565803f113a1c844058bad0cf21cec45083ad00a200d401c838d109a2d943398197165216543d383ab0d6e11e403c8ea096530eb42c6805311220e9c2e38b2896cb228401c83ad071a2b2c390803f113a19e42c68b650d72119c5b04b659596228401f889d0cf21cec2ca8a4b8f4e2bc2426c721007e227433c828b1496213435d846f0b36088a5aec44116671954595ca050d452c5e60984be9143224458b83ad007e2274274858d006e00e459585a10c5a2b844508b3f0e322ccc35c8a790931228658b869b1142163401f889d16562b845b28d0a966700dc01c858d007e22742d0862d0d861cec38c86f70b4e38ec23a847d091a19d403c821319c92cae01f889d0cf22b8258bc03f113a22445648b8111492c16274889900a2013c02985190a3622543648baf17212bc64548acf8c2e01ba55dc1f5061e08fa557c1870b5127f633f86f291032d1474447a78d8627f23b8c5f31a150bb638e82cb15e101be0378239807e2b3a037c89100de2b82103c81b15e501be448806f040e0a2c59940ff8bda322a037cacb0472207c39e88150ede206c39f84e91132221410381fd00de1e9c44684df0d9e1634028804f006e00d40298bb510fa09e444884610112088417582ed0cea2ebc44a851b1a221534253816b02c6024c3b880fe85db1b2c59f4207840e014c028804f19e200fc44e807100da) (ReplayFast.packedGroup 6 0x19f45c54b678cfa2e045b3890097172dac4794b6796ce19e433e88f90cee23fc33d88f10cc22e2c3888b910b9a17dc477836f161216cc47b84d70a6223d25c8c1590cc617142e1842b00a12e2e33c867d11f219dc47f867b11e2198c38f86a511ee170c26f8be5103e1cf43544b678cfa19dc47f867911f219ec47886610cc62e04480870f0e2e1c7c35288f70b862c245b388ee970319f45bfc69711e52de631b890096db0adc4754b6b8cfa19845b5869712021c7c29a85370e2233c418888ea96d719f45b58b6d0d2e24025b6c42f0a6e190c6784b6b8a3219ec33e88f10cee23fc333866116d62404298870d11ea135c57988150ede129c45288ea96d719f434a88fa8d4f19ec33e88f10cee23fc26f867911f22dac5b686a50d4e0f3c3de88ee96db19843aac00d0e251aa633e867911f219ec478867711fe137c4798a1908be0dbc47784610eaa0e5c354854d09022db4066849511611aa633e8697120214643544b77861e23aa354c67d0cce1984102800d0d3e1c4c38b88e90d52170411f4b6d81121534240815d019a1a7c05988b1147a03d25b5c67d0cee23fc33d88f109be150c33c88f90c3a1994330843315e223d43148b9516b52d9e33e86630b8a0e8c0ea8a4b062623aa5b2cac511f52d86125825f119d2d7e33286611697132425f812b021d2d160208516968318744934b3f80fa043a59cc035000a2f8a594c95f115323ec4548982964718d447d4b0598f2256c26b8974960710041f44af195de132425f812b080e145a577c41d07fa112a570c2e9099212fc095840b0a2d2b3e0c7823e8fff023c13087fe9597055c5284ac9852e0d32563c69b12e12a960ec8648952b0c4c4964a4f806a001c0028846915b19dc438c9710d36265242bc15513b90816102800d12da1a7448585d3861e2482102c67b0cf219dc33082050ba625ac4ab897110e214d4215842f084225a438884df0d4a1a9c54a8b0910ad21c610286770ba625c433d89570cf225ac33087130e2e1c7c35286a70c6610b4211861b12d2227426f8a9510af251c43885b28ba7081433b89710d4219f433c867b115a08142e9871f0e421aa45638661149e1c5c3338aa50482055c525818f11e619e44b5893511b20af430e825f10ad2a9634e891111d22a944874ac78d3a199c11f891111d2243c11c8aa59212241426f861d15131594530c81b14bb1f845624a4f8ba61aa435287210e3e1a7433d86790cee19f433386a10c66293c528823f122223a44878239121236fc48285cf0c3a2c2465281d31d32241c46788b3004e06f2528c1d71495293e4b8890b12ae23cc4b48935048202fc507ce991179174e34e867b0cf219dc33e86670cc21c44389896b1216255c4b888f30ba6075c30d8a4b02ae0904141828511b2283c45e4a4b806a2c8a2e9c67d11e619dc4b8867b12ae1a74485867912d6199c11f8283050a236445e85d30c2e2ada507c5d3156d27d663c86d0915b08144b648a581fa0ada426c0391225081633c867d0cce198434f869b03fe213447d89131316229438887170e421aa449e823f048226d430e8157103613a40c7820511c122a64628e9912792296330869b03fe213434f8913114a1c4c3198679131619ec4af867d11f6199c30e88a9130614dc27481d7047e0a0c13f88e1127a178465248a98c3a1a6c34f89131612137c4a786d110361f8439f8ae9118a125414285810b9a1b02452c67b12be19f447d86670e3e1c843548983127a08fc1208e9903ae231405f84e8914318546d3464784da32ea322c035024e011a288c64500be191a286c50d00861442105c687041522762ef8e629133097c6fa482d8cfa20b20b6c06702d922561378a4e912319e4694488d8d123252444c6c7171522163428a60910319e44fa487d8aee33e243ac58f1cc1213633c869b131619ec4af800d03fe1984426842d085e108c389871f0d4a1a9c4c184df0f7a16bc4a7887186d20f3a426c69b0cfa23ec33c898b0cf6257c00681ff0cc21c4438b871f0e421a94353842b0842260c49e84df136a1ef440d894f0e7e2edc1e7400d8d361a7c0068913061e24a23efc3d5083e0f62274c035000a001c409400d8d3e13a400686410c861f8c6df400d8cfa1a7c27488e90cf6242433c891103fe198c3ef800d0fc70c4c61e400d8b1a014418385c5120a17e42fb82bd119e003448347df8cf61a7c4848679122207fc33086630fbe1c3c38f86a5121e170c26f83a30ea51f7e34f89090a6a10ac29c890f0b8631e42fb87538f7a241a274c1ff0cc60c5c1828315061e13a43f187530cfa1f7c47547e3806a0c5418b86670cc61904357800500a21ab45f182428fbf19e4331858d0fc61f7c49347e38cf6247a3efc6790cc2198c3ae87e30b8610ac1d1870f11aa2a5c38f87de8fc719842e686a50bee1c3c46a85350fbf2b1c46e475d857a097c1008783103626d23a9c67b0cf207fc3308663126624ec1d586410ea6170c21583a30e1e2a5c498871f158e24e23a9c6410cf224ec33d893303fe19842e686a50bee1c3c49885350a720dbc49c8c7918110eae01a8005000e213a0ffc69b0d3e1a4411c81ff075619dc4ca8753006a19dc33e88ff0cf6258c33c898f0cce090411f8c4b032a23943ae8641164602fc30a85e1156e23223aec0350cc2198c38887170d4a055c2e1842b1645))))) (q (q (q (ReplayFast.packedGroup 6 0x288618b8a2102ae1f5a3e6c04f062e1a44347896d161e159c0f78a41126a288413980c1029208fc5dd82b90d2222f446c82710bd61f325ddc3491d9e01040e0821d043e1a240564a418d22013c18b868f12da2c3c46c8567117a07bc5dd8edf0a32054c29b853b12d2259c0b584d10a9a1f4451586d512420ae45204bbb8d2218cc2f5861703be313c15c8bbb12413b7e3488edc961f07bc13a8c4a809f1a442e9804e94bf001c002800a819f07bc13a82d8809f07bc067824104ea092452f8691126a23642f5804e8e171d5c32b41eb837a06ec0e081ea8c8f07bc13a8ace8bdf15e400b426f943a02b40208188846b28ac314404f83be013c35140cf8d1e1a444b68ea9019e17342f789470bba25ac2ba85c5032a1b9a067cedf0a32159c061808100fa01d400486910d1e25b475488bd03de3b8c49a80cf062a08cc11e87070e162ce45f98535085614e44b485c90b96259c44a86470cc6132c266897110d6255c37985fb107e11f2067c5670d2222f4771893504de3b7c28c80c3010201f403a80090d1e25b475480b31dca09d411a88d9019e25c43238969161e3b9c5f9896b0c3a1faa773c6911db71b2c4904b0f8a62259c29a84cb09ae255c34484790906156c1d38edb0e21191e28c88950996134426f896712ae1b2429c84c70d12304c23e40cf917a09bc34186c30e222fcc38d896b12d2191c592816b0996201c4078a470eda2c3c067836908ba11f44ab4ee58a3202040f78ed918962ce429a853912d2259c44a84d1099a25c44ab86c317e621b2771cedf0a32159c06180750d221a3c4b688bd03de0c1457682731516236476c897104e22ce429a853912d2259c26886a3100e203c515873d0daa153415c815d043a0d240e081e88f9b1f3435145ef8b9a07bc2f185ef12d623642ba82751c013b860ca8315179a19a42e24edf8d221a3c4b68ea91dbb3b544904edb8cd2172a76cc1951daf0c5411f4ea98c82190c59c4a8b8d062a2a5c4c7330e1d159e5c486911241044e07b80f1024a05ec08985671d512e26347868d0d222e244b94a7f899a29fc22f4b8984ee07bc18786cb1576090405f80bd12da065452586411daa14e45de82cf17113b5618786cb0e2d3b4e3428bfc9da3262c34d896a9d9f073c0f446e18dc21c9c767834f069604c414b82b3055e31640a381f909e20442767c40f0dc2071410880469d9b0a541a5834d03ce04c40234ecb84fa28ea16cc19304850b5e16c82d7008d3b2622b845910253b1e53c8a7b092a1822762c285050600a25edc5010d021b0c5ed4ec38cf6180c24482830d7d097612e88b704ae22ca12ec26f04ba24126d0c5731b4215a2681c4cd06de340c5ad4ec18cee1b1c33a4ebf83260c1406d8aa9017e19c44db89e714b13af618a8195179a19b411f4ebb8bee39d275cc1df1ac533fe2e28cff0b8d3ade32187109d6b1154229800a9d670ad40a881109d630b2416380469d5f17cc3734ead85aa3aae16980469d4b1bdc37982d514653a8e67d89469d3b0f743a64cbd946632f220cc66b0a6a10626ecc2f9047d00d601a8dd89bb700d46ed4dff806a37fa703c0351c0d000601a8000985b00d46164c27806a309a607c035181d28ce01a8a3294fb00d453e4a37806a28da19fc035067d0c7601a831c971f00d45c74867806a219a16ec03505b92c6e01a8b1a800b00d40024007806a001a572c03515c92a8601a8aa0940f00d45034855806a2152551c0351545270e01a89c2907700d441d49e7806a279a014c035005100ae01a802a93bb00d44ee4047806a011a417c2b5055e05444174e979d22263c33b898c9d2319fc33c89989d1f0e8c2e44e8b806a292c002800700361722744c03509f213d40234e73814e1a2409781311b7619cc23c4e6b838e0632733c5791051398e2bb88289cc300d460786f50392089272ec035000e20a260cc0350a7214ec60c4e5b8a321c4a71dc71114a2091a704c03515ca18b2700c03503061a1c6d585a7081a37fa6fac56d0ae2101c2244da7806a38026cac1cb039208726b6c4df17c935a62bc87c89a5300d42fb83d3079e12540144cf9806a001c3e44857806a090c2e388570b8932ee347869112d932563ab8654991704ac59f4c7f8d96392263cc15918fd31d633885c7193e30be0eb81968a070fcc2bf44ff806a13fc2818046983707dc4f8827900ea21aa605c4f5098d301e01a8005000e1f1a5fec035071234bc2d085a7192e103c0e4804697ef17e42e24bf583f220125f1c05b00be0e9c5e9c00901852f363218716967f053c59f4bcb898610046034bb982b22ee25e3c4d70da12efe2f985c4977305445114b778d4e23f45bb868d12012dde5bb88e90d4e1a4c47e4bb78d4e2ed647e8baf8d2223ca05dc0bb00a92e2e0848054970309fc5b6c66702ae05641204b6b8bbe16ca5b3c81b0fc2161a3aac42b0a7d1aa60ca85c48d4f19f45b386a7085e1aa4325805b11e62dac29f46a996ce1a9c217867d0cce19843868b8111ee2e2c3218cf102a62db2353c67d0cc21a9c354871f0eaa23ca354c67d0d511a9e33e86a70d532dfc48046a78cfa19dc47f88f70cf223e433d88f109be2f9440f873d10361cfc47986a9176e1a9a5d6cbe510361f8456a4b8b8cfa19dc47f867911f219ec4788b6589be2f9440d87e116c92d9e5b3867d11f61a5410289009703) (q (ReplayFast.packedGroup 6 0x267434689989dff1d0c3f34efd92d2255c77dc4df0b5d3be67798ef78d3e3bd634e896c9de7242c34d89129de31b3425f84c50cca3bbe15386fa9ddb241c4898c29121d3b9e4d986d11266137c49c4edf809e245434f896e9dbb10141c644eb83e234ea091c6550da61b4421e812309d53b6e0ea83209d6b053c03e80c89d5f265426b89789d471b1c6bbc1f9056d272e22c89ca90ab1ca46bb88549ca31a0c0f88e509b5311446b98cbb9826131a61cc48317f92fb6343867503e6006a595c6630ce2088a403c575165509b62f4826d03be201a595c5cb0b8617d40cb4a9182fe0872010c16902d6008253fc7150e2e1b0c3994a2d89a227ca502c7e11af120ce08e816c901f18745f48628901b1854488480796562c9a3d3c5750bea1712027c04f18710fee0ea819684cf0ba41e9411f8af2212a027c6911dbe20340278edc80df15d4757404f8d22201c027861512d5013e4038691009e185c4b8404f997615d4516880d0d2201bc46c85eb0cfe013c2f985c5032a29fa027c8070c2614643488a2d12d201bc46c85eb1dbe013c4798267111e251c22086a3101e1cf45c185510996047c1fd87a7126a28140b18832900f1a445168969101a01bc46c85eb1dbe32ec02788f304ce2fb43fd8da912e21a8c4038a470b0225ac2ba8a91032a372c2e289350be63a8a548ccbb0d22013c479806f11b217ac1338edf0a3236a44b886a3100e291c2c0896b0aea2fb43fd87d3145a25a44068edb1d6a255c548894714ff29fc7574edb8d22013c479806f11b217ac1338edf19763b6c28c8da912e21a8c4038a470b0225ac5f687fb0fa628b44b4880d1dce255c7768947152311045c189f9099a24d438e8a909ddb15d433f85f30cea07dc6cb4ee78d2201bc46c804f11e6099c76f8cbb0bd636a44b886a3100e291c2c0896b0aea3b9c1344da997da206c3488a2d12d23b7c76d8da91dd92fb6348806f11b217ac02788f304ce2fb2776c6d30c52248415c896703ea31e429c8a5e9b531b3c516880d0d2201bc46c85eb1dbe32ec76d804f11e6099c350805f00b6065418a853d0e221ccc351880714561b4c49082b903ea2aec51f824704fa04340614a2d901a1a4403788d90bd63b7c76d804f11e6099c6908edd0a6a297c18a87110e361c8c4b889350c2e28b44d94d21862e14dc38b480d8d2201bc46c85eb1db6013c4798cbb1dbe18cc320864314be0c5c6d48713101a1c6c39189711d0e24d2406c6911b523b7c65d86430c82297c09c863300de23642f5804f11e6099c44789691dda1f5c4b88617101a1a8a5fec6850aea17cc5fe480d900e20345158bd505823482776cedb1dbe1a4465d86430c82297c18b8da90e2618cc03788d90bd6013c47982670d4224d43998a051dd625ac53fccbb0be619fc2ba8edb00de013c3488a7f1a16259c1be8d4300a93bae6bc86151b4529fe65d857514fd36a676f86911976190c3208a5f062e3b6c771892094ff17cc53f4a0592d217ac4a384410d4628146d44ee382a62e9a53fc69112d201bc46c804f11e6099c33f8d0b06d20e2453f89569db71a4476d8ede994f232465389869d7f00641234e59861e0c54710c317180d2fbe40e89b2975f0af4561881b0f062182592c6cb056d2aa615e8b9f158529163d386f705be28ca4dbc60f094901be347869100de25b244ac17906a1209e0c782468f030c5418b80068bdf11ec64b80aa80df1a44773806e81b311f406c84748ba717ec1d089b684c70a0477241218bf63a3a06dc5351c4101be06d8edf00de1a440c98ea7126a255c2f786630cd215e4005857512d6174c76f8ee904c61a4475a8247017a01d475488bd0e2e1c4428c878112e21c6c4b485dd164a225440384cb148e048423e478184c60af45cf8b1e8bdf3b7c03780db0d22255c75a826912e2064c13182bd0bde171c52c89e718f63ba402a881b074229144a385e90d4517be13185cd0bea2fbc4b542698d86209a06dc04f175d01be348804f11e63b7c348806f0492098c1348cbb032624d445e830501b62aa47728ebf0ce219b475485fb1dc6251a037c68f0d2225b476f869103261e042fd8e8f00de190c52f83170bde091c0fb8e59136d17be76f86910f02064c2fd8e8f00de190c52f80c10bde171c72cc3a1001501be76f81930f0217ec7478691033a17242e283a10cd219c42ba800b12d63ba452f83151db22aa4123871100de24d405988bd011e3bac4b4871b12e2185c72c4eeb8ffe1db44078b249dd30c5c06082469d1f1904747478183263b7c34889471dd23bac18b8247029e02fc45e808f0f013bae34889471dd2064c0ce8edf1dd6091c11f806f117a030c047807d0f0317a435188070f02080c15c8a3f12413bae34885d31dbd3ba63488ee783ea2482772c317017e0912771c5c50e2217d438e872312d625c458489689dbf1a34348897286570af419549a78aea269a767c7cd12c9345613d82d897770be41584a418cfe342a510c615156d1f362668d14809f1a34348804f12e5159e0028007104509c6181805103de09cc1808b390485013e02783170ace07bc347869112da2c3c01488d90f9a25c43418a21126a2eec123827102a62902138c6c3117a09c435087130e2e1c6c31985bd0b8216e42f589690cea1a8c75a880d09362f546d4843308820f5c4a34bbb862e053c520c8251241) (ReplayFast.packedGroup 6 0x90c2608f37021e010c0948125071a353c11283c90c0203cc15143378cea130c25f80830d19044e19b845102261b346d4810d0d1a12fc1558f511e5a311c36683111ef93cb6366830b061e3cb42978f718ace3cce34b8a5e9e5b11447b5867b0cea0d6c421468d98260d5c02c4113866e3d4422881130d8a1a044dd8da90de63cdc199816f0792358425f87070ab63d8418f4113866e044c7b8868d188d34563f08f328d1b3d441808d150d1a000c2978f808d1b0da42e6868d07923dac2468f2d0bf23c227bfc1ef04451a3668a8f510a7e10ac217845106d21a3433d827f08f227ec79b833d1b5219a43368f7f1f060dec3018f9110853e0e2e68f159e2a21c27bfc5cd0bee17e42e5802d047a03e47964f498fc22f542c18f47929a237c07f89809e5b3d2434b894712d623644b889691e8e22f268acf5108a23e0c0018f2d0792121c3068d61097e13043368f7f1a2a1812796cf511f1e304c20e8f2c9f073e0c7844f9180ea38427c1c3011ea2114434685f71ac212fc2608f8f0cda3e0c52585bb0b7210c4202844e8d1b3c64346892a9f1f114425f84c10cc23cdc23c4f8d84e621aa7b8c113066e3d44228831f00be07640ea8f711ec20efc7b5867b090a11e479b8da90cd23e2e2e58f08877f0efc7c44f5180ba3d427b8c113066e114402f805b03aa304c25f84c10cc219b479b84791ee20c6c7c18f729f130d541d34f83891a1adc1218f7f80fa030a7a1c63f1329044e19b84510d9236a40a881130a3214e4386853100a2301c0a88f3705e20c541838f4306aa0d6c7aec5cb1e613d0e02b80831dbe19ec23c8b850792123435b85f910d628544968617124e234448d8899857a226250ac8f911de233447b88ed1d3622c2089c3370d9236a40a88f3708a212fc60983ff08520d5c20e8425071e01641e483cd00fa040c23c86630cf63b7c0a88f37060a2e242b58177022608c414085cb0c0d1e360c582e703990cde17483370d9a1e347788a150e0e3d7439286a50df60a9c7a18457098d3d7619b82e90f1a3bc450a87071ed53d560c581cc9e870ba47a1845910853d0e36684c7021a210a50ac6cd0de61be43328f428f1b3d7419b8f7f0f1a311a2edc5f90bb51e367bf8f830f1a1b341748f3906d217340fa82f9142a115c003835b0cea14bc33e803f1dfa3d5250ac2e9072217dc301857b1f0e116450a8ec89f0f07d436684c70cea04343568f85802e38423c6c6cd05d2272c25f845707221e344114f839efe3daa7c0c567000a1a3472e4f7f8d9a0ba479c830f1efb3c947bdcdbf1ecf1a7c52f4f5d866e0c444d0c30b188d267e4cf8915049624fa4cfc99f13413d6e4b98dd58d36265a25ec6a50ce90cde1748f391eb612f419b8dd5063e3dac33b87270de52a2e0f78a8a9bab0ba479c8f251782131c26086650e0e1bca19bc2e91e7217346ea8323063e0cdc7ae8f6f1ed50cde1e382e9098e1304339845708b20e4400b884300320f2419b8242897b1b1425e4dd585d23c941b48bc11ba93c9629c84bf1e47115c22c80589bab3c8c2608007000a293c29888511b3e05143ec44bd9eb60f1c7ac82e906d21b247928151097a3d741e483cd178210c46ea85f70a21375633584bd0d92054418f83230cda14442dc8f7b048601f46ea8f669ef70cdc78c868d1e152f06003800517820e4a792c6c90cda3d6c17484c102b20c8c18f8f7504fe3dec2fb86031c223c9459c4f7b9eb60ba426081590722001c36484c10a5e3de601f891f124e247458489249dfb1a5c77e4f77932225944aa899d161226227bac6c91ed53da600380051c293d6e7ad82e91eca131c7b4805b1eba3dcc2fb8677170a210437d4f6b809e3dac4cd4f73809e24aa7b6c04f1e353da61748f5b1eca131c7b48f6d1ee30c04623433786720cda79bc0771e6d3db61748f65098e3da402d8f5d00be3db47b7c5f71e693db618d82e9098e3d741e683c9097e0f1c1b485cd0e5a3c0429f8573024a05dc0878b3f00ee03dc13b8f55009e3dae34b896e9ed3016c7ae83151dbe17dc77c4f0b9e1626627b3c07d01863cdc07d4f6588ae116402b4337866e15ca6b5cd6b131d3d8e02d8f6180be14fa7afc91f123624b449288eb1d3222d2657ccaf13393d761c8839500122f021e3c3c7080a0e527adc6691eb207540ec85cb0d923c22175c043008a0baa7acc3bf06aa0e427abc93b057a23e27aac9911202250c65789a913693d4e30b8c4e9ea305640a88f4f982613027a6c1df12753d2e30b8615131d3d264c88955133a262447388cb1e8f2b542208a49803e29227a2c04f0d3224527a1c2a7098d1a8e12d86a29e833cf479fc6950d32244a79ec9971e771a7448c4f1b9e36266a79cc15902a21306260866b09893cde093810e9e6b24bc34a89288b0b16144934f338b06249a798c9211e5f1a6c4944ca3994623ea796c569067a15aa795c0f701f204b40574f29809e3c9e793896e97130c145c44f27809e1a6c4c94f259e463c22781cf0312b93c8e364853909893c8634a898a9e133c2478fcc3712e53c76344821e9e371a544c94f19809e266a78acc371e293c5e2bf8ed09e2b26244aa8997195e35fc6144f13932a3c4634e8916986f1a5461b4f0f933a1a544ca4f0d931239e44b24f0b92c23bec4c24f098d3630da783c96f0a4a2612782ce9911853c0e26f89809e03))) (q (ReplayFast.packedGroup 6 0x3f463398247047e09dc6954fcf80aa043a7e5c1531e6d38f60ca8246995f03ec4368e3d01ed2c464c8899d162232ba7e4cd61071e102c25f4fa5945608b44964fa189ee2a6219bc005021d0a9625f833700ba304a116cbe5124d044e11686cd1f420a9422b835706b63ec408985990be23eb47d28f40854f1cf45c18930822708b436682a508ae3ec41ad835702260a9c2388fad1f4a311a153c22d0d9a0a9422b8fb106b60d541ab8fa10226102c1ca83c70c0617dc15385111f9201047e786770a2e3f2c1858f409f9f115c1538fcd8d9a3f1a7e5c0070a5e10c27e4c6cd008e041409b8fc11e810a9e22b86cd06220bfc7dc81ed099204ac15382ab008e073433a867d03150a96089840b1f4208b436682a50b32162c2cd85ff1a9e11447448fb508a21b342f88fc79f5a3d027dac31105fe07b47da42a58226102c7d0822d07260e3c22884711d12180c2fb8f090d9a0c4417f81ed054a2cf47e2c1f103150a9636682a5167907460e881cc9f8725842d789989f4b115c3668fb91f493f060fa82b49f7f132409585169f7b15fc5238fbb8ff2195a7dcc3110a72001a7d2cfa509913e867d08f6a9f6f162c33a4fb182b23ec27d0cfa1045918fe0f8863e9f6b0a9433a4fad83ea19d27cfc30f1df13d7631a8ca4854b0a940e64e659b4e0ad218dc697124108b618d822d1f363992778c98912ca24044a187b7119539961168f6a864713cc023422d863608b41aa832302b2162c77843358e7e081a198c94712d239944b6422d863608b47cd8f6b045b044c7ae8e8908d611cc27c831b071213b41918159095e12ac2cd858b0b321c1c3868539077e01442e58f290bfe1af4016822d06620cd40e6422d8cea08b40ac8dc71f760c627c6c0571ed10c8e18d811309960da4191800908ae0d5c1c18dd309921b1449685af123d0c8e18d811309963d7427684f706463dac1c485f1125a2494494891d1f1a2bca7c5c2751efd0c8e0898f5d063611442c5859906463e2c77c4f8d8eae30a27c5c4510d923ec40898e8909ee13b418d859b0be23e2c1838fb514a60cec7cf4f8b8e660c640ec870e86471b2418a83229ebb0c6c2cd858b02262a7c2f9840b1a9e3ca27a8c8e311fa3a1c49f4bd984ee3dfa191cfb51f6e19d218dc113081635f42e68bd908a211c427684f71f5a0c6c25781591f1614fc02f842f06463eac1b48e6d0cea08dc2e58f149913013c7ae431b9f5a3e2c7d58f8b1ea2044c2058d7d17b211442358fad09ee3a2423984ed08e23584736838f0012374c264866d06363c242fc8f8d1912176a7c6c9fb1f1a0cec1998f5486370c7c18d872f00ba1af432582310506172c3044f8b9f5a3daa7a8c113081635f47d681d903aa3d441ad8f8a9ea3044c2058fad1ea20e3a7d6c11317b213dc235847309f213b423884510816132c1b485cd0d923eb40ac87070e1a14e41df80511f723ef40038005149e16cc3ec4fbd8d7a0c54183817b1f7a00241bd835b0cea172c0fd828f0c113ef61c783cd0c0617dc2bd8fba9a2b3d2c3688d1510353eee33a8057111a01fc079829a9f733ebc7d9c04f18313ebe18a8ede9f5b1b245ec845102263eb400483571f653eb65ec84510d923ec408984f709f213b4238840b071e3eb47da8faf0bee3ee4390870f085213245c2810e9f730c6459e8fb783ee01627d7cfaf060a3b7a6b5cf4b1ad53ebe36483191f5e2e24320842916fa3eca7dacfb1182600147d9cdd309913ec602e8151182613227d7c67503ee1f1a7d6c11317b21b2427b84f909da11c4228805f00b607641838c130992043c3878b850bee1cca7aec98d0b6626627acc72713f51bbe3778c0f16a13d467d58f6a97b3044c20582e91eb22a645ec83951ea23d747d5c5f71e113d767b58f518012374c22b86c909920564778c70d0a7201443c085cb1df135ae5238a2b0da235aa6e9c12b02a2043a31fcda704490cde22884bf0986358479b83c908f1044e08985990b363d4419b86cd1eba18fc4fe86fb054e0b4c16a8da9008e0ffc1c383811de21c1c6e9463f82260cdc366858b0b3218fc2288da91f4b0aac33a463f8226166c19b8f5d1ea2162c2cc85cd1f4a17c42ff85fd1e5a16447d58f411a261b340fa82f90cea115c7918ec9109e211c41187c9002e18fc30b89f1194a33c27d5c6cd061e3c947d4cdbf0d3a13a27d2cfa5066d3e9e36689cb0d1a12fa7aec6cd00be07447b28c130b22131c02b82a7020a0e047ae4427800a109c2c84fa59f423daa7d1cefb0ce9374e2c58f2d0b2201647168dd28b231b3422c85909ba7374c0054fa1861e3b7a5c6c1f317193e7e19981cc9f3b1a744944f45809e3d144cd4337866e044c7b98f9b8be23cd2716c64b0b190ce619c8e2c9e5b0ffc1ab838c866f3cb40898307060a162c2cc833708ae11643e343378d923d4419b85391ef53e66050809f05ce3d760e680469e5b3cb40898f5d1f2f17c47844f5d9ed63cb6089858b0b321b24796838308a236a433a80830f8d3cb67a881130b163cb429c870d00a20efc7ae4f9592ae3e4e34d895e9df7115c22c884710a23bec41e4f91926a3e0e34d893c9e17013c7854f8191f623bc47b8e6511e13cb63648f2d1f02115c22c8f6500aa0c627c0c4c3097e05446098f7d80be0c62796c6c90226166c2c58599062e0cdc339845708b2006400a80170d1a) (q (ReplayFast.packedGroup 6 0xb4c0f086f90e060a225dbc61514b718dc44e49d793ae1bea524c59907023aac37d468b81fe0d5c1ad86cd08ae1dcc1aa868b0a7214c400389a91fa60dec3028fe70c19287652d8e7893530da41c18f0a8d1703fc1ad86cd08ae044c7b68a1d149226a41bc860d0d162c3c7a249a9943a1b341ad811308321b3422b868b8d1626a2524c369143a3c047a586cd06b6115c08985cd06f618340278f45131a3eb41618b0f0afe2edc49f89c917dd2876366835b08ae16644d4cfad1e89204e1639006851329240e640ff851240d47d38a1d206a1b3468d859101fe19dc37987190e4a210a1c8cf21132103fe81a839105120ae450e8145022603fa2b3cf191e1e1a54656898a81ff346c2c883690b9a201402c884701fe048c63d8617135232a21c8ca1d051240d4366814502263d4c7d386cd06d2346c2c884c7020a03fc70d85390b9a2014423883d0c2e048c3ec8ca90b66272426f881d10a226cc33d884f0e422a340558c5908f21adc1a641238c2e015c2e685f10bfe204c32487c90c6a2cd46528de281ff346c2c883690b9a12843c78847104618dc30b8f870ace32a42fb85f90722272452388190f92116c40e87f901fe048a7c3c58b0be217fc7c38f409ea719dc37d4f19932232b44ce4efb933232b44c64a1da06a0a247d38d1b1439094600b801904920944122884a984f1a046134ec9885610bc2e54289851211441c884591d921a6c00543918be217dc1c84a49835e076a396c7c91d26213a24ec05700b20154716428988b238520a2d0350d9a044c0f88289028a1a24228903503e21b3424e872d14920f2423786b71ac20e3c11185910ee601140c4805700b2002c2fc8e578d3613a2524ce57206a1b340a28451093a1cb443c868906d2173423c8e3501423bec2fb85f90f9220643ec8847107a1fd430e8441149232a277dc14508a240d4366872d08a21b3434481f11679395e81a86cd028a114424e872d0d12044c1b484851af6386c0508e570bf238343e487d91f1a208a72bc1450d1212742428d7b0142044c78c472d8d1207c47db449da06a051424e83c908de1cb46b08a1d8b223852396c6890b360e2c31f449d828a1a2422884790142385220cc1f12081051681a81f10d9a044c0a28289881641020a2c113206a410c0f886cd0b9a21e42c8814507920e441c685990b16166c02182890e5a17c42fa8497093a395c15c841910461f24423884f03be18dc7a9441988322b9a396d0350d9a07c40a283c9072216642c5887906d23e8c0a283c90722166c2cc90350226410c2c881f10e5a1adc2498a1c8e5b044c81a90430e59395e11280ed043d1cb62c88e571051051681a811320861644366887906d2173439683911df617dc7f581449f773d2c6b5857f1392291c40e87f9163e23944ca9027128135ae7a5898b131e237c49d8f030c6a077c6b58fba828b21443ec8847028a20f27f5c5911e33386c2b34efba06a1b3443c8fed0e5a0e4479485fb206a1b3443c83c70226410c2c881f10b9a3bec71285fb06d23c643e487d91f1b22844274efb8d9a14c47e985690e461062656ccad13522c7a627c10b0a661302396d035022616642c5872d0be2313c366887903e20da47d14c6392be3fac2d74c4f9c363c22566c63503be313a396c59b0b16166481a811320861644366887903e20da479485f30bea0e34021840505122b34396836903e2410c2cc858b0bea17cc1c685910b36010c1448acd10861b341b48efb097d1cb639690350b2215a4804852f1f192b362e68ae71df610662c886cd0a6210642628717179a042c3198cf9149e0eac0ef861718c60aba144c1f1058a0a24566504383e21b341ff90419b4e0aba81fc92711a2246c81ec6371dd52fe63368bf88acf015c02c80550acd40ee0018c46a06340c481cc195047d40de2288fcb1b52304c02e8f36a06b40ac807500ba016030a819cf7320563e6a818c6b3050a3682815cf7302261b2479885f10bee35841c783910086102c228867b17f23f2c33a84790b6240aa817c971205b1a7c48b502b8d621c42814c9a90afd409e31a8c48a04b07b40e64c09924e302448f43b3923a24b44928929123e0ecc490502392be3fae7f58994a043089410f829101592fe633984c70ee62fe270dc6c90e3e386a80fcac31235407613e8cbf0f893fde7fb88eaa03702fc59c40d7847e035c1235019890e38d280bca4b167209127fcc4591ff1405634b892ea0271eac40050118c2e24b27f7c92d1fde2492805c15720153c1e783899aa01f0c6c497500d995624ba805c14f0981402629984c1028e15ba803c1e3039940162928920a00707bc13a821ea00304a45fc4fff9266250473c89389ffb29441224ffb8d92130c263853918253fe63398ebe941b256c47b8afb11810ece22083991cf228341d94ff7857a246a6adc907121e242c2208d5a990704a46414ff58e060d3a6adc9071ab6244a41ac1331069339e67388969fe714e47c64ff18b16166433a4fef89be247a7f6c3691e153d367a688de9fd7137c4c1456789d21a542b34fe983ee01527f3c6430322172a7f2c07d002d3f8e3338e3c9fc3190c7efc5cb1fbb065476f4fd386d23f4a7edc17f1e393f6603a80169faf07941a54bb5933e2ed27eac42918250a9636482a51b5211e429d8f369fa70ba425f85311e153f2e25f8fcb098d) (ReplayFast.packedGroup 6 0x37ca5e0ce6d17812ca61c886c908a20e0c7f8903503ea3be21c8c0ff165213dc26583690b9a21c42d98390965303fc23884510b160e0c7e690348b0b206c5f244ab9d620aba1e4c5f10bee0e520d9c2110a2d051675882b2824706cc07f84af0a32102c265811306d217341e48e1b024619dc41d84f705ba1c6437a871105a618cc8158cad028a0e5430183b308be1eec4e485848767235c4ae8eeb126505162fe85cd0bfe051434d8d01130637ac4af414592d2251c46c8935170611040ef8bd70fa9048e1e481130366386c07f84b1095e102c26583690b9a048c28b8041026204dc0a283950c0617dc5948c091ad63d2c2bf89c9103a0ac40fa8be51e25051607f840b022606cc1e48e1b0246145c25783690b9a17c42fe82110765048e1e48539077e14ec08981b31c3603fc25884af0a32102c26583690b9a048c0a285f7071e39b47a580070c8634f425589270afe1f944e4873d103a1b4477e44ab9e960acc15c84ab0afe2fd64b585118d3e2442255c7e513921cf440e86db1df905161e4812301fe3a24239846b036619ec29d8539022612c425784ab09960da42e68511205600241ad837b000e19d430481e117ea0a3c0bf814504392fd60fd8283031e1af438181da9097379c425451186d21734159814585723d2c4388ed120521b6a091c0ff0a72044c0d984af09563fc41c19035028a07e45fa8123108d0f260d980ff096212bc2058113079213dc6f183950c0617dc28882dd1cab40fc49742dd8cee1c9c16e4511856e07d47a043c9836603fc257840b02263aac288851704220f22288ceab1ec603fc0d984af095639541e38511201d3bf64c38b8312a5395607f84b1095e044c72a4eab9bc606cc07f840b09da3eac1ca4e55a06a0adc0fc88429bc73e5c0d94cad8a7214ec75b800680031a0c00041b383660d541ad804f1e523dac76f8c1918b7190c69e4c59907612c42578bef85a60aca303c61b17d22c7a0d9c0ff022640d420584af095606cc1c9838d1fe217cc0fc8f6d054b01547f941b3896212bc27682b703f2015c7d9884281ff03fc004845706ae0d6c30382a5036612fc7d386c9201d285662c88fe9353123471a42a58d8a3d4c57f84c70ee612f41548840836703fc30384570012044c1b485cd036626a470d85390a76001c50a82a506f63fbc6044b298e420d3c52dce230e210a967fd8cb100861b241ca867b054a1ac475b8f30942b386c1b4837d070617342f883b2935306cc80743cd9e96296a1e4cf9b1ede3de21e3c42f0c950dfe2978533000d06ce1e380ff06ae115c36684c7020a1dcc28c835b0c0e044c1b485cd0366371c4d48539000e0dfc5f783c90c0617e443883cd1f021a9c506c1f10ce90f364388f4b1dce206c3f08f1687932fbc7a5835b06aa00241b485cd141a0f241e683790bee011c6b58fbb0afe0ae41578a47177a07c47e287f91d6a02bc78981cd01e62ca40ee8e54941b3d2c2e68609005a190c75b85cb0d621acc25e81951ca607c450a8a0d18b3254c4b188e5131e004c4644a0d9dce206c3f0873f0afe3ffc5068f0512b92fbe1ad85990be22f067d68ef886ff0d6c1aa83690b9a0e0c1bd867b06fe3d2c7d68675008e07c452485f910e23b442bf87e7148e1e243fc8ca31dda37e47c849a983660f1c07f835708ae1b343b9860702263d8422b86cd06d217344d48bc10c0632b25e0c4570d9a0d5c3b98007085e131c08285111b8e0d6c0048567188e199c35586ad0cfa090411f80af2016066407d85f7005926a61ad8599195114461ad835506d217341c1837b0cf63eb44d441b3878e03fc1ab84570d9a131c08287730c0e044c1b485110a721c840038de31d6e2fbc0d98bc10c06314443883310d36318a5e0cbef031618241bc8bc083670dec1bf8a8d0c123ac462c81b28a230f1c07f835708ae1b343b98607022614447b08c5a94b7254c4b1898f14b6261a62dc6cd08ae0da42e68c5b0c0617fc656c5f91e29316e1b48c4703ea09fc11f8ff1033200fc2fb8efd1eed14461e380ff06ae115c36684c7020a1dcc1ad860706aa044c1b485cd07060dec33d85111f5a001c21789a98bb63c521e3c0ff08ae0d5c36687730a5e001c08986071c36131c08289a90a22115c1ab86cd0ee614bc0038e1b098e04141ad8f97078e159c33386ab1e1240c462345678d9a32a2288c35b06aa0da42e6838306f619ec1bf8047149217e40f0851105120ae42b34a498c1219d41548fc5039a074c0e785ca93530da42e6872b17de26a42fc829503ca316c2b349a993522fbc1e3872b001232b4355867d0ae6062c0ba8a4919423a867f18c469bc707c47124cad86b632a67d68c4694932fbc1b485cd0c12159c1bc82b914912fbe2cd838117833ac4524d007008d26a639580090cf6121475084788c0f03fc303835708ae3dd425f468b85460902303c0ff06b60d541ab84570012181c34586c5098e1dcc42086f90df626ec2cc8f6b0a721c0c5e08fdf1e511a2e7ba860701fe0d5c22b81130b9a1dcc7b585390a62001c34587331d6e26a4302837b1fa526a61b4837d07060eca345c45706ae1dcc29c80070a6200242638cb1024a21040d989a91fa60dec30641b3836607947fa41b383ca0d240d981da8c0f03fc1ab84570d9a131c082868b14920d6c3b9835502263dac29c80071fc218143038379008e)))) (q (q (ReplayFast.packedGroup 6 0x42267be8716a10f0a646a9508588b2115c02a50838e56124c14b86c0944f19f451350818cfa09e435d507f8026247283ec24b049e22da83dc52713592d7e3328005000e2d7c72f80430802043c2615047815a088411182eb208d41e60e38046815b01dc09380ac96df273c1104399873211045b750779856072c315507592d624d477588d8a0e723e44668c4911d941c600484591cbe1322804c6c509f620ec60781c90de91316094812f182e131420e856e9f0b1b145c79059181d2d5622b8f84951f2d3c27886c5151e270c4ea840920122d52837c90112aa239c00988caa04f0d7400d4e0b983e2552653c6770d8a1c942788b4f15fe303c20184092012409a42dc1df130e23246538e0b10b541b6395849302ea0a5c6fa805d1ca541ae31380fea0d3015402c8057168d419e6f28716a0a320745ea9050980b19f41458c049f1b006c02c8f8c991707bc33e86c90cea41241b28781191628d2832c45109da121423a43fd87fa1122831c0c7010d41867ec886aa0bf0dbc4aa4c95992a1b427fac0051fe9417639087c4995f029c148848d195d33be2498cee94c70dbc110808914c5416e4f18926863b114427b86810639416631184fb13f93efe6f28fbea0af093447e4c8b897e322c26447f78fda1fda82ac30706123452829c67f10761ba40c285a8a0a324a431a8f04a09f235c46e88cd11a61ffc4574a398cfe38e46b58a3314721bea7c5c1831f15413631a896c9f8f249448d890312423f1c45a504b98661bea7bec05d1ef9412602e800907ce043c2645047838e04a40234f199e323d22822c90911d22ba445941d183a20c62821c041030d41062148648a06b10b4214836700b140ce3918dce97132e2438b50318296055407c502b860e0c2452750278086103c5aa50258d920c4c5a28054a033061474489caa01710042644ab1956238e40a88f36a00f2ac479b8e389e2f1a2478b4fff92ae25a46b689709feb001c3ec4ff380120fa27f6c68910d53fae56984e316013f86291874c9fbf24ec56188f8968f0cdc0038b469fa72c441f44fcd862a1c427e3c16b01153f0e7f7822c9ad71a240208d6a9f7f0c2429d87149f7b0c4c7ddc007000a21427dbc4f708a21b1437b86f305a2303c20684031f9638e27d1cd3b08f13e6e34b89349f1b112c1e84d959b2a3a227c3cf351d113e06096812f04413de62658be49a3f056468f4f7581fe10425aac4bf16aa13126cfc0071b3d3dbe5be81f90ce93d262288f489ec301ac03385529e931a0423a49cb8d12272a79ac689059a05fc0f8821e9e5b01641f44f2190a2137c41e4cf9800a33e273bc683181e1bea5d4c45109062ea215fc2bf1ced3c063448f009e3338e42458d3a9a7b1fbc5158be51a7a278a78bc0a11c713c564a78b2f13053c1632b88d103be246a780c48b13493bf605e8016934b11444d24efb9be63a246af4d6b88a202a46b5459588a213b480c42dd8b2a0b72755c247047e09f48054e658fde184272ec1f105692eee0fa8bba9be73a245584de39bc6254a6f5c4bb06ce015a6f1c94509be252a594cb291e4936d625882b69b4b0aac1f384c89afb0b4c41d4b1383f22c4a6b5ce8908f9353e22b84c3097e04141f280469a7b132c1ed84be9a2f199c15b439f873e016268ac0051cb932260fa8df2864713bc1914ba989da11d24e5c47508fa029c24f459983e21144086859913952d160fc8a6696530f9c02c4b1187ce001a524c04516891d6664682ae8b3313242008e6488e3345c15743c9838e0bba089c577002d03fe08980fe82470a2c43541138d921b3480740ff81fe102c16e85990be2048c1e484f70bf2132c08983690b9a11c43ac87130e2e1c843198f4b1a2a23944c78da512811d66807847185ba166407f840b0792114423885f10bee39b433a8d61024613241c784ed09ee3a246be85f909960da42e68fad14923f141548f4b0bb60e440e686330c82077458886e50da23ef44c746e590363d2440e459985ba048c07f840b02263dac3648bcd0e261c5c2d88599107613dc37686e50e3a1d647d0839508ae17ec33a81ed039a062c0f78ede8eb33dac09181130d920b7438985990e3a03fc376883b179a166c2fa90248b3303fc26585990b9a0da4644459982260b740918f6b0d921c5c7ea85b10c822f3407f84cb06d2166481a8383009e3f0a2ccc5f30b320e4454f84510ddf3eb476f439188ae001c08584c885bb048c08982dd0d8a3ca43ac8f0885bb03fc205839105ba0e4c22b812302263ca478486c91c362b822c5cefb06af24fc15e88fc85bb03fc69e8391165240cc09184571e5213f41ab86c509922cfc20582dd0bfe0024087805b03da20ec2cd858b02260da40e682b9181e328c3778ba904920a1448f8db5116934f67948b2920660d5c22b8391024603fc20581131a7a1b2470d8fbe9a7b3cd4594c59b0b160e4409180ff0816044c3668b291e5217f46a78e1b0e263cb422b87191f7d12ce366867309660ada680c04f1813264c5ebc69d12292f064ad844112892ca6366859b0b1616641c880ff08163db46a784571f8d0e4609180ff0226114427c83910d921c5c594902b00120d5c2648de5021d2ca6794812301fe102c59483910d92044c38987211d1211c42288bc106f6180c5eb810d181215ec25e4c099f8a0aa402b902497af0adc0fa81f91bce) (q (ReplayFast.packedGroup 6 0x12fc21884fb089d2b3e0fa830b159d438637d84111d59437e7568b12a1bb1a5449e50d78b421bec1c08eac89fb13f441d8a3321ab06042d1505383a606f2811c1cb05dd40261a5812f02f13ffe34e890a9f7f0bfc39086771e3f1b840364ef58d72288614b8498804b009479886cd1e121c8417f8fbf0e262cd429c8a511df209fc55d48a98e7e2ba2048c2971aa500967988025144225b477a88a912d602444b88a611ffd3bd65108f1e96cb1b345b24a2191523cc40128f0901223d2c77a8a2112be24cc4ae896311ae173c31a8fe18ebe3122510ca211df13e4e4c5893b11be263c566c5d9159928860128f311e1209e477a88a901223d2c0f8867d10d602245de82b90d3628844c14ef59f26009479888a91e1202440f886cd0d363be44c1898b132a0c3c5848a35129e290c24a8de7807a0ada048c1f10cfa1b34168871918fa1bdc6199009012132260c481c71625314e629895e98c71a7448448a991523be2113c5771bce089a5aac043008218b2454cf31004a3c240f886cd061e28d44548a67022522a601288a91e61288636c8994941f423c0cf48a984f207c433e86cd06623eb46a18b54866317fc1478e0081232c4c51040259e6200940488957126a23cc78483311dea242a198c4e112e225a41988467141d024634d8f31004a3e4c47d8f0909c22654811893d057a1b5440d8783109a24f447d84e1132a0af44c19023113e318c37e8617103e1b6439e80911152119c4a790ab17060dac7f047398a46149c39c87b1216218425bdc46711892ce65258007167236fc6448b7a9e873d0c4ce501d85722ef27f5c2bd1a0d368e0fa823e9afb245c23389529abb2554233891895ef098457b4d5b857a2b025b2c53b06261c4a478c95b11162f043a681630a4e154217bc2f719911ffe2728fea8f3335742b24545857a0cbc3c8879514562f542b285450cb5138638c8b8f20b23ab2012c0251e11050e6d18c68804b3b4465188f11e621c6433b8a5d0c261b340128f9080e72df46a14025804a018e4c1869b12d100967ca87190cee01cc447896d0b9e414c826894720ea3bac3018e1918ce1aec48588bd049205ac3cc87930fa61fec32a8439004a132c27086f719920ae4031402582d6023c56b854d0ece1ffc06a814300491e663c1901c80e73e5438c867700e61e4c3e987fb0d362d94470825f03be3bac2f089f90f3218e421f82b905761bdc68684cb21552d9638c8b65129e42941b789ed0bbe18cc3f28b350f560c3c34f8d5a96cb1c6433b8e190d3e244a039c7190fc21e0c0398d7913da23844a7901d18ce231252ec6cd0de635f437a48f194ba23c447b88f916ca23fa52ec8711da2435c86a8a5d130624f481182bd0c3a1b6c40d873f0f0639e4454836f129e00e424a8913050a1afc2e68be694bb187452e881b1dcd436e18883130755436624a8b378c062cda7dec3111f79435e1028f08a1ab257c4ae893321a729844da50d18d9a042c2618c8d0569433e2498e52a19b17fc6d550cb891e2172541c4df141628ac5418e78a193060c0cdc1bf0376073c0cd50c78d3a2412862c28f0c061aea861c6031c320a0c35f8707202e12540c78245047e07dc06150c1972a2e0a69cc16b1a7142fe14a90bd8c061b02692c679091e349285dc9431582232a85cc93b1582230a11dc23b15d142de57488caa16b1a7c48c50538c6a429281bc005000e2062810c26111653e1614c8c549ce30a0c7388e198c06386220dc4090895105620d84150cb53c660488460867f1c9419f4db58d023c6251ccdb514713ba60fc8f848043019c0104ee382b23b8a370c6e118c939863418e609a9f1b346a74ee18d9a2d12616c6431dc12a9e33b8c2c907307dc77442cf859e20e242ac67f0e52215455389c2a03b098457e46e5952e1b927dac6cb1f6931862bb8c60a033114480c4f8d802a3e3239ac67d0e6930363658c0c9b23198c6c8433f890a0cfa78cc4f71e3128e63628a389f0b19c424e41238cfa048a1a3c3472039288633e90208de3178451046e18de21b82730c0451cc135c62708d7094fb19fc53e4db5a0a63e12257c4af1b690e7e791839e87231b341c84419808a1062656c6c9195940ce23990369ff3115c7fc4b5b899a2d6a60dc67d183530b63628c2c946f1a1451b50098d0640227dcc5372065345e3308d16934b1a244d24b298d922ca25f7c6c717dd3c963648f24884f109c7424e2982b23ee242ac67f10a92efe2ba8bbe9c13103c7044c0b88a2302a41cc1ef1c510cf619e8838984f1b1c6135093864a424a7c2c6871f093d2627b8f48971b1a245c650658cf641927dbc6831f6d4166362905896271b34589499f83fa267a545c273151542ce21583a6957b19e455e48798d8e21e2858c3f107c12e3e33f8b8ea0030aa48004c378dfe30da01ac1cb006942be04884e108c142b60338069065d42ae29390a982c6153231ec63d1359329e18b8b46802f006400b8242951f100c31544c58cee1b142788ca7169e2bfc0e58a8f18561314172506fa0de2642853c91d214b185444e50a38d3e240a630c5a118c20d9a850c5d70bb2235284fc72b144d427620185a0a007060c801509b8816168284cc7210d754256249909495ef023c57b509789262f7a84ac2990d81424e83e82551161424666a8498a11f1dfc401508d8522354a845ccc90aa5) (ReplayFast.packedGroup 6 0x56e0d9815b004943ce0ec864a82b705f489a817d02b619dc3668ec11f5a0aac264849d06ba20ec0ec902783aa172a0bec45903f23b020adc6cd096e115c76082ab09920d748a240c5818a05f40ad44b78032006c2e3444f8d9a12fc261810b204e3dea1e6cc8d056506ce3668025089e3c7c77086e5096e0f340d98d929f8b0e8c6944d938dca0094791849d15c226be1d289ae8367292433c85f121f2168420581b28dcb009433785790aea364a1e6c025089e3c7c3668ee1096e292487c8fc51e96132c24e90f308ae001c8a0913b0bf217dc7bb83cd19ae1b4440f86e50e7a1d641b7895712b62f04415513ba28a0e847bb83cd19ae44ec5f2514183e2279289dc81b0fc2063489d8a9715a944ee14a819103ca06da7e2c6790be216848a2835500353e863938a30896f1b340128e8509fa12dc8a3849c9e070f3466b8f4b05723c0c372875906de33723acc697128d13f674280250cde15e42ba9141222617e47fc44b79d0a009489a844f1d0a1b3401284bf0986042c716849d09661b346a7835d058e45147d082af0be23f143138812896719dc393806c889f1b3401284b7089e15e45a28058889f12dc27e86cd089e12cc7708f2315c20e7a259d149004a12dc02f844f0bee10b433b913b1922311a227c6cd089e199c33b867d0eb24522227c4b7004a4524770844f074a006a227c4fd089e3b8402f805d0d9a016422b8b1115c20d9a227c02500be017436684fb072a12cc33a81f91dd240d41d28b11089d452625b86cd228e3a1402c514780be017422b8b11097d41be8378964a2873bac4c844b7896e199c33b867d0d9a1d6425b86670cee199433e90d11dc2198c3668025097e38b424e835d228a1ab481c8c46896f13f43668025096e3b848a1866f0af2364e8898ae115e2006c00a8d92a28b171c2e181d70c95450e77086cd0ace115c6544fa18bf206442e34567893a009225bc4fd004a12dc2b38579228213ec7d0844b10a6444c00d8d28a28300942bc866f0d9a3a1425f8fa72226006c5778d28a27f0e8463a483b8c96176a2b3c5670d9a20ea2b3c0251d0a44d42b350d78c6e262225bc4fd004a17e486b84b70cde15e47fc84fb1f42112c429801b002a0f4a7fcc6cd1d0a12fc7d3801b002a2bbc1e944b7a1ae00942fc86cd1ff212cc33a8ee9074212dc2e3819107213fe601285f91d0a3fe489ac45709393fe63668675097e288c7fc8ee899230a0c64850d789fa009486b911310a613ec74251138af2208c41e88510fb22edc40c50d7804a1b3486b883b896632a225bc83b096e2fba86bc5f90d9a3a147388457097e288c7fcc35d02163dee2e38a510b8539c62fc913489fb00942f8857509fa1cbc7708e7100be10b48898679004a17c444084991f0a33540cb4e718cf200942f884fd0e5e1aec77085750d9a435c4488e711ef60a6c0f889e508ae15d424e4f7b9dc217c42ba86791ff2365c02d864a9ce313f439780250d9a3b8486b88910be215d433c8e711ef6292487c85a106fa12727bdcee1004a17c42ba86790d9a0ffc0858f7b1eca064425f85c706ba015a86bc679004a17c435d88810aea12641488f8519aa427422b8d0b0cea0e0486b513788ae3e9a84ec575226913f601285f10aea19e484e842d227a017c2ba84fd227644da89ec429084a170a89dc6cd096644e67d68196a26f1b3474284bf08ae0062216c5c5085a171a27ec5750d9a13f47918e85144612fc082868d220d4276012909d0be215d433c91371076440c259837d1dd23b0289bc6cd07fe041451985a10df60e1c756509d804a17c433c9137213a00942f885750cf21b3427d883b09663eb4760910321af0e347c48c74a13b15d436690d687ff130460b83ff213944de01285f10aea19e436684fd21af3a1489a8d4f0c4a435a89ac3a70032171a899c1ed1ea944b615e8f4b0db62fa47c95021a12640824f5c29113d500960128f09225a3cc2898c313062244be7b38b38a25b3e7c70d512b88521324086911720692b3e1418acea2531a544a75127859a0ad2892c5d91615448e1f28410828726544c78941028623924e2ca13138944862bd8faca23f066411f511d8aee015a88dc93522331a7c48251178aee016288acb552045444e1cf837d00b102b605682b4a223382c4c840139a3a33e47fa90371f76004c67849e1926a23cc4b589e112e10f2602d805f0d9a294415b82af037204141e4510f8d3e25c2886d0b512e5395e72b8a5e9ff31b347708ebf01863fe27ebc2951fad433e14b8175219d442e3958175092615b2884c2950bfe079c0c09083005606fa883d1030b42100c02351058d2a231275fc1f51f5a15dc0898ebea207169c0e485a0a203246434a8912989f092c1044a5d8d9a1c942788b4f14ba01b416a8ead081227542b78569189e124c0bb4f939e963e4a06ec6bf01ba0f6287fc2ff0e2543f66468b12a1f7226c3a650f9881e18b287bcac5132143d608282b2a1e71b3402e805b021601541c8840102893c7e33b87271e3d3c0e36a86d30c363c0a878cb6717c910161eb83d5080a112a864c5ff051e4322877c98113da252a010c0210aa143b64f88051146943ae52581eaa1d30a0c6ee50e7924e249448d891d11a23a6c45a50a1a14223842f6894ea1cb24e44c386fd11ed31561418c549607132458184c2a1c7250477588e4889f))) (q (ReplayFast.packedGroup 6 0x940be815b0a5e311c25e8579109112f6002830b1dc10ba64ea8590847b056c1748755004a05f42ba85790ce219bc0ad86cd097a017c210842f00b2043421382b709962a6411e832085d300940be857902b614bc17483a7097b12f402890f30b9112f627984bd1d1513ce1e384bd9dc2015a174c02502b605f433184f3097a14bc2ba85790ce21b3424786b90d7e1c94174801b021a164415a8d1b07d20f646ed81b285d30f5c1e7801505d21642278cd7700a90bee51086ba82fb056c0be86cd0e9d0aa62208c9482fb05f40ad802505523c7c17c82fb1c5a0f1c21585db07290aa601289a1004a1b3415485f10c4e03fc2fb85f902fa056c27884fb093a04347bb853f1ec63c0c7648bbb032d13ee4d7853e89e3009415485f90be21b348a0818b0c4e05f40ad852f1c5a0bec40984f11dc21272278c32302fa00940ad852f1c5a0aa42f8862701fe002427885bb06ba3f040be802502b614bc71682fb1d56311a278c2fb0d9a12e61b384bb07ca0512154c15b0d9a00941ca913b055219cc25c42a9804a056c1ca913b1c5a3b842aa8f7b02fa1b3400d853f06ba1cac154834f055e15745f142a9804a3b840ad817d210632843668eb109de131c1548ea10ce90e56215842f0b8505f6012856702fa44d4012856702fa19dc1ca815b0d9a3eb4278805b00aa192c2ac85db06ba1dcc27d8ead1c1d1ab64c885df12a913c6012815b02fa3b0424e853f0cee1b3439284f1169e3ab480083e5098d159e356845908ae159a356c82302b614cc01285590d9a0e547168a5d0b76311c7d686ad0616368a52ec559004a17c431380ff0d9a0e540ad8c1b1dc237ac52e4c1ba1e6409a52ecfc1056d226636a861d1ead15662ac882382b63d8c01286cd072a056c716874f9dc6311a2acc025072a056c299913b0d9a38b47708c4703ea3eb481c8e451fc515560e981cf0b8913ce2ac855f0d7112f62aa85570d710e560ad86cd004a017c764842b085e170c2fc8f23072a19dc89c4395804a1b348a0815b085610bc67e85c30a5e017c02e862701fe26bc42190fd084d056e0ad8025072a15d42bc86710cde198c44c872b146212f441d805700aa3ccc41144bd8d9a009402e8059021a2d147428c8905f213cc54c874f097a00b483680b120c5226601283950aea056c52e8f4b0af219bc36688991076015c02a884710461f64427864b0c6e3a2c69e85cd0bf21fe45858cf89133056c52e8025072a15d42bc866f0cc61b3402e805f00b204345a28e8509920bc41908429084a32142e685f90b6a306c44c4c858b9208c435d85610d7d226601f8c85191a2de47a590b91286226447350b98c6e321683a8c851dd3438c4c74c859e961a5c4a18901194a239a4f0c0ef00511b963f0873f0afe0dbc57488b8897b11147e24395804a056c25e805f14ba1b3479189e1072a17c431380ff135e12740868b4509920be421486e4872b3c8c02f86cd004a10b489e84bf099213bc191810d00b20e941b385c3084632141ca8679221244e2642d0830e56123c1eb90bf0051278601286cd097a3c8c8a0815b14ba42e42f8862701fe26bc24e89e11dd219d24f0c0250bee17c42fc815b14ba1a84366810d1d0a132426583db19be27846468637133a1ef44aa49e19e963214368881d17aa2784888894293c31a5c4f050b982b6297401286cd097a3c8c8a0805f00ba10b489e84bf0992132c2778323021a01641d283670b86108c85c90d103da065c7d686790c4e3d52868c193188d42e62e1863306d21a8415c90010cea1a9c33c8f4b072a123c1eb90b9190a1b5440d881d0fc22f5486890df2223239c6248990a1bf1f8486887830d2e218446c50d19276332c2bf50b99e96064c013902f0daa206c3f087830b0e364a805d0b712c9364e85c895c97c7199c35c44bd804a26845f18fc1004a17dc0ad86cd0cea12f435586ad1bea311c3668d93056e08fc81c810b1495364e879830b029616325f1c6cd004a451c8a2883b00360d741d083910992016c89d8d930d9a2f8c1578fc183ea311a5f1c05b2002311c123823f050a2f8a6d2c6792205364e0ca8c46991b18dc4c84c85a1c63a5a60bc6791a15297633b8a5c90771b34086883b1d09214e6468c170367010c642415b8d9a00940ad81b30cde15e402c810d1d0a132420088531627145c09b8b1290a7056c36681b30cde00942bc8059021a1324742840121bd13f634b84fc847b172411e8193010e34a466f8089152e444466f84610f761a5c66c89c91af2236227ec63720e90bf614b88628367056c02f81b3004a13f417c82fd085244f4372c4250bb50bf60d9815b1e46009417e86cd097e13245248105021a011c02c8d9307020e941b344fd8366056c17e86cd1e46450402f805d06423eb433c8d93021a3a146468fc085fb3c8c366817d1d82369402c415b8d9a056c17e866f0dca13f4086883ba016214a17ec1b3004a20ec17e82fb1c5920ee012883b1343115c22c849c907700940d9883b02162684716483b804a1b348a081b321a243cc0ad84c90986100464683e91f820d74813883aa1a3056c0d9802522764514868914788ae116425b50d182161b34012914121a213241ae8ee8a2773dec02889dd0b89056e012913b0bee056c2ba84fd222613ec429513b804a056c2ba857909fa13ec54c844b10a6005400d83d32225) (q (ReplayFast.packedGroup 6 0x6d611381b4911b21d407f422788a21b2427690650a622c5a0dac6c9036a1c441888f30836b089c0da47a3954e3d22113c7cb1df106d60ec867b08a21b243d18a69044e19d40da848907ce1ae435e862701fe17bc107847a836b1b2433d8451044e19d416e805b0c66076452881d30f4629a43898ca1075206d40fa8a35048a0a0c85088ba89e719ec1c18c170d6e17ba0dac02b0d9219ec228867514d21c4c16e887109e63cc40f88ca300ae22343138ed1162603fc2f783670d6e12ec0da8e6b05652c4e5348f4b005619ec22886bb037209240c68e6b00820acc05584b108fa0da42c387e70f1236dc7c8488d8cf617fc1c18da518c113ce2288f3103e22c4c02b887d070612ec256847d0793339415942278d92016c31981d914a21e8c534867b0ce230c411388350d92016c31981d914a21e8c534911d0c4e0b7438986711862089c33d802b089a3cc425782af056e12ec1e4874b1eea369a1e4c1d303b20f2467280ff1c71089e1b0867b08a200a41138627111a122420280ff07a213cc23a4a698cf6114427b8fb70dee2a9c672847c911b089c58948358912180c35c433988a23fec71c42dd8e420b7419c88318d9214e452943398d921c8416e8dc30cf63704418833914ce2a340028d1d1b3e33e45f18dbf14be02dc12c88350e220bfc6034835800a001c52786170cf618cc41a84b70b9a17c42fb8627206e03fc220801f192a195426587fb1c721da404480d0906b18cc33d85750b623fd435c85e1091235e481b8a47088235ba16ec7210d920b7429c87c51df10b7616e8a67000a0c1c3d1cee11e610f9e33d85fd0f450b76533872108a21b2416e85391bc20f9a16eca67151a2f8c7d4805705ba1c843648a8d14ce2f8c7d483070e2218cc19c8b4f106211442bb8a69162520c63908fbf16350ce627684850a62386c19c8e7a87cf1c3c2148b4a85bb1b2433d84510cea1c841f3808305ba14e46b9870f09ea41c216ec4510e42299c1f386c90cf619d404181f910ce01e46a1888d00122a340028b03060e14c43888b4f0c66074c16e86b909122c4c60b846b1b510b76228883105ba41aa418c67b08fa11ec4188ba287cf299c22886c9106a14e402c83e71bc22d2a41aca8d106a2f8e53387210d924174182827f0e2232847fe483594ce2a343648835052a39ec72b8b4f852a1c841838fd703ca1c4c1a8812f197d20d6364867b08a219d45338a8d0e423ea418380571c361c4c388863303a629a41d48835144e07ec7df8b130706305a589c87121423b447a58b1311c21a6c46c4b1396261a746348d7f1dd92c4e4a78983112b11046bc8d7f0ca920d633d84510c1221f416e84ad08fa11d441a86b7112929a6546867b06f6122460285ee94cf1c84364853b1b9d29760f989e494430e9c7bd474b8cfa1d2a4f4c67913d2305c0c380450719285633e8a6893ab064c14188571895268633b87250d71131639284c49177246c468892d1d0e23aa429c91d0bda2342411d13d06ba3dea137c26f10d5156e35d855b0d7d1b9630985a11e9513ee26484bf0256412211ec6cd02b608f429d831316ca378470d871902160c4c29d805d0d9a0adc0f88853056508f60ad86e5047a0c3c770815b0dca08f418781f504521b3401284fb104614e459c8ed90d663ada27dc6e5047a08a40ad802509f614e459c864300ae0654409c5790b891b960ad86cd004a1c8417f8de11d6e14e4897423d82b6204c29c86e504790f364a088e512a6261c74d88c8847b056c40980c9004a0f342fb85f9005a17c42e685390a3208f436689a106223d9402b8eb70af21c6435886b322823cac50a89d512b624cc46b894512ba3a6c45d49d593aa3d5c56a89c9103a35b487249d598f6206c3f0878315aa364c47c49a19b3e3eec1d58ff5206e33e4424c4410c2a27b46bf89f8879b056c4098539079a1b9600283111dc115761488862879b056c40985390d9a00941e68575096e451c7bd9141000e279c1aa85c50322305a1e6c15b102614e411e86cd004a26841e68719109213f61888eb6879b08f40ad88131342032429c86cd004a212432183111eca015c64f8b350af20d742e29141032200b41e6855d09fa31ba1e6c6cd079a131a2aec105184a15646e3855c89fb2a5c7a584fd142a199c35382af1dce0ae440d87e10f06364c37289ed1bc521266cf8fbb10923a2a4d0c15b102614e4012912f10b7190c02b83a1193d204e11e8813104613ea428cf8102f5208e01285f70be208f440986cd02b61d5441185790b62214402c87d910322c741b78a4f1e4216ba411c23d10260094366815b0eaa208c6cf858d1f7621267fa90370c664292411c15b0d9a00943208f2300b226bc58e8ae090270094366815b0eaa11640868e85000a132432083e3163a2c4a3aac3111799159e4a088e510b6254a2aec6b501e115660828c2502f603ca27ec499180513ee11e815b0d9a009425e866f0af215d441e801b00320054428805700b23fd42e48633214a20647fc8a9907a613ce203844a897b12dc213913b179a001a213c641074a170a11ec15b1c361b3401285310e3e05f6529913082b71b34012815b02fa15e411e810b02b213c211ec02502fa15e433886cd047a311c17c827f14ce005a11ec02502fa15d411e85f7097a444c2fc85cd02b63d8c21384cb19be336427e8e0a897b) (ReplayFast.packedGroup 6 0x1b24228867b00e601d416e889f089e010435884bd015608bc2658e3889e739ec03a807305ba19ec228848d09e638cc64b853b005a371c729422f8e32189c3648755031608bc18987051f6a3a2c2bc8058845f3d2c364822e889f01cc364875505ba20c45b2870f1fea0eac7498cf8818b01cc36487551cf60b7422885f903d612f400c80c50af2109c27c844e897b114400481f9021a40940638e8508da021a062c6c9003215e425e8313021603120c0c4f31cf601cc33d84510d9238cc35f8f4908ea132c0c0914110da15e440c884713e61f620c0c67b08a211ec044847509962a5c7a482dd1e9601d403985ad0bde07e47708ae705e206044a0898711ca263c4648eb91dfe35e20c0c181193613ec47b88f310ee22c4477816b086a318447c44fb857a1ffa279ce7b00ea01cc16e867b08a21b242468e331e9211d47a5802d0996030c818822f8e2e18cc0968ee88303343c0a1c9f3126104b610387e11792368a061c12d1ca501d636484510cf601cc0618285050609e403a85750be2350c27984b680eb030c039867b08a21b2403a8d610286060429c853b1f1208bc02184f518162e8c19b86b5194108be1c78e6d18b6364a0c0cd610d9235dc7e4857909f61e0433a8713045e1acc2e341439ac21b24228867b00e608a47d685791cda3f2427a85390a76164402b8b3880eb09e414182850d9201cc16e9065028601d435a88311942060428c853b1b2106063648073194220c433d8451113e1c4c0228041194d01d6228867b00e6062c7a4847508f617bc27a8d3b03ee01d40c085390a76001418a8e3c8303002416e84510d922c0c02f81ed0c4e3e620a1c279050a08a4039867b0d920c3c0a186b510622d946508b388287114477085ee81871b24228867b00e6030c01581430aea17c45f98d43096e1aec1c18c171a2606020a1c6c908a219ec03980c3028639ec16e8b511ac240cc5be846b1b5212fc3b98f25007a36cc7c486bb1ef61c1c67a4b7d8cf61afc0b7906a96a31b2433d80730186050c0158e7b05ba2d445be85390a7636cc35d87070e06405c0ca8d31207136ce29d85390a321b242fc86b11942364668e83ab1b3e33e481b8e9b1fe9328618a8eb696fb1b24228867b00e60b7475e8d910d761c643138d9d03da2fa40f78d6b10da2df25f4c2e71eaa227a5a8c0730cf6114436486bf08f62fa45a885390a76328487685ee818701cc2468abd0185368e54b86550cae3d346bc8d5111b936760c981ea9b2301cc36486b11062322e710871297d301cc33d84510d921afc64b847b16a217bc0f78b7d9916005a5a8c1f71a8601d42da824282870c3c0fa8de70481030e73d807305ba19ec228848d0f96269471986bf0e323d2c31380ff08ea325c23d84cb09ea026c06181430a3224b454b8af3103e1cf448d8b1f10bb23dc5c188ee836b23745c188d482871b2475e81430e2e0c5c5a58b111e59050e75e86c90c8216e47728b46818701cc33d84510d920c3c7d681f5095e16c438b40739df206d438f80c3028601ca2e7cdb30809050e244885d0bfa0e2476287df16a101ce77c80c31d8612240da871905ba19ec22886c902860a1413c807306d20dec890903308f2132c4968c850b66173c4944143836a1c643138f4b1df2030c761848905ba19ec22886bf01fe11d45f48707198636444ca8635028501ce364867b1df201cc061848908a22df42f74d919e96122433d86bf0b9a3b0c228862701fe11d426590510459330e0fa84ae97d33cc476a8cc31575030e0da8719018621c258fc56517d2249a087c25f115d030e061810f1e61060644f8181037e07142d2489f88a23bea1d4c4411ad9043e77c867b08a21b241878ee1061e3afa061c2dd036a1c7c7c88ef90e3219ec2288f4b0c4e030c24689a5050a1afc65185cd0c1203fc23a847b0996026c2b2881d17aa043c7988ed50c663c5434d89691852251a087c5390a761c1c25683a9202e063c02b823f0ce20d9a061c2dd036a3e4477c87190cf611443648b7d19462c7c1418d13021e3b5418781f51ede37940618240821f06d477c82dd0e3e1c647c88b7d19462c7c1418d131e9626cc515810f07b6364444f898312da253c4628d9582d610d26c8c9b3103a1fcc659410f8cf6114436484bf099213e45c28dd320ce043a689c5390a761c1c80b818f048a08fc0fb8ca0963f0af47a58c85163e42845f44b7d9df219ec22886c903de09e433a8b7d1b2200641b28d13031e0d6c6b58d9319163e1c25f4d938a7214ec0034d138332075c6898e1119421c5a6c8c27903de27c46ce823e95f30af4627424b857a15941258af89aef0d547e44d6da14227e44704cbf84960af45cf86fc9913431c49e4c859eae3e4a630ca4714563de46c84c31800a001c00a412d82f604b409884788fff2be42b2443588821f4421a85510aa6149c3ff4c1b8bc216ca601d0eb14a2414a5d1c45117452f8e04d847a934b12342288e35014e0a446ca848d0cf60a444d280ff0d7d2e8e7e5847896a311442448d4507123b4c27a836108960f3a5a7c48914852c6e40d87831b6e23aa589c67b162520d633d8834962f246c58b8ae390361e0c57188ea962f159447541b58d9206d429c87131f3e3cc2589c48d1c0522ee1478f34836b1b240da86490e1e14ec72b42278d920c64386815109922c0c004836516a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ad2005c00b018a01d403982dd0cf61144364812d1e9211d423d8f4b099606d44d2829901362a5c0fd86750af2213c4238b1f100906d6228867b025a11d427a847b192e002c062807500e60b7436481b5045e07542f78d3b00122c0a0eac67b08a2083c05086750af241a20dac4510cf604b423a84cb1e92002c83280c500e60b7428c85390a7606d42fc828f0d7217bc3818009000a0e9c0c885c8836b3d2c54b81b4825b002c83280c500ea01cc16e867b0d92123435a86b71062219c7a581d10c66190c09684cb180e14ec558871283a320c4364870f0e2214ec18c81d5023e44ea096c7491259002e36484510cf601cc83280c5049201d416e81d10eaa080c7a4847508f63d2c26580890016269414c809b152e113c0cb86b3025a25044c3895311ca263c47f844113f22e1c3fc412d825a050c49d412d825a13ec31988131009002e228867b20ca0744101847508f6022426582dd1e923d2c062824900ea01cc364800b051e40bc88d83cd13e613ec47c43cd89f623ba005c29b228202842bc87f50fb21e3c427883d1032002c4238be502d628ac21a420380e61b243aa8451018a0b7424686b510622d9418e870f10763fd40038a5f0756367c81b8d1d149e18cc3c7816b1a7a10d20e8c4510cf601cc83280c5049201d416e81d11e9211d423d8f4b099602241e689a50532026c10186db1c52176c42346db8d9232b4388872d0fb1195e74987c88bb714e471490db09f62012101ca970962132c16e8f4b0a320314124867b08a21b2438382b30572080c87286db12a6263c47f8b83170e1f42101c81b103e1e0c39e820310b90f36228867b08ea12c4744847b00e60b741e685f9051e1ae42f7870709e707e425743cd8d920a6c107912683a314ec29c86c908a219ec039906505ba123435a86b70316190c38689e71ef619c43c084af056e0a3c6af418b98423a2a0c0c1f1224d0316039867b08a21b2406281810aea17c455e83830cea11ac6d48083096d0606062867b00e639ec16e84510d9235840e8848d08d61dcc0c584bf0a7200ac0c0851921cd062e22880c51ac21b2433d807303a211ac3b9848d005639ec16e8fa71e4a06047c4818a83a31af435f871920d5062e0398d6105ba11ac2c887810c860c4402b8cad0d62327a062c67b00e6114436480c5031615d42f88da50b421aec744871908fa18b42018fca8317031433d80731cf601d416e84510d9213cc015818b045e0f342fc8e330d76074438c805b1e9607ac2ed86330b7a19d44968749099611f42618d3b042606fc0ee89270cae177c48e46578ebe195a3a4c22d103a207c5ea873d0e9224e449d89310bbe2cba3a4c925123a110432a85530bbe05ac46145db8d921c5c0a88b030992159e1ae8c9e879b19ec0c580c505ba11441e686bf1e9211d464b8f4b099613d448d892d045a20745ea8073152e1b2416e8075045e39ec2288925163e23ac43687490ace016c364871702a22c0c264857906ba176a3a4c6c9168e2d2c8348643179a15e41ae9026879b19ec54b818b09e6031473d807505ba114436483cd08fa2ac404487130e2e1c643198f4b125a1d2449c893b1262110469e8d6e8e93326c4938d3d0ece3f1a1e6c0c50cf601cc0c581d100b62a5c36482dd00ea13cc73d8451099613dc2368f4b12360f3435887130e1e054431984c907b61d24472898f16161fdc70b4749952e08b440e8bd50fe62c2c4f188de879b24b47a58a97045a249440e8bd5079a3fb433881970b8a159e3198655161635421e6c62703da2fa2153c3a70b85074636482dd00e601d4117867b08a2401c27c84f503a108be320908883a31b245a38643179a1c3c0ea86b10b9244ec0e6c579074d062e33d82dd00e613cc01585390a76060428c80c51cf6114454b818b1e9211d47a584cb036b074411681b5103e0a9c49c41b5845a249440e881f17aa1cf40da81df164e24720c5c67b05ba01cc279802b0a7214ec0c08519018a39ec0c58d6b10da32c43c08057039a1c647db41cd80e615e4321807505ba1144364822f0d623adc0ea85cb06ba0732117c57908a2208c0e6c4c70996446c0e681d1879a263a0e6c22d124a207c39e854d0a92058c0b48cc8831701cc29c853b0a3201d416e867b08a21b240c5822f001200141d381cd10ce3adc173862703a2159a0e6c0730c8601d416e867b08a21c6435882e70c4e17240e781cd0acf3a2423e80891236326c49383cd15c61bf4475422f8d921e040fd80570af219d2062c07305ba19ec22886c9018a15d42f88abd0cea45046d286bb091a07e460b8e89113e1c0c01587a7165214ec0c890ea818b13cc062822f0cf60b74039802b0a7214ec0c086c908a239ec2b3914110da15e402b87808acf14ec29c86c90ace07e408687490009159e36484510cf601cc0c5853b0a320b743c0864306223adc02b87190d6215e44118c9f0aaa0e5c2b38d3f08f9159e3138f4b152e132c74481cd0572159c36d881b103e1f8439e87ff1af206d23ffc981170625323c0c53b0a7214646c8422f8cf6114435e84750e0e12bc0fc81f10bdd06062fc86bb0e0643ac0c88bf7023f17242bc90b2818b01d4279802b03020314364845100e639ec16e8a97045e450443681f10af235a408f8fed107a206400587f5109e1f640ef82530112110400f80b70c2a197c50180d0845f) (q (ReplayFast.packedGroup 6 0x44f460985a116aa441a128c5e91299083e38b820f062a064c74584250b91083e18c822f01cd08362ef898c83c715e402a41db80163dca0e6c8e5161625020dac7ef20b6385c4c7418b8d923ebc5e640ed8e360c72073c64303221714063c1cd0b91005600580151ee503162bc89af000d008618884f300ad005600a800b08a21b240108755018a1a142ba85f50cea07e406384f509ee13b460686411c2a1b24005800716ca0c4c08581b4818f1b24228867503e207e43aa800b1f4e12fc2618e3908ea2ca44e9810b020a0aac055800707d21634389848701da039c0ed80450e66388c1a440c58042005422886c9018a03fc6b08b490c4d031600580210d921d540c580150016183401080c703c6132c27b8c0d0c66013c06241e380161b240108755002a114425f84c31d0a042c0ed8c0d0c823da20edc681001e2b9c2d88f2d0e2e100c77740c78d9200843aa800b08a200242bc89af0722001c1f28b650626042c68b84c3056e37cc27b81f10e663ac40f380c680431b24010857508a21a1400586ee83ab0b1c0f18348804314e400a800b0c1a00841df80ff111a20fc7f38d928043002c7d980150016183429c853108a21b2432183111d6e06440e88021074e015c2e5810d0cc60ce453a84748043002c29884510d920c4475b81d1002a18340c88643033a32dc28c85cd0af23f9c1cb835d098e04140ea86811b96438430981db03ba078431583ef009e25444c2893f08822c9c3fd880118021cf401083b683ab189c39984111d620794144804683a313d427b84b1036b0514399401588a21b2400a811f036a074208fc6850aea0e0c08f867483a31b243aa8fc91ac207520dac015001614e429d8d1b1f123dec2bc8575036a164415240738af2109a00ac015041a1b2409681d100e508363648755040708a476a830f03ea19047238b3883a31b243aa800b031713b450f8e8502162ca47b4412d88a21a142ba85a1220619d47048d4f023f07e425b40738d9200543aa800b08a201cc27b831d1e92288c02984bf1d0a1c7424f810b01da03ac5888b291d163fd41d590eb0cad01ce00586c9002a1d54606864100e60bfc08f89b902163da208fc015001601cc17f8451181a190441d86331e961b243aa811f0986042c81b8d9f000e34547fa8cf10bc609445ae411f85fe00540058c0d0c821b243aa84f51ed2042c0a240c7818e127c2f740c782e20a4a062cf4b12a226144c689990bbe0aa2039c00b181a190436487550e662d946df86931a290056039801480eb263430d899880e714c429d853900161a142ba91030b4e07ec7bd9019030e364c4f3801b83221e9a00ac53b0a72006c00a82291672190c0ca811f0b89006e00d80730d021c74036407380360bfc2988cb70a761b247a5862700e6198c33381fb104610442554073801614c422889cb0a7614e43648e3908ea127c07680e7013601cc60c8d93206e3a2c6cf8ff519e2178c220863304a22cca039c0570af2208c33a8555098e40041a4401b85fe1b2427a84b102890056298800b00363d24029849f01da005200dc00b0035014e22884f70d0211f200dc5390a7614c436487330316190c6c98005198d00560058531093e005434084f70a7214ec298800b08a21b2423e809b01d6006c0c5870d18061b6a00dccb70e063a2c02b85791046171487081910c262a5c00d804f127d006e00d898d129a260413688de8037006c02981df17ce1fec593804f12a1006e0278984802b14e429d85310d921ccc0c5864318321a4452f400b802a01cc00588650bee0b743648075003619041178e8f04621c5a00dc00b00e611442448bfd0cf617dc35c87191e96005438f886504920b74364801b06d240cc23c84cb018a2d3c496892718362342062c92d15e62c6c48d4075801601cc244867b0bee1ae438c80150e3e0b743648539091211442fb886517fa3d2c00d90330cf6122423c84cb06d22ff47a5892d15e6206c3f08587124d006e12484890cf6114423a847b099613d4044844b07b2376c58b892c802b19ec005848900e617dc35c871f10ca114436480750eaa005402e864107463a3c3738ed5193e065c3388ff900b22cdc0d8810d018e0f542398086802b114441d80c506f6005400d8404818b114423a84f51f1a112c1d083ce80eb1b24228867b00e6002c24485f70d7214e429d87070e063a2c42d81f9021a12bc6d48474801701d403982dd0cf6114436480c5001615d42f88675025a07441c181fb045e2c0c7c48a210106171c02d8e71032d07ee29c853b1441074633d84511b4a169c744820d08fa01e40fd412d8d9219ec22880730aea19d42f884e1228207e425b83831b4a168460b8e8916ae11f45aa80aa801704b400580c500ea01cc33d84510d92080c0e88d771f9200242bc867518ea0a3c0fd41d1818a002c101812d1ac201d403982dd0cf61b2429c853b1f123dec0da8e6d1b522e8c02186b5066e190c0e8412d80163584062807308a21b24101812d0eaa3f240eac579084e0e42096c0c50016080c096867b00e6358429c853b1f1206d42c881d484071acc07f8aa70c4d075635c8f7b0e0615e400c85c8836b13d427b8e6d0c4e03fc7bd412d8d921144039800b018a0b7424686b5090a1adc235883116ca2a9c7d3818b0c66190c7fa83ab1b3e40dc52787811e9611042ef8c4d051e) (ReplayFast.packedGroup 6 0x125c28c86c900ae0f3464f85c510463e240ca84c7019215640b389db07dd059e3338d0b009e25444c2893f131a238c74d88c681db0c4436483bf062232dc36480ed01fe059c208912309763a8c02b41b9a1de256a0b9c46112b5059e75689d681db0c4459a86c90dd603b40868c8681db0c4459a86e30dd63d9407683110d9243d2076c6c9146618141e686ee81d3064c74740e382ce132206bc16b0f31005618a80150d15022e49288b5161a246a010c6c91a85005618a88268017005400584510d92008427685310906287c6a480ed097e189c0458369070a3f5460980ff00ba017c22284250ad215ac1eb8723024a05dc0238595004e038c0f68d7b0cc644f43c685d51e963b545da8f13190a2d4c2c5408b8d921144010853109da12fc00580151a9203b47a58a1f09062ea423b86670d1202240938d3b01163cdc59f81731f7205840a8856b0e2e111c72f83a101ae013c47e899906ae267c6fd40d781ae09042dc80e907a9022e00a802109da14c43648451097e2ea434483db001635240768f4b01160ce4027899913260d5c31a80c281171b242988a1f0216005424184ed08a211dc5d486891a76198c25f8755018a022c1f48445074615ac07183d0811714c4364875507c6111c045858c830317cc2ba910282cf10945e540218042076a0b0cde502a21c5a096c04307ca3f3a010c0210d92059c0c08599025a00541c481f10d121b2474484f5030a0b340b08e49052618fc003846d1f1904b6010818102ce00541c48d6b0372078409686c90b3207c422884bf0986042c0ea8045059a39241498fd283ab353c42541b989ee28cc43c41818042002c027898d03720da40ea899905ba060426585d50b6506e6005804f131a059c01081b903023ca20dcc00b03e2114436484f714460b4425f8f170372042c588882883ab114427b8fa683731b2472441678042005400586c902ce1a141c481b909ee04b40f081d518110786096801507121a1400584510d922e240fa830f0cea44ac3248b452239075601081670d920054342838908a2075423d81e10526043404d84c915de10941e783d10c0200a20f0c01502ce0e2434280210d9206e40f0861708a2008441d81d502ce1b2400a8685071206e40f084f51d12132c7c685772206173430089ab0d4507560108167053e0a4c0ea429f802a122c25e4293802a0e2488b839e83ab0054245802102ce1b2434283890372002c27b812d1d1213e4228883b181a37943248aa5052605e438991030e66180414f81d483c304b427b868508a21b244ca869d122e07d41878675168a15dc423412d802a0e2436485f30259059e0108015075a002c228845b0d9212840278985131a18540b38999030217544c986351a7a1fe432a843903c2132c25f84c31d0a0f6c08289e301861fc415c87e1054229c41d542a18cce0cdc60641e195e616cc40e87f306e6278a0dcc45109863a1408283aa8303002c4cc84510d921d5460686330c82345408584c30992132c1ed8af313be278a0b3c01508a213dc5118fa71b69058636483131c8d030e30889df18f5022e3aa89e718620f42010c00b009e24ac005804f12de261460c801502c20e2434284510d920c440108f01030207c44638e391e2e06e40448e6313322fc430b89150186022c712893e811705ac12a808a8187205c3b340218016013c60c8311002a05841c4868508a21b240b384f50962078425781f9028a008406185ee852715d488e8292830312c474486c9030100862568e89002a0e24342911d0042440c1e1887c83c30c3c66140c3802a0e243428451091611ec04d84ad0a76002c88e80211da621f430083c50542030a0e8c57515cd06e600a83891e2e35ac29d8539147228cc88e8879180d059e0b086850d92114400a83891c7234bc2458d3b098e059c29d8539002a364c002842707d1059e342801507121b241888ee10791058600a800b009e30644c681d102c20da40b384cb1d1213dc4cc86270b6603fc60d85d511c6190c0c8817f03c206e42e44167855205860e8800b009e26344c28519002a3c0446383f7099613dc4cc8be5103e1cf42a4854d02ce058466443f783a2013c005868908a21b2478b83f71256002c4c986350baa263430a8c190d920c440f884b91332189c3f487f90caa10cc15b82af097610446d344b980163064188888887ef399c33a81f112550746005804f131a18540e8836907ee132c27b90f1133106e61e081b887ef0744154cd1b002a0dec005804f1256164441441d18016013c154892b0016306418881d11986190c77c42a98016013c495800b009e30641fb82a9074f190c79442a9801630641888ee10552002c60c8311002a1b2459a8829074e1cca1fbc00b18320c4400a84510d921a047a480531b6a122c2638bef151e1bec7708ce486e70dcc3d790b08793114423a8e39091634ec1e441d180161b2418881d10e210fce1fb83f30a91121e2fd885a889f0e841b3442780860e141d543ef95ce0f362bc8056877f1ccc38843ab88a211d456c8e38874f11441bd83a10af212e21c8c451098634ec71c434984ee090219cc7230d9243fa19bcc7f20810c7601680f085bb11447d342c79466011c37d81c70b450aae5c28841209632c2154c00b1e510a963408c270ded005600580151e510a4e34784e885130424581426d8aea))) (q (ReplayFast.packedGroup 6 0x19e4440857504da0ffc24784c909de0c8c22b838d1b49083e12a88c6840707140e5834e839b06142d141178bea36aa03fcf29009e006403f85310d92190438b873b1dbd013609d8117009906d65ea843313f101fe027892b009e01fc68a86c902160c4c5d38ede825b006429886c9000e04b20c5cfb9180d00860108c0682030c3c38940c58c861c3a041c57517d901fe79480190a62062a010c6c90a76307200cc00b0406009406286790be215d40418019079200846cb864100fe451c080407f8aea17c437389e701cd0066062807f040606d400580250aea17c433c8073085a07340108018836b002c1018025018a15d42f88083036a040422b8459213904060058203004a089c06286790be209b42ba807f0d9212fc2648a4921f2040484d8046839b002c11e80250d9220c4390822e836b001c51040c58406002c01281b50bee0e9c06240e3884a249a062c203001600940da85f7047a089c062807f0d920b74389815100ba3ec45788b0301c60f4c2bc8d290b8e06c4490800d0d7506d60058203047a089c0628a6700fe1b2416e8713004a1c3c7a5891b0c66054402e820f09963ce426183db0cde115c22c81b5123e39c43fc8a970399083e00582030d9201fc16e870f044e3d2c10742e78bf21d2a16ec2030016009416e85f7074e0b741138203018a002c012807f0d922b8457883c900ba0f8c17385f7074215e44ea8d2887c73fa42e983a11a510f26101800b047a30f2173cb8b160507360e68b0b09be237216ec2270406002c11e8fef05cd083e319823d095a258c4ae8bc107c62512062c0c50792080c005823d004a020c03f86c914a61c3c0038633025a0b7433785f7227503161e482270406002c11e8025010601fc36487210e0a0c6406285f70dce3a2c33780e915c22bc47e240c58016080c04183c90e0a0094062866f08ae116402c858c818b002c101823d01060f2439083190e0a089c012807f0d922b8406282e70996083a173c22704063d2c390800b05ce258c4ae8bc1128a121c1f1c5df19290b9e0058203044e08f4256412d800a2c0c0968b4a841f189c005823d0d92130c25f8f37025a01641f18103008e083c39a82e72265083e005823d004a17e4107412d800a04b41f444ad924e24b43de891c890f222c4ad895712c624cc4ae894515e618e42ef881f145616cc39e843506da05a447843c98406002c11e8025010601fc36487170c6619044f382dd000a001c61885f7096e076c25642278016080c012807f0d921c643898a53095e054411386770be215d45c7905907fe00d453e4227895e421403f86c904061c6438984af02a20c5c53384870016009458e863314a619dc11e80831f62089c2648aef0792431469443c98792247a258c69f120d12be243800b0406009403f8b1d0c661b2438c8a53047a020c0028a4b1862039c16e85f703b6171c256c66f1695121e0058203047a01fc36487190e26009458e89e7062e30f2213c69f1269109662488d087ef023c10443ef95ae1d9a1e8c10b16050f2649290a7124d0f163438f8a8787198c435420f8d921c5c18b83ab041e3c92101c2031e510d260f7834884c7269c0c983bf04c6279a1dfc1930f4d0d2605f83488757064c090420384063dca12bc25712050e9e3379146840701fc04186c904063b7a1cfc16b11710dce34f891484a332746c588e2841b09441068950867325441b7898c866f256c4d8898085bb3eec6cf9037214a3fd2041c00b0106009403f86c9179a08f4154c315187909462ee8250853f24744f6892684cf1a1c50641db95de099a041cf29031601fe00585390a7601fc041823d180d039e2f885751ef5020e7d9807f80161b2403f8083004a1c846e140839e52020c027896e810701fc6e586430a32020c34889851332185c26f86d11036207c3f0873d1706254407388e301da26347ee8bbe81db178456a40e78c860c1c70e4083853e01fc6e583070a32020c34889851332185c26f86d11036207c3f0873d170625440ed85cd0be62b544c640838016320203fc53901da002c012807f010608f429d80e6852725ac0f6c5e111b1039e0f680e683f7332c49d41ed924e0b742f088d081cf039c54b408381da07b403fc00b004a190c29d85390d9219e42f8857519fa07ec89d85c51d6e06540c887191a163d947c483c1077a19d442d8387157a01fc041807905363fec07981310a2d07b6076800b004a14e429d823d052607b41548c3c859b35fc59341ed859a246c47589270c2a0b7446881ed0b010b76490864303222fdc33190c321450b36073891d12362494493884911a10a4e00580ed047a247a0fdc67d00160094321823d0a7614e436485f10aea0a4c67e913b03f63e2475b845710461684881871913ca2d5487c8bf8855309e40f78ed883c32cdc0c8866317ed039e2fc80e681db3ca407681e11ee50a866ab832c853f002c48f42938aea17cc7bd8f6507422fb20f0c643062207c459a8f650e661a0c412810d07dd03b67948f730c8603b41888b350e66078402788fd127e263414f8c9d05250a7e18888e31dc2121a149cd7903db097c0ef87e70efe067a0f0cf650be619fc42d81f903a1076e770885a81db03b47b941d58dee41dc37941679f12342a076c3a706222cd43998c591e520c4477085390a763d9407680e7005a0c4459a87330016) (q (ReplayFast.packedGroup 6 0x259c4b4852b12ae133434587d30e7e118404480e68b3f09e411045918cee1b1c16881f100b21c6400b859f0d2e265c2ba8a5d00f616422cfc0590e4a1c64056852b002e015c0f882d10cee1bbc34b898912fe232c0b5859f12ca133434f854d12321f4c13c873f16dd167e050859184420c8613c90b4815b005c02c871902b6212474285911a363c5a00bc32105a207c400b80570d8e02b2190c2d103e2016438c867701cf088413c8c46802f20bc43c805905a219dc00b8a330c4602a40738e510d6a167c6d6401780b2173c41788790e321c9c39281f105a21b1c33b8889056a0544371822101ce363c201840d08a212fc7a48f630a7e1ac419083c70856005c64f8f088dc707c415a815104f2376c35986b50dc60c8476d805f083621b4337845308a217147178d8f107e36b2436c47508f2103432245cf905e21e402c87190e4e1c9402b81f105a21b1c33b80450082189445d80e711120ad4436802904f21acc35a810b08a23d241908ec11cda017c1e685ce905f016438c81f105a21b1c424882e826b27bc2d0405985a21b1c33b86f7026a0164005884989ee056a09ac2d10d8e31f433b86f7081e21240f88135008e397403b8e60826b010409a882c80b30b4436386770dee07c4417405783e20b4433b82911bae088411e80a3013221b202ac05900ae0154002486d83e20b44363899e9097009c4e046ef8e4e1c644a1872512720b44363867710961bbc478886d04f2241439387190d32250a436c1f105a21b1c110886d0152267e759888891e307c416886c70cee0a3c11080a101523974088815111111bbe33b86c705a21c9c39289390e32250c42581f108a223c4147822101421bba478c6770d8e0b44393872512721c644a1884b08a223c435a886d0ddf1bbc7c848f188a21c9c38c894302de028437790dc90bb1e6c478484f999a1012425c93b03e208f44998937099a147c4258931109e1524219885d0f6a1dbc478c4a701fa0ad242ec45f08c20da404482211bb61acc35a83d8909f13340f887d30e7e11840448699044209e4482484b899a37b2424c2d10d8e31f437b8a3302563972423ccff06be171a41ec6811079210e30a895c8f8f18d4892466b808a061a003c5f5000d0ac6339866b0561001e2ba85c6800b3dc400380051ece1f1a420c30504891f1e59c87c685630bfc158483d97b614040e585d090771a042808478906f1cbc35e4831a1d213e445642b3826e1452156c2b30cda0ab2414c96509be2672413c1ef1c011a3e347845e904b147c3db48198aea33f440bcc2f0b8d05de2b48571026205da409c677142d2016395848f217d1ffe2298685070611f401a85a88fef1a1469647f59126002c45547d98a4a146c48c800b12191f2636590fe823705a408d832e8f5f1f4c3bc8a728f3312146bd478f847a240a3c6c6cb05691e0602085128e9308f429542a78ace078c89e82a683c7078c1e680591d151d16660899c8e7725a44b884d112cd1cb6228868d108601547d38f8e8ddf07c436689e50af2213a371c2b5055e054472046db86de40a2364ccb513391a8e64c89668d273934231868f92a60dbc4c7468b917a25a45b889348caf250426b893280e301c406a46498452065a31fc23d1249063e0c78ea6854b1b1c28082a48c23051c0bd460d921e147c48645ef9fb6011a2f4c7e11af2239a2f1c48d0cf611545f145db844e25fa2ccc7e112ca27b44c84595890a26822c6c185008d162e1c484890cf631ac23f44ad8bee17f425645598f062b044b24555891a36c44b94407880e19bc6a2453d960a25f44c384cd12c514e636385388a771b1c33b87250a731bd437982d3154114c62fc86ba89f3199c33184f88a2f022443544fb9b8a029c3768c0f070a36b227cc5f913a90fa689e83e889eb055c25e44f38aea29644d3830313b913a61d0837d07a5138633f804714661d12262c96312e225f42668a808987198441b44bd8a7a002c29f44bb881e143a25cc00b1ed9121e243846083cb06440f281bc895f013c4cc44ada1ee265a243cb05099a25f222bc2d71522011a212c00b0a7a1c521ffc61d1a6e2b121f1c66d0cd2312c0c98856879315d42f985a0874f26444b2801915b50e3637984090ae50ce6211842f0ae10c8e19180a9008607f43538c43123209e41108da7125d0c8e0f7910c86332d5c01682dd81520a442468e7301f509be31a899684ab0b6c3938c7c845f1a0c39286f515fe1414607412d825a089e0ad892e825b0a3c48089650506246414c88cb011e0a544a1824912fe04b44c489a1133a0af426b8c4e825b240476788ca81cf07c41108e070152072402340e3864a407a062c2bd09ae29ba03fc6c5206500860058f448033259482f899080270ce44b0400b80261b2403f80190a621c7c00580251062031411e802101c5004e364807f003214c438f870f0016009441880c5047a299c551812d14a200145af80e70cde19cc2e38dc11c5617dc009828b04dd038e00c807f1c36002c11e86c90a621c7c01280c50632373411786c900fe0064298871f0e1e18cc0058025106208f4262891f0c2e09541139085001601fc11e86c9003214c438f870f124e0094319891f0c2e095448d8d3d09921fe41ed80e301861d2c15e88ea84ab17342fc85f10bee3c146bf829e845f006403f8531001608f4262892c844f) (ReplayFast.packedGroup 6 0x392a558c29109262af242ac6c310a926ae38989ab0e212a9e21784bc954b21840b584a30aa12a8e38f86b88b1b163410f442389d20e84225842319f913862fe84e0953314dc0024a8f83f20152542cf4f08e903060608054950326744c4897f0e8a18a453acb9516c5171e08f8d0a812b025406a4167885a059c2e34a1b84be286a538c6770e4a33ba537c7270cfe29bc4c486e3125d29be2a1845b0e4e19fc5378f5b05f717c417d888094df1c9c33f85fd14cf27fc8864a5f9b021b4252ec5fb050613e435d86bf149f123c3974a4b8d322432524ca55033d28e613d8a3a833f077c2f0819e944f123414880a701ed288e14b8812943f392c4a1431f80ba017c18f4a1790c217b43e987791d0128364ed8900940727244f649ef899a25fa4efc9df12ca3b0c88649df93be0a0c62349df88b6089c30189e50a56277c73a894293bf0c944ef8f0893cb19dc392806093bf19dc22d853110c61c944c489db1de213342ed49db802e24ba096c6b502590e9e4c88615074d275e1788c908e932dfc66f852b0e92274e34b89688e931a5c3a4893493631c64623485b91e61d263db88bc8243048411e850d0cee1d244878969050614c4421c69b13051d2609088430e92216c11e850d0cee005c26589d71362274a4ebcc671c3222cc48287b711d1274e0908843047a274c4bc896d129e244c2208d0318aa3b424e9c12110861d2426589d30d36251a4e9c69b12162e0c3e98c550e7e271c4b549bf937e2b5a090c1211ded26fe3098ba5137d272e34f88f30f6e24d2090c229047a143433b86c70bf214c435c8299093231140908b350e26190425e81530a1a1b1c27882b70af20e8433985c719a606c42878ead089613a44e0cc330de904861898311000a19040908a5308561084039880703622a641e949b98d3e25a24cfc8f5126e25d43db88be908708f42868677133e210c4d8c5f90a621ae414c8498908708f43a4884312bd26ae2178de50979267e28686771c3231ba421c50d0cee132c631863512b6386462a89451782210c2eb865511e31ff42a440b5816a0aec3a647498a3208f428686c70e922f74080871303b20c4c00286411df121862208b6890b708f4286867705963194393840f1d9a28c417c82ff1e81216604f805490732fec5e3476783de09e4708805b02aa06646cd47298aea2a4c2d1840d1bfd194e0f5805b18050286050805488ab115422980548c5f0e547bd45ef9196172e34b88bc896f1b444ce449d8ffa196a0d7c5c3035e172a22bc5c3206a4512143c5c5085a192a138c90d099a243a109c67103e612720dbc1b704261034201840f08ae0a1c19380550af2114c1b383a504e2311a23fc727144d115e34480a108aa11f2138c271161d0a1e0db8213081a194a109c287198a0b5c2f741b7850e19c40f98729096e06dc3b38383081a18bc22b80a7042611fa3b3c1b70ca72f1431341b78e5207cc33884b70ce60a1c73a8767178a30cc329862b08ae072405381b68ca719cc3388403081e113c32941b78c56079c0df81b7005606441d0844f0b8644f4325800b07d51d9e1438383081a30cc31584570392029c23f472983e217e47b946538cda19cc5328729139511fe206837b008e00ac542447792ca239c4658ab312010fe64b084d712f50eae42c8af2852711dc332847e83f71c844ff418f92e21cec45e88f311b22b0c1fc8fea802b17341068a59002a002c54b8d970dce07dc0c783170182090451a827f050a07ec14987150e222cd4330803b0a321b0c35c84890bba191c32986910a7a247c1d587b711e50a4e0fd800b0e3e1c642ee86470ca60a4c1d5c4d107551a4646185e1115d194e4c085e111b9191e4bb85e111b50eae28d83ab1036207440f878317aa1cf42a4854d0c9e194c0b59073115e0af443045dd931e178447243ab9d2a3f7a106c0150b9a198c338857903c615d40c7820d0bba37040c983ab050638cc6ce824301be00aa2eec20d002a17342bc81e30aea063c33886690cc6002c54b8e8f07461774187823110ca218c35f86bb0052123c383871903b63d2c2188433124e178446e88d911ca235c46d8629172a2d6a2eec00b0b9a1c5c38885350e321c842ee84950d6a1224120853d0166418403e82b71f4a1d9c82785e1124d177635f8ec51999083600a85cd0af2078c2ba818f0ce219a40028d2110720c5c06081930b7e1c441208a970d6a3b14202418f841a09440c983ab1072001200ac5cd00be016c6168315032a1aa425e86690ce20f342ba8711048e1c7c05e80150d2217744b540158a6a14dc00285cd0baa190c3548251002a19c40c74015927e25bc4c685350a6e001418a85190b9a083412885d510b60644323864303ee17142e4801511fa19a41cb80b30e221c6c4cc89b510361f0c24048bb8e46370a275cfcb09d6131a241c4831a5d085e10b86f89113250c005893681d30c5418b80e9000921e63b7881490db06ac549483f8a021bda417c6790bfe4262377c44109a23252371c6c70a7228cc28382d50ded173e2f6877b14e5158e145872b0d81086633d85fd10be0e241f38ddb07b2158c6a2847f0cde08622c8c40b14f9039e43788731146319c44340598c9a0cba02bcf7d0e2210bc389401780b21c6400b85ad1e11005e056801700b21c64393872500ae07c416886770b22173c05080e68b9f)))) (q (q (ReplayFast.packedGroup 6 0x20da0d7c00b1e1101de03b80548353002c0298f08818f0a54397405382b619ec007800b0bf20c7c0638489090a00ac055874b051e3d2c313872f03ca06a40df817f1d12014c15c82c5043638e41b4807f125a06bc49385df0eb106be66b8d370b0501fe4c8899d0d5a181a029c05303e62ffa029c07f02fe3a24228800b00aa014c0f38e3909860d5425f83c7035d079e7448451015211bc02389af089a448a0d4c4510016079c1a18e8900fe0a1c0d48f1d171a0874336821300a613aa03fc67117fe01fa19dcaad06762c3a055c15b063e031c244802b015606362fc818c86bb2d7445988e904c22412144c90f0fb2242a063c15b0cf617e435c8e33052a003c00580c70e5d06464a189010d9226ca084c6cd07a1031e063815b0cf638cc1418def063e1144005879920ca13b469d8fd5098e1b3480640c782b619ec7198295001e17e435c84510016031c0c8835d000a0a242e183a100aa04241bf84ed0a662a121bfc00b0cf61ae4007872e86bb0e8c2e481b107ae11143974289851200120c8c15b0cf617e435c8e33052a37bc18f800f0016017c0c88bf70cd21cbc228867b0f3241942768d3b1975031e2fc80c702b619ec2fc86b91c660a540078def063e002c1ae872e851301fc3388669001619ec719828302120a240ac82b720190d7633d879920ca13b469d8d611b521304334837f072a14cc510431f8cf6123414c8e3285cb17e4063c05f0322031c5fb418d8506366455681c103190a2622c800900ba0a22155c9b3057a40845cf42a7850613e4719405380160f94029415b8016056c80741f9891e00aa007c00f03f2002c11341f98016003c0ad831a839b19dc2f881cc83c7251c4b58bb712d105be50989c68207250c4c488e719f62552056c285188d02ae0058c46813f0a0c719407f8af20152029c0530ace078c1f440538852192c72f805b079a208a007c6c50cee002c22884f7015a219c392800f1e92014c24686b109123f2c03f86fb015628cc31280a9013e227c7b183c7054e3c22055c4f708a202b4362800f00a63f2c33b807f0df6100c7a4848d02de34ec08180aa82df003c05684f70d8a19dc03f86fb08a2014c7e584030c5607240058b31188d01fe0078f49091a13dc22880ad0d8a014c7e588670d621c9c33b86eb00fe16940b78f17163e39da0b7c4f708a21b147e58d3b015630ac081cd731fe501fe09981c704360b92007c0ad10ce1c9c27b86c50cee01fc6d4816f091a1ac435a8489007a00ac0fc838b0206003c607812905ca0b1c0e381c30ce206fc7088c3c801f13dc3628da90706114437d8875001e28ca0fcc0ad00fe05bc24484f70d8a36a422886771ac21dcc25f82ab09ee1b1422880ad00fe05bc2448d61097e219c3928773097a1c9c005831f1b52123401e86b50d620e54338824100164032081c4f708a21b141c1838b0aea0b1c007c6750206003a056c4f7096602b40058b44815b1b141748725015a13dc2288677001618bc246835d00a60e4469d8d730a7e2ee40fc8ce5055907e627b86c503f102ae0558ce520950d7636282e90c5e1224358835d0e4a13dc228800b1b520414086810b08ae358425f8f63097a0f1c2158c37193e0152317c35d186e1b1427b84510cee11d46d4810508ae042c1748725021a0d740058fa70e5a15e41aa8fad0c5e17e43d18699119d1e8e31b8eeb0d1b1a64488435d8d8a0ba439280ad09ee114433b800b13120d7423a816f1b5204140868d3b08ae264434688e7059a25541bd80548d1b19dc14c8e331eb50d7600586c505d21c9427b84510cee123435889730d360d744cb4457871628cc7568f5286bb07e402a85790cea0d741aa868d226e1dcc317435d80aa15e4228800b00a6115c1ae84ea83f31144005810d03f23a146b9853f17720ada174c00b109208f433b87a30dee123475682e914d11b8614c853082fb05f438942cd8bda077c30a82cd1af101b638c806d05fe1b825abcb5715ca18946e8407d83ea0c3c0808711085e379471d8bbd056e0b5403e8110971319dc39286e2970b28c48374b7d960a2fec5614b39923e2ce445a487990f2129a5b7c14b1be92d9688288ca821f2d9445b810f11612d965b2826504c2234a5b2c8ed04d623325afc9411192261c430895293df27bc4b24b5da12641f44764b578d8e3a925a9c8c512f2260c6dc88fa96a3248c48f88b51b7223aa5a5c369182d2d261ef8e9c968f22f44b48e9b11b12d167cd8942867f19dc242833f0d7928460478a10967f179c60f4b39924e41fc4684b338d2e2362043c08700a927f6388815917b90c7618e84988b2316444fe4adf8d961c8456f4b298d4e2cc2450c36911412c7e1f28054962f2a9c3884b038f8a3ee45814817902e170a3a0c74110c12c465b18b0d8ffa2aca25dc6f709761bd24e0c2e313812c0e29a800495e323cc668852500162402577c2e70056126439581358aea0a3c0c18117037e071409a45cf8a7a285a1cfc26b003e173a09ac1831c09044e1cf8930817b02f4089813500a92b8e2ff874a95c30a2c75d4ad983e60152550cad905c20b8c5198aa095b31b0c38d8ad88147028c5704aa195421742570c27704412b6663e86f70c4a2a8204ec09d00a9073631281cc87770eec76e4ac5832e059a54cc53515312ad62ba8c170d760a6c691881913d20e947c44ab38bda) (q (ReplayFast.packedGroup 6 0x178c61e43b58cf6122467442f7924a22d41928f31033a077c01489210a4a0bdc1f484330c6e0ed21f4cf31091217dc1ec8389207d0bde0b5880110061cf43a182f70aa10ed632e865b0bc2184c4428926816f116c05b8543099a0a7c7f740b79e6224941f4867d016e17dc2478a151546403215fc699125d02de1f4867d1e622494265891d016e1cac14582e7078e214c4938a23125a0b6c532866d14c502de798892507d2116c05b8def0bf20b9c249872515de24b426b81a9124502de48e892112363cc449283e911a2214c52b8ab1116a0e7c3dd80b708c602247418f310cfa23442f88ab1116a0e7c40e879504d6007c0ef887f0efa1eac68c83b5086e10f41cb881904f207bc84082210e4a1c7c15c892d125e0afc19440b79e620fa4492891b11a217c455888b5073e1dac135801f08ba034405b890314d2420252bc9211236249452b8a698e3e405252bc92711a20fa41b7892507fa22d452b8e8287fb124c53d43e9924a116c2658f3111d629a42f885f90bee249c468802d16720fa448d875d125a29c461e43e989261cac8858175052e0fa407c85730d7a0ff40ab84210a8129a6492892114d2246c53e872b0cee2a164ff8c3c94d329a44968677064a00d480a4a7d925a29a626b892300164052511c4d71246281e005900e93d73fdc5d04831899a2e0c3e88a2b150919ae1ec83d5083e112e1c4841b089619ac2d2440787b20f5420f841b0896101c6b24785904e0f143bdc577014115be38f86c3067d062e24a818a85531254511429f801e248a117c67b091a1afa055c91d009e24ac2be80ab1246206c027892b103e1cf439f84d1138e247c18f818b916a05ac297854c829329a401a81491b963cc20a4c6c3006a1c6c58189031f3a2a64529818a806b00d47b9412f99422a645298c8a806b246c38d86c3006a249c55089211a4a08bc2e886f71466188c15c812f029212142498f2f11d622d448f891d078e2b043c2877b1d0623441418c3c845f1c6c01a892712421b0c283850514661a6c49485750be229f201ac035135e2c741548a98806b15f438d86c3045e30cc01a81d50dee303c4f584091b423724490856f0d362a643868eb7125100d6117857d0e36132c5038501006a072448f883111d6174c481816f00763e720b7c57d123a05bc14f4831987a140448f84cb0afa1c6c3678830845f15f438d86c30d9e1bcc11784cb0a0223ac48f8c3b120620c667788b515d21eec4e48d79053e23442478830956b064c083824685ef0bdc75c4a6194c23a52542c4cd15e514be28d8920879b29e448186770cf219ec353892d124e247c1e6800b0e3e248c26b852f123624b43ae87bd11a22474141848f217914be38f86670cc209fc58183051f9a075c11f43cd8cf6247c33b892d0d4e19e453c8903150a132c26b8923004a13e455a891b04fe1cac1fe8b39091e0f321fec72b0cf6009433286610926442c1e881750a5e00b407d857307fa3f2a542c67b123e19dc49686a70cf22a1445a8ae90e7e206c1164a858cee24b433d891f0cf229e44818285150a246c55ac677125a19e449386a71c261d7449484f911a12a16493872b1c261ef449483d1123929e64818a79009e24ac49289210d4e199c33086970d3624bc494800b001a13e449188d106fe246c390905d04fe1c445c08ea9048113ce2fa84f315d929e64968a698cee3dca513ca990e2528762bc8fd89427028423e409b88f207dc04d49fb8c2e18dc37749af8e3238da2dac5b511f7115433a407180e2118244fc441130d21d62f88d051305219e741886111b91fde367912c855707f4155435d86ba2c6a03ec00b00f9121e22d84868c8b1b3c7e144f1a142219a172c4550c8905860a9816083c3078417244b98bb23d7210dc21b097113ae33984ea80ab015427840a383de028a2e9c1fd165107de22987f6820f174c0574055820e015204bc09700a9026e04d80548133026402a410d821a015203cc07900a90216042805480f701ec02a40af83ee0152040c08100a9002600480ae82230024088486791c223144a78e811279212626690a8906f23cc4b388bd011e20e2411c97d130e146c4b847d9928e1a6c4a747a38a3611045b1855109a2181a3b9c9790eb31a6c4b3472d91d21bae34f88f28d93121454089728d8b2d4c4af45658bfa23ec49e8d050aca1d5c6b6465392822874314464b91ea25f44868bc3126d19164f48359182d18be3ab8b268c0f261c4a0816b1191178e39089fa8b3b2cbc58589308adb326c45b88d304b224122b3c97112ce255c56886288a7f17644fc453390522622063c6791c66031c440442d885a194a263c09d04411126207834d069604c40e2804683e719c470841498ada15cc29a84488193029c148848d0cf600b416e8b9b144e052426380c9195e07cc1c58dbb20f2088a263ca27052212345cd81490bc60322261c0a717b112ce15e859c88b3094c55444578d962aec187871f0e262cd429b853514a1113644283890dd228cc0528dac885317c466a83e487d3124c14b8e2b210605d433085f70bf2370c7dc802d1606394a1f2c8811f0a19e42f8848d14f22ad21e8c495079b17dc36043c78cf23a321c8c15922750dfe2688bae868713341b785e715710a1e34a8982843706a4304421388a23a2423a84791b520e1432241e7814e37c20f2c67b0912) (ReplayFast.packedGroup 6 0x24bc49280e3123623ac171882512450b8e00781cc8313073405f8c3b1206119c45a8f310bee27fc490891b001e062449141cd817e3cc418d892f039a1c7c01d41cd9e6202fc2fb8c3b12060c6c49781fb1236002c491892d08ce22d401a891f124a073450a88eb03ab023c5be41cd9e6202fc2fb8c3b12060c6c49781fb1236002c491892d0aea00d448f80b7031605be54187d0825f17dc5c98ce8817f248480a891d1876240c01a891f016e3cc40e6871f025e0524330892d19de22d40b789270be231540fd88d1017e246a0e6c00b1246247401a891f124a0734496852f1061073661d8a79120600d448f80b71e621c640b789270be2424444041899876240c01a891f016e3cc4840803b11d6249428d87b681c7119c33c85f1039a07bc13c882709c200a402182e30846131a05fc39f103a2bca045c493134100d6798808b0be200d445a80bf11d6062448d82610cf602dc0ea89250b2a24b45618ff710361e0c07183890b160afe0c084fe81c7038c468818912363cc404585f103aa24942ca8035116a02fc475892d016e2b0c21b881c83ab00d4071802911a23cc40458189123622d405f80b70a860afc50b891c81c73cc404585750be2062401a89210d3e240c7618193077e0a0c015842c81571154769408b8cf63cc404585f901561214551900e8157062405f81d5125a022c4758035123602dc798892501c602ac761835c815724b4055892683ab022c490869f12060a0c04589211e6219ec29887192029022e468892701161f9c6bc408b817e23ac01a88b50312246c1308789011624b47fb820081171d0c3bf8035116a02fc47581891236098479881df1d0624742fb8489076a268438c808b125e0aec17b4189806a22d405f88eb0cf63cc40c48727076a28c448e885311a2007c132843d1e6219ec0c487270be22a120c4c67b1e62075479881890be208b44928575006a22d405f867b016e234401482bf123a214c61e801f088207ec497892110561f4c60b8c0106d20ee215fc5f109120e241ea83d90746112a116c67b090a28a20c4c67b1e6206240eacdc1201d062649388d10bc224b430e80b717d500d605f80b71e620c7c2468035050a1f2c4328abd123a06245468003102624bc492892d200a4304116418991d6249c468891b03121c6472a41898eba24b201acf31063e234405f88eb0cf602dc481824d006a0bf40c48f31006a0ed438c900c83930ed4246844c806b240c01a8a8d057d00d6798831f11a202fc4758903049a02dc01a818993d624b201ac035124a246c48e8f31063e23442468cab125e1c6444082cd124d00d648d89031e620c7c46880bf11d619ec0c4892d006a0afa0c4c0b708b105ee20b89ad0a061cda07bc2f302be0cb205fcc3d016e3cc413c81d506d205ec2378469071e37bc5268abd11a2249c05f85d30dbe306c49640bf9e6209e40ea817b08de2af44938a4d10ca37bc42988d108d20e3c3348a15017e22d41b4891d03de02dc07b81c901fe248c17589250312110468c892f0f4a09a45238ad512590bae7988865123a02dc0018725123624b47418777145608b207bc1d502f611bc798827901ed062645a891d124a110428f8d1914d62e0a0bdcf3104f2219405f802b116a07540f7867b016e08847bf81c702f612140c485f905ce2c3c556833b0229062648e89250882071c1b488d110a6062468c838b0f5a1ea416b877f0faa219c48d417b84f219ec7bf81ef0442071c07bcdef157a062205fc27910ca07bc33d831f091a1f2c05384c31b8a00b407b81c705ba2e6c05f8047068a05ec39282ea83ab19ec0ea848d014e115423d41d59e6209e4432891d03de19ec05b81d5090a2494490836708aa11f41c786690d2e24bc61182690a36377c49643679e6209e4432891d090a2494220892103de19ec05b846d04423dfc15c81c71d122b94491892d0a362e5c2a441d58cf6115423d80a11e6209e455e8a4d03aa19ec50a845508f60e3c36e892d016e2d04368881b0ef219a464b88b510ca24746f788d1003e214c22e85bb06ce12d42008513000639fc48d445d84f207bc11f89f102aa2f4a1c7c1ef0cf619d4193c5790141075633d838e816f132c05b891f0cf607542428327071f115423a432788ba3cc405b891f0cf607542428c3d064e2934392892d142a17c4493861d0bee24742e681ef013e2344001891b06d20e3c1758dc5116a3a0c52a858288bb075405b891f090a30f41938a4d1e6228542f889270cf61c7c497809f11a2000c48d84cb08a6228423a43279e6202dc48f867b03aa121461e809f11a20c9c22e8920864f23ac1938f31016e247c33d81d5090a30f404f80030ade1c944978881207d117605b891f03aa30f4001892d1e6219ec24288eb12361d7449385f11546405221bc39f12390c9e05b891f03aa30f4001891b1e6219ec18f909714e223442f8892d0eba249a16fc48d1d3d07568078925016e247c33d84cb1e62002c49184d1125a1b0c38c8aff0dee184c490851b076a24740ea848d116a10dc48d83271b820b7c47588d110a628cc132801f087b068c493443788823cc40b585510d3e1f544818bd507d22344141853087d317b44fc41d59e6202dc48f89250016248c268892d0e320ed448e84cb0d8619ec490851b11021ae449385f911a20fa448d8e9b03aa29ec45a43e98cf6))) (q (ReplayFast.packedGroup 6 0x5dc4ba8977117e2c245468958873b18dc03f8c46865b12147064095812a05dc31b807f03cf05dc6234095863217c47a585f90bb6173404a8143130e23744c089390eba23da0a1c14311ca236c46a84d10c52207c39e8b6311b1050e0a1815f03ce0d1426882cd12ed057e49b84d11281050e0af893b028625020afc1df02be079e4c782cd12a5057e1a280b78c5e2bca04ac3190be2176c2fc802d0b9a18e431b82dd130e262446e894b130224e404a88c103ce14f419b8c1a812b17e446e81df0be226044ba889703fa1734135801f175a2c1426b84dd09b602dc36581f10ea21cdc3b189ad02be0cb404a8792865b057c2fc88dd04d619f407b832d121e0bc42da8d9a812b1da404a42dd805a0b7447288db11aa237c46984d116123a5446b881f03ce1cf443088ae85bb3d2c01682dd12fa263c4a98941068611041f489630ff6079c3bc8e8311910b760fe802d05ba2c1426884e509c6137c0f38893126e252445f844107d209ac0b5801f0ff61da4675809485bb00b42d682dd127624dc498888306863a5422089331036207c0f38c010e7a22dc5b18b83073a14843ad42dd83be0b7423b87411292203c4a64477918622fc45c8e9508821d5c1f442dd83be00b40f389f5103620743f08bd5164e2b544a641e78522123416e81e68633176c2e6863707de1c7c23b85ff005a09bc00581770f2a2764220863511c225e449e86170c7213440ef87410aca1cd4462848d05220c640f347958c6e18cc31a86f9132d1cd64bc84d10c2e257c4fa881b103e16bc39f873d06d639345c185530a420474686471f8c6a253a133c6cb04cd1c5631986f995be00d2355c17704fe0c1439087110e2a19b488f824100be13d22edc5fd0bee11de1f786370b9a18d44cb898b001605dc4bc880f13b10fbe31a8994834b0c3c01a407f8b9a18d44cb85f90be217dc4738c8d005a069403f867b0cfa1a9c355844d1af21f9c3c484771b1a02241d341a58c6a265c2f88c8d0bee25544ce8f7707de33044f9407f8c6a265c2f88c8d0bee17e44ce85cd034a0a14677872b089a2de40f785db06360ae403f45db92aa25944f68a6313920ae440e8c7a8aab135c2ed41a5834a41bc1d381ef04f2145a0d2c8cb12aa239c00f8c8d133a000c4a181df04d61fa43bb81a487df1be40058635132e17dc4aa8c8d001e267431380ff0b9a19ec228830308ea435c4b9848d119627cc0058639191a003c4ce88ab1e96160412cc4e309ca1f9439e873720f610ea068c6f9001618d44cb85f712aa32340d488e7001e189c07f85cd1e9624640ad867b08a238e423a80890aaa1234465801f04b20fbc06846f980163234265800b0c6a265c2fb8955001e27cc4ce438f871e1cd236fc6771eb119ae2f88cf68c47022415c84fc8ba717ec55645bb8e46370c513459f81fa12a22b7c725067e1b1c01a44c7844606143428a3708f608841c18ad884471a1411184c7043915a628d8525111114de1c485fd091219aa29ac6cd047a114433d86748a5f028423c45038cfa157227fc939001624dc22088d3003e032c67e8397076e1ea43ea87a31269074654781d089fb07bc2cf44c78ce21ffc56c422595ca0b84344850b15ca28cc0c284c7044a19c456c84e1870616a2263cae5030a142c519868908e61dec2d444b9919e241c559890488db01143118aae88d31a7c47444578d2a1d74470444d933a250c4c8875d11cd10de09381cc82ef1c7c21b81771102115c77c4445971200d2211c617097105de225817708d210dc38f84450c8619042118a99089a0012222c2050889113602e8b6e888b05dc38f84370d7a2a8c30482831df10e360888a8e82ef00d423481771532190c1c68ef888030ae41578034867301b401a41d9810a2cf20bbc71f08b211a421b871f001611340ec846d0cf619dc353803508020c3c18988ad13ba001422283390ad205dc265813118ce145420583cf0b9a1fdc64444b5926a329446c446d806a113421b871f19d23e7a226c71f089911a638f803506231b2c59a870f06222a62231c6c301b627f47e6800488bb2cd401a44598f9200d222bc035071b1c7c365830f08ae040414285370a6a10b2072c0e507191136389844b8d9600d221bc437006910f630b87c6886f10047cf84930e3e00d43658401166a1c4c6f285351df210b636581f51bce38ea211c71f082f3adc51344018e3e1b2c0be84fd15310f362fc8a5886cf207c39e82890a990d7606582911bfa28f21a2c94d126237f4477433b8d9a36a218dc2771b750c0e07f90648247118404481228603042c62b42f789f214c2038c08f00e10b8e3cd89b6859f186c87d42c58016267214fc30106060012139c2c5059e09cc17c8a3b055a07367f2814f0221062e30986f881c70af472740bf8cce198c0c98aed04f6215a01acc3b079a3cc405f85f71876240c05b80e3053e24b45a086d1103e1cf45038923006a249480781cd03f61afc0c5891a806b00d414f892d016e038c5a086d110361e0c7988c3b120602fc0c488b50bee247c247803b0e56285448d8d5b11d50a7e79880bf05d60b8c14f42eb8e4a00ea171cf31017e17dc49281cd0d761c6480741cd806a247c7988c3b120602fc0c488b50942092413c88eb14222d420c4c28510c5038e05f8c3b120600d448f80b71e6215d423388b5039a062438c87250e4e) (q (ReplayFast.packedGroup 6 0x261c49c894b12b6237430b8af30b5e077c2f6881b103a1de45ea83e907620682133c53d04ce24d449889410ad2377a16ec2a7079a064c08184990ce2037c59642678a7a099c29e82dd11ae236446d88e514ea389a16ec44103be17b405b897112fa208c5b187d10faa1e6c5ea84a50c1e0fa205bc617016d099e4438945128e23544a489530c7216bc28d86171c4e297c40d881f07ba1f8439e8849041b2b4c07682f48287031c005816d01a20064319867b087600ac08182370286252c49888871172251c46a894912a605ac0ef826b0a3613442a687d10fb61e6c3a184a7094a358c0b281411691050e0b6863300320344063867b046e10ec01581030286261c49c88c111ba08342ba839f103a1bf422a88f704b3099c01a420d91ba19ec4c0875d11ee09e40f7856f08aa1a4a0a1c16d0c66006406880c70cf608dc21d802b0206002c2208143041a22bc45e88bf11921e8c30b87350fa9050e0b688b702da234c2f68639018e002c068863309fe0b747a58142846f2c744d78719062a056435d8005046210ac2e4420d888218cc00c80d1087600ac081800b02d6096446c88db0a3615443e88a2b046e19a43378575041a237c1c786150a2e050a11bc00b11b6171422a8c7111ca26bc11b826884b3110433d80d1003218cc0ef801f04d609641d4866f01aa20043cb83e91ac63d2c17889ae81ab09ac00f85ed02d611043b687ab0e7a035468c886101122c821d4c5ed0752170a12cc5ed08ed031e0b686370032250c4aa90d7018e09644738c470876232c00f826b0c6e255447385ed0882034431982cd132211de67e83a9872e0ea221dc285045d0966063863702da034400c8633063e00ac88681039b320f340c98283155a19c411f81c10229031e31b895521ae25cc22080d10c66259408180c7001e25fc681843b1321031e081816d01a218dc7bb80c70e5e19e421484988207435c31b895502da03444738103001e09647bb410392aa239c2f6897312fe14ac4f78b630fa21f543cd8bd5094a183c08142598cf2250c414872f142e10a4465416d81a218dc00c8633064a096423b86d721ae259447389730c721c544aa84410bda29bc33c857519fa20a44ce8a83072e2bcc3d287d110360edc5c185530e7e007c2938e1f02d91c5631b86330032034412c86d71eee280462346d78e42133c77a9098899f1984267447784b2034431b80190c660a5473a84771eee1c8484c8a2f099f1c445c8870e88ef034414a8633077e20bc623425981a218dc00c867b04b2370414a89551cea11da25fc5751b5511de31b899d0c2e25cc0688633150206a421dc3bf188d096612c827f0e2a311a12cc01901a218cc1a1825919fa0e5c33d86371cea4264136899d1156255486b88cb11ce25cc30b8639088217b400f83b70f4a1ea451587d5099e10ec4bf85191a9a1b442658c23097d0d0e14b822e84b31b5c31b80190c66096446588c11186002c3ad83430c72185423b88c884b31b5c31b82590e2a239a36bc637003218cc4aa875b0c5d15be338857901420f0a12cc6370c66096437c899084b30064319856f14021d6c12c90d68adf0b1412c8c47068718cc2b78b1d0a320d0a162c5db12d1096631b8259145a18cc37c899c84b31fd412c82c512f90966319803515be25cc31c8d7904b227ca349cae70069194615b80348c6b1ae4440844d0d4d0fbe0478df687530edc4fb8a7284df19dc38c86b881a318d431b826f01a20fbc38c86c3006a01f4489869f12d9034631b826f0c6618d437c86930c6e09bc0bb89d9001619444bc861701a223140b5896d0a361a7c2a689130fa228ac3cd86fd0dae129c4948b23057203f4365830f17390346349863704de05dc005865107522b0c068881f0e7a1da438f820521b11da631b826f001625e40bb89d90ca22d8c82643a98c2e18dc137800b12f205dc32889d900322c8c3538291045e1afc4b689f5092a146c40f8e690e3d034647086170d2618dc137817713b2002c32882bd15861d7440d881d01a21e0c5ea884d08ce0ea438f476382ca3322328c9d909a218d44bc454f84c218cc15e816b06560cbc17886510e2e14642a7475b8e420c140fd86610e211d4605980fd010d1d0633e828b2131159645284a6803318dc00c433f85f23c7a152c03501cb19dc24287250d7a140436382a5107e0cfc14980e51d5900662b280191df10ce633b83388e6b2f541f446938c6a24f200cc5f70aca0064317c4b1128d01fe34f890c803301fc00c8633163a14642b285f90be217dc0bb83430ade176e34f890e8adf2fd42b785b58d3e233a2b7c633006a2b7c166911a868705dc0078677128e23644b3896b12d218541a189570ade2d1c19c89348adf05dc4b4896b11b22a3416689348acb18cc00c807f0a2f06944d740d18c6a262a00cc07f0cee173413785f90be217dc6468615188e0344538856512ca0064837827903de145c56d456594e215ba068cc4704de17c464686150bee25542fc88e700fe003c4bf90d7068625942b288cb01a225ca2b2c48d0dbe0c66166894281a311044738639115635e43f2873d099d025600b803480ff0c642f88095001618dc03f80d0899f146c6a084ce873b2394502898e812b18cc04a86f9073911de23b83250882134451688c3151a27d44ae881b103e1cfc39e85490aa61a4c290883288ef) (ReplayFast.packedGroup 6 0x23600a863712e6002c4b38969016a034400c86330d9e185c26886f9126a023448583e9031203a40c788bd11b209e443289f50ace2084044874309fa0ae4683408d802a18dc4b980b501a20064319808d006a1b2c0ed86490b8a3a3c2bc800506260152046c015126a25a431b89730016259c26880b501a20064319808d092a2cdc14c802703c2198c35385c30dce2be41d080bb1aa9023649a896912e6002c4b384d10c2e1b3c44788bd02d604945a7895713ea16bc40d881f0ace0da43f0873d011a2f142a9868b12d6193c290817a824b25a4005896709a223cc37e881f10421cf43a1844b0a9d005609286330032034405a80570d9e00546238a5d0326041c57685c907460a7a092c125002a015c05a80d1003218cc005812101d204bc14c869f120a243426881b4825f006406880b5002a049402b812f0032034405a801501d218cc0909118825f002c4328b0501d204bc35390d9046104be0058865160a03a40fe86fd1036207c39f873d0d3e2434484904508be2d6c24a802706d210cc1ec4125802a02d4068801921ae176c074c0e90506041c62541218e42133c6e0401580ae18cc00a86170242435c37c89388243006431b80d1016a015c00a812104ce1b3c319812f02be14cc25b89651036205440f87e10ede1cf4113812486bb09fc6948fc507420a7c057903904820304002420d84fe15242198d291f8a0e5c1d0829f090202bc67641258b5e22ac31c83ad0c66049429583f3094e153409d820c82bf1b3c00583e90eb604940af89f5031215a4499881b103e22dc329873f0f861cf41b4846116b6153421980cd1a520e5c240412f8d9e19ec432848905e209fc097893b001635e409289c9103a18a2133c0150c6e18cc34f89190df22412092c97f0df224da090c63311ce234c3ad85b4802b015c05a80d10c6e0064319801511ce237430b800b11b6146c268869f119e0fa40c488af02d615343e88a2b1d2a27d417888de802b015c05a80d10c66005409082670a06049447b875d130200d45df81db032d049602b8617002a048400582670826034405a8503092a015c19280190c660d7428884210aea33f460b8eb5184a0f0407981250c21108602b8121001627d440d873f160a02d406880190c6614442ba8cfd182e0e8c1d0836908be247c7de86cb151e0ada1aec75d0bc21a9c431869f06b9104e02b86cf016a034433d82f10aba3d2c288875d11ea13442f08bea84cf0054090800b00ae10842098266884300542ed441389a201fa133c0570bb608c634f81b483b71b2c02f805b097a1d520dac289116634e457941218c6e42d200ac32500ae1b3c05a80d10c6e0054005872f076a089a00ac057064a1b3c05a80d10c6e006400a852b19821cbc1da863521021254778401580ae1b3c05a80d1003218cc1f48189005204841878315062e001403783a31d1e00547a5823110ca1aec32281db0e0e20740da84308243112c06880b50c6600641f4818900521c4438b81210ce2099c01e865084cf19c41238cf50b7e1ad442741218c661aa43738ee30069015e05a80d10c6e0064319807300ae099c09083e98cc619842e186a90dce0e8418b83cd80aa00d2090c75b046e25040c4860706da2194761824904f23b1447285370242263a1b6c9870312232441189630a7a13143db87d30fb623fc39f874308c2022427e82b91a0e239415ac0e9161d099e31b807300ae02d4068801921ae26742958677140206244a188cb04ce25944f787b71419099e31b801901a228044a180b513be239c33b8189119609ac014886504f214dc6468121949235e2039c00b001e267202bc6330032034413380b5205a0ad46238b1d0d8609bc4d787190912056435d84bd00be10ac74780730842065c6e081b100ae0f4c0908dbd07250ad605a80d10c6e0064319857519fa0e8c1d082f513be28340fe892f182e1b1c54783870cea021475682b485eb2c741c889ae85e3122422a8bfc84cf1a8434f823882872d8c25840c7928e25c44ab87bd12d502d60b68633003203440638143016a002c1788967128e25a448589710e7624d430b844105ea23cc133802b117a21843e887d514562f5474a83e912d604d446c42f5926a1cec259897084cf1cec4b88969128e0a44117826712ae16bc3de8369178a25aa178c16d0c66006406880c7028602d481681430bb6050c258863301a205b4063800b0286006405a911905ea0bc42688b630fa228ac63842f185e2185c29e826712b216bc3de836912ee2f1432542f582da050c88c816d018e050c319801901a202d481680c70286002c03f8633003218dc068816d018e050c05a84b105ea31c40a185da85eb002c40f873d05ea1e8c2ed42f594561fd44ba8d95117d0bc630b89751292110418f80c911b623d41f487570df902d60058677163a1b0c4d787190a320bc40ac86bb097a092402f841308560e5402b85c919fa19c400b81970dc202d2115c947117a2d3449a40b5858a0bd44b5888f128e22f448588f3126a185422085df02d615443e987db0fc21e2c3a1857f0456323c1b680b485eb0ec417a807e87631a7c45942f588d20bd43ed869f120a2d3448342f58e861a7c482890702d6323c22082b90aa21bdc3e884cb10b9050e06380d1003218cc0a182378cee08da0a1c633003203440b6814305ba031c005853d04ce))))) (q (q (q (ReplayFast.packedGroup 6 0x239c4c480731202267405d881f0e7a206c39f89650a6603440d4897f1b72232c24a89731e1a2d6c1b4843310950346843900a812301cc48080bb10361cfc3f08d79132202d429989651312267404889430e5e3a6444888ca8123024480540b587ce068c048872e80e702ec40d87e10242239c03989910bc2025456a899c80e7048447380bb103a2f5400c807312aa17b40ed80b51312034423f8a1e816b06dc00c80bb103620745ea812111ce01cc4aa81db0ef21c9405a83fd12863a0c46541db8bda267430b81c903a6034484f41b78242239c03989550bda02ec40e8bd5003225940db899d0c2e072419681d3965e26220e4cb0b128506de4b283230cfa049422a8a33090a1c94280883b042e1af2039d08d00e6116c2448219024a068a039cf09024217f405d881f0e7a206c3e1873f00e625cc0db8ae1213e26743a289890a563c3485a8369041906de6238a152102123c09f872e80e725cc190857500e6003c09085fd0cfa02ec40d873f21961aec786872f06d219ac6d2862d08120d7462341218242064457181c9001e074c0db41c9824206440e9813f0391074e2ff8485091e124c5778f5a8393048457181b78e5e317401a4121835202ec4c8828f0cfa206c3f08f090a6204844ce8725027f04fc09241219bde1854367812112aa27b43648964824337bc33e828f0a6225cc247872f216a03fe16180348177072405d896501fe121470681211bde3d6a090c1b7133a250c09089910c2a006447391110bc21d7a0e4c1b7133a02ec4b280ff12021bf481d8942836f02ec4b282a501fd048607f81210176259407f8485133a06dc48086fd1286000c39588811e7906de4ce86170176259407f8485003208644aa8e0d128606444738f5b0bda2c2c55e8ab10ff60924465877916e906461478c5e81ff02ec4b28989024a03fc4658191034607240db895511ce17b4220801f0032267430b8b2f0ff630041db839707720da44b280d11eb619ec2ba826d0cd6440c43e90f908aa284a0dbc67b0bfe0a3c4b986bb1baa1cbc0db84be839302ec4b2812501fe06440d189550afa232c4ce8617131219ec4558019120224bc16086d10c52308c265874509c61144019879f0392239c2ff89731baa15d4136811f0cea13ac23e41c9888217b400f8b2f20260dda0d1c3e710be1cbc1458295005214da0c8c0bb024a267430b898912ca19ec455801913223a545f2897f0996139427184510352239c2f0819112aa122423a83690afe1f7452387ed0ff2278c32a803308721ec41f041918bc231da07fc0bb024a267430b89890032068c47380ff12aa17b459787fb0fc206440dacd791321064600c80bb024a267430b81a311ce03fc4aa85ed032225942468abd1eb5064614b82911286329448040ff817604944b280ff07ce17f41a1872e81ff02ec4b2848d024a26744c4867b1322189c74a8be512fe132c22889a908ea064407f82970d7d068e05d896502bf0c7c7ad41259eb626244b28019024a17342fc85f70be2239c4aa8991088218540af872719c2232c00f85e90ff619640ee8179120209940d141798e4e0a2c16d834b06a6052c19e817882bf262409285f712aa17c44c885f90632239a092c019024a057c4ef831f005625cc34f89190506040c55681d31b39057e4c488e702be115421d88cb128619ec0da895509122ff48a141b5928617b450f817b81aa20020afc91911ce250c4c489db1dd626440af886503920a6a0afc94311ce094c0ef89550bda283c50f412f8a060322092c67b0e4e299a05dc0bb024a04bc09fcf5b08b626244f7801902be26440bd8955131219dc22d89ef12fe22ac4b9852b16c61f4c3e887d50e7e1f0c3cd8bd508be118425284a706d20dac1ef81190cd6184c59783af0e9a04fc240417b8032116c4c489ef02be26444ed8a6f02f6063e2338c4682f726244f7852b1de1057e4c490a512aa277c47389db120235e477587e51286286415490b6825f2624713899c824b02ec4c48e2700e503462f88f5a817702ec4ce80bf01a204865c4892e81a317344c8861513b62404068895507de232c5388c4681a302d44ed89010c2a250c2fb8603132e239c79d8c6904be29c43f388cb0f122bf205fc9e5088a25cc392845b0d5a0e9c04588cb216a023c8408900816b1c9422d80d1210625cc5378991017e02d46ea40d188b61734537897301a217e46ea40d1988e19dc5388d87091e0e9c8378089151502fe84188cb100a123c47385630de2240205dc61708b6155436840198c6e00540bb89730d3e00540bb80d10c6e006448c80bb04fe420c116872b213e1b0435d83c7091e02fc83740bb802a05dc31b8919011a034400c8633128602ec3538901212e28544658485091e25944aa802b0206239c1cf881d0aaa2bca05dc1771286246436786fd057a206c40e80bb075a29742268d5d05e2156446540bb82ee250c4aa8121090a10ec15380ba824305dc4aa85990cf20efc84b80bb91ce0e7c465408d8c6e00540bb80d1003218cc4ce867701161c942ca82eb005602d404689192102040c837857519fa305c1aa89e8816b259433b847f14de2e12046c637002a05dc621401581a218dc00c8633016a00544b989690016259c04689710cee2c74361826f0e3208dc691851913fa122448588bd097a255c02f8e8f099a065c090874b1395) (q (ReplayFast.packedGroup 6 0x18cc30b865b05522002032c8ab009e228c0bb800b034221cc2fc804b009200c401782950e4242644058e7500ca19ec87d88a70a7a221c3de888a80cb013c45181a110e617e43a58877115605dc44b87f5075a03a441a80e710f6093c03242d78c82036a167c66f108d087e3008183043e19c45438ad885831c6c29c42bf820e13ca159c1f51bb10aa639e8f60854b1a24261429f8d2e223a038cd0d0d36223a032c06500ce222c26680708343223c024804b005e00c40d0869b1a19094e15e90ac846321ec34f888e8343012c018802f009201a403581a121f608c445185e50c2a26f452387f90cbd08c60188049009600bc0d090fb04a619dc35388a7059e08c414f425380620124025802f034243ec129829f8bc201a40358d270ef21fec00c86150cb1094e0258031005e01240d090fb00d201ac12985cd00321854639865884a709240188049009600bc0d090fb0d76094c44b829f0eee1df4523873d19ce178456a88a7001e1c64449851f11550a7e0188049009600bc0d090fb0bc20aa20d0c06900ca0a7c443804f114600642f681a084a7094c3958882834306848478d74853f0a940ce82b3053e222c447806900ce01ac04e80190dfe05dc3fa8897099a146c2a587d30faa1cfc5ea845f06d229dc1e442b385660bc445142b3910a184c034806b0bd60aa43bc87fb0cbd0aa6034806503410a9633c829f809e228a118c29f11060934132887b10de223c152889721061cac2498cef04623612152c2a511162a3434b88aa854b137c6b38f60853f0af412f881121590a4e30b8c4c84cf0e141494253849209ac35f849310dd08de64181cc8463173403480650bee19dc33d8887114e222c30e836f0b061f9c3bf81a0845b0dec23d42278cee1c9435d42258bfe1e1210cc72f05cd085e39185bb041a190482a420d8e221c3c1838a9883d3216423e41e1872a0e420edc34f03d2388c02f805b0849074e14a8c5e83930dec74f847a801302c40048efd015e09020dbc073133506d621c851d0a9106ce3418455044a029c23e41a38a4221220c7c6cb1dc604020c2d0392036090209fc0af0ce900de0c280370bee04fa0c2c037013a01cc01290dd18a618dc34a8f0f11c2262c0ef85e10c3a1c2c0c24037806e123c70641858d2a187475786d082471a544bc40c5938212ea01bcfab00e611fc61b812102b601cc04e8f4b0a7a00dc66f86d110361cfc091409d80e630dc062818f0076311c2fe81210cf20a2c3948185013a0f241ae84090c59063e0ad8cdf0076063c039803702bf1a5c30b8836821f30dc039409d8cf20e1c1be82d7008e027427e40c5831e057c087803b00e600d411e803716fe1a5c4ab893512ce031445e415f807617f409fcc47025b42045278a14807701cc04a815b007604b40c7874913a6337c2668cda825b17f433c872713fe311a01dc5fd0e4a1ecc01d412582b614aa090c1ef227e2b62077c0a7098d034e72786231c9902ee04484fc815b05ac13580d28077123c35c803b0866123c0bb86630cce19ec33b86790d4e02b405d80350a6a18d431b869719b225c44b388d90bc218746268c95057a195a068c97d126e236c30e8ca4817719dc35386790cf600946298b65011e113486e80bb11ca3d0c2ee81df0cba286c3fc40bb857a115c4c588df1e9a25dc31d85d91c9e1d5c32e40ad82ee123c36082851e82123c0bb86770cf218d400c808b8d2e41d2021c2af061a0c2c002403b891e1b04021803b0ae227841ec83d706aa02ec35c403b8086123c360803b005203bc2b98ec5017e0ed4045815b091e33a43318395076a0acc05640bf82ee3d0201dc48f07b20f5c1aa80bb199a00ea05dc67b0cf20e4a021c48f0d8205dc02183d9079e00a46ed8ec501de15cc2b8850509de10ac0d98f41015b05dc2478ce90cc2199c2a08c790069010e021848f0d8205dc20580ad1b4100ee247803b1c5d024634c80738176206c3f08073001e02444aa89df11ce35e44c885fd13ca04fa048c073001e02ec40d87e1017e239c6bc89911eb617c404840bf817e01cc05d881b0fc226442cc89ed054a049205fc073001e17fc048c13f00e602fc2ca896480e701cc48080bb103a2f5440d87830e7e00644ce8617012225cc06889650242166434d89970be2057c0d18943057a06d40968abd09262bdc46541b5a12a42ea0d1c72b1015057e2f885751202239c0af8c1721060da457d88ca8243024405d881b0fc2255409088050e56239c69281b482432554068897300e624044ce80bb1036250c15e855911960484226869f1ab904864b98121188e13e46ea41218122123c8748c4681a302440398901133a02ec40d87830fc219ec24280d112aa068c4a182bd0242267433d84850346250c15e88e7089a108c12f83890b160afc4cb41a38e5612b435c40d18122121433d89730176206c34d899701a21cac4408a310bd22642068c9730176206c34d89970122121433d8073133a185c40e8bd50f0600644a1815f11ce027c48082bd01a1057e2f681c8824343a4068c039123102464ce86170176207c39e881d0fe6206c39f8019131202444aa844101a214cc5c18965131222ac4b98f0d16b61ce2068c091003202ec40e8bd5133a185c4aa81d30bda239c4c48c29132e110432d81dd0b9a057c0158b59188d024604888e701a23b0c62340d18122) (ReplayFast.packedGroup 6 0x63e05687bd12ed03de07b86771152206c579897c82df22a440d40f7815a25dc04780f7129211940b2ca030f7503de30180f712fa059414a8e7482cb03dc4be81fd0196259c34f890d1c321c64392852b133d03de574873f1036039e0568be512ed02de5c185750be205ba056c18f015a24dc3908216815b1a8466d807302ee04fc47a80ad129217f484680b70052039c6088389080d039e0c78cdb00e602dc09f88f5015a252484680290bfa1c6433c80e70d6a09e448680f706d2073c2ba834e81ef063c66d80730e3225f40bb8975027e23d40568949211a22fc05b88db0a7a25640738279121a117c13581df02d61efc50587430fa2059407b908a839f440c2d083d9155618b2073c1cf0cf202b44a485fd19b601cc0bb8975027e23d484688bf12b2063c38c853d016e236c4be80191506185c2d78af30f221fe41b4881b1a0e449488185a10e7e0ae44bc80e705da121a0e7c9670aea0e3205bc13f11ea02b44a485fd19b601cc0bb8975031e1c644be83250cf2290c1478183169e087c4ac819b05720f2c2d385a51656184c04486d8815b04fc47a83ad016e03bc01580ad039e0a3c11290c8839f04fc47a80b701de22fc46d8cdb00e605dc4ba80b38cf2115418040ad99b601cc0bb8975027e23d405b80ef117e0eb4015818f08820c942ba85f1026a236c00f826b073e0ea43b58705015a02cc51a86a2816f063c66d8073064a1c6409f88f5075a03ac46d81df12fa05dc29e89750bda02da075c6790bfe0a3c0c18191033600ac0758b191656087456c90cd0b4e072c1c0862c837f35642a9413f99b601cc0c7871912fa04fc65f890c827f259c0df895905260e0c0e78cdb00e619e42ba8455068e04fa149c1bf12b2063c66d807302ee25d438c897d0cf2073c2f8866b0876184c45f89b304c205ac41087431fd60cac01a89d711b5073e0df89590d4225e400c81cf129230442fe885f1d8a0d820e7c5d7031e336c039817712ea110438c897d057a0a4a0dfc18f19b601cc38c897d02ee25d426f8ac31036207c39f873d1d3242bc85588bf08ce25242738b830a4600c20cdc1830bfe0a3c0dd81bf039e19e409a88451662066a1c6c69b12f1063e0c7821799b601ca0c7c3470ee6063c0be8034831f063c101c2171219063e10185750be207840bb83470e222a9c0c78034868f1bfc61142038dfe308c101834f1219080e4bc8203126e315446d8035061e2cd4217807d1bca25f452884231b3623d2101c773068e080c22c85f10e8215d440583730e1233f48598355182d0dce33c85f103f61d042ba880b1b862b121a7c69d12f1076e35081da868f080c33c85fd12ce07ec03f43398d2a01ca101c20300e5085e34f896684071a5434c8979121a09fc1e341db867225ea0e2c5ed0c2a22520a2c05f00b612f2098c6c30e3a1bd437b8145042e25bc0e28a330c4a04c41b98305089209ec0ed41c58d861c740a28347042e1bdc37a840f0c56071468f8aa704061c421a3ca5320aa1c4a0a2c71d0d861bdc37a814504070bfc4954145881e080c28381450291080e38e8449081e1b0c101898d14661894098834f1a0209ec52d4203932615f4619862b04060d1c5eb41458d86002c0a282af02c20e321c8c6850aea0e243b84385852a20ba1bdc61706190de614185f907c50dde14f879c806700cc3cf436187120f541ec841f06c2342476940ef891a0a44077436b8ffa2cba067cb4f09123b1c06784fa82f31c9c6708178851b029c57286ed05190d962208aa486bb01143c0417982f229940e28ae4863707bc18d428d851a2a421a9c1ef04ea3f6a077c45501dd0d2e22a838e853b0a74487434380be016c510433d88aa047a186c44111e22cba0c6c18d1d8600aa180c0d50efa3a0a14ec911120a22cc46782891d36241a0f4ca3315ca07a2129c49d0aa1088e2f68946836317b43174159929617b446e410b8aea38246b24109830637bc1478bc508de088a07ac76104a5017614f844280431b34010800b0e9d0086366810b0016008402e845109920d9465440218cf6199c180830d004103ce07a80f303620a7202eca8f02160174228810902b2315a196c98512de3c1c28d800b12f508264cc8ccf041223f212dc25b11c6415c48a432386123fdc54a4321816a027218cc50915ca270c31286f4860f1a54470402f805e18f216dc02f16910136017804c855300bc21a429f805e2b4a019c02f0065094e01785aa849f00bc39b4231805e2c02116c9390ad224d20d0c699120d04860a98aa6818b002c34182db0d861c74062410392b2146c4ad40e795b219cc33881210be618c41bc8403089d033e56c86730cce122c053822c80e30a5c1e8406b92ae13344b4406983de064c5878275019e215c50e822080cf2bc447b404b8096245a032c8990da1012e3a98910809319ec47d40318e9a00be0328049009600bc018807080cb0a7c0d08873009e228c2fc88ab00ca229c33b87190d760a0c118406580ca220c455804f114605dc44b87f509a2019c02788a3034221cc124828f10ee390c1294067809e228c45581a110e617e4033888701d208c2033c7f5009e228c4558177112e134403480e71116068443985f900ce01ac584889b0aa619e42ba816e81cf019402788a3034221cc2fc831f10ca00ac447869f020621ea034c04f114605dc44b806900d6))) (q (ReplayFast.packedGroup 6 0x171a033c00b006a013433d84510d9a3c24623827f05f23eb451d81f50af23bf46f3404d845e01fc02686cf0e7614a429684dd0185017600c8b0a809b081c117807703b601fc11680190c2e01346718c490ff228ac3f78bcf0da1013611780190f0601dc0ed807f045a185c02684cb160a1344251805d00ce0af412f8ca50b16056202ec6cf00ee076c33c80ef005201742e685d902b2087c1c484890aea073a02ec07703b608b430b8019161639943fc404d8c2e08b403b81db03be08bc00c807f15e620744108bd50e86196c5d9804d037a14842a3822300ba019c84688bd04d61d8a02ec1df04be1512026c07703b617b4116861715e620745ea87c7043e077c20a88210e8620543b786790e7e08bc03f896902b214b402e80cb0a0606246a980670512092415e8af9065e047402682db09510176117807f12d214b403b81db045a185c579881d17aa1f1c10f857510ea077c20a86790d9e00a402e80df871212240e7405d92d2040c1fa805c80ef01dc10f869b01bd04d609481cc81bf08bc03f89690a3a1484367873b00ee037c6718679043e08b430b86291036207439f878317aa1fcc6148cb3128e0f7486c88bd02fe019c0c1813482ff09844048030826b17fc33c828f03222d3c0cd89570796273c59585a681bf01dc10f822d01be434c03340df80ee087c117852b01be0a241ff81278cfa0ae427e8035061e28fc21b8a3481bf01dc34e821e81870a7c26d823080ef08bc3678237016a01dc67140b5830604d203bc22f0a56186c03f80b50186128c5f2881f0e7a206c3f0822d0a32037c144857d006a1b3c31383db046e0a3c33e858706d201dc6d3869f13e6251c5a790d90a1a049c2198410824f25a45b488bc80ef07c43658e5d00ee0882061c237045e14ac00c86cf048a05fc0c18f4b006a030c36581f1057220b43c68077855e049c03b83130221091611b828f0cfa006436781351e9600d406181f1162904d62fc8a090cfa04d454983cb01d508de28c80b5045e14ac06f8289045a32fc03340df8bf20a0c6168193054e03a46ce802b091a037c16e8705048908be00580b50d9e1cba112c6cb020102d605a8034843f260c0de896c83b723740de88d8816b185c05a822d03b6002c039823d0cf61ae435d82490c6e087c0de8d3302d61a641449081050623cc46c81df0a89087e0ed800b042f274c03941db8a3214ac0be86cb02023be20dec5250a3601cc005807e816b06f40ed8617006a14ac11e80730a4a18dc05a81a920e902d633d852b08a201cc29285cd045a1b3c05a85ff128e06ec46c84b510022bc406a80ef1179076e0de8035001601fc28d851902fa1b2c4b681011ffd06f6116803512d2210c28c85f90be223744c0875d11ee1a9c0de81c18a5605f6365817c837b07c42f885f70bf208f429a8451111a0c9c2b786b708f5004613f8e19002106ee2ce8b2f11a9053e2208b2f20260ee20a3c147029e03e20bcc1bb038206f2068cccd09ea12f40a680f8815b01fc027897a80ff0344056897700fe236c0bc8937011a3baa0bcc21701a2076c4be41758dea30cc25d40c58d8605dc12a81790189034605689770c3a05d403f88db003203447f0893681a3085c06888f5040700d4090c72102ee28943e4812115bd034600c80ad12ee187410b81770d9e05d44ba86ff00fe236c0fe8d7901a207144e48721129220741d58c7b13ea2bcc61182ff0572100433d848919c2132c15686731f4505d603f80ad0c8d03de13f8a3b05f208dc5dd40e78e5605d4564409580323baa03fc21700fe25243b985f901d2080a03fc21f01ce25d404a895900fe132c0568977042e1c6407b80191139087e04a807f01ce14f20c7c1770671025604a88bf063e1dca04ac0950ee503de05689770c2618745a1897c812b025406580ad05ce06341014095843e23d4147818f01ee259c04a80ad12ee177c10e8721126e05ac3f482a8843f02b406581fd0eb225e40c68967043e24dc390821c843f2434065869900e61c644be8617055503de4ba80e782ee085a03fc07f0bf21dca03fc0f712b2039c33d86bb12ce0a0c03f4123853208ba073c0e712fa1c6410b40e781ee2564112897901ce25d40bb8485043e01ca073c0f712b2039c40f873d0a86048c49b82950e42063c2958b82824703dc4ac8123015a08944bc80e7103e1cf418f88bf12ee1874367832510c22524761864a844b02b44bb861d024623d434a80730e422a2449b418f8cf61a844a48c111bb9048e14780f712b219ec0c78177090a01cc7198122831f259c04a80f712b22d3c4a489750882063c05689770c3a089449b872100e6359c4154225815a25dc07b89590d3625e418f88bf12ea2d3c4a4816b15d60aa20c7c0f712b20a3c33d85310ee503de056897701ee22fc0c78c6712920dbc149897d08be1cfc2c2418f852625f4112897501ee22fc05689770c3a063c4bc8695192601cc4a48721092a2cdc49b8a890d4d063e4b380f7117e063c4a48495054e01fa0c7c293031e25f2149c22512ea03dc45f80ad12ee19dc86c894906de0a4c38c845f0a5637a2149c0f7117e19dc86c8949044a25d405689770dc225e41cc8966844b03dc45f817700e6124c34a8979043f0a9c52540f781ee23d410f8095812a25f210fc967071a03dc47a818f1292180c10b8967056a01fa10ec69700e5) (q (ReplayFast.packedGroup 6 0x1b3c22d84df0d2e031c05b8946823323bc04788b880c7241c4e3891080bb051c81882b6806700cc039805d0d32243a02ec06300ba116c019809d210e1b3c62a81190e5d00ce01988f700c6017422d800b00fe048c1c29087127207544604123824604b44874123801601fc01988f700ba018c2fe867908b6048c0fd89d116fa24e2096c61700c62374005845b160a00cc47b824d025a06445548938825b002c22d8b05006623dc031805d13a2063c125893880670b14031805d211a17f422d86cf006600dc0968119857e0592019c45b00ba018c033857d075a002c03f8b05024e393c40d88150e7e1dbc22f8173094a129c1f8811900660dd2031c05d033617dc031419b80c6260430e805d08b6066c58281b9092a23040de823b11ed073e09f8034837b260430e845b03362c1402e81b915361a7c48786cf0cfa07bc84082790da2206c39f8173011213f443580e9161e0ccc10c41b992d208744c0805d058a285407488f711ba1d7449c827f0e421b020cdc45b0c7d059e22d815a80bb059c02e819b0322085a0cdc96908b61b3c19b81b90fca286422f853d0016087209fcadf0e4209fc11282b3147610bc565405d827e116c02e815982b601fa09fc93908b623dc09f8981136a206c3f081b8827f23dc49c845b00c605640ad813e82b3274c4c4893900ba23dc071881b0fc243bc3c1873f02ce135c0ac85750be22d2c22f415984c637e4487405d89ae252c22d819b0cfa24e436784d701d623740ac89690d36260c579881b103a1cfc5ea845f06d219ac309805c82cf274c0b389888337260419b8b6a83230a5c39083c700c505961438989040605920c7c6790bfa07ec16241678016116c582894b0f7a26040b2849912d21a7c4878279157a018a0b2c00b08b62c144e8833508c104e601a803f027205940bb8073002e14ec5c480e50c26059c34c818e82cf05dc01f87251712005c0c88325027201cc2a18677037a073c0cd8167119a0a0c2988ca2839f05dc0728cdd00e506f600c8677129a3bac46a82830d7a1a5c54e419b82ee00fc09c8b89033605940398cd702ee14ec309807307de172a0cdc5cd152e0a0c1134191807e04e40b28725006a005c29d8b8901ca184c0c8819b126222dc476893b0bbe0fbc499419b8d8e0ba416580f6832314ec3098b8901ca005c0b2817f031f23a448888b3120e2b74484417f82ee02420b2ca7103cd04e601f8677091e2684301817705d601cc183803f02ca04e20b3c63711f23bac476416582ee01cc31b848f0dbe26842fe867705d6063c49e8eeb131504e633b82eb017d049633d84891bb9015e0b38c1707060d0c0cb403f80ae00fa030c6790bfa01840e9832080c31cac0304123892a2f7a02bc87100ae07fc4b8405780ae04e40b2872121b2049409141398272015c0bf89710322122450a902c832305dc02b813902ca05fc33e87210c0e2504005836d205d05fe0bb88c9001623fc0bf81650e42181c4a0813900ae40bc074836d005214dc091417f82ca1c844a08177130e002c33d853d12c6208c3db41658272015c0bb898700160ed429e8963104625c40bf88c90d3e245c84088ff0f6e25040fd827f0eb60c14333864102ca39ba0bfc05718ce22441e882970245059627a82408273015c2fb89951e22015c2fb88ad0c0604e4008c6ab060a1c840bb80110cda26aa09cc057128217dc4ca85fd131e180c47285cd1e9631cc3e3412380323ba2059c3130069015e5638165132a02cc4a980570246263c2ef8177130e232444f800b00fe04e44a080191e9619543fc88010fde1cf41b28e16827305dc44f8019131e19ec6e081391c2e0e743f841398c2a1c840bb8987001601fc26985df160e291c3fc865903ba0b6c4b881390d3e245c182827f20122eaa0b2c95300ae048c7a5816513922cec4c74165932a02cc33d8177130e254c02b889f00161f545af87211b821be432086432056208c4b8854b0d3e057448b827f175605166c1834c8167254c02b8123131e05dc005853d02ca258a02bc95302ee002c02b89410e422a3414b853d12c62b1c4ca83c702fd015e4388177130e254c02b831f01662394166898e80af05dc4c3895312c605144728057131e0064852414592a605dc4c38963001614f444f807f028a2d8c4b8417f931e05960b2868e828b254c2f687d30faa1cfc5ea845f0d1e27e41b486790c2619aa091c05711ca254c0bb898700162324091894110e202cc2e741238246080c47f4123919221c402b88e504ca05dc4c3800b00fe02cc3e689628167015c47289530bda05dc44f80b311fe17c42ba867912e2305c1b481231192007c1328d190f5a1dfc34f8a73122e07ec4a041238be215d433c80570166059c60b8383068610ec0cb40b38be2015c472895302ee261c3a08941024603bc05988c8824717c43a0894100ae23944a98177130e002c03f853d12e20054588405790e225c40bb800b1046015c4b189870a7a0e144a080b511fe1edc46482632059015e1c285ff0cf205dc4b8814510e215d43728057024505161c188710aea25c42ff8cff032640b2092c3ad221e35f2091c177130e254c220800b024600ac303882312e2094c0ee8b59205904761d288068207051438b40c38d960c4c15b406780ce049402685190185019e026851900ce14ac061c72108b101de33d85750be2) (ReplayFast.packedGroup 6 0x44005807f0066137c02887b514161cfc3b787d11036129c2a48e4f01fa10cc15c803509d20ac40e840518e5a116c26f805080e315f4033801100ca002c03f80330e5a446c15e813a80d301942fc8067002200cc26f807103fa1d04579881b103e1cfc39e845f223634441f980f500d101c6006845b00ce004401984df00e2446c579881b103e1cfc3c1873d208a2dc46fc88b080e3019430b800d0022002c03f803309be116c6e086a713ea206c39f8051a08a36e434f88bc809705a4018400d80ca012c03885f7092a003402890d90532009c33080d10e2e2f3432081eb0b821012038c72100e1014601980110032137c02886790c2e41d4579881d17aa1a7c467890518922442028c0670066019402585f7092a0064005807f09be014433786710af215d483a8af31036205440f873f0ede1cf42308e79094e2d6c044836901fa10cc06e808680a3012c02880650bee004400680930c82190c002881707420f32049c1030f710146225806480970194225803300ca137c049872101d2019404987210066014400884df0d9e02cc03380c7009602d40658a830fa22e0c25840b380ca024c390800d016600440328103017615d40cb8be08167019432180930e42014400880bb0aea2b140cb82cf04b1024e0198051001a004403284df0e221b843898e5b00322a9c0a680b307ca185c54b809281670a5c1a8834d0386388a049c30d0c5d0036006809300a319e400880330097137c025400d812619e4032801900a20f446338297001a41d2028c5f70cc61c142e185c5074602cc028409380220194005807f0066137c06687210e0a024c2fb90d900ce00641fd8bbf0b9217145799075072e0e8433786711036205439f87c30ede118424084a701121d42049c065019a1c84008800b00fe00cc26f86cf0246024c063804b016a032c54187d10285032e03380650e4224d44a388f3057a032a025c45b0d9e012a063c45b09be1b3c2ba804b80961a7c06340938246019406687050e4200cc26f8019024e17142ba8a9701262bcc3ab80fe824f00441fd412380ca0334390803309be03a207fc1bb0c3a253455988de81d317e400c8af30eae03a2066c065019a05f401a40e98b9a03a2066c0650e1a1be43708d2300220f9405dca970c2e00cc032800b08b627d440e8bd5002a06ea008c065034a033405d82850022048c07f86630cce1a941ca818481ff01940918721002202ec06680ff08b6062409385f905b9049e00880bb08b606240328123019a03fc0338285001600cc26f802d006a07d40c2824108563bf464f86170d6227d440d881f0e7e1cf4230854d0112057407d412380ca004405d80cd08ba03fe14287030e1a2a9c0918cd50b723b92066c01101760a1403280cd0c8239640c281f500690336066806481d3185c0dd40cd9daa00d205dc03309be2bcc22d8065002203a406686790afa02ea074c30504fe1c840a38123093217dc84c40cd8066137c40f873d00ce1a2c2a484330a9a019440d873f08c2117c1b487c30fc2004422080e902d6033449880ff090103a646188b90c3a17dc07486910b0103fe1cb85f701d234a205dc067001601fc019881b103e1cfc39e80bb0275032e032800b00fe00cc26f90c11c9d004607f803301963b44008849516121f62008c12700ca081407f80670066137c22d849900223e445cc816b118a1a6c45e40118e423864008412780ca063c65182bd039e3e42065c06501fe019c005807f0066137c22d857d02760ae409384990196057c5c187d10f360592093c03300ca002c03f80670afa04ec10284df075a17f40af81fb1f22049c3db8ca28277137c7278b991036205440f873f0ede1cf422f84a7036a0fcc5c1813b06ee0dd207fc06700ca002c03f803309be051c0b98e4f103e1cf45c180ff02be032c5b88f830d15057e0af869b16f6253a07fc03309be0194005807f02e6393c40d87e101fe3b4430e819b194606445d0419b80ca002c03f81731c9e3b4430e881b0fc233cc50a41918b0209246a5417381fe01940a38067001601fc01984df057205cc0c78ff71eae28fc07e84a70ede205474a418f8016049a0b9c2b900ca051c033800b00fe00cc26f8af50fa202ec3da876f02cb129c07e8a3f006902ee15c806700ca002c03f803309be2e0c05d8db9057a22dc2338930817705945b88461017623b20b2c461011213f447784671161057e45e8467128d03fe032814700ce002c03f80330cf21a9c0af82bd01fd057e26f8e4f1732206c40a881f0e7e1dbc39e845f215e129c0da83f3027600c20a3c30504fe1c842f181239cde19845b68b1681ff24ec530893c812724ec584893080d3206c40f873f0e7a11845b88d110125019601a845b0066311c0328e27102a1dbc039823d00fe147c26f84a701fa207c39e881b0e7e2e0c3538db90cce198403482f9056d01a6039869500fe1a9c33e86cf0e5e2d141bf80690d8a13e4457406980e61a5c1428f0907a2251a032c10f00d2019205bc69703c501a601985f7016d019622d803309be01cc623806700d203fc36781230e5e1ae466a8499013a0194096c81f0e7a1a5c345412388b601cc034812305fa056c0af40b780ce02da07fc6cf050614c407f872e80d3311c367810f025a0b9c10c8b0f0bf20ccc034412d88b61b3c01b810f0247019c01980b780e6)))) (q (q (ReplayFast.packedGroup 6 0x18c00e86b3005e23a40068905151a0164719910080b3007402c85f1122200bc474800d120a009433d82fd120e233c6c4890f0032071202cc025005e23a40068905151a4402017c025134a03bc4868911005e04bc0648913019e245c880817714c2243a017c02501de24440538063003a1734246867b08aa38d423d84cb051a0da42d98916801b0c94031801d0d660094246867b005e17fc0928e331222244c006890f00d2245c38c8695123100be031801d0d660094246807110be2af4489800d005e1c647a0402f920e243c2208b61119e0c9448b872f057a002c48684d1158620744108bd50e8612e429f8059005e18840b4824e803b0094246867b003a1afa038c071119d018e0128ce1162624144678063120e2244038c0951221018e038890f004a33842468b13119e19ec48286b900c6245c04c85f1059a244204cc3ad0cf618247a080778d862d5c4814063804a123453d88e91626233c670890500c6108c4894063804a123453d88e91626233c67089050cf6018c35c4071804a123453d88e91626233c67089050cf61ae409c800d00c717c43ae8910804b1a84484800904720094038891100c61af424a8077120d024e036890280ef242400489170272243c220890b1a06003c03f40639212002448b87191e82242400489170e32246403880250272243c350823910c6241c220878f04e218342a48a6d00c501c64848009122e01c438c8c4080e300941e38ef2804b242400489170272243c12482970532241446781df004a1c6403889111122241c00c85ed141e12e2038c9090012245c14c88cf052223a401286c30e320a5c48282490d4208e42f0819f137e1dda012c9090012245c14c8139052e1e3c48c860d0126241c48288cf1212002448b803b0131007614c88cf052e241414888e90cf6123435c8077122e0074005872f0eba24440128034803b007433d848d1546311a00ec299119e0a444748297120a01dc48b875d1222077c48682bd0492243c26886d5103620743bc878317aa01c429b858b003a0d7408589130bb2069a03bc67b00ee0a5c4828299119e12341378099923240f4488407788aa123413789190d720a64148809b0dba3cfc03b8caa81271b3c09c8093001e09c2049c3ad0d9e04e44878b830faa2f54038c019097101a6483861d0bbe01c4880800b00d22432038c9070bbe18742a189050012242433d86cf00e201fc00584510e5e024c459816b0132233c17388e91366242c51582a88133110406a880113f1024e0048909063e0324467875d11d101c62ef861d00d300643774065920a22cc0bb890f02d6002c48684d112220d9c74a4061871606ca02ecb170f89014634389a2805f19340178329027a0cba019cdaf08f211ec205851302562732012c48509da419419d81f7021900462bc8099078500360bb8f08801300240068177004a0a2c3958011078e3c22012c02500230044030896b128e059c30e85df00fe1b6c5e3402580d200240068177004a2ac47844025801209e401986cf0022116c075867d001a150c01285f1157a156c2b0805d00fe01443bb8061126a2a7445e8e8311b101762f8827903de19f411e904704da1302012c45b004a01fc26b8af500121b3c00880eb001a05dc03987770d2a13c2028c0090cfa282c51580d280671b3c004801108b603ac33e800d02ee01cc1fe80330be2009403f805103de09e43b38e1116662f4c7ec84fd0572393c40d87790d2e24d445e8e83128d014605f800c80670024840806880130024032801100e200b40068493006619e43338661006a0144867829700b90026032801100e200b400680330cf2116c142803500a20be40738e3105920022038c00d0022116c0bb807302b601fc26b807101261ef48944093801a05dc039845b02b601fc03280710c3a2f1c40d87e10926004415389ed034101c6032800d006619e4249817700e61a544c582a70d19019601986a70cf2116c0ad807f00ca024c461406588b6056c03f807108b6056c03f801102320dbc30b8b67178d00ce22d815b00660044032807f013a04644a6861d1071027603f84d7006600340bb87bd19b1024e04780718c2e20e2032c069001a05dc039849300ca027c61b4065801a01a42498d8700a200ce019806880c300340bb821c806700340bb8f97001a00cc84b816702ee01cc03280611f3609842e54065801a05dc5bf807280c301fc26b800d02ee01cc34b8b45117a0af41fb40338e5627fa008c45b02b200340bb80730d9e116c0088679091e027403090e9006643645bf85cb09ae446c0b780e2802300d4006845b047a0194034872b091e00446c3406983ce0032032c00d02ee123c0328f09054e311a032c00d02ee1b3c22d848f00660146006817700e600de34b88f312d623643ae89348067290c01b40118cce198413f82f901ee090416481cd056d003600680111df1003600880650c2e0144006845b001601fc01984df13ea206c39f90450d3e22f46dc88f280a30034032845b00a21d0460285f7093101460288069001a019c008803309be2bcc40d881f0fc21cf488d868b16e2144407688ae80a301942f880510e8219e40068067002200cc26f807106d2117c39f881b1c4d01c6367857509be1b94368881f0e7a446c3458b7107610146038845b0cf2019439082fb0be20034034802900ce) (q (ReplayFast.packedGroup 6 0xec33d84510cea0adc0868577035100be0e6801582522ef2001c003061e1b2c01d81f5002a00bc4d7809f15ca10bc03b82d31c920012017c01500060c3c09f817703ea0d745de8137005e28d40e68b24805f04dc177401580061b2c187803b0cf607d4024801508aa2c947f2803d06b6036200ac0030d9600ec0fa804908aa005418781770cf628d412082851b5e00cc23e86b506b604043888055154d005618781770d9626bc017809e8007000c01f803b009a005400b806b011a01cc19f808a80d70c7c0c6404d800601f401f4015800600fc363803b03ea01242ba8f0880073c2400180ad002a07d401d80070be215d44ea80730d2e25a446c8947044627ea00ac003015a01cc01d8617002a0b0c13f886502da274c54b80730c52206c40e87e117aa1bbc7a38d7911a900de31486d311ee0af449c40158d9e000c01b8617015a00ec33d872f0f960ed404b818d068a0054377809c806f000c3678073007609e443282730e5e1f2c173804d0bde1a5c4b4893512d6236474d8946800701cc01b810f19ae00ec0018485054e01cc00385f1142a0064599806b0d2e088a04dd115055901ae5998b450c2e32945bf4037806e00ec087800300e60de40358697126a006430b8fe111b101ae039869703d900de01d8485006e0a9c784403780e61a5461a857d0076000c1a58036807700ec01f823d03ea01ac0bb830f0a7a05dc033823d0012256c36580ad18e220543b7856480d700ec01f800919bd00ee3678139002a0cfc04d81f500d60ecc050803b1e1101ae03e86cf027208f40fa806b01431c641878b35013e01dc553406b80d601ca04fc7190449026e04d807d050608f40c98abb00e61a5c0358956813700fc0048c51159e0a0c04d817718a613e415385f91b3a425c0fc409b807e0024628828301361cbc17b8c52813700fc004830f19223e52035c009007e0cfc00b8677027202b422d809b031214ac34b85ef12d224d4479806b0f6d027649c809d1301026e22d8009007e00ec04d409d9dd6237204dc009027202da01dc1f50d8e005c33b85750be219d44ea803b05c90266229804906b611d416f847c80fb3c24363871900f9025e2e686bb0d720a0c2448a96812b00d4495409384ee07bc3418c0f01461632025c1630095020e1688bbc80ff15dc270407b8cfe1b0c38e831900f319fc361871d148901de0a980c280e31b0c182871d1082055c02e40698aea11547d6404383ea010c032c135056d018e39188bb1f720834320800480b32a6439940518d8e1c6c188807d0e26190c54c402f9dc62a9a00dc5750be6006c3f186ae803715d42f980070f4e170c00d806f07460e840aa814b06120144332867300f6018c0179087004e0162031c57506623b7a028c01b00de052c2f985750b860e8400381e100c6014456c808306d20eec1de83310d861c042b88f0a80c7006c0378309029605542f985750b860e841d187a7000e0784005802f210e018c0328369070e0eec1de80f3012e14542b58f0a80cb1e9c2f985750b86006c037815502960c2400383a3005e018c8438bb5004e05441d08065011201a40d580f909220c4c0058323009e0822034c313152616945bb8613064637ec4964065810e03c4333886c80c7009c84383a10be615d433f86c30cea01e402cc0f101e606ac1de8a92805f0c4c01782f51ee500be18483131ebe05dc76f40078be615d422a8ed309121a14031800703a23daa003c5f3071200bc3428a93074201640d6800680c717cc2ba84551da612247b9402f8be615d422a8ed3091600a434283890302359402c81e9005e0e4202cc45518720e242f985751aca13a4227841d083500be2f98685071211540c085751aca38245aa847d220e113c050402588aa1a24297401d951e0aba006cef300ca00940068289188e002c00e890500b2245c38c802f12120ed4031829c805f243c00688b304e21edc017401d988e243c144801d00d224240048093122d01a639080190016243401288cf076a241c2f68069122e13441bd40698e420ed436786c300d20dcc0624069804a233c48385ed001a22cc00f891702721c9c4878019038a24442f885751102305c1b4846b0716053c4e1818a80cb05dc620406385e2241400688b3121e05ac01288cf120e11041cf87d50512154202cc90f004a00342b689050052233c00e88b30d9e002448480590be215d406f8907003e110450b83a909a218cc03f84b908a205ea02cc00912121b3c487800d122201a4032872f0769009602c891700c6241c01289b11069009602c8917005e242400e8ef900b2245c7d0890503ce0a24487800d116600943db406383ce243c00688b3003a3be402c89171f4224140b58289075a11042a887d30e7e018c48484991bde009482240639216016448b8063003a016448b807100ee311a038c9110bbe079c144800d1166243c220801d1df2016448b8fa1120a05ac2a887d517aa00644068b2e80c71c6461f40599216079c4878ef9003a0164488806300d2370461f40638012242436781e7001a049441a829500ca1cba02cc00912123be42fc857500b2241c24480aa80b300244848ef9021223a40f3890f1216110461f800d1166079c4878ef9003a002c6e0890d0c2e241426880d6805f23a400b8902804b1e3c138401d8d4219ec11c800912110036012867b091a) (ReplayFast.packedGroup 6 0xc3c12380430326238c0088075131a2664009800b04a2005476a82250c66005c391893f0066312434487f907f22bd200bc003002209440058017015900560018011008607d41878247032a064c128800b015a2a6400b401380220c3c0fa86cb0016004c02d8015048e065415782b703b204a408840158042004e0fa800b061e004c36580368027004418781f50d96002c123801303260adc0b081d9002a0442009c00303ea0c3c12380110d96002c05680130cea06642de8ed5153209440278017800626644c6880f1309004e0fa830f048e066400181f5061e090412380110d96002c15b8455010a0d641af8017055e04a4088804700ee3b5411285b906820bbc39982770052006402780031332004c01f4019888e0f4a00bc003061e07d41208249048e0044365800b015a0114020811100ee3b5431985b90832005c2dd8ecb093600a47858d47009e004a00bcf4b1dd2000c12883b30066135c3f54011977a07d4187801d0482091c3658017039618b4206801903260654008803b007a2a4c002868700ee44541a082248033005c0fa830f0d960adc094801d0482091c00581610222021401a80190d0e445451c80488033000c00586cb03ea0c3c15b81610252044404280170c260ae400e8241003219d402690230da609d440e804f17aa264c471843d127d013636581f5002e002c18782b7025204440428035003a09041238abf00930d04765803d085900d62c485930ce9005e00e8017006a00460fa830f0482091c36585b9032a004473e4035800600740fa830f002e2f4436582b7025203f412082470032002c0b0860b02220664042805f03ae3fc471d83ed1daa0d0439985190aae157c20884831b4e00d200bc1f5061e007412380170326010e0018f28807f000c01f4017800607d418786cb056e0ae400e8241048e006401e801702c238ec1a0804f11c624fc4c98617159900d60278034802f000c0fa830f003a1b2c1208019001615d401d80170b460da4342804f007f0fe42d78960807b017c0cc86410aea0e5476a403b842a11c201bc065055d00d6001800b015a0d5c1fc887918f500ce0018f50805f15dc33283590b5100461a08010803b0c3c0fa86cb0039008618786cb0016017c021401d856e002c0174019800612ba00bc5a50b421a1c238401180062cd402c8716801f05141a84003800600d2006c00b015900263388010800700240018ef8801300640078613001219ec001800d0c2e00fc36380170de900660078617007e1b1c30980091d5a142457f80031361005e38c8090801f006400485f1000e15d400b800f0cf6000c02b4019801e002433d8003001a0064010801d00da00ca010c00900420ed400180370e42311a01bc019001e000c00680338d3e41d2010c03f003200840078003152e007400580ad0c5e1bbc16240218006079a00bc003001a05fc001800d002e0484048401780060034048800f002e00fc00580ad004200dc00c8003001a185c11a87f9006606c40dd40378042005c00c800b015a00fc001800f001200340038617046a1fe45fa80331892109a019c69f11b1003e0048003001a1a8418f800f002e37bc0848b4f007e121430b805300ce00cc0db8121137202b411a84d10fa200da007c0090cf6000c0078dc1188d00de2a4854d0882044a007c00f00a600242fc867b00761ae42428036801f003c00485f9007611540018c470aea002433d86b9090a1b2c0be811f03c20e5425e866b02a6026a01dc00303ce003c01b800b0e5d00de0078003001a00fc0568617006e206c3c186eb0d3e37e449a400f800626c4007801900120394363831f0cf62d5c1da8021007600f44b58947045618542ef836a807b000c34f800c807714640e04021800626e40064009800600340108009007e04e433b801d00da1c640be851900761b844dc8009007e005c11e8003001a446c05684cd0d3e216a01dc01d0042002401f871902fa19dc09c86c700da005c11e80ad0006003401d817505aa00f4691862f058a133434f896b167e236201ecdc7053632e405886bb0d7a17dc18e403b88520a6c1e3401d80060244006401b8d96006c1be801c8067000c34c800c8043000c636800c8007000c36681f500420adc00181f50d9a00ec33d84510cea002c08685791e11008601e82790006003c01f804d00920a1413f803303ea1b3401d867b001601cc010830b000a01540828d3b0f32019c0358099021901ae265812d15e50156007803f0c2e002c0398d7309962bcc40d8b330d2e33644a385e717cd013600181f50d9a00ec33d84510cea002c0398575186d012601e8ec5000607d4366803b0cf6114433a8489009215d42fe8360809300f413c82850076122400184510cf61b34109804103923b140fa8675004215ec08685f7056e0c2c1198005010e35cc23987de807b000c00781f50d9a00ec33d800b007a217c24486bf04260114313830303ca0be4255403d8076000c0fa86cd0cf6114433a803d0aea06ba01ec003001e00fc01981f50d9a00ec33d84510cea002c0398021007a15e41c7810d174e0c2c17c80051ae6132c5998697168a2ebc479403d8066000c0fa86cd007619ec2288675004207cc2bd8bd3043610ea019c003001e002c01d867b1d860a0c01982f9007a1afc35d84850e5d00f62ff85f9043500ce00181f50d9a))) (q (ReplayFast.packedGroup 6 0xadc7f2824719ea2ad402d805700ea122c5c38777033d009e21f804a803701b4009804f009a00ec01a869b00360072012c0b50492019c12f805b1575006e02980170d861a042d6806703ea3eb41878579059a0adc7f2805b048d006605280368027000c340850100ce01b45ed8051107a174461580470c5604cc22a868108fa0e0c2c780af04d1002e1408026801315d47d64003809e004c02680090016132c28080ab15ca014c170835306360154010816b03be01f42a680030fa21f6c3cd8743094e3ae40a0811b05b5002e00c800b17b601b200cc00b002600645de809480331a04024802f0ded004e00d803e8013013c009804d00121a04030802104d601541e28183007a1dec0548cbd181d002602680130012006402a826b00420a94053831b0916071c6078ae504cd00660098009008a02740214009802607bc022845504d20064004804280330114009805f00aa00d400c869b00b500661248013005607bc22a826900b22b94121823f1dae05540f58bd3003216c40128097006d017e0268013033a09ac01082a510d20c6a02cc2e106a5004e009824900b2017c124801300b2025202fc257123501661688dd68083021415b403d8d0e400a016c57516e5007e3618062800f001c02140018c26000400f8617007a3a44016804100e500b602c8617007a00b400080450d86396400240598c2e00f4000804305ae011601a8697036d010616081488073022c04a402d812a00043098617007a007c74882c1188d006e34f8034800300040214003894a1f3c2a64001805a000430b8e96800300040168017011a06dc3098617007a18640018039003607d404a401b8aea184c2d4801b0d86003402280a3030e01040e380b30df50116361857511f500e602980390be6166c01d8441008a02bc36185750cea00ec1b4800d00a6115401a8033099a117c50587d116c501161b486c3001a014c03f83810066133422f8a0b0fa2011437986f5026e02ca022c00d0e3a06d42a9804b009900e600d86c30aea00342d18045015e0e0c1c08039030d01163618575001a19d40c38455008a00e602080b3013d006e2ba85f5077e064c4d385a10c820d544f38e59015e03041234003811a06dc30b803d0d860004014802d002e15d430980390bea16842c8871d000602542fa85750d861684040800d003600ec02c86fb15ca2a7c205805f008e44c4108405980a60ae4756838b00660804266807d1cd21e1a00dc3871d5a006a01cc03f011a06dc30b803d0d860004014802d002e15d400680530c26016400385f3079200cc1b48591099a117c38e87bf009a1e2401c82b901121bea02cc001010e00fc04681b70c2e00f4361802d002e15d4309803b00b2025403289bb00f73ab41c580a280cb026c03d800d0a161424376845503a2017c1c19131015a0ab42db80b102a6019202cc055005215d4006803300b201e403b89c30816028a02cc053099a110430c804d03be024c17980590c722c340da40598c32012c14f81bf05760162049c1df099a11040498ab30c72012c1508552812713343fd88010e7e1cf485781a3036a00c2000c08d036e07f40008066812317cc01d408d8dfe01b2044c5a30b42102c82180b2810315d42fa90d480df012404d406180c2024a02cc619046100be3638094805b15f400f400b85a20252000c0010d961b0c8084001816a002c000804f060a013472c864101b6014c18b83150c26003430a801717e60234037845500aa00ec019803500fa13345c18b1105c61f42000c001009e007e30a8016800b1c6c20b4001816a07bc587800b0d06184c0068bf301221154000871d000a024c13b8349207209044288ea91dfa02f438b806f06c600bc65b802d00b2165c07d84cb0112013c01a803300a600ec69a8b62800b002c05a861300021c740488bf308aa1a0c00283c9070e0da473b84cb009e0134010803300fa014c22f8a6d16e1001600580b50c26000438e81ef01222fcc22a800d0aea2c3c04085cd000a1c5c28c8d2b04820924027804d00aa008401980530076007c26687af1705001605a861300162fcc2ba81ef001a0204000871d01222c3c34186330c86190400285b9047e091c060802f042a1bec265804f009a015401a8053162200ea040c4550d0607bc2d08359153e020437d820b048100062ba8bf30d06000438987110b4216e47e840098af207bc13b8efd05b20022005c00b202102d60278028801315d4004405f8c82017a028c30f00a1026e363809a8167128428740b189420442056c4a107d502ae27b80ac80bb0c1402e40a38cfe11b2050c04f0129027e33f82c680bf017c08e409d8bf60ad204dc67f16ad026626689c680ff1a1403f40978e36118a048c683154102362ba8116811719fc3714027804e17ec0c981070ba605e408a8c4a8007000c5da40878006096a03ec003065901de001813080eb000c128407380063c6a036c0031ed501ae0018f2680cf000c76f4065800629fa02dc00301c10166001849680af000c15140558006238a029c00313090136001893e8093000c398403f8006245201ec003133100ee0018950806f000c24f4035800625ba019c00312c100a600188fc8043000c463401d8006264a00cc0030c09005e001898c802b000c2ea40138006097448a820f127d0046001892b00170074027800303ea) (q (ReplayFast.packedGroup 4 0x23c01080430012004c1ac8040802701b400680030066014c2668005005a15d403e826314822e0c048400b806600342668a0b00321e6c18781f5001614842b2400b801a2c9416d859e800f01b4027871b007200160278017000e01b40068005000600cc026802d016a002c3e88053099a06d40d1801d002601f46b880308027187c1b889c50025002e0278017000e00540008ad6800f01b4027804d005a16b400380250129001e0368005009e000c01680b5001a00cc00387d100a613340da804d006a01f45ad80270a99001e2d6800d00a6133400b804d141600640098db90132008401d80670452002c02a807503be093c3a387650f42008c01a807d034e1dd43be87c10e7a068c0da80b907361202002c06d009e00ac77c806d02921b0c38d8007000900b6027801b80ce006c04a402b80a2025200dc08300d9006626c8f1880270dc426a4007a262190418840038036001c0278095009e01ac009801b00561b0c0018681003200b40348064805b1a04361802d0aea01ec71f402d8bea0cf4016401980360064015c04f0056025200cc09b00261a043748a3308aa07441c181f7003211f2015c01300de006e0508455000601b4027804d006a006c34d80248037013c036801b0086005c0268003016a1b0c34085ad00ce07d47d6830f0af2) (ReplayFast.packedGroup 3 0x13c03680670022013c00d806d0002001c03340018086013c0008021000a000c03686c30e3a007c6e5806704fa0c1402e8171001d00060278001006600a400b800500aa09940368681000a013c02a800300ee0ae460a8d788003013c014800500aa005c03a8001156d001e00180790cfe013c03b89c308160014003857501450016001806700da010c36180630009001e00188550e3a1b0c18287111bca2a9c3eb4005800609ec3eb819300e1000e027809500da013c0168003009a00942d680428007000c036800d005a02d4027803300ce001c02986c3000a002c3e884cd203a0c3c0fa867f1762)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2227995 : (runProg 6 (evenMask 217) (s2227995,get4 s2227995 0) p2227995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h44 h53 h56 h58 h59 h64 h107 h120
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2227995 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),(R u70 Z1940 70),Z2689⟩,⟨⟨(R u65 Z409 65),(R Z3988 u29 29),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1409,(R (R Z2192 u41 41) u44 44),(R u121 Z2978 121)⟩,⟨⟨Z610,Z4062,Z610,Z610⟩,Z1565,Z2367,Z3241⟩,⟨⟨Z884,Z4140,Z884,Z884⟩,Z1725,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3564⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3879,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1318,(R u71 Z1993 71),(R u56 Z2767 56)⟩,⟨⟨Z457,Z4004,Z457,Z457⟩,Z1426,Z2276,Z3052⟩,⟨⟨(R u6 Z650 6),(R (R Z4080 u29 29) u107 107),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1585,Z2386,Z3297⟩,⟨(R (R Z974 u18 18) u19 19),Z1775,Z2588,Z3644⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3926,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1371 u123 123),(R u56 Z2028 56),Z2849⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,Z1500,Z2324,(R Z3103 u123 123)⟩,⟨⟨(R u7 Z700 7),Z4100,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1626,(R Z2434 u107 107),Z3337⟩,⟨(R u70 Z1095 70),Z1829,Z2639,Z3716⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3962,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1387,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z2931 121)⟩,⟨⟨Z563,Z4042,Z563,Z563⟩,Z1525,Z2342,Z3192⟩,⟨⟨Z746,Z4120,Z746,Z746⟩,(R u65 Z1682 65),Z2473,Z3415⟩,⟨Z1190,(R (R Z1874 u5 5) u33 33),(R u56 Z2660 56),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1295 u18 18) u58 58),(R u70 Z1947 70),(R Z2696 u120 120)⟩,⟨⟨Z421,Z3992,Z421,Z421⟩,Z1413,Z2263,(R u121 Z2982 121)⟩,⟨⟨Z619,Z4066,Z619,Z619⟩,Z1570,Z2372,Z3251⟩,⟨⟨(R Z894 u81 81),Z4146,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1733,Z2568,Z3570⟩⟩,⟨⟨⟨Z188,Z3902,Z188,Z188⟩,Z1322,(R u71 Z2000 71),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z466,Z4012,Z466,Z466⟩,Z1460,(R (R Z2301 u41 41) u61 61),Z3091⟩,⟨⟨(R u70 Z667 70),(R Z4084 u29 29),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1609 u64 64),Z2393,Z3306⟩,⟨Z978,(R Z1797 u107 107),Z2592,Z3656⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3938,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1375,(R Z2060 u120 120),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R Z526 u107 107),Z4030,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1510,Z2328,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z717 71),Z4104,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1634,(R (R Z2456 u44 44) u64 64),Z3353⟩,⟨(R u70 Z1102 70),Z1839,(R Z2645 u123 123),Z3735⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3974,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1391,Z2152,(R u121 Z2939 121)⟩,⟨⟨Z567,Z4048,Z567,Z567⟩,Z1530,Z2348,Z3198⟩,⟨⟨Z755,(R Z4124 u107 107),Z755,Z755⟩,Z1693,Z2482,Z3434⟩,⟨(R Z1212 u120 120),(R (R Z1901 u69 69) u117 117),(R u56 Z2664 56),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3864,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1301,Z1952,(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨Z440,(R Z3996 u107 107),Z440,Z440⟩,Z1417,Z2267,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z628 u69 69),Z4070,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1575,Z2378,(R Z3259 u123 123)⟩,⟨⟨Z931,Z4152,Z931,Z931⟩,Z1743,Z2577,Z3615⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3910,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1353,Z2005,(R Z2805 u120 120)⟩,⟨⟨Z473,Z4016,Z473,Z473⟩,Z1477,Z2306,Z3095⟩,⟨⟨(R u70 Z674 70),Z4090,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1614,Z2411,(R Z3315 u120 120)⟩,⟨Z985,Z1812,Z2621,Z3670⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3946,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1379,(R u121 Z2096 121),(R u56 Z2869 56)⟩,⟨⟨(R Z551 u44 44),(R Z4034 u29 29),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1514,Z2332,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4110,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1638,(R (R Z2460 u44 44) u64 64),Z3376⟩,⟨(R u71 Z1144 71),Z1847,Z2650,Z3759⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3980,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1395,Z2160,(R u121 Z2943 121)⟩,⟨⟨Z574,Z4052,Z574,Z574⟩,Z1534,Z2358,Z3204⟩,⟨⟨Z771,(R Z4130 u107 107),Z771,Z771⟩,Z1710,Z2486,Z3445⟩,⟨(R u121 Z1249 121),(R u6 Z1912 6),Z2675,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1309,(R u7 Z1976 7),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z450,Z4000,Z450,Z450⟩,Z1421,(R Z2271 u107 107),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u6 Z638 6),Z4076,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1581,Z2382,Z3291⟩,⟨⟨(R Z947 u81 81),Z4165,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1754,Z2581,Z3619⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3918,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1360,(R u56 Z2019 56),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z4020,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1481,Z2315,(R Z3099 u123 123)⟩,⟨⟨Z686,Z4094,Z686,Z686⟩,Z1620,Z2422,Z3328⟩,⟨Z1000,(R Z1825 u44 44),Z2627,Z3710⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3954,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1383,(R u121 Z2109 121),(R u56 Z2882 56)⟩,⟨⟨Z557,(R Z4038 u107 107),Z557,Z557⟩,Z1519,Z2336,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4114,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1675 65),Z2466,Z3384⟩,⟨(R u71 Z1156 71),Z1851,(R u56 Z2654 56),Z3763⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3984,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1405,Z2166,(R u121 Z2974 121)⟩,⟨⟨Z578,Z4056,Z578,Z578⟩,Z1561,Z2362,Z3208⟩,⟨⟨Z787,Z4134,Z787,Z787⟩,Z1720,(R u121 Z2528 121),Z3510⟩,⟨(R u121 Z1261 121),(R u6 Z1924 6),Z2682,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1941 70),Z2693⟩,⟨⟨(R u65 Z411 65),Z3989,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1410,Z2260,(R u121 Z2979 121)⟩,⟨⟨Z613,(R Z4063 u29 29),Z613,Z613⟩,Z1566,Z2368,Z3245⟩,⟨⟨Z886,Z4141,Z886,Z886⟩,Z1727,(R (R Z2564 u18 18) u49 49),Z3566⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3881,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1319,(R u71 Z1994 71),Z2796⟩,⟨⟨Z459,Z4009,Z459,Z459⟩,Z1427,Z2278,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z4081 u29 29),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1586,Z2387,Z3300⟩,⟨(R (R Z975 u18 18) u19 19),Z1778,Z2589,Z3645⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3928,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1372 u123 123),Z2033,Z2850⟩,⟨⟨(R Z522 u107 107),Z4025,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R Z1505 u22 22) u29 29),Z2325,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z704 7),Z4101,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1628,Z2435,Z3339⟩,⟨(R u70 Z1097 70),Z1833,(R Z2641 u123 123),Z3719⟩⟩,⟨⟨⟨Z315,Z3964,Z315,Z315⟩,Z1388,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z2932 121)⟩,⟨⟨Z564,Z4045,Z564,Z564⟩,Z1526,Z2343,Z3195⟩,⟨⟨Z749,Z4121,Z749,Z749⟩,(R u65 Z1684 65),Z2475,Z3417⟩,⟨Z1191,Z1880,Z2661,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3861,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1296,(R u70 Z1949 70),(R Z2698 u120 120)⟩,⟨⟨Z433,Z3993,Z433,Z433⟩,Z1414,Z2264,Z2998⟩,⟨⟨Z622,(R Z4067 u107 107),Z622,Z622⟩,Z1571,Z2374,Z3253⟩,⟨⟨(R Z895 u81 81),Z4147,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1736,Z2570,Z3575⟩⟩,⟨⟨⟨Z189,Z3904,Z189,Z189⟩,(R (R Z1343 u19 19) u25 25),(R u71 Z2002 71),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z468,Z4013,Z468,Z468⟩,Z1466,Z2303,Z3092⟩,⟨⟨(R u70 Z668 70),(R Z4087 u29 29),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1610 u64 64),Z2394,Z3309⟩,⟨Z979,(R Z1798 u107 107),Z2593,Z3658⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3941,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1376,(R Z2061 u120 120),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z527,Z4031,Z527,Z527⟩,Z1511,Z2329,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z720 71),Z4105,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1635,(R Z2457 u44 44),Z3372⟩,⟨(R u70 Z1103 70),Z1840,(R Z2646 u123 123),Z3746⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1392,Z2154,(R u121 Z2940 121)⟩,⟨⟨Z568,(R Z4049 u29 29),Z568,Z568⟩,Z1531,Z2351,Z3199⟩,⟨⟨Z758,(R Z4125 u107 107),Z758,Z758⟩,Z1704,Z2483,Z3436⟩,⟨(R Z1213 u120 120),(R (R Z1902 u69 69) u117 117),(R u56 Z2665 56),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1303,Z1958,Z2753⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3997,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1418,Z2268,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R Z630 u69 69),Z4071,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1576,Z2379,(R Z3260 u123 123)⟩,⟨⟨Z933,Z4155,Z933,Z933⟩,Z1744,Z2578,Z3616⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R Z3912 u29 29),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1354,Z2011,Z2806⟩,⟨⟨Z474,Z4017,Z474,Z474⟩,(R Z1478 u85 85),Z2309,Z3096⟩,⟨⟨(R u70 Z676 70),Z4091,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1617,Z2412,(R Z3316 u120 120)⟩,⟨Z986,(R Z1820 u44 44),Z2623,Z3689⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3948,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1380,(R u121 Z2098 121),(R u56 Z2871 56)⟩,⟨⟨(R Z552 u44 44),Z4035,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1516,Z2333,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4111,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1639,(R (R Z2461 u44 44) u64 64),Z3378⟩,⟨(R u71 Z1146 71),Z1848,Z2651,Z3760⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3981,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1402,Z2161,(R u121 Z2944 121)⟩,⟨⟨Z575,(R Z4053 u107 107),Z575,Z575⟩,Z1540,Z2359,Z3205⟩,⟨⟨Z772,(R Z4131 u107 107),Z772,Z772⟩,(R (R Z1715 u2 2) u33 33),Z2487,Z3472⟩,⟨(R u121 Z1252 121),(R u6 Z1918 6),Z2676,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1312,(R u7 Z1978 7),(R u53 Z2758 53)⟩,⟨⟨Z451,Z4001,Z451,Z451⟩,Z1422,(R Z2272 u107 107),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u6 Z641 6),(R Z4077 u29 29),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1582,Z2383,Z3293⟩,⟨⟨(R Z950 u81 81),Z4166,(R Z950 u81 81),(R Z950 u81 81)⟩,(R (R Z1769 u3 3) u33 33),Z2583,Z3620⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3920 u107 107),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1362,Z2022,(R u56 Z2811 56)⟩,⟨⟨Z501,Z4021,Z501,Z501⟩,Z1493,Z2317,(R Z3100 u123 123)⟩,⟨⟨(R u7 Z688 7),Z4095,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1622,Z2424,Z3331⟩,⟨Z1001,Z1826,Z2630,Z3712⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3956,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1384,Z2117,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z560,Z4039,Z560,Z560⟩,Z1520,Z2337,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z735,Z4115,Z735,Z735⟩,(R u65 Z1676 65),Z2467,Z3385⟩,⟨(R Z1158 u85 85),Z1852,Z2656,Z3764⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3985,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1406,Z2167,(R u121 Z2975 121)⟩,⟨⟨Z579,Z4057,Z579,Z579⟩,Z1562,Z2363,Z3209⟩,⟨⟨Z789,Z4137,Z789,Z789⟩,Z1721,(R (R Z2537 u81 81) u117 117),Z3512⟩,⟨(R Z1263 u81 81),(R u6 Z1925 6),Z2683,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),(R u70 Z1944 70),(R Z2694 u120 120)⟩,⟨⟨(R u65 Z412 65),Z3990,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1411,Z2261,(R u121 Z2980 121)⟩,⟨⟨Z616,Z4064,Z616,Z616⟩,Z1567,Z2369,Z3246⟩,⟨⟨Z889,Z4144,Z889,Z889⟩,Z1730,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3568⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3898,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1320,(R u71 Z1997 71),Z2797⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,Z1455,(R (R Z2297 u41 41) u61 61),Z3089⟩,⟨⟨(R u70 Z661 70),(R Z4082 u29 29),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1587,Z2388,Z3302⟩,⟨(R Z976 u19 19),Z1784,Z2590,Z3653⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3934,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1373 u123 123),Z2042,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R Z524 u107 107),Z4026,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1508,Z2326,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z706 7),Z4102,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1629,Z2437,Z3351⟩,⟨(R u70 Z1099 70),Z1835,(R Z2642 u123 123),Z3722⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3966,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1389,(R (R Z2143 u44 44) u58 58),(R u121 Z2933 121)⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,Z1528,Z2345,Z3196⟩,⟨⟨Z751,Z4122,Z751,Z751⟩,(R u65 Z1685 65),Z2477,Z3424⟩,⟨Z1194,Z1883,Z2662,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3862,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1297,(R u70 Z1950 70),(R Z2699 u120 120)⟩,⟨⟨Z434,Z3994,Z434,Z434⟩,Z1415,Z2265,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z625,Z4068,Z625,Z625⟩,Z1572,Z2376,Z3257⟩,⟨⟨(R Z896 u81 81),Z4150,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1741,Z2571,Z3603⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,Z1349,(R u71 Z2003 71),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z469,Z4014,Z469,Z469⟩,(R Z1475 u85 85),Z2304,Z3093⟩,⟨⟨(R u70 Z670 70),(R Z4088 u29 29),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1612 u64 64),Z2395,(R Z3312 u120 120)⟩,⟨Z980,Z1799,Z2594,Z3660⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3942,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1377,(R Z2062 u120 120),(R u56 Z2863 56)⟩,⟨⟨Z528,Z4032,Z528,Z528⟩,Z1512,Z2330,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z721 71),Z4106,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1636,(R (R Z2458 u44 44) u64 64),Z3373⟩,⟨(R Z1105 u85 85),Z1841,Z2647,Z3756⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3978,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1393,Z2156,(R u121 Z2941 121)⟩,⟨⟨Z569,Z4050,Z569,Z569⟩,Z1532,Z2356,Z3200⟩,⟨⟨Z760,(R Z4126 u107 107),Z760,Z760⟩,Z1705,Z2484,Z3437⟩,⟨(R Z1214 u120 120),(R (R Z1904 u69 69) u117 117),(R u56 Z2666 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1306,(R u7 Z1967 7),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3998,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1419,Z2269,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R Z631 u69 69),Z4074,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1578,Z2380,(R Z3262 u123 123)⟩,⟨⟨Z942,Z4156,Z942,Z942⟩,Z1745,Z2579,Z3617⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3914,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1356,Z2016,(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨Z480,(R Z4018 u29 29),Z480,Z480⟩,(R Z1479 u85 85),Z2310,Z3097⟩,⟨⟨(R u70 Z677 70),(R Z4092 u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1618,Z2416,Z3318⟩,⟨Z998,(R Z1823 u44 44),Z2624,Z3707⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3950,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1381,(R u121 Z2100 121),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4036,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1517,Z2334,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4112,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1670 65),Z2462,Z3380⟩,⟨(R u71 Z1153 71),Z1849,(R u56 Z2652 56),Z3761⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3982,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1403,Z2164,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z576,Z4054,Z576,Z576⟩,Z1541,Z2360,Z3206⟩,⟨⟨Z784,Z4132,Z784,Z784⟩,(R (R Z1716 u2 2) u33 33),(R u121 Z2516 121),Z3508⟩,⟨(R u121 Z1255 121),(R u6 Z1920 6),Z2677,Z3823⟩⟩⟩,⟨⟨⟨⟨Z141,Z3877,Z141,Z141⟩,Z1316,(R u71 Z1988 71),(R u56 Z2764 56)⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,Z1423,(R Z2273 u107 107),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u6 Z644 6),(R Z4078 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1583,Z2384,Z3294⟩,⟨⟨Z951,Z4167,Z951,Z951⟩,(R (R Z1772 u3 3) u33 33),Z2584,Z3632⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3922,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1365,(R u56 Z2023 56),(R u56 Z2812 56)⟩,⟨⟨Z503,(R Z4022 u107 107),Z503,Z503⟩,Z1494,Z2318,(R Z3101 u123 123)⟩,⟨⟨(R u7 Z694 7),Z4096,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1623,(R Z2430 u107 107),Z3333⟩,⟨Z1002,Z1827,Z2633,Z3713⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3958,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1385,Z2135,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z561,Z4040,Z561,Z561⟩,Z1522,Z2339,Z3187⟩,⟨⟨Z739,Z4116,Z739,Z739⟩,(R u65 Z1679 65),Z2468,Z3386⟩,⟨Z1163,(R u53 Z1860 53),(R u56 Z2658 56),Z3775⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3986,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1407,Z2168,(R u121 Z2976 121)⟩,⟨⟨Z580,Z4060,Z580,Z580⟩,Z1563,Z2365,Z3210⟩,⟨⟨Z791,Z4138,Z791,Z791⟩,Z1722,Z2541,Z3514⟩,⟨Z1269,(R u70 Z1935 70),Z2687,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),(R u70 Z1946 70),(R Z2695 u120 120)⟩,⟨⟨Z417,Z3991,Z417,Z417⟩,Z1412,Z2262,(R u121 Z2981 121)⟩,⟨⟨Z618,Z4065,Z618,Z618⟩,Z1569,Z2371,Z3247⟩,⟨⟨(R Z892 u81 81),Z4145,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1731,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3569⟩⟩,⟨⟨⟨Z187,Z3901,Z187,Z187⟩,Z1321,(R u71 Z1999 71),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z463,Z4011,Z463,Z463⟩,Z1457,(R (R Z2299 u41 41) u61 61),Z3090⟩,⟨⟨(R u70 Z664 70),(R Z4083 u29 29),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1598,Z2389,Z3303⟩,⟨(R Z977 u18 18),(R Z1794 u107 107),Z2591,Z3654⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3936,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1374 u123 123),Z2048,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R Z525 u107 107),Z4029,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1509,Z2327,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z714 71),(R Z4103 u107 107),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1632,Z2444,Z3352⟩,⟨(R u70 Z1100 70),Z1837,(R Z2644 u123 123),Z3733⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3968,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1390,Z2145,(R u121 Z2934 121)⟩,⟨⟨Z566,Z4047,Z566,Z566⟩,Z1529,Z2346,Z3197⟩,⟨⟨Z752,(R Z4123 u107 107),Z752,Z752⟩,Z1687,Z2480,Z3433⟩,⟨Z1200,Z1889,Z2663,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3863,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1298,(R u70 Z1951 70),(R u53 Z2703 53)⟩,⟨⟨Z437,(R Z3995 u107 107),Z437,Z437⟩,Z1416,Z2266,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z627 u69 69),Z4069,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1573,Z2377,(R Z3258 u123 123)⟩,⟨⟨Z929,Z4151,Z929,Z929⟩,Z1742,Z2573,Z3613⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3908,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1350,(R u71 Z2004 71),(R Z2804 u117 117)⟩,⟨⟨Z472,Z4015,Z472,Z472⟩,(R Z1476 u85 85),Z2305,Z3094⟩,⟨⟨(R u70 Z673 70),(R Z4089 u29 29),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1613 u64 64),Z2410,(R Z3314 u120 120)⟩,⟨Z981,Z1802,(R (R Z2617 u19 19) u49 49),Z3661⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3944,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1378,(R Z2063 u120 120),(R u56 Z2865 56)⟩,⟨⟨(R Z550 u44 44),Z4033,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1513,Z2331,Z3158⟩,⟨⟨(R u71 Z723 71),Z4107,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1637,(R Z2459 u64 64),Z3375⟩,⟨(R u71 Z1142 71),Z1846,(R u56 Z2648 56),Z3758⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3979,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1394,Z2158,(R u121 Z2942 121)⟩,⟨⟨Z570,Z4051,Z570,Z570⟩,Z1533,Z2357,Z3203⟩,⟨⟨Z761,(R Z4129 u107 107),Z761,Z761⟩,Z1707,Z2485,Z3439⟩,⟨(R u121 Z1246 121),Z1905,Z2667,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1307,(R u7 Z1968 7),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z448,Z3999,Z448,Z448⟩,Z1420,(R Z2270 u107 107),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u6 Z635 6),Z4075,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1579,Z2381,(R Z3263 u123 123)⟩,⟨⟨(R Z945 u81 81),Z4157,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1746,Z2580,Z3618⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3916,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1359,(R u56 Z2017 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z484,Z4019,Z484,Z484⟩,(R Z1480 u85 85),Z2311,Z3098⟩,⟨⟨(R u70 Z679 70),Z4093,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1619,Z2418,Z3320⟩,⟨Z999,(R Z1824 u44 44),Z2626,Z3708⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3952 u29 29),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1382,(R u121 Z2107 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z556,Z4037,Z556,Z556⟩,Z1518,Z2335,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),(R Z4113 u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1673 65),Z2464,Z3382⟩,⟨(R u71 Z1155 71),Z1850,(R u56 Z2653 56),Z3762⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3983,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1404,Z2165,(R u121 Z2973 121)⟩,⟨⟨Z577,Z4055,Z577,Z577⟩,Z1544,Z2361,Z3207⟩,⟨⟨Z786,Z4133,Z786,Z786⟩,(R (R Z1718 u2 2) u33 33),(R u121 Z2522 121),Z3509⟩,⟨(R u121 Z1258 121),(R u6 Z1923 6),Z2681,Z3826⟩⟩⟩,⟨⟨⟨⟨Z161,Z3878,Z161,Z161⟩,Z1317,(R u71 Z1991 71),(R u56 Z2765 56)⟩,⟨⟨Z454,Z4003,Z454,Z454⟩,Z1425,(R Z2274 u107 107),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u6 Z648 6),(R Z4079 u29 29),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1584,Z2385,Z3296⟩,⟨(R (R Z973 u18 18) u19 19),Z1773,Z2586,Z3641⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3924,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1370 u123 123),(R u56 Z2025 56),(R u53 Z2817 53)⟩,⟨⟨Z506,Z4023,Z506,Z506⟩,Z1497,Z2323,(R Z3102 u123 123)⟩,⟨⟨(R u7 Z697 7),Z4099,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1625,(R Z2433 u107 107),Z3335⟩,⟨Z1003,Z1828,Z2636,Z3715⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3960 u107 107),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1386,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z562,Z4041,Z562,Z562⟩,Z1523,Z2341,Z3188⟩,⟨⟨Z745,Z4117,Z745,Z745⟩,(R u65 Z1681 65),Z2469,Z3390⟩,⟨(R u56 Z1181 56),(R u53 Z1866 53),(R u56 Z2659 56),Z3776⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z3987 u29 29),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1408,Z2169,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4061,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1564,Z2366,Z3211⟩,⟨⟨Z882,Z4139,Z882,Z882⟩,Z1724,(R (R Z2562 u49 49) u58 58),Z3515⟩,⟨(R (R Z1290 u18 18) u25 25),(R u70 Z1938 70),Z2688,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2227995 ok2227995)
