import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2437917 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 62129722712165) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 3227927) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311925) (lf 102264782405656) (lf 68723839311925) (lf 68723839311925)) (lf 12544182333624451366932)) (node (node (lf 1695879) (lf 140203773485263) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 3342661) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 35738356260913) (lf 16107044948) (lf 35738356260913) (lf 35738356260913)) (lf 68725718556701)) (node (node (lf 1253401) (lf 16443547829) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 3408241) (lf 3691421747) (lf 3691421747)) (lf 56630687948871) (lf 141302345490593)) (node (node (lf 1302559) (lf 141304358953183) (lf 1302559) (lf 1302559)) (node (lf 135802505322647) (lf 1187847) (lf 135802505322647) (lf 135802505322647)) (lf 15906480331) (lf 57731273482311))) (node (node (node (lf 1089541) (lf 132507057873125) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 3178789) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472885) (lf 12080300084) (lf 139101174472885) (lf 139101174472885)) (lf 6510288983)) (node (node (lf 5570207763) (lf 13577312605488510992432) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 3391829) (lf 11611234469) (lf 11611234469)) (node (lf 106115691323553) (lf 138553095848026) (lf 106115691323553) (lf 106115691323553)) (lf 53332690034767)) (node (node (lf 119307280490633) (lf 139654554501302) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388627) (lf 3416479) (lf 12282388627) (lf 12282388627)) (lf 15637995657) (lf 6778806339)) (node (node (lf 10671579287) (lf 141304358904033) (lf 10671579287) (lf 10671579287)) (node (lf 4362543157) (lf 14630469639) (lf 4362543157) (lf 4362543157)) (lf 7449731143) (lf 131407143297191))) (node (node (node (lf 1630343) (lf 9298240007368016167116) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 3277107) (lf 11208532105) (lf 11208532105)) (node (lf 34638576148527) (lf 126456051843126) (lf 34638576148527) (lf 34638576148527)) (lf 104576584825608357357961242)) (node (node (lf 1220629) (lf 132507057660081) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 3277149) (lf 4228243499) (lf 4228243499)) (node (lf 1597507) (lf 139653412798566) (lf 1597507) (lf 1597507)) (lf 140202833862875)) (node (node (lf 102814874558611) (lf 8255135803) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 1089553) (lf 103915996995733) (lf 103915996995733)) (lf 50033081294923) (lf 8634112179769926238370)) (node (node (lf 123705863954589) (lf 3227907) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064487979) (lf 10200743953) (lf 33539064487979) (lf 33539064487979)) (lf 12396644407632502292496) (lf 15638257893))) (node (node (node (lf 1679493) (lf 69826438324271) (lf 1679493) (lf 1679493)) (node (lf 1044936280432214152) (lf 3440955) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 140200686117023) (lf 12885590080) (lf 140200686117023) (lf 140200686117023)) (lf 999919527894007962)) (node (node (lf 1237015) (lf 811059) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 3408231) (lf 1450033) (lf 1450033)) (lf 15235342531) (lf 53332555800657)) (node (node (lf 4093911069) (lf 139104664395965) (lf 4093911069) (lf 4093911069)) (node (lf 31339772796951) (lf 14630821978) (lf 31339772796951) (lf 31339772796951)) (lf 981897982156300482) (lf 125909316706469)) (node (node (lf 6644080675) (lf 3293453) (lf 6644080675) (lf 6644080675)) (node (lf 855787295844221098) (lf 15033171985) (lf 855787295844221098) (lf 855787295844221098)) (lf 5704933395) (lf 109412288176132714901618730)))) (node (node (node (node (lf 548883) (lf 68726792478821) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 3375385) (lf 12148056227) (lf 12148056227)) (node (lf 95507501207548606221221916) (lf 119856968712216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 52232775721031)) (node (node (lf 927837191354318982) (lf 9372026984762366017742) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 3342663) (lf 1417261) (lf 1417261)) (node (lf 35738222010401) (lf 15033172054) (lf 35738222010401) (lf 35738222010401)) (lf 123709890977949)) (node (node (lf 31338296188949) (lf 974951) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959873587) (lf 3359091) (lf 3959873587) (lf 3959873587)) (lf 15503777987) (lf 141302345474209)) (node (node (lf 6375612447) (lf 141304358756543) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925142) (lf 12080021511) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738501) (lf 108203214782563847118798918))) (node (node (node (lf 565253) (lf 139104127639781) (lf 565253) (lf 565253)) (node (lf 12282290339) (lf 3162407) (lf 12282290339) (lf 12282290339)) (node (lf 139100905971869) (lf 126455917625396) (lf 139100905971869) (lf 139100905971869)) (lf 53332287332377)) (node (node (lf 5570256915) (lf 141303419363565) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 3359063) (lf 12685025453) (lf 12685025453)) (node (lf 106115557171361) (lf 128657893703776) (lf 106115557171361) (lf 106115557171361)) (lf 53332690001951)) (node (node (lf 7969822190145161576596) (lf 7919566904) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 3539325) (lf 1482805) (lf 1482805)) (lf 15638143173) (lf 6913024035)) (node (node (lf 14966579351) (lf 141304224686273) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719541) (lf 15301640199) (lf 106115288719541) (lf 106115288719541)) (lf 14966989007) (lf 8781695141208057757862))) (node (node (node (lf 368657) (lf 9298226494919463764140) (lf 368657) (lf 368657)) (node (lf 15637815463) (lf 3506485) (lf 15637815463) (lf 15637815463)) (node (lf 69823216705567) (lf 139650191573046) (lf 69823216705567) (lf 69823216705567)) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 8892402629997261095088) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 3342687) (lf 7449600047) (lf 7449600047)) (node (lf 5033746499) (lf 138554572243056) (lf 5033746499) (lf 5033746499)) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 1711436586065690684) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 12080021509) (lf 101716973625493) (lf 101716973625493)) (lf 12175256455500821782594) (lf 59930162520133)) (node (node (lf 106113677893785) (lf 3350935) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178124558541550665754) (lf 12214255633) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15101206735) (lf 16175145189))) (node (node (node (lf 918828892453732484) (lf 132507192090855) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 3309887) (lf 58827831861283) (lf 58827831861283)) (node (lf 140200551866543) (lf 125357211287616) (lf 140200551866543) (lf 140200551866543)) (lf 53332555816989)) (node (node (lf 47832447049751) (lf 2007267) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702701) (lf 3228009) (lf 11879702701) (lf 11879702701)) (lf 1613893) (lf 12986944728738600452128)) (node (node (lf 6241624093) (lf 1153060609204125884) (lf 6241624093) (lf 6241624093)) (node (lf 93696104730989123407855654) (lf 15301910628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5167996997) (lf 134706081079493)) (node (node (lf 6644129827) (lf 3244303) (lf 6644129827) (lf 6644129827)) (node (lf 855786745484361882) (lf 15435874321) (lf 855786745484361882) (lf 855786745484361882)) (lf 6107586627) (lf 130307900334251)))) (node (node (node (node (lf 1597573) (lf 68727060930661) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 3195163) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472891) (lf 128653061865496) (lf 139101174472891) (lf 139101174472891)) (lf 103367511432038939215151126)) (node (node (lf 663569) (lf 9372026984762097385646) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 3260747) (lf 7315234859) (lf 7315234859)) (node (lf 11806208975238779502624) (lf 16107044950) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 139103322218653)) (node (node (lf 88520954929301) (lf 8523800663) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840787) (lf 3506547) (lf 3959840787) (lf 3959840787)) (lf 14027382981) (lf 8302034753247350751392)) (node (node (lf 4228112407) (lf 1153061708850118878) (lf 4228112407) (lf 4228112407)) (node (lf 1515577) (lf 12482723847) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 131407277777123))) (node (node (node (lf 1613957) (lf 139104127639725) (lf 1613957) (lf 1613957)) (node (lf 15503646887) (lf 3162411) (lf 15503646887) (lf 15503646887)) (node (lf 9298023808193998979228) (lf 139650057355316) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15101272217)) (node (node (lf 12013707411) (lf 132507192074449) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 3490135) (lf 15906349229) (lf 15906349229)) (node (lf 141300197728417) (lf 126459138850916) (lf 141300197728417) (lf 141300197728417)) (lf 69825364451415)) (node (node (lf 1269787) (lf 8389615723) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 3441023) (lf 33538661834773) (lf 33538661834773)) (lf 15638077577) (lf 15772459235)) (node (node (lf 53330676293663) (lf 1157564759124345024) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719513) (lf 15704342535) (lf 106115288719513) (lf 106115288719513)) (lf 16040714443) (lf 1908841))) (node (node (node (lf 630813) (lf 69826572574827) (lf 630813) (lf 630813)) (node (lf 11879620745) (lf 3424567) (lf 11879620745) (lf 11879620745)) (node (lf 106115691405495) (lf 119859250413626) (lf 106115691405495) (lf 106115691405495)) (lf 122610245066955)) (node (node (lf 86321931657363) (lf 1007735) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 3473761) (lf 16040468655) (lf 16040468655)) (lf 6644392003) (lf 1144037465621479582)) (node (node (lf 981871590655615122) (lf 141304224719085) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002857885867424759972) (lf 12482723845) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 129206509478091) (lf 13134568226422340206660)) (node (node (lf 7084274890716363292816) (lf 3514795) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105016045559963) (lf 12885426193) (lf 105016045559963) (lf 105016045559963)) (lf 16174948557) (lf 1925227))) (node (node (node (lf 253959) (lf 140203907735783) (lf 253959) (lf 253959)) (node (lf 129204361732267) (lf 3440961) (lf 129204361732267) (lf 129204361732267)) (node (lf 7084410014100092207262) (lf 138551351017536) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 68725718605901)) (node (node (lf 100615582834835) (lf 2023635) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686383) (lf 3457387) (lf 16174686383) (lf 16174686383)) (lf 11953940561512599404548) (lf 123710025212113)) (node (node (lf 14832345243) (lf 69826438225983) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091763) (lf 15704563818) (lf 105015777091763) (lf 105015777091763)) (lf 6241787981) (lf 9003074085041039229124)) (node (node (lf 11476983971) (lf 3490067) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311931) (lf 16107044881) (lf 68723839311931) (lf 68723839311931)) (lf 119860928987282) (lf 131407411765419)))) (node (node (node (node (lf 1335443) (lf 68727060930605) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 3178785) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021037) (lf 100067638165556) (lf 139100906021037) (lf 139100906021037)) (lf 1777753)) (node (node (lf 1712273) (lf 62129856913489) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 3211601) (lf 4094009381) (lf 4094009381)) (node (lf 106115691421857) (lf 125358956118106) (lf 106115691421857) (lf 106115691421857)) (lf 1135028616763637916)) (node (node (lf 101715631349911) (lf 7986667575) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 3187075) (lf 12148170915) (lf 12148170915)) (lf 15638077639) (lf 9445746396616225063072)) (node (node (lf 10805829787) (lf 1148553160883421374) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558553) (lf 688135) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 131407143526599))) (node (node (node (lf 581639) (lf 139104396091597) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 3178801) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956091) (lf 12214517814) (lf 69823350956091) (lf 69823350956091)) (lf 51133398278171)) (node (node (lf 14161207443) (lf 132507191877809) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 3359067) (lf 3288719399) (lf 3288719399)) (node (lf 9445602264933595545760) (lf 139653278580836) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 69825364418639)) (node (node (lf 10404368998033204142098) (lf 8523833435) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 1089543) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1044953874094915720) (lf 15504007363)) (node (node (lf 87045020344130017658339344) (lf 3162371) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12416622745) (lf 16912449543) (lf 12416622745) (lf 12416622745)) (lf 8781650092566125297862) (lf 7584161893))) (node (node (node (lf 1417361) (lf 69826572574767) (lf 1417361) (lf 1417361)) (node (lf 1044936280432230564) (lf 3178809) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 106115691372719) (lf 128655343566906) (lf 106115691372719) (lf 106115691372719)) (lf 999920078253867210)) (node (node (lf 6641530511650192507012) (lf 1007715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 3391845) (lf 12819226791) (lf 12819226791)) (lf 14161584323) (lf 53332690051161)) (node (node (lf 2214830107) (lf 141304224653501) (lf 2214830107) (lf 2214830107)) (node (lf 9002857885867424645268) (lf 688133) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 120410416439491) (lf 130307766132963)) (node (node (lf 8265006124671490523280) (lf 3178765) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 105015911276715) (lf 704529) (lf 105015911276715) (lf 105015911276715)) (lf 1728595) (lf 109412288176133265261609002))) (node (node (node (lf 1433745) (lf 140203907735727) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 3178821) (lf 102816082649251) (lf 102816082649251)) (node (lf 9371810785588483047582) (lf 15033172052) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 53332555767837)) (node (node (lf 711652314142883974) (lf 1728691) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607917) (lf 3285391) (lf 132504104607917) (lf 132504104607917)) (lf 15369609413) (lf 141302345490649)) (node (node (lf 12684861589) (lf 14093884496544365527102) (lf 12684861589) (lf 12684861589)) (node (lf 105015642841239) (lf 16912523388) (lf 105015642841239) (lf 105015642841239)) (lf 7315628109) (lf 9003074083391570215076)) (node (node (lf 15235113123) (lf 3277077) (lf 15235113123) (lf 15235113123)) (node (lf 68723570860077) (lf 17046683665) (lf 68723570860077) (lf 68723570860077)) (lf 51133264076821) (lf 1071986469458493610))))) (node (node (node (node (node (lf 155655) (lf 68727060930667) (lf 155655) (lf 155655)) (node (lf 10773132750418740527108) (lf 3277079) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 68723839311901) (lf 105563317338136) (lf 68723839311901) (lf 68723839311901)) (lf 52232775721043)) (node (node (lf 1433759) (lf 140203773485231) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 3162439) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 35738356228145) (lf 16912449620) (lf 35738356228145) (lf 35738356228145)) (lf 105180088500219139439820828)) (node (node (lf 18143619768341) (lf 138554908639412) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 3441009) (lf 3959857203) (lf 3959857203)) (lf 12027664488512300269574) (lf 141302345474265)) (node (node (lf 2214846491) (lf 141304358953151) (lf 2214846491) (lf 2214846491)) (node (lf 135801968320663) (lf 1187975) (lf 135801968320663) (lf 135801968320663)) (lf 14027432133) (lf 61029942616135))) (node (node (node (lf 73733) (lf 139104396091627) (lf 73733) (lf 73733)) (node (lf 10846928735012479320070) (lf 3227941) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 139101174472877) (lf 119858847760436) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348761)) (node (node (lf 1812127763) (lf 13577312605488510795824) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 3424597) (lf 12684992683) (lf 12684992683)) (node (lf 141300197744817) (lf 139652607492186) (lf 141300197744817) (lf 141300197744817)) (lf 69825498701915)) (node (node (lf 119309428007061) (lf 7047159865) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824099) (lf 3441021) (lf 12550824099) (lf 12550824099)) (lf 14564335813) (lf 6778806307)) (node (node (lf 12819095707) (lf 141304358904001) (lf 12819095707) (lf 12819095707)) (node (lf 3825639449) (lf 14630838362) (lf 3825639449) (lf 3825639449)) (lf 7449862223) (lf 135805189808295))) (node (node (node (lf 1188959098322862084) (lf 9298240007368016167084) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637733541) (lf 3375413) (lf 15637733541) (lf 15637733541)) (node (lf 34638576148511) (lf 128655075131446) (lf 34638576148511) (lf 34638576148511)) (lf 104576584816600607743361050)) (node (node (lf 46732801122323) (lf 141303419314385) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 3342685) (lf 7449468971) (lf 7449468971)) (node (lf 4765294659) (lf 131957099724906) (lf 4765294659) (lf 4765294659)) (lf 123710025195679)) (node (node (lf 120407060603027) (lf 2072701) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 1187973) (lf 99517816152213) (lf 99517816152213)) (lf 58829979623499) (lf 1876069)) (node (node (lf 106113677910169) (lf 3260675) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576115755) (lf 10201735192) (lf 34638576115755) (lf 34638576115755)) (lf 12396716465226540220432) (lf 16175145191))) (node (node (node (lf 1417373) (lf 69826438291535) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 3522875) (lf 1400875) (lf 1400875)) (node (lf 105015911309487) (lf 12885606464) (lf 105015911309487) (lf 105015911309487)) (lf 1810525)) (node (node (lf 30238247673875) (lf 679987) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446959) (lf 3424615) (lf 62126769446959) (lf 62126769446959)) (lf 14161633475) (lf 53332555800609)) (node (node (lf 6241394717) (lf 139104127525053) (lf 6241394717) (lf 6241394717)) (node (lf 34638441930791) (lf 15033171973) (lf 34638441930791) (lf 34638441930791)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 2886000675) (lf 3326221) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844221082) (lf 15033573472) (lf 855787295844221082) (lf 855787295844221082)) (lf 6107619411) (lf 131407546245323)))) (node (node (node (node (lf 9518817198302440767492) (lf 59930565189677) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369281699) (lf 3408153) (lf 15369281699) (lf 15369281699)) (node (lf 106115557187765) (lf 123155503644696) (lf 106115557187765) (lf 106115557187765)) (lf 48934106488855)) (node (node (lf 139273) (lf 9372026984762366017710) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 3162443) (lf 3288703019) (lf 3288703019)) (node (lf 35737953509409) (lf 15301640278) (lf 35737953509409) (lf 35737953509409)) (lf 139103053766861)) (node (node (lf 48930482233365) (lf 974935) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691405347) (lf 3391859) (lf 3691405347) (lf 3691405347)) (lf 15503843527) (lf 141302345441441)) (node (node (lf 2080595991) (lf 140204310388927) (lf 2080595991) (lf 2080595991)) (node (lf 9076626847213796245654) (lf 12080701492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906480325) (lf 108203214782563847118798886))) (node (node (node (lf 1122437) (lf 130307900350669) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 3211559) (lf 15503515811) (lf 15503515811)) (node (lf 7084401006900703232156) (lf 128654940913716) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 5973385241)) (node (node (lf 82814444134824463330082835) (lf 132507192107217) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 3408215) (lf 15906250925) (lf 15906250925)) (node (lf 141300197728441) (lf 131956428636256) (lf 141300197728441) (lf 141300197728441)) (lf 69825498701903)) (node (node (lf 7969822186296669536392) (lf 64878166081592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286643) (lf 3359103) (lf 33538930286643) (lf 33538930286643)) (lf 14564237449) (lf 7181459523)) (node (node (lf 14966841503) (lf 141304224555201) (lf 14966841503) (lf 14966841503)) (node (lf 12416639157) (lf 15301927012) (lf 12416639157) (lf 12416639157)) (lf 16040730831) (lf 9076843046387410583718))) (node (node (node (lf 630801) (lf 9298240007367613317292) (lf 630801) (lf 630801)) (node (lf 12416508041) (lf 3522869) (lf 12416508041) (lf 12416508041)) (node (lf 69823216672815) (lf 105565599039546) (lf 69823216672815) (lf 69823216672815)) (lf 121510733439179)) (node (node (lf 46732801187861) (lf 9445818464107209818288) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 3375457) (lf 11879702699) (lf 11879702699)) (node (lf 5570617411) (lf 139654083887216) (lf 5570617411) (lf 5570617411)) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 1711436586065559612) (lf 120409073901723) (lf 120409073901723)) (node (lf 134702591025301) (lf 12080685108) (lf 134702591025301) (lf 134702591025301)) (lf 12175328513094859710530) (lf 59930162520101)) (node (node (lf 123705863938201) (lf 3416479) (lf 123705863938201) (lf 123705863938201)) (node (lf 94905178124558541550600218) (lf 12215001142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16174948559) (lf 16175145189))) (node (node (node (lf 253969) (lf 140203907735787) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 3350935) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140200551866527) (lf 126456722931776) (lf 140200551866527) (lf 140200551866527)) (lf 51133398294605)) (node (node (lf 84022336846697872777953286) (lf 2007251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 3359083) (lf 106114751783085) (lf 106114751783085)) (lf 55531042021443) (lf 12986944728738332016672)) (node (node (lf 10805813403) (lf 1153060608667254972) (lf 10805813403) (lf 10805813403)) (node (lf 93696104730989123407855638) (lf 15435874309) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241755211) (lf 134706081079461)) (node (node (lf 11208532131) (lf 3260687) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 15436226662) (lf 1548349) (lf 1548349)) (lf 6107586579) (lf 130307900137643)))) (node (node (node (node (lf 1204359) (lf 62129722662989) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 3244315) (lf 12148121765) (lf 12148121765)) (node (lf 103916399665325) (lf 131951596797976) (lf 103916399665325) (lf 103916399665325)) (lf 103367511405016791359471638)) (node (node (lf 1187977) (lf 9372022478413690945710) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 3293515) (lf 3288703013) (lf 3288703013)) (node (lf 11806208975238511067168) (lf 16912449622) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1135030266232520908)) (node (node (lf 84122774184073) (lf 8523800631) (lf 84122774184073) (lf 84122774184073)) (node (lf 92484965266054652776169490) (lf 3539315) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14564253893) (lf 9445746397716005191840)) (node (node (lf 6375596055) (lf 1153061708850118846) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558581) (lf 12483354682) (lf 35737953558581) (lf 35737953558581)) (lf 5436465227) (lf 128108608643271))) (node (node (node (lf 73735) (lf 139104396091621) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 3195179) (lf 100617059360931) (lf 100617059360931)) (node (lf 1564735) (lf 102266795671606) (lf 1564735) (lf 1564735)) (lf 15034163352)) (node (node (lf 14161191059) (lf 132507192074417) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486564) (lf 3539287) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 141300197630113) (lf 128658162139236) (lf 141300197630113) (lf 141300197630113)) (lf 52232909938719)) (node (node (lf 50031738724379) (lf 8389615707) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286629) (lf 3473791) (lf 33538930286629) (lf 33538930286629)) (lf 1044953874766020804) (lf 15369789635)) (node (node (lf 53328528777241) (lf 1157564759124213952) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416639129) (lf 15704580202) (lf 12416639129) (lf 12416639129)) (lf 14966972615) (lf 62129454243941))) (node (node (node (lf 630829) (lf 69826572574823) (lf 630829) (lf 630829)) (node (lf 15637815461) (lf 3473719) (lf 15637815461) (lf 15637815461)) (node (lf 106115691405487) (lf 123157785346106) (lf 106115691405487) (lf 106115691405487)) (lf 122610245066907)) (node (node (lf 99516071190675) (lf 974947) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 3490145) (lf 11745452199) (lf 11745452199)) (lf 97322144410151951708749891) (lf 1144037465621381278)) (node (node (lf 981886983952629915) (lf 141304224719069) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9002857885867424759956) (lf 12483338298) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 120410282221763) (lf 13134568226422340206628)) (node (node (lf 8264866511433774596240) (lf 3547567) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399648939) (lf 12886089792) (lf 103916399648939) (lf 103916399648939)) (lf 132506252353741) (lf 59930565173291))) (node (node (node (lf 385055) (lf 132507192058063) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 3522881) (lf 102815948431523) (lf 102815948431523)) (node (lf 9371810785588751548590) (lf 139650862661696) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 68725718605853)) (node (node (lf 100615985504407) (lf 2023603) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 3539307) (lf 132504104607919) (lf 132504104607919)) (lf 13758931139) (lf 141302345490653)) (node (node (lf 10805813397) (lf 14093884496544902529118) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091751) (lf 16107044869) (lf 105015777091751) (lf 105015777091751)) (lf 7315529805) (lf 9003074085041039229092)) (node (node (lf 12013854883) (lf 3178773) (lf 12013854883) (lf 12013854883)) (node (lf 33539064504365) (lf 16107315312) (lf 33539064504365) (lf 33539064504365)) (lf 48933972369429) (lf 129207851638955)))) (node (node (node (node (lf 1597587) (lf 68726792429645) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3244321) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021021) (lf 102266661453876) (lf 139100906021021) (lf 139100906021021)) (lf 53332287348821)) (node (node (lf 1543675923) (lf 62129856913457) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 3244369) (lf 7315234853) (lf 7315234853)) (node (lf 141300197744829) (lf 126458467762266) (lf 141300197744829) (lf 141300197744829)) (lf 1135030266232406172)) (node (node (lf 119307817394327) (lf 17114783975) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 3219847) (lf 12148170899) (lf 12148170899)) (lf 14027382921) (lf 1859683)) (node (node (lf 10805829783) (lf 141304359002353) (lf 10805829783) (lf 10805829783)) (node (lf 4362543159) (lf 1106004) (lf 4362543159) (lf 4362543159)) (lf 5302214727) (lf 127008828350631))) (node (node (node (lf 1122439) (lf 139104396091565) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 3211569) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211759) (lf 119858981978166) (lf 35738356211759) (lf 35738356211759)) (lf 52232909905947)) (node (node (lf 12013756563) (lf 141303419347177) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 3391835) (lf 4228259887) (lf 4228259887)) (node (lf 9445602264933595480224) (lf 128658296356966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69825364418591)) (node (node (lf 87421711769747) (lf 8523833403) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 1106053) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1044953874766020744) (lf 15504007331)) (node (node (lf 87046200935750735069642768) (lf 3187075) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953526425) (lf 16912539772) (lf 12953526425) (lf 12953526425)) (lf 1712209) (lf 1621357445551800420))) (node (node (node (lf 1679505) (lf 69826438324327) (lf 1679505) (lf 1679505)) (node (lf 1044931881714614408) (lf 3211577) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 106115691372703) (lf 131953878499386) (lf 106115691372703) (lf 106115691372703)) (lf 999920078253867162)) (node (node (lf 702645114753925252) (lf 1007699) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452263) (lf 3424613) (lf 16040452263) (lf 16040452263)) (lf 15235326147) (lf 53332690051153)) (node (node (lf 1946378261) (lf 141304224522429) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 1089620) (lf 1499191) (lf 1499191)) (lf 129206509461699) (lf 128108474425541)) (node (node (lf 1335331) (lf 3195149) (lf 1335331) (lf 1335331)) (node (lf 105015911276699) (lf 1187926) (lf 105015911276699) (lf 105015911276699)) (lf 5839167571) (lf 109411845445267746617638954))) (node (node (node (lf 1695889) (lf 140203773485287) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 3195205) (lf 129204361715875) (lf 129204361715875)) (node (lf 9371806279240076607646) (lf 15301640276) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 68725987057741)) (node (node (lf 819738705199775878) (lf 1108019663920054450) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16174817457) (lf 3309935) (lf 16174817457) (lf 16174817457)) (lf 1026932878448541828) (lf 123710025179297)) (node (node (lf 14832345237) (lf 14093884494345342271550) (lf 14832345237) (lf 14832345237)) (node (lf 100617327796375) (lf 17046683653) (lf 100617327796375) (lf 100617327796375)) (lf 14027432139) (lf 9003074085041038983332)) (node (node (lf 8338730055520019054755) (lf 3326229) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860061) (lf 17046839422) (lf 68723570860061) (lf 68723570860061)) (lf 48933972254741) (lf 1062978719843958954))))) (node (node (node (node (node (lf 286727) (lf 62129722712141) (lf 286727) (lf 286727)) (node (lf 10773348923200854310916) (lf 3293463) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723570810925) (lf 10201235480) (lf 68723570810925) (lf 68723570810925)) (lf 48934106587207)) (node (node (lf 1695903) (lf 140203773452495) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 3211591) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 35738356228129) (lf 17046683732) (lf 35738356228129) (lf 35738356228129)) (lf 123709890977997)) (node (node (lf 31337759301653) (lf 2023543) (lf 31337759301653) (lf 31337759301653)) (node (lf 3557187619) (lf 3457393) (lf 3557187619) (lf 3557187619)) (lf 12027736546106338197510) (lf 141302345474257)) (node (node (lf 2214846487) (lf 141304358887647) (lf 2214846487) (lf 2214846487)) (node (lf 7010591510958326464662) (lf 10200743943) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832771277) (lf 57731273252903))) (node (node (node (lf 172037) (lf 132507057873101) (lf 172037) (lf 172037)) (node (lf 10847144907794593103878) (lf 3309861) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139101174472861) (lf 123157382692916) (lf 139101174472861) (lf 139101174472861)) (lf 5973401625)) (node (node (lf 3422740499) (lf 13577312605488242360368) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 3473749) (lf 15906218155) (lf 15906218155)) (node (lf 141300197744801) (lf 125359358771296) (lf 141300197744801) (lf 141300197744801)) (lf 53332690034719)) (node (node (lf 6789122479188201341064) (lf 7919698008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 3473789) (lf 12550824083) (lf 12550824083)) (lf 15638077637) (lf 7181492323)) (node (node (lf 14966579355) (lf 141304358772929) (lf 14966579355) (lf 14966579355)) (node (lf 4362543129) (lf 15033171975) (lf 4362543129) (lf 4362543129)) (lf 14027448523) (lf 9076870068535266394310))) (node (node (node (lf 1253513) (lf 8855504637150434525356) (lf 1253513) (lf 1253513)) (node (lf 12416589991) (lf 3391797) (lf 12416589991) (lf 12416589991)) (node (lf 69823216705591) (lf 131953610063926) (lf 69823216705591) (lf 69823216705591)) (lf 122610379350227)) (node (node (lf 29139004497941) (lf 9445818464107210014928) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 3277151) (lf 4228243495) (lf 4228243495)) (node (lf 5033730115) (lf 138554169589866) (lf 5033730115) (lf 5033730115)) (lf 140202833862863)) (node (node (lf 120409073885339) (lf 68726792364093) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 10200743941) (lf 103916265447573) (lf 103916265447573)) (lf 58829979639883) (lf 57731139264581)) (node (node (lf 123705863954585) (lf 3293443) (lf 123705863954585) (lf 123705863954585)) (node (lf 32439015923739) (lf 12080021521) (lf 32439015923739) (lf 32439015923739)) (lf 14027448525) (lf 16175145191))) (node (node (node (lf 1679517) (lf 69826438291503) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 3277117) (lf 58827831877675) (lf 58827831877675)) (node (lf 105015911309471) (lf 119859653066816) (lf 105015911309471) (lf 105015911309471)) (lf 53332555817045)) (node (node (lf 47832447000599) (lf 13651140118577370775602) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215908654132681342992) (lf 3457383) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15235375299) (lf 12986944728738600517712)) (node (node (lf 4093878293) (lf 1153060609204256988) (lf 4093878293) (lf 4093878293)) (node (lf 34638441930775) (lf 15033475168) (lf 34638441930775) (lf 34638441930775)) (lf 1679437) (lf 134705812644037)) (node (node (lf 3422871587) (lf 3162383) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844155546) (lf 15301640209) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151171) (lf 131407546245291)))) (node (node (node (node (lf 1204357) (lf 68726792478797) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3490073) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187757) (lf 125354526933016) (lf 106115557187757) (lf 106115557187757)) (lf 52232641470535)) (node (node (lf 270353) (lf 8855513644349823500462) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 3195211) (lf 3020251173) (lf 3020251173)) (node (lf 11806208975238779568176) (lf 15435874390) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139103053766813)) (node (node (lf 84628054252200188107210772) (lf 974903) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3691405331) (lf 3424627) (lf 3691405331) (lf 3691405331)) (lf 127007486173379) (lf 141302345375905)) (node (node (lf 4228112411) (lf 140204310257855) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651826838) (lf 12214255623) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906611405) (lf 108203214755541699262988326))) (node (node (node (lf 1220741) (lf 130307900350637) (lf 1220741) (lf 1220741)) (node (lf 12282355879) (lf 3227943) (lf 12282355879) (lf 12282355879)) (node (lf 9298023808194401632412) (lf 131953475846196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 6510288921)) (node (node (lf 10134659219) (lf 132507192107185) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 3424599) (lf 12684992677) (lf 12684992677)) (node (lf 106115557105825) (lf 138553498501216) (lf 106115557105825) (lf 106115557105825)) (lf 69825498701855)) (node (node (lf 7969822190145161576584) (lf 6980042808) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579237) (lf 3383707) (lf 31339638579237) (lf 31339638579237)) (lf 15637979273) (lf 7181459491)) (node (node (lf 8191210140627843104918) (lf 141303419248833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974297) (lf 15435874311) (lf 101717107974297) (lf 101717107974297)) (lf 13893198023) (lf 9076870068535266164902))) (node (node (node (lf 368645) (lf 1957999) (lf 368645) (lf 368645)) (node (lf 15637880999) (lf 3359031) (lf 15637880999) (lf 15637880999)) (node (lf 69823216672799) (lf 12482936890) (lf 69823216672799) (lf 69823216672799)) (lf 121510733439131)) (node (node (lf 83417800140907063963435012) (lf 9445818464106941382832) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 3408225) (lf 11879702695) (lf 11879702695)) (node (lf 6644359235) (lf 139654889193596) (lf 6644359235) (lf 6644359235)) (lf 1144037465621479630)) (node (node (lf 120409073868947) (lf 14020088513050138345532) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 12214255621) (lf 103915996881045) (lf 103915996881045)) (lf 113813212455107) (lf 59930430971973)) (node (node (lf 123708011454621) (lf 3449251) (lf 123708011454621) (lf 123708011454621)) (node (lf 94905178115550791936065562) (lf 12482723857) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506252353743) (lf 1908965))) (node (node (node (lf 385041) (lf 132507192090831) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 3375425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 140200551833775) (lf 128655746220096) (lf 140200551833775) (lf 140200551833775)) (lf 68725718605909)) (node (node (lf 84023517438318590189256710) (lf 2007219) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 3391851) (lf 132503030849709) (lf 132503030849709)) (lf 55531042086981) (lf 12986944727638820388896)) (node (node (lf 10537361557) (lf 1139544861982818492) (lf 10537361557) (lf 10537361557)) (node (lf 93696104703966975552176150) (lf 15436128358) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7315497035) (lf 130307497435301)) (node (node (lf 11476967587) (lf 3293455) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026805) (lf 15704342545) (lf 35738222026805) (lf 35738222026805)) (lf 14698569923) (lf 131407411962059)))) (node (node (node (node (lf 1335431) (lf 62129722662957) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 3277083) (lf 15369347237) (lf 15369347237)) (node (lf 103916399665309) (lf 138548666662936) (lf 103916399665309) (lf 103916399665309)) (lf 103367511432038939215052822)) (node (node (lf 1319057) (lf 1974385) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 3342667) (lf 4094042157) (lf 4094042157)) (node (lf 106115691421881) (lf 17046683734) (lf 106115691421881) (lf 106115691421881)) (lf 1008927827197264028)) (node (node (lf 119307280507029) (lf 7986798679) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282405043) (lf 3252619) (lf 12282405043) (lf 12282405043)) (lf 15637995717) (lf 9445746397716005126304)) (node (node (lf 6375858207) (lf 1153061708849987774) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813337) (lf 12885426183) (lf 31339772813337) (lf 31339772813337)) (lf 5436465223) (lf 131407277777063))) (node (node (node (lf 188423) (lf 132507057823949) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 3244331) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356244535) (lf 105565330604086) (lf 35738356244535) (lf 35738356244535)) (lf 1794139)) (node (node (lf 10403111059) (lf 141303419363537) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 3227993) (lf 1433647) (lf 1433647)) (node (lf 7121298999747529801888) (lf 131956697071716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69825364451407)) (node (node (lf 50031738707987) (lf 8389615675) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286613) (lf 3506559) (lf 33538930286613) (lf 33538930286613)) (lf 972891882010476680) (lf 15369789603)) (node (node (lf 53330676293661) (lf 1157564758318907584) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526453) (lf 16107044871) (lf 12953526453) (lf 12953526453)) (lf 16040714439) (lf 7047274597))) (node (node (node (lf 9887797121271134814212) (lf 62129856897071) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15637880997) (lf 3506487) (lf 15637880997) (lf 15637880997)) (node (lf 106115691405471) (lf 125356808634426) (lf 106115691405471) (lf 106115691405471)) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 974931) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 3514795) (lf 12819226795) (lf 12819226795)) (lf 13356277955) (lf 1144036915530023070)) (node (node (lf 981886983818403986) (lf 141304224719037) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9002839869819446395028) (lf 12885426181) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 129206375243971) (lf 13134550210374361710628)) (node (node (lf 8265006124671624773776) (lf 3383707) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399648923) (lf 688145) (lf 103916399648923) (lf 103916399648923)) (lf 16175079633) (lf 61030076801067))) (node (node (node (lf 9961593105864873607174) (lf 132507192058031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 3547567) (lf 129204227498147) (lf 129204227498147)) (node (lf 9371810785588751548574) (lf 704596) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 53332555767885)) (node (node (lf 100615985488019) (lf 1859795) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460909) (lf 3342701) (lf 12953460909) (lf 12953460909)) (lf 15369543875) (lf 123710025212065)) (node (node (lf 12684894365) (lf 14093884496544902529086) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 16107217008) (lf 105015777091735) (lf 105015777091735)) (lf 6241755205) (lf 8707908163813707907236)) (node (node (lf 15235080355) (lf 3195157) (lf 15235080355) (lf 15235080355)) (node (lf 33539064504349) (lf 16912449553) (lf 33539064504349) (lf 33539064504349)) (lf 51132995624981) (lf 1071986469458690250)))) (node (node (node (node (lf 1597603) (lf 68726792429613) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 3277089) (lf 1368103) (lf 1368103)) (node (lf 106115557138605) (lf 105565196386356) (lf 106115557138605) (lf 106115557138605)) (lf 5973401685)) (node (node (lf 1812111379) (lf 62129722695761) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 3342673) (lf 7315365933) (lf 7315365933)) (node (lf 106115691389089) (lf 128657491050586) (lf 106115691389089) (lf 106115691389089)) (lf 1826911)) (node (node (lf 119309428007063) (lf 17114783927) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550856883) (lf 3375485) (lf 12550856883) (lf 12550856883)) (lf 15638143175) (lf 6913040483)) (node (node (lf 12819112095) (lf 141304359002337) (lf 12819112095) (lf 12819112095)) (node (lf 3825655833) (lf 704519) (lf 3825655833) (lf 3825655833)) (lf 7449731147) (lf 135805726941383))) (node (node (node (lf 1237127) (lf 139104127590605) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 3309873) (lf 11879637157) (lf 11879637157)) (node (lf 69823350956087) (lf 123157516910646) (lf 69823350956087) (lf 69823350956087)) (lf 104576584825608357357961290)) (node (node (lf 14161240211) (lf 141303419347153) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 3440987) (lf 7449485359) (lf 7449485359)) (node (lf 9445602264933327044768) (lf 131956831289446) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 105784551419033653416149022)) (node (node (lf 102815008792731) (lf 8255266907) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 139269) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1044953874766004360) (lf 15772442819)) (node (node (lf 88521357631641) (lf 3195139) (lf 88521357631641) (lf 88521357631641)) (node (lf 864792845495992472) (lf 17046683655) (lf 864792845495992472) (lf 864792845495992472)) (lf 62128917192783) (lf 132506789404901))) (node (node (node (lf 1286277) (lf 61030076833839) (lf 1286277) (lf 1286277)) (node (lf 1044936279761125512) (lf 3359035) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 140200686117047) (lf 138550948364346) (lf 140200686117047) (lf 140200686117047)) (lf 999920078253801626)) (node (node (lf 810733704834072708) (lf 1007667) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040583343) (lf 3457381) (lf 16040583343) (lf 16040583343)) (lf 13624729795) (lf 53332690018385)) (node (node (lf 6241361947) (lf 139104664527069) (lf 6241361947) (lf 6241361947)) (node (lf 34638441930803) (lf 704517) (lf 34638441930803) (lf 34638441930803)) (lf 129207314800843) (lf 128108474425509)) (node (node (lf 2617548835) (lf 3244301) (lf 2617548835) (lf 2617548835)) (node (lf 105015911211163) (lf 14630469649) (lf 105015911211163) (lf 105015911211163)) (lf 6107603027) (lf 109412288176133265261412394))) (node (node (node (lf 1302663) (lf 131407411994831) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 3227973) (lf 129205167055019) (lf 129205167055019)) (node (lf 1581121) (lf 15435874388) (lf 1581121) (lf 1581121)) (lf 68725987057693)) (node (node (lf 819742003801809030) (lf 16980549861) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8855301943827497320592) (lf 3342703) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1630279) (lf 141302345490641)) (node (node (lf 14832607389) (lf 115457101795695841518534718) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 17046741118) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 1892455)) (node (node (lf 1351717) (lf 3162391) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 98966247473176) (lf 35738221977645) (lf 35738221977645)) (lf 12544200349672429731908) (lf 1071985919098699946))))) (node (node (node (node (node (lf 286739) (lf 62129722712109) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 3326231) (lf 11611185315) (lf 11611185315)) (node (lf 68723570810909) (lf 10201251864) (lf 68723570810909) (lf 68723570810909)) (lf 48934106587159)) (node (node (lf 1695919) (lf 140203773452463) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 3227975) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 35738222010417) (lf 14630469718) (lf 35738222010417) (lf 35738222010417)) (lf 139103322218715)) (node (node (lf 31338296188951) (lf 1040503) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187603) (lf 3482023) (lf 3557187603) (lf 3557187603)) (lf 13893165251) (lf 123709890896033)) (node (node (lf 4228128799) (lf 141304358887615) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925158) (lf 10201653272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906513101) (lf 61029808365607))) (node (node (node (lf 303109) (lf 132507057873069) (lf 303109) (lf 303109)) (node (lf 11745419427) (lf 3326245) (lf 11745419427) (lf 11745419427)) (node (lf 139100905971885) (lf 125356405981236) (lf 139100905971885) (lf 139100905971885)) (lf 6510288981)) (node (node (lf 5570224147) (lf 132507192107241) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 3490133) (lf 11879686309) (lf 11879686309)) (node (lf 106115557171377) (lf 126458870415456) (lf 106115557171377) (lf 106115557171377)) (lf 69825498701911)) (node (node (lf 7969714099905612644488) (lf 7919697976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6863008549520194945170) (lf 3506557) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027366537) (lf 6913024067)) (node (node (lf 12819095703) (lf 141304224686305) (lf 12819095703) (lf 12819095703)) (node (lf 11511056563710617616408) (lf 15033491552) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 14027448519) (lf 9076870068535266394278))) (node (node (node (lf 237585) (lf 9298240007368015970476) (lf 237585) (lf 237585)) (node (lf 11879637129) (lf 3424565) (lf 11879637129) (lf 11879637129)) (node (lf 69823216705583) (lf 138550679928886) (lf 69823216705583) (lf 69823216705583)) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 9445818464107210014896) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 3318163) (lf 7449468967) (lf 7449468967)) (node (lf 6644342851) (lf 139653681234026) (lf 6644342851) (lf 6644342851)) (lf 140202833862815)) (node (node (lf 102815008776339) (lf 1711436586065690716) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702859493557) (lf 10201636888) (lf 134702859493557) (lf 134702859493557)) (lf 58829979607107) (lf 57731139264549)) (node (node (lf 123708011454623) (lf 3326211) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178124558541550665770) (lf 12080783412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123709085573325) (lf 1908967))) (node (node (node (lf 1679533) (lf 110620845065368920025317422) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 3277119) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200551866551) (lf 123158187999296) (lf 140200551866551) (lf 140200551866551)) (lf 68725987057755)) (node (node (lf 47832446984211) (lf 2023669) (lf 47832446984211) (lf 47832446984211)) (node (lf 11216124826914795126800) (lf 3178857) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8338874188302428700867) (lf 12986944728738600517664)) (node (node (lf 6241361941) (lf 1153060609204256956) (lf 6241361941) (lf 6241361941)) (node (lf 34638307680279) (lf 15301640197) (lf 34638307680279) (lf 34638307680279)) (lf 5436448843) (lf 128108474179749)) (node (node (lf 6644097059) (lf 3211535) (lf 6644097059) (lf 6644097059)) (node (lf 846779546229620890) (lf 15302008932) (lf 846779546229620890) (lf 846779546229620890)) (lf 5839151123) (lf 130307900334283)))) (node (node (node (node (lf 1335429) (lf 68726792478765) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 3162395) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187741) (lf 126454038577176) (lf 106115557187741) (lf 106115557187741)) (lf 103367511432038939215151174)) (node (node (lf 401425) (lf 9372026984762365821102) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 3244363) (lf 4094009387) (lf 4094009387)) (node (lf 11806208975238779568160) (lf 15704342614) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139103322218701)) (node (node (lf 84628054252196339615170568) (lf 8523800679) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959840803) (lf 3473779) (lf 3959840803) (lf 3959840803)) (lf 1035941177349128326) (lf 9445746397716005191888)) (node (node (lf 6375596059) (lf 140203773386943) (lf 6375596059) (lf 6375596059)) (node (lf 9076653868811560468630) (lf 12214919222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8707854109071898132676) (lf 108203214782563297027211302))) (node (node (node (lf 1351813) (lf 139104127639757) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 3309863) (lf 15503581351) (lf 15503581351)) (node (lf 9298010295745849426076) (lf 138550545711156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 12691792317210438565912)) (node (node (lf 10403094675) (lf 141303419363561) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 3473751) (lf 15906218149) (lf 15906218149)) (node (lf 141300197728433) (lf 139653010145376) (lf 141300197728433) (lf 141300197728433)) (lf 52232909938767)) (node (node (lf 7969822190145161560200) (lf 8523849851) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579221) (lf 3408255) (lf 31339638579221) (lf 31339638579221)) (lf 15638143185) (lf 15504023779)) (node (node (lf 1318945) (lf 1157564759124345056) (lf 1318945) (lf 1318945)) (node (lf 12953526455) (lf 15436144742) (lf 12953526455) (lf 12953526455)) (lf 14966972619) (lf 9076870067985174806694))) (node (node (node (lf 368669) (lf 62129856929895) (lf 368669) (lf 368669)) (node (lf 12416589989) (lf 3408183) (lf 12416589989) (lf 12416589989)) (node (lf 96111964126363120197550110) (lf 12482953274) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 121510733373595)) (node (node (lf 83418980732527781374738436) (lf 9445818463007429755056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 3440993) (lf 12819243183) (lf 12819243183)) (lf 5570650179) (lf 1008928926708908190)) (node (node (lf 837756402579759250) (lf 1711436585126035516) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6936804533563976614036) (lf 12214902838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 120410416455883) (lf 57731139018789)) (node (node (lf 123708011454617) (lf 3482023) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559979) (lf 12483436602) (lf 105016045559979) (lf 105016045559979)) (lf 15101206733) (lf 1974505))) (node (node (node (lf 647185) (lf 132507192090799) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 3408193) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551833759) (lf 131954281152576) (lf 140200551833759) (lf 140200551833759)) (lf 51133398294557)) (node (node (lf 87421443301523) (lf 2023651) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953460911) (lf 3441003) (lf 12953460911) (lf 12953460911)) (lf 11953868503918561476612) (lf 123710025212121)) (node (node (lf 12684861595) (lf 2089087) (lf 12684861595) (lf 12684861595)) (node (lf 93696104730988573316399126) (lf 15704342533) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5436448837) (lf 134705543946405)) (node (node (lf 15235063971) (lf 3326223) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026797) (lf 15704662122) (lf 35738222026797) (lf 35738222026797)) (lf 14698569875) (lf 131407411962027)))) (node (node (node (node (lf 1597575) (lf 68727060930637) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 3522847) (lf 15369412773) (lf 15369412773)) (node (lf 139100906021045) (lf 139648178307096) (lf 139100906021045) (lf 139100906021045)) (lf 103367511432038389123694614)) (node (node (lf 1450129) (lf 62129856946281) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 3178833) (lf 7315267629) (lf 7315267629)) (node (lf 106115691421873) (lf 123159932829786) (lf 106115691421873) (lf 106115691421873)) (lf 1135030266232520860)) (node (node (lf 88520954929289) (lf 7986798647) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840499) (lf 3449251) (lf 12550840499) (lf 12550840499)) (lf 14564335815) (lf 9445746397715736690848)) (node (node (lf 86441664369572614550798358) (lf 1153061708313116862) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3825655861) (lf 12886007872) (lf 3825655861) (lf 3825655861)) (lf 6376005711) (lf 135805324288167))) (node (node (node (lf 319495) (lf 132507057823917) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 3309867) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356244511) (lf 12214501430) (lf 35738356244511) (lf 35738356244511)) (lf 52233044189259)) (node (node (lf 12013723795) (lf 141303419363505) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 3277145) (lf 3288719403) (lf 3288719403)) (node (lf 9445602264933595545776) (lf 138553766936676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 69825364451359)) (node (node (lf 10404224882845128286226) (lf 8523833451) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 3539327) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1044949476048404616) (lf 15772475619)) (node (node (lf 53330676293657) (lf 1157563658807279808) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703129) (lf 16107233392) (lf 106115288703129) (lf 106115288703129)) (lf 16040845519) (lf 7584161895))) (node (node (node (lf 1286289) (lf 69826572574799) (lf 1286289) (lf 1286289)) (node (lf 828759099600830600) (lf 3522871) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 140200686117051) (lf 126456320278586) (lf 140200686117051) (lf 140200686117051)) (lf 120410684874907)) (node (node (lf 99516339658901) (lf 974899) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 3375461) (lf 16040452267) (lf 16040452267)) (lf 13624713411) (lf 1843297)) (node (node (lf 1286173) (lf 141304224653533) (lf 1286173) (lf 1286173)) (node (lf 9002857884217955877012) (lf 12885991488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 129207314784459) (lf 13134568226422339960868)) (node (node (lf 8265006124671624741008) (lf 3227913) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399583387) (lf 1187924) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 109412288176133265261609034))) (node (node (node (lf 1302673) (lf 140203907735759) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 3457347) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371810785588751483038) (lf 14630469716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 68725987057749)) (node (node (lf 6715326495144419672198) (lf 1859763) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686381) (lf 3162479) (lf 16174686381) (lf 16174686381)) (lf 125907840311491) (lf 123710025179345)) (node (node (lf 14832378013) (lf 14093884496544902398014) (lf 14832378013) (lf 14832378013)) (node (lf 135802505339063) (lf 16912449541) (lf 135802505339063) (lf 135802505339063)) (lf 7315497029) (lf 9003056068993060733092)) (node (node (lf 12013887651) (lf 3227925) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860085) (lf 16912621692) (lf 68723570860085) (lf 68723570860085)) (lf 51133264076869) (lf 1071986469458690218)))) (node (node (node (node (lf 873787397950718084) (lf 110016382146554406048989228) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 3326241) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557138589) (lf 12080283700) (lf 106115557138589) (lf 106115557138589)) (lf 48934106603545)) (node (node (lf 3422724115) (lf 13577312605488510992464) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 3375445) (lf 11879686315) (lf 11879686315)) (node (lf 141300197744825) (lf 131956025983066) (lf 141300197744825) (lf 141300197744825)) (lf 53332690034775)) (node (node (lf 119307817394325) (lf 16577781943) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282388643) (lf 3391869) (lf 12282388643) (lf 12282388643)) (lf 14564253833) (lf 7181475939)) (node (node (lf 14966595743) (lf 141304359002305) (lf 14966595743) (lf 14966595743)) (node (lf 35737953542169) (lf 1106006) (lf 35737953542169) (lf 35737953542169)) (lf 6375989319) (lf 135805726941351))) (node (node (node (lf 1368199) (lf 139104127590573) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 3326257) (lf 12416508069) (lf 12416508069)) (node (lf 69823350956063) (lf 125356540198966) (lf 69823350956063) (lf 69823350956063)) (lf 104575551798932480008470554)) (node (node (lf 7748434236364146507923) (lf 141303419347121) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 3490139) (lf 3154468903) (lf 3154468903)) (node (lf 9445602263833815416992) (lf 138553901154406) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123710025195727)) (node (node (lf 120407194837147) (lf 8255266875) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995749) (lf 1187845) (lf 103915996995749) (lf 103915996995749)) (lf 1663051) (lf 15772442787)) (node (node (lf 106113677910173) (lf 3219847) (lf 106113677910173) (lf 106113677910173)) (node (lf 1531963) (lf 17046757502) (lf 1531963) (lf 1531963)) (lf 62128917192781) (lf 15638257893))) (node (node (node (lf 1417349) (lf 69826438324303) (lf 1417349) (lf 1417349)) (node (lf 1044936280432230536) (lf 3391803) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 140200686117039) (lf 139650460008506) (lf 140200686117039) (lf 140200686117039)) (lf 990912328639266970)) (node (node (lf 810733705035423876) (lf 811091) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8781505959783715651750) (lf 3359079) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14161600707) (lf 53332690018337)) (node (node (lf 2214830101) (lf 139104664527037) (lf 2214830101) (lf 2214830101)) (node (lf 31339772796967) (lf 1089622) (lf 31339772796967) (lf 31339772796967)) (lf 129207314768067) (lf 130307497681093)) (node (node (lf 2885984291) (lf 3260685) (lf 2885984291) (lf 2885984291)) (node (lf 102816351084699) (lf 14630920282) (lf 102816351084699) (lf 102816351084699)) (lf 5704933443) (lf 109412288167125515646877738))) (node (node (node (lf 1433735) (lf 131407411994799) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 3293509) (lf 129205167022243) (lf 129205167022243)) (node (lf 35738356260921) (lf 15704342612) (lf 35738356260921) (lf 35738356260921)) (lf 68725718556749)) (node (node (lf 819742003734659206) (lf 16980549813) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466419) (lf 3375473) (lf 1466419) (lf 1466419)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 8117414157133615939732) (lf 141304358953199) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135802505322663) (lf 139271) (lf 135802505322663) (lf 135802505322663)) (lf 14832738507) (lf 61029942616163)) (node (node (lf 55528894275619) (lf 3211543) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977629) (lf 100065759117336) (lf 35738221977629) (lf 35738221977629)) (lf 12544200349672429731860) (lf 1941613))))))
set_option maxRecDepth 524288 in
private def p2437917 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3534435887b08d632ac65383e311da0c7418b8967187a30944cf8c67072633f26bacd7507c623b4479896d0fca26626bac3d908d635346b889831ae625b43f488fa9ae723a44a887f49ae325a46aec8e71321355e67f8d4b04fa09fc13b88d11aae325c49c8933195e32b46b88d731aba1fd44148823194a32ac6bb898908ce115c4b48c3d18ce23fc6ba8c249aef352c13b827f04fa355c64b8933195a33fc49c8caf1ae235cc3fa8823195620a465288d107c6356c18e8317133e30f46128c671aeb0e4c67c4d738fca263c4c283e311da259a6b8c8e911ee1fa44b3898907c535763fa895712ba356c1ec898d11f5356e1f188f31325355e5f18ba716ca197c6a38caf125e32b46ab868d00d133fe6a5827d04fe2f8c5d38b6507ae35746578cff195a24cc64b8d4f0cc2351e36586c9011133fe6ae8caf1a960f3c1e988d117c62d9420884171abe319c6128cff1ad632ac6ad88fd1a8e32926b7c3a1124d356e6b58cab1ab635b648d873711f535ae4cd886b1ad3264c6b3c8ef0fe933fe47a87f510d633fc6554d6593aa2a7a69fc00b040234fa6aecd4b07ae09fc13b8be3174e2d944978939195a325c20d80691aaf1a2c32f8d4f8bde17b400f4d4b97c62d946a58d4f11ea23dc1f38d571aba32bc4978939195a325c20d84190cbe358634580689abb355c6a58d4f11ee0f9c1f488f517c62e9c5b2846b08d2353404487f91abe32b44998c970d9219826abcd4b1a9e23dc1f383e917c62e9c5b28d51195e11ac23480890aa215746ab4d4f9a962f8c5d38b651a9e32bc6b28d4d0ffa35741f383e506460c946b0801e9abb2e9c5f18d4f195e35946a687fd0fee352c5b28d5f1aba32b44998c970aba02242348d5307d135966a78caf1a962f8c5d38b6508d60f941f488f906460c9400f8d5d0ff6357c6568933192e1b2c3304d5f883634a26aecbe316ca157c2aa8d57992e24cc656841b083201a26a7cd4b17c62e9c5b2892f127232b464b8d4f0abe35441f38d5386460c9400f4d51925e32b420d8d529a9f1fec694841b0d1a0f9c47c865e9a972f8c5d38b651a9e05bc6a5814b029a350c6aa8d4d195e24bc6a98cad1a5235426aac7f70ffa0ac42c080689a97353c0b78be316ca325c6aa89331a95353e5f18b651a9e05341928141192e0f8449c89331aba32bc65684571a52319c3fb88e912ce322469ac99b1a69353e5f18ba716ca350c6ab814b028a353c00f832307c235743fb87fd1a5215746568089125e357a6abcb65174e350c4688c97127224cc6578cad1aae007c19183e11aba119c22b87f7187a319c4118829073635926abcd5702a205c464b8933195a2d945d38d431ace0f846ae8d610ff9359e46888ed063a0c5c4b68c3d184a208c41483971acb32ac67c8ca49aaf325c4998cad127232bc5b28ba71a8623445f1813d08d634a41f087f7063a0c5c435887b187a30946558ca7072e355a6a7cbe3174e2d940a581451a8a157c69487fd195a24bc6a74d6385b207ea6b0cbe3174e157c2ad8c97011224e46afc469195d35760d18be3174e2d9416e8089110216c46578d51125e24e46568c97028a34a26aacc97126632b449c8caf1aa22f8c5d38b6502de104420c841718ce01a461285550afe15446aa8147003e1cfc3fb886b10f632ac6adcca71ab323441d08d578f6e249a6aacc97126632b449c8caf11a22f8c5d3808911061fdc474873112ca32944cd8d471955354e5f18b65125e24e46568c970832155c0344d5197c62e9c5b287fb0ff21cf439f801f029a051c64b89391a9f32bc6a6c883110202224f3c9e7137f01544df89da9a9734a46564d49909e1e2a6a3c3a119f126e64dc800a9a8b1cf42af87fa9a871cf439f801e9a83002c69fc05513722c644ec4d3d965a293269dc7b90ea534ce49b8caf11a205140a6814b17c62e9c5b28d3301121b2432c85590a9e007c034832304e620fc41d83e1194a32ac2338457187a319c69cc39b19f134ce49b8caf08d223440a28c891a660f8447689691a6f267c4cd8c671a6b33dc6554d3397c62d941378069107a20e46528cab191231e430e8d318f722492697ca8b16322a5a696c7b91a5718644924d29906220bc0344d278aba1b2432c4d25862e102c1f14d2399a633a2690c8f711e633ea68fc913088a25d268ec4011291346e2838d198ab2139a68ac8eb11ce24dc49e8caf192e1b2468a85b10cc219641ee8d1792a6265268ac8eb11ce26444cc895307ba196a689c3511849087e10f82211a23002c03a89bd1636279a687c9e700e934361cd89269a1727345914d0989b6135c3fa4d07921a249449487b7073631ba682c3b30259340e4ce8d01933632ac4cf8c6719ff33dc6444cfd8f6e24244934cfb84621eaa67cc7b9124d33de4858ced07220e6c1d283a1187a302c6128cd3124a1ec43db87b9194e32941188217008a097267accd3124933ce485892699e31edc3dc8ca70e5e3292677c90b19db334c4944ceb99d631ac6748c6e99d733ac622839b125133ae494839b188233a63db892499cf085c3bb4ce598521edc6164cdf99be336a671c3a11869338663e87b71901337e10b8cdd87220d4466dccd9186a0e8460c4cd9872e0e6c60e4cd799ae32c43db8cb499af1ed43dc8cbc99ab322c3108ca499a7334463a862118f13346313861d1911333e0a7800d00d1) (ReplayFast.packedGroup 6 0x1044633895519e224dc65783d11332265c48d899b1aad25561ef8ca9127a325c4aa8145126e32bc5d38be31a8e11a46788ceb126232b45b28d031a6610640348d150822264c4b28c67123620e46abcca71aae32aa699c3df195224f464b89550ca633ac4988cad1a6625b2681c3df195224f464b8937195e2e9c5f18d4708d233c44988cad11ce340c4c9495587be32a449b8caf174e2f8c49e8c971a8e11a46788931195a356447388ed132625541f14d6b84f20fa26acc3df195224c46568937195e2d945f1893d192e33ac6788ba71a8e11a46808d5b1326259420d841911e201a4691c5810cbd33c61ef8ca9126232b46758937195e33c44c2898f174e2f8c49e8c971a8e0b5c691841118ce21e465588871aae329a691c96911da0f82678cceb07be32a449b8caf126232b449e8c9717c62e9c67889871a8616c432c865d11d60f444b44cf187be32a449b8caf11a233c44428877194e348c6554d5787be32a44988cad082e35646124cf199d60f7c6548937195e24c4656893d192e2f8c5b28d5719e2106c0348d6b11ce23c44bf86591af716044b243d591f20f5432d4d6b87be32a449b8caf126232b44ca899f18ce33c420b8c25074223446764d4b99fa329a678c3df195224f464b8be3174e33c41f083e305ae352a6abc3df195224c4656893d192e2f8c5d3841919e20f841f1826f1a97052c0444cf199d60f7c6548931195a24f464b88ed11f225b4699865a99d70f7c6548937195e24c4656893d192e2f8c5d38b650d161a34034841919d623cc6788d431a9634544ca4d4b9a8e192413783e49a8711ac23480889a2b0f7c6548931195a24dc6818cae99e333ac1928ba716ca0c8c00f88f911e60f7c654893d192e24c46568937195e1b242ac866107b6340c4ca4ceb87be32a44988cad127a325c3458be316ca1a340348419126e32bc4688ba719e20f841f182a504de052c32480891a2a259c4cf899b195633ac4cc88851aad33ae48d891d19a633aa678cd4307be32a44988cad127a325c3458be316ca1a340348419126e32bc4688ba708ae11ac233846918ce022461e8d471a960f9c3268cf111ce246c4c18cd312ce0e6c41f883b19ae24aa6a8c8771a27266c4c84cf1926232b449e8c970d162f8c5b2868d00d224dc65788d119e2264443b8cab1a2623fc61283a119d9344e4688967107e0abc6528cf907220e4c689421f81d2039c10f4ae5960e2b92678c99b12a632ac67888fa9a9709cc1ee8d4f0cc1350e1ef8ca9126232b449e8c970d162f8c5b2868d00d2106449b8caf11a22e9c32586470c9e0f9c1f182a504de115c23584671af6319c0448c3d0b6234544c888fb133632ac678ccf11a1934de06085fe9a6b04f41f14cf383fa1de21efc3df195e33cc64443df9a8632b41ef8d4b04fa09fc13b8be3174e2d9449c8d51192e157c2ae85571a9e007c0448069029a0c943468d7699e7350c6568d4b07be1fac13b8be316ca34dc208841b00d215fc67988e7123624744b28cd3194e30f44cd8d0699e72f8c6a583df04ee2d946a18cad1a6e106c034857f0822319c69a8cf29a6f350c6568d4b07be1fac6b58d43195a352c1ef87f10fd609f413b8be3174e2d942bf806902e235ec69b845708d6319c04485af1a6a264269bcd4b07be1fac6a18cad04ee2f8c5b2857f00d205c46bd87f11a6e264a6a1c3df1a9609f413f827717c62e9c5b2892f126632bc64b855f0aba155c6a7801f011201a46a1814d064a11ac0be83e29af7239c479896713060f8a6bbc3e30356196a6a1c3df1a9609f413f8be3174e2d944978933195e325c2af8d47003e33fe0a6865a99ef11541f14cf39a960f7c3f887eb04fa33cc656896b079e35444c98cae99e72f8c5d3892f126632bc64b8d4713210f7e6a5827f174e2d9467f83df11ea23e46a78c97127224cc6578cad19ee1fd44148823195633cc1f1846708ae30f46a18c669aeb13ac3a84d439a8632924e7c9cf15b935ce072836a9acb18442ff8d4d9aca2aa26a1c8d119a61ee41cd892a99e72d945d38d4b04fe0f7c6a78c97126632b447a8cf70fea208c6558939195e322447883dd19e6264a67bcb65174e352c13f83df1a9e325c4998cad127232bc64488eb19fe1f944358967195633ce4cf8cf718cd0f7e6a5827d04ee2f8c5d38b6519e60f7c657892f127232b464b814b029a05140448d431a5201a43fa868b0b6e19621efccf31a9609f413b8be3174e2d941ef8cad1266325c0a5814d028a351c6a68d4300d2196468bc58d0fe90f7e6a58cf307ba0f7c67f8d171aea35cc4b689691ada1fa4411899f194e23ec6558c67123a35ea6b9c8e71ae6264a6bacd171a9633fc3f28d6b9a0625aa68bcd4b19e60f741ef8cff17c62e9c5b281711a5235ac3f78d4d034a35d44738d169aeb259c4bf88fa9ad7352c5f18b6502e20f746948d6b195623443fa87371aaf348c6534cf399fe352c5f18ba71aae198464b8939126632bc6568d751aee33cc4738953132133ce6bb8ba717c6352c67f8d570cc2325c49c8caf126632b46ba8d7d1052255c41189971322119c22b891b187a319c66b8c89073633ca6becd7719fe355c3308c97127232bc4998cad0fea259c4778737133e266c4cc8ca718ce32ac2338d7b987a35e61cd8cfc9aef2e9c5f18d4b19fe355c3308c97127232bc4998cad0fca)) (q (ReplayFast.packedGroup 6 0x2b6a792c9091e493c7e30c8f1e9e4b1ed44924ee19dc224ac1c8839b1e4a2f2a770c09701261ec47704f158e86241c4848bfb17d63c9c49687b10f723c52793c90d179624245f583911e4b025c049823104ad3c8e42d878a9e430ea425f4f1f83fa2f6c04b8093121624943d88eef04c13c761c8892a9e3710d41b54f1997de2fdc526c93110122522504ca4d165a282278bcbeb1e2b36245f94f13927e0c244724f118132025c3ff8809119e26a45fb4f0f8e3e20043dc87509e1b3c2c12b49bd963626f24f3c9e700e93c2e1c8892c9b13026404b805b00b221c46c4884911913c26180836a9e0f1f843ec856d0a913c1649b885b087a3402780c7b51e013c0e04b809507420e5c76f8bd29e03186477fc90912493bf61c88db09b8324246e04efb87420c0c1f683369b13026404b899b1b1127664ec80549db7026404b87b10f723b6a77cc69d0e293bde1cb8dbe9deb025c04a8391072e12d42288bca9de723245f94ef19b362f6a777c3911b353bb612f823117953bae2ed8ee9819217fa773c3a512513b9621983e09dc713f47674ee184c226ee1c88928937326ec4dc4edf9dae2f2a76ec39107d612fc5e94edb919e2fca76cc7b917e53b5e22e84bc9dab10044a54ed381920ce2768c7b11d9f13a429b4aa5954a17f257dc07510ce27b45638afa9d9b23ec2718eb30c962592765c26504d2190431e8133026a151c2a18d4095172c645454ec989ae15f427d4ec7925e252c58e89d51656347a70fc5d31c3d3b1605b80f69d870ebc760c23104bd36ce2128db29d7f161c2c187709d7b21d411a87a69d770ebc1c34eb59d6a3ae6347883d12c93ad66ea8eb49d6f073434887129d6b25944b386911b653ace6bd85609d631634034869110913abe2c484fa9d5b21d44664ea580b2016c04c8849119d3a86750883d107e3a92755cb6d16d23aa639787769d4f3a8441d88391d4b35840348ea3884a25a2750c96512ce108c6b04e9f8336069c25d4d618d1a358274ec5b10b4a233274dc8771d33172c4664e9788ba265274ac3bb039e04b2749c6310e2d3a4621083529d1f142c3d24e8d921a24aa745c69d12ed345643a8d149d131f0c3d34df782ee16346fb4e8785f612da742c4f50eed3a0e1d08d9a9d03097c16887a69cff18746ec4e7d85e2233273dc7b1124939e63ff87709cef1ec44934e75921a249a739c4451c1539c65b7880916cd39be4848e6d8f6a249a735c2ad00d139a630c89289ccf08743d34e6592d2259c1a9817b1a51398e39b87a49cc308741c54e5f928e39766d18b1c9cb7175443488c49cb3244c21e89769caf382c72acd930c1d394e58b8aac9ca3085c12e4e4f9a9a183a726cb2d1551392e6c08ad69c932dac6ce8b6694cf01d422789eb15f2299a723c73111f539161d189289c87241c4924e419202085c3e5873110421dca4fec9fd163228622ccc5970b3138fe1da8dde9c7b0ed46de4e3b862e102c1a84e39876a0bec25a4ac9873a36fa4f7cac9139301d44e489ee9c6f0fdc1e44e3591ee1fda719c14d0cc12a865508b21159938c6487886312e538be0a683e89c5b20d40344e2b884225a2714c907124d389e6d18ad69c4b385c4a54d9d8052009c6ce4e239072233a710c90b1249387e41a88ce9c3b20e46fb4e1b923a11746e44e19874a366a70bcd0b148d38566858aa29c27214c708c71d0f11376e2288dda9c1f08c43d34e0d863a119c1f14e0b8d4e24444bb4e09910a2642703c907125138164b98e039b462b2a700c2d9011137fe553894b13a22c9a6fec4fd0f1137ee5228a6e8b3316644b94a45964229126fccb2115b137de41d8068941b2b545064d919b2234026fac85312e937ce42d878e94db29345968a6c947328e4507cb19141d37c60d584789bdf25dc2d189749bdb0c5c1f14a11963628426f5c31d08220f8a6f4c54d09cd379e18e891d071212ac1f14de58c1e16844b94de390ae25ca6f0c421075212e26efc2fb0979377620b83e29bb70c741c44dd9805200942ed86009baf0fc44a54dd5907e01a26e9c871132537465908b1e9397272c58f894a9b9f34f45214dcd88ae34926e5c6a312ed372618a83a90711371e2ea87169b8b24244944dc3842e24041a84dc18f6a24aa6dfc90d125136f617d84be9b7723444944db98abe19826dbc9d3149536d617d825e9b67108c0344db1921224aa6d7c31507560e2a56ec9d1154d2a9656e8b07154936b65538dab95aa29226d4cb211541369e1da8da5842e09626d1cb2d1655368627a801e9b3f199c4a54d9d8e3a1d526cdc90b125128b658a8a2c94bb275452e4d99921624aa6cbc99f12c9365641489669b272ab46c8cb1716612a1e58a8a869b1f0ea46c34d8d8e5e362e3df87aa9b1321c44664d87884212fa6c2c8ff133e10844b34d8386060fdc19b4d81965a2b7a6bfc58900d135f638e87529af715fc6bd4d71856e09aa6acca8b163229e26abc7770ee6162c41b806899d716d46754d47910e16d40444d4384fe1ff2699c71f10021f6268ac8730111340e43487fc9a03241c4ba4cf1963a2bae5968aea99d70b7404449558e76007a1efc3df195224c46568937195e25546788ceb1a0634046b84d0392aa33c467583df195224dc6578931195a24f464b8be3174e2d9420d841900d2340c32d865d11e2153c6a189989a070f7c6548931195a) (ReplayFast.packedGroup 6 0x24aa4e8c097012a0e441cd8d8717a51bbe3158ee68683025c04a8d8e824701ec03b81230dde1b4a091c05b00ae048c34d86c10d31048e5eb8bdb0dde2f8c30d83410246260448e898d1796025c04a8eef097a2f4c1cd8d9a86831bbc5eb8bdb17c6186c47e895312ba2f9c4858edb1249048e03b86ef17ae2f6c5f1861b1dbe2e0c091863313a20c5418d80ff1b360c545e58097012a024c1c8839b024a2f4c1a0899f097d274630d8bc71d06366c5e98391133e3c0a3c8cab115aa2952091c9d111f601dc03d86ef0d9e19245eb8bdb17c6186c76f869d012e02545c18b4313aa267c3c88d890e661cd400f8633024612fc2108bc71e06366a091c123023a02fa6c4cbd717b61bbc5f1861b133e3b7c04b80950c6636241dd84bd097e263c22b89631d9936265f38bdb133e025404980d91ada362477781249b13025c04a80771706047476b80fe9adb006400d87408f23267c47d871b17ae2f6c5f1861b0bb635b4397895517de2f9c06c80bf01c236243c8899308ba115c4858bcb179e18447898f5995562c845854d8997ce267c5eb8bdb17c6186c02d80591b122fcc422896708422f1c319890b0f720474781892a9acb138426d853693ab2f4c5eb8bdb17c6186c04b809312163a0c6cd8925178e0e441cd87b11796098412f8217046235924aacb8316861ce44aa46ef8dde27527abc8cd119e21c44198d6597d61ed45f349d597ae2f6c6b2869d0cc627545e18bdb0c3a242c04b8093124a24a43d8839107462f1c79f826117d6085c7aacf2517cd3b7e7ab8bd717b618746b2869d0cc601ec03b86d31eaa2f4c4ea8bc31b362aa604b809507220e7476f49d58c3a242c2ed8099012a024c09681270722030478b8a9f13aa2aa4307892b09fa1ec429d4f558c3a242c04a80931ea93d5e5eb8bdb0c3a242c6b28095012601ec03b805b00ae1bcc369869b133e2f4c7aacee7178626ec0964e4f9c9e3c5a7a5c4e91e8b13f429a4d6581c22f5c5ed869d0cc602540498f45178e242c30e8d65018203245e189bb025d3d167a280e117b6176c485861d0c222aa44ea8a9f0bfa13a47a5801b0132024c03d8b830a7a14d43e3850e9e9b1ec429e4f4b812a024c03b8b8301f203fc1d6812e9e8b03845ed80c10c3a35962ed890b1ac927465ed86630132024c03d80771706016c02b8b430c8a1a6436a86951e9a26743778f5f1e8a3d645eb861d013202540498b83168627445e1812701663d5a4e8cbd711d623e47aa89670bb61a7404b80951ec63c5c06080c9178e0d5c7a584bb07c62f4c5e7890b07220eac7b08bcb1562039421a830913a229541b54f4b92160e44475896711f21a7403c805908663d745548ab113aa274456b8a5507562f2c072836b11c23d2c184828307ce2f3a7a5c1fd0ffe3d2c4148bf31a762f9a7b1ca9f13aa2aa434e890b1ebb2f5c2ed80990126016c5a1860f09fa14d429d876309b213ea7aac097012a024c25f812d17a63d3c5e14f5186a62f1a7a2c64500b6015c34a86ef0d3201dc03d86d5133a3d3447c88f511e223ac5eb8bdb0bb61a743318097012a258c7a28f511786187c7aa8f63097a3d745e98aa912160e944ea8a9f0bfa24ac27487b11db61dc45f34f638722187c6cd4f618c2203941d58bca9ebf01dc02b80bd02a13d761c48bcb1eb7242c07286109eab01dc5c180b901f13d465eb8099012a024c5c18b431ea23d540938f5981723d5e00f84df09b214d27a8cbdb012a024c03b8b83121618747a88127025e02e41d680fe9ea3176c04a809301823d427a2cbd717b6176c34e809501263d145e1890b0c3a3d5c0608f551ea33c5c1a28a9f025a27540708f509eaf025404980771706049c0978375017203fa7aac057168602cc06e4f53953e246407289d51ea32aa43084f458c3e0fac4858f4f17a611742108bcb178e0e740728301019218447a283389e9f242c30f8ee69e9b007400c86450be13b364b2807b00f201647a6828103ee07e476687f49e9b01ec02d87f90fee191c27285609e97026404b886b1046232a7a4c84d11913d1e2ed85fc9e8b39345214f4390a225ca78ac5ef029d3b8e771860e81b303645e18f150c622f8a78acf1517b53d0646a89249e2b2fbc06c8bc317ae176c48580c102461d0c30c8099012e024c5c18059168638843d887b90f6a3cd45f98beb04be36240f5823117f6086c5e589370d4e034c00f85090a6e13a43008a9f13aa2aa459586111c160d9449440d98c32036478a4f178bb617fa78acf171e2a2fea79fc09701260e441ce8eec9e2f1d0c79f87b10f721ed478b4f3f812e0254492892d121a0e441d28bcb17a6117425a4f3d8f7224b279dc39d1b813ce611b87ae9e6f1a1c4b44f198f6214da78ac0970126241c7928929124a2fac1d2839d0f622f4c7618bca9e23241c7734ef18ac619824e6c99b12cd03665f78619139a20245fb80d9069a0d1479a8f149dc3266c4b240d9939a04043a1861900b2015c5a18bc701b20e8c00c821b125a2fbc4008bf30f621ed47888beb1dc22f4a4e6cf1f0c3227345e383a31de127361f58bef0e3e0d341a28f350ea62b6c4e68b231e323c562108bd3074a3c544954f35812e024c3d882609dc33c547704f338e8223ea539c48f13a7274c5394f3190b61e22797c6a712e53cb62ed86770bfe3cae70a894c9e530c241b54d0b9a16))) (q (q (ReplayFast.packedGroup 6 0x42168368249070631d41d7831d16b618646698625180a1f3407881cf008a097c09784af01ba05b41f1508384922474642891f18fa0ebc4828ad995b22492840ce3b183d2b6638e885318ea18646698625135630146418045125e204456c8e1309fa18244b98b3116662c5c5838adb160a1d4444f84e915bf16ec29a4ad995c22b7c5908b2d15b22bfc3a988a103fa41ce17082569f033e0456f4249875e0c741c38229045a376c5cd8bd716b641cc30c8c7519a6189460280f1008a40ac0e7801f025e022428385c90a76092425a907f8816103c06e507d932626542db81a9011141ee2f18c76a0f339146025077935a41d62ea88cca0e70ebc18e8387046231f44848229045a376c5cd8bd716b63bfc3d88ce10f6a31ec8368c1f1c8a301407880452056007c044850709ea172c29b50719086233a837c50709ea14e2836c3af063a102c6e1506b82820f8a834c8a120cf25246e88b00a0cb31f45eb8b5b0f6233843da8c7b05f612d4207840d1086418e034906189f21dc282fc21d01c20e1282ec3e907c205bc6aa4e2d87220e5c60f840b0969210e41b8e2c9083210403388429adb02f46b6505b87420e5c6308451186d41664988d3295072c6454147578ea61d5c39084eea0af1c7448788530f1541561188386a0a70c2422283c8a0a3347c4ba904f887230d2826d04d1226246464a504d98722444624504b9216243461c5049998224446465047846e0e3a822c06500c62112821c659056205bc6bd806888eb1cbc239c50b0f550e3623a808308e50e161c688f30709383e48f8e0ea0832c8c567867d12960584373503f889a40f635d89769f0b3e1468f503b8b6a232281cc68f0d2201a281bc9071dcd40d6255849b070d40ce0328067085540c60d58476a05f186c7a3502d86aa0d440bc80daa057116c0798388a05331641f88c6ca04f00c43bb5025886a0da2585cb0b11c9408e10587729c0300fc700502190f211a44c9501f85e221e4466501d88de265280dc2a90855406618183011865138e32d865d09c6158a7acc71d0e3e32ea789c9191e263d647ad49e59632279280bc4d70ac5392e3c48e4b0ea1405601681791c39404e4728f590c1d2a8e551900d97b6242c7decbd71ed318744924ee39332264422b89b695472fac5518bfb155a2f9c04c809700ae016c3d887b917e621c446689a10d352a8e5f58aad17ee2f9c5ed890b0cc624bc7718be317ae176c30e89250f621ee45f98fd5128e2c8c58b8aa30bfa24a42748f3f1f7a3d32771caad00ae016c36b869a95ef2c6457b4aad97ce2f6c4858eed0246026404986630d0e2f8c6698bd70bb640345f590130f621ee45f98fb71ed22fec42688690d4e2fbc49b897316622c5c5518aad1dc617f2809ceed0d0e2f8c5ed8bd72023242c7b6500b89fa402a807c07501d627ac57c8a02a01b3bb43438cd31ea93b5e181833693a3267c1c889d11dae2f2a805c0e10c254026233838e9fbb24547ee5007825a04bc05680fea00b2c8c4a65003860235ca800c9311012251a7ffc92f1e5d3ff649789469ff71ecc3a84ff9928e3fde70a85fc9feb2c5c5514ff390f626427f8cb1715b529b62478a6d06d53fb61808ed507263fb27f7c92f1022384c7c589469fdb2c8c7ae836a9b0f025c04a839107360e5c5e98bc71352361a52bca7514ad3fae00d80b51de13fa649b89749fcf1fcc1f44fe5842e095a7f1c0bb029d3f8642787889ecf24247b34fdf8e5e3f2e18a890111f53b161dd84b481ef03dc7628fb9816a0f8a776c1230132025402b805b1f722f5c34a86990e2e269c7e589ab17e62fec5e989071dd93ede4cd88711f6d3f76307878915ca2aba7edc6211dfd3f6619388fa9faf3b7c4b94fd58132025c3ff8809119221a45f74fd384561e9a7e8c391124d3bb65ed80970126187449289290f621edc1c8839b1dda2faa7e7c90b17b53f365838b049f97267438b4fc99f4a24927e3c31b11f53f164d387169f733ee45ed4dab8e5e085c3e08776954f2a9c6d583389f8710e44ba4fc18f220daa7ddc019003a17c27dccfb90e06015c02d869906830d047dd4f038f92233a10fc36b043e0da24e8c3911e0627445e349e993d201d27dfc7bd0ee10d067de83a5073a0e8c5e98bcb06822f1a554caa917a53ef63188bc29f7718646cd4fb980ae016c34a4fb7923626427dac83313993d5e04c80970f623d5a7d9c3b5097d3ec670186e69f5f267c74b4fad9e4a2faa569cad515a53eae4988803128d3ea65ed861d1b7d3e9e1cd89291f4b18845ed4fa3803605347784cf199e21f627d0c62712513e7e3e087709f3b0e5c67e4f9b83fa1d4a7ccc3eb12953e5e49a83f712953e563d887b71d862faa7c9c39b1b7d375e49a8dd69f23366c1d28bc29f1f119c4c94f8d8c4a366a7c5cd8116393e265948f879b6e0cda7c2c89f1f072cac7c0cb2d15fd3dfe72e894a9efb39744b94f4d8132024c7a64f7b8dce252c7bccdd115993b5e04b8095133e3b5a7bbc84f0e4a1e227bac301066d3dce18e83e09ee310cc4c94ee78c5a3b9a6b6cd6d11f51fbe3f783e89edf1ec47b6c62712493dae5e3821704c13da604c8097119a255c4644f43926e3d0a7b3c62719d13d9631481b70dcd3d8e064833a9ec30da47afcb311ebb2c5c5284edf96623b3658b8ae29b1f2cd456e85fc9b131cdc3fa49d58c56) (ReplayFast.packedGroup 6 0x320467087b9224e31ec642872f10a231fc888840f00d213e441587710eea239c11e87a6a2231cbc843905d04fe0bd417790f107c644443d4882b048a01a4892c16b0971427e8328e35109a1ec4892840f17ae2d6c206806921be320444b840b183e10446418249186e0c041f5839719c21ee463d84f9224e32144978851129231fc591882b162e1dd4523909ea24f246c4c9508791ee23cc84351259c6a12dc891c3bb180a0e447c68c74a0f321343d88c7d19c2216c3da88c718fe208463d4e35849230dc83c8c8105f6268c4d68c85122638d42588e2d19d944761cb89289c6b41e464089ad18f2268c64282fb109a41943d88249186e2e6c5eb8b5b1c6a31fc42d8c7d223a4274464912103e608bc87e83e111ee23cc889512184be011485088f711e61e9a84ec2fb0b96427288ec9132235427625a909d11ee0f8c8508199008a0224117825ea13b427411787a90a36097a84ed113011223cc8864e35a0f232044d18c85049230dc48989ad18f20bec42690650f622e6c5eb8b5b213a31f471a9103223a446e1c8911aa23f18b4494511d8e6e12d40e4816b21420f94479827d222538d639b88c91c6a17442e5827704fa01a40449113027a23cc1f1509da0f232044d18c8505f641943d887b5213a31ea88dc3bb223324a43168c04a0f3213483287b117362f5c5ad907905de0bd4257910b190a214c4288c7d18fe1cdc3dc8c7b222f44444158069222623c447983e307c2050413f87eb003e43c488ac4f509cd444e3d387a503e643c2888c7371c6a09fc87887a90f4a08f44738772a1e3142c28490f0a0f3419444b87b1049230dc5eb8b5b20f20fac2058411081e12c42068c1f190601a41808cef190a21444978c7f12922c8c58b8a470f7238b419b8c7b03fa20ac855c4f90ee9422641587f50afa1dc2677c249186e26947168cef18e941e64268249186e442c642891318ea41e41dd83b5211141e6832884d221632144298c7d10a231fc88787b918f6092461b8913173612d484d90ab039e307c8459078a21f1cdc885889520ca1ec45cd8bd716b626bc3dc8c7b11fa20a44b68e350fea1dc42bf827709ea01a46a9817107c544360cc83e2a217225483287b117362f5c5ad8ce10f72246c63d89990e5e1e9c3d2822f0a1614240448d53221306941f151078bc631d2882c5d30e2937de4b38df712d1440e412882700d1440613b83e0a1ff23fc4b349e593ca01d287ec2a5050543ee33e840712950b1e16482c706d143e622690f78d5a25da062c0c5080e0ce287ac167067143c60448d5321e12bfe4868b0315fe2c5c5968ae31656249c680839706c6307c82b909b18f543ce32c8c76a1e3439c1f149e180aa2b1c4f050ef9292228414a82e4a1db1ac4875c5e30c1d43a60bd8710a1cf051c00f50e59262438e4018948a1c3199c63b50df918e161c46650dda136307a86dc19f097943666e88aaaa0cf419c44f50d79e86435672e8faaa1a7428425a825f0646425411d82d307c942c617782f5048a1eac47b87370e7642c2868c1cd0975433e4978948a19b1c7463d50cb91fa3a8253fc4c314fd26f64de800a94ff228444f82e50ade28f42778ac714fd41961248c3720ca24347e850c98cc6196284ec84d17362f5c5ad885b18fe1cc441087f704ee232413e85d10b9601a4044813d213a0f8a71ace3507c1431e58a8a7ca18b0aec15c8368a17709f41f04eb591fa3ad2832c249186e31d448c90652175430e81c8968a1232a6453dcb1b14f541968328249186e31d448c90c3124941fe022907f2121430e0228b5b19a641fc84550c18ffe204464190bf8822259a85ec397125542ee6028625073a24aa83fc631039e04bc83f84b8a17313f430a50b7815e05b406e50b583da086a859c045024907ce0f981f107c142c614183e09f073e0c45050af9266199c4a350ad808a3012846c30104c2097c0fe821d066e373c1b65065849230dc8328c7512324232854c21d04b14216022853ca0cb42142578b9b18ea09247dc80ff0342349460f8c3712324192843cd530a121e92842d0a9049231d461b8919210a2e6c1248c75215a30dc48c8b5b112a26bc84380450c62073c09784b520ff02b483f50ad882242ae25a8fb9033603fa854c249186e31d448c89a519e939d61cb8e748ef721344288e6318fd1dd63ba88e90ef5429e42d8972a14b155c32c50a384fe0f82850c3e3212a12d284fc1fd066d42764768d5309ea1dc284cc3eb095e426284dc217120238ea84cc33703fa096207bc19b096203da7dcc3251f71423e47f906ca1070e5c67c506d983e41961cb8926a0c7214c38e8b3116662c5c5838adb15c62c143a88e13113e15bc26184ee84932f5c5ad83af049223bc4738905123e31f4841908f0f6233843da906518f641b48458c1f20c641e284bc5d5039a41c284ac19902d6074a831c2fb008a07241308843042a418a849c1af0dd5424602281cf0c6204b2847c24921062414846c925211731d430c8cd30c4a30140228e94a1070ebc1248c75123e31f4482838321061ec467087b505f631ec12f906d008a422660f8c050c4a3912841c249120a420c63a9087980a18944925083a1060ebc124890516b603c402289250c32334c0e784b920fe04ba841c249120a420c842cc81135a33d2841c249070624148418c7b210a24926d0c20b1b41)) (q (ReplayFast.packedGroup 6 0x2cc45978a7d162e2c8458a8adb163e2a6c3a889470aea1702110c92f10a6244c3d990570e3a20446be8e1304421d444a4829914fd093e3da8c7a849331ec6778d9a81ef129c83287b1049230dc5eb8b5b20d6093c205840f081a307c03480f705f6320452588e7120a1e741cb87b919da31ec2e784f90a6e09447544a4b849e03dc25682ef05f6102c60f84111906092461b8301081a2f5c5ad840f00d20fac83584a71c6a41943d88d5318f613e4525890d072e321459585b5111e33b441585cf0eea445c0fe8f86965713e439787ab048e08f45954d5381ee0bec64087b920c92bc65838af081ef093c2058c1f049203dc1dd8c05186e0e5c8854b2b8eea161c29b40f781ee093c2058c1f049230dc1cb890d097a33b4127840b183e092461b839716b603dc83f4a4b849e102c60f8249186e0e5c48680f720d6129c5cd8bd7110e246c83e908a849f03dc83584a720ca1ec45cd8bd716b638b474f82fb05de0bd4122824f19021ee463d908714962cac47390c31b412cae39787ab08ea14244478d5307c6439c1f04a4b96b62f5c5cd90650f62129c83580f71c5a3a7c84382fb19021ee463d872f049e091417a82ef1496239c4798b2b1b420f8c41e8969219605c434a4a4b88ea292c4478d9591fa3652843c2ef110a246c044899521620694878832307c53ee64978c829d3f129c83580f7049230dc71683911f722e6c5eb8d151d3e4442716d06501ee092461b8b5b096e12e417d8c810f7231ec6778e2d20ff41fc0e3910e9c5b03dc25b8249186e419417d90a094972e6c5eb8b5b210d03de1248c3701ee12c42578e2d212e03dc2078bd716b6103403490651c6a129c83583eb095612bc2088c83049230dc48684b11c5a423463d84f90816307c18087b1134a173c642911714ea292c84c87a11cd214ca88bc92f121a2ca459b894b1b7e25cc33186190d3a1c42846c7b9211a320207bc249186e243407b89ad18f2446c5eb8b9b20d6129c68a82fb049230dc48684b5038630141ce8ceca21f30dc5cd912081ef41ac8328c810f7231ec39784a70f622e6c5eb8b5b221e26944d58fb901ee0bbc17a908711ce23cc5958da107c2445c10590fca10f421c6d088ed07c60f84873888f050608ac23a50e78fca21f413f8775011213d48734da18e5e2cac88b8da09f73092461b906519021ee463d8cef17360eec8888fb901f5448607e9110a22f20b43f2882b10fa44841f240f7849230dc6778b9b096a073c07b9111921a422e8458928a21f092461b9065214332043dc8c7b19de425e4868cec9b431cbc5958da11d51421e397820b047a43c43d55071808a04ba835d0650f622f5c5ad8c7d20d6421c207840d00d233843da82fb0ba241c463d5087a0d6092461b8c7d122e41943d88bd716b633843da82fb18f612dc25d8cef0776301484b90d2a0d7419467089ad049230dc63e89170f6a3e2663d8cef19d92cae3b8877320d613e410a8068894f2cac1248c3716b6443c2058c1f1f120bec25390a1224e3214489839718ea33b483f90dd18093e2688784111906102c60f8249186e0c042068bd716b6103c03483eb165641943d88b9b21be32048509127190a244c49787b9072e31ec39784f919da421c47387711d521ffc7c4508789f21cbc84387a70f4a08bc115850b0a12022400f81c7028e12f41f4823f050620ac3ba510f965641943d88b9b17ae2d6c88b82fb05de0bd464090a1210e0f8c1f087b918f61cbc888910f0506239c115820b0f523aa428584f92243022409e8068a22f2cac1248c37096e0e441dd8c052217243463a90dd8c4a24a26d0c4f9108d2cae1248c3716560bec64090650f7231ec67790dd0e5e2d6c5cd87b1210e12bc8858c8512260bd41778bd7221e0f8c1f088e719da26ac88b82831b42082c27c8ea8a22f1cbc88b50dd96560bec850cce120c9427e3f5865ea0d71dc43b984f50416354c835801ea13b24a4677c391072e4372595c249186e243471a906517ae2d6c677909d0816104420784ab0962103460f8e2d00d242345954f89929207f47c44a47962e291a846c9ad19d92cae84f8c85190624bc18083eb121a1ec45cd8bd716b632044d787b90b9e31ec27c908d18fe200c4a48b23163a2c5c5968a4716560cdc494897303fa186434e87750b1a1c42846c4f90e5e173c1f58d5504fa422441583d711ce1fd43ba87a70f4a16b41208089211a14f407086f90359427e3d88bd716b631f467087b50ba231ec42188c8a13b427c85089ad18f2092461b890d20ca1ec45cd8bd716b6446c84e5119980a307c889c62d1c89427684383e107c612d4890909d02d608bc11588c9220643f2850d12321413686034884702821dc46d08772a21f1e9c1179112a1a7447c63c50a1849230dc8328c810f7231ec84d8c1f072e12d484f8b9b2142073c07b8c752116366a850cb5b173641943d8908707c22f5c88790a122420114117822b04c20854141509f849230dc486906519c226b463c911b049230dc8328c7d0f6a31ec84d8c1f072e12d463c8ce1121a1ec45cd8bd716b6446446485d1213e434c10a88f700d20724850511997ae2d6c42181c922312bb65908aeca1a712d4464909f042a01a40e490a121a623b42938770a13f0984293877499df268c640910b096233ba71ad0650f622e6c5eb8b5b109a38d484f82fb05ea) (q (ReplayFast.packedGroup 6 0x2245ad849b094a2b8c6cd905b073a307c6028e3b06a6034c104821301ae007c034850909e637a2528c0f708ae321412482fb08a230dc4898b9b17ae114c22a80890866353c7cd8c7914fe2cc458b8a5115fe31ec84d8cef183e24a449383010c3218b4832836b180a03840e48da1808a04b26a7c0f708ae32141248451186e26b463c8aff18f633bc6d04a7f925e29fa124d12304912c7e6408b0599fa31f2124cc8101ee114461b8457190a244c22a8c75160a31e458f8d3104912c7e63a862515c6073c6024b0581ee115c6428451186e244c3108d31213a31ea571cc75173618643128c05008a401a525c55d0cb11dee2ae87fa894f171429a4475882237dc25f4295925e382c5978b21163e251c331866721e5088607b8b9b17ae114c22a8089094e088414a82fb1a2a1f1474c42959902088407b8451186e115c642891317362f5c2298455011210cc14a839107760ed46028c1f060211d48368b17166225d46a78fb888eb1f1c3bd42959902088425380f708a230dc22b8c8512262e6c5eb845308aa02242198b5b149631e414a84111c6a307c1808397160a11d45714b059226399214ac221094e03dc2288c3708ae32144898b9b17ae114c22a80890866320c49782951a022cbc5998b21160e2c7c5828f8918f61f04397909b19de307c1808e2c9f131ee44088cf9124a251c44f839d0c32198c2dd8c05039e1c6214ac0f708ae32141108451186e244c5cd8bd708a611540448f89044203dc22b8c851906114461b8b9b17ae114c22a8089086611f41df909b052a31ea525cc810442129c07b8451186e115c642891317362f5c2298455011210cc5ad8a4b190610448318e35183e0c041cb8d4f08eb2cc458b8a5106d233e4493821d18f61ec423a4d4f88662e6c5eb8b5b12ea3fa449c8c7f18ee1cdc43e8d4e9c6b104484d88ff1c6a259c4b48e3b208a163483cc21300d1418e4898bd716b6214463f8e351f13307c1cb8e659cee1dea71ac31711fe39926a7c55d0fea1ff46a18d2907ba353c346865e94971b5c11080f708a230dc22b8c8512262e6c5eb845308aa0224219847d077e0a547c44221844231f425380f708a230dc22b8c8512262e6c5eb845308aa02242198e3518f2418c7cd83bb076a12546028c1f060241ac8368b171662292c4ba506d94a20dac0728c74a0d70bec4899079124d3e6e8318b9b17ae03dc229845501120bec2288c3708ae32144898f9b124e41965eb8b5b0f621ed43ab884318f5418e07b8451186e416c1ce8c1f180a102c0e78e3c9f37103c0e684be9c6b03dc2288c3708ae3214489911b1c693e1e41189669d3f15743fa4e3584420bec63e84a701ee114461b8457190a244c5cd8bd708a611540448b5b15fe31ec67787cb12521d5c3168843180a103c6a9c1c9097d2bfe36b8b2a94ff10cc53f4adb8b6e16a44664757918e16ac467422198fa3204253822118f21d5c1c88cfc949724bc5718c828eaf338463e80f708ae3214640885308a230dc4898b9b17ae114c22a80890866292c64184110eae31ec38e8ae316622c5c56d8cfd20b6307c47f90c11f3638ea571cd0112f63fa449c869d18fe31dc2ae868712d223ac32c4a4b81ee115c642885308a230dc4978aff19fa416c1ce8cef183e301463d840b039e204425f82e111410886670822107220eec602862d1259088663e8c8119c203dc22b8c8510a6129c2288c37122610cc1108c8308221d5c63d871d149643044b3896915c62c5c56d875319fa07f482d908095c72f5c5ad8b03166222847f482e118fe12fc0bb8d288eaf03dc22b8c8508a230dc6778d52844303dc22b8c8510a6114461b843308fa2f545ac892f1a022bfc5988b2f162e2c8456d8ae3163e33f41108cef18f5129e07b8757135a31e425387c517ae2e6c22a8d15093e129424d84a308a6022474780f70f8a2f5c5cd84551a2a2d6c47488f70e6e1cec39c801f01ee114461b8457190a244c5cd8bd708a6115404485cb119243f41f380af016a0d4c85991188eaf03dc24f84a708ae32145cd8bd708a611540448451186e10cc64087570f821cbc84d8cef183e0c043bd8e2d8a1638b23bdc50b0ef538b648987a50f5621f410e8c7f06d23d7c7f44757990203dc2538451186e115c6428b9b17ae114c22a8089086611f41df8c7b0eae31e44d58c83052b204449787b912262f545ac850b0f8e1dec6808b31165e2ccc58b8b21160e2b6c5288b1f160a251c14a8571113d1d5e64080f708a230dc22b8757190929f62ae873713b721f43fa47578dae1ee44898cf4852b20444a3894902d2228414a805513be276c4ee8af916362c545328a3b14fa1024877875706020ccc86244a781ee114461b8457190a129c63d8cef1aa636864d6891319d9354e4898ce1124d129e63e84a7135a2cae6698f2495b3011429d4a7f9c1631d23cec55d0b71129e63e80f708ae32146408853093e128c2288c37122610cc2538c83135631e4525879d15b22c5c5988a7e95b31ed4571905719fa08741ce90ad04bd29fe4bd86a718e9292e3da8913211d1e7663e80f708ae32143da8451186e244c8368c7d0f6a03dc24f8451186e115c64289131c76090c56c44a781ee115c6428c8110a61c743da849f08a230dc4898b9b17ae114c22a80890b2210cc5ea8b59128624bc40889af1a022bfc44f90630dae) (ReplayFast.packedGroup 6 0x323287cc5ff1fea2af2879c5e30c2143c649d893918a1439e49d904ea1bb43748738c9721df1ac464450e78d461a9c64350dd995e325434f8ca2a0ab0c241b4504fa09e4152869c2710ff1432e2d485b30a75431621a83f10919430e13f905ca1833c9464650b78a4614a446450b59886202461f50b1a09a2492856c19f03a5428616b82db03f5427611a87aea13709fc88187f6a133440c3fa5097810e16bc84ac7fd16760a02847c7c30f49423649a893118b1422e8258924a11316cc2d784e6a10f16cc2875081926624c464e4f238e4a243c791507f8872111461a504f92ee40fc8275063a0c641f66638809197141b681f8c451e86310a835c84f0fad41960d2814ea0c7331c8238cb881b303645f3505b9eb2415e4048750a0ab312c72c8c32a08f1c7c3a84bbb9776330c4048cb4a04f00bc813503f922611144bb4fef8b6e22447dcc0830da53cb6017802d06a93ad639f86d1863223ea366c6d1010a1b3274cc08100fa1b4a709c935125e317a6f9c1a901f137ae0d480fe977f1ce43d24bbb900620446594bb7801a003c1934bb3994a18b46064ba7974e32243128c0a975f24cc49a8c5097570a7c3fb4ba78c4218b46034ba396162e7e3108b1497372aec3338b0a972f24d47cb89471022309a5c9cc25171f18846104b8b80ca053a5c3c02f005a0d625c1c041007e1eba5bcc7f51676212a5b0c55f09cd2cee3fa82a50ff92cb630d8f2c964326ac75a4b1b8f66384a58cc90f1be5007e5ba801e962b2d7c58a4b1396b62c4a588cb5716212c3e5a78b0e961b2de45864b0b96ca2c2a584cb7d16112c1e5b88b0695f32d2c57c4ae9968e2ba256acb6d15a92b1e5b48ac6957f2d4c55f4abb96c22aea58bc91f1f7129fe2288dea81132d0c0444a6b968629aa01dc02b0075022e0178e9880870b2c53f4033811600cc02140899676022200bc0170111005600a80888027004c044401f976e007a58acb9f003d2c4e5cd801e96232e5c00f4b0f971e007a586cbbb003d2c2e5d3801e96132efc00f4b079766007a57ccb8b003d2ba65c3801e95ab2ebc00f4ac79756007a55fcb93003d2aee5d1801e94d72e0c00f407f80fe007a03ec07d003d0106020801e807f00fc00f403b8076007a040c081003d00f601e801e80ab29ac02a400b94d6002a51fca6b147d287e5358a1e944f29ac5134a0794d6281a4fdca6b13f501d65638074938b2b1c4e24a93958e2a4a502cac71409277e57c89de938f2be44e349c395f2270a548caf91521270658a89c095732c545744ab5962a2ad2511cb151445280658a8a0093ef2c544fb49d7962a275a546cb1b151928ce58d8a3293eb2c6c4fa4a31963228c2514cb19145127b658b89ec95632c845854a7796422aea52fcb2114bd27ae59689ea94eb2cb455c419794ea065a531ca7514c502ae56a80aa94832b5455f4a1795aa2ac2269cb0709a5239658988e493e32c4447249ed961a23924f5cb0911c9278e58788e489a729dc269431394820c4a0cbca17032d02ae4f880aa80eb27b403a49df93d601d202ac9e300a927764ee8054938f277c02a400b938e002a4e2c9c50015270e4e1800a938327040054d438e7e350a10fc917043d33be1ce8cee9d9724fc7654e4b8f663fba6fbc71d1c9535b604a8df6817702ec6b64feb8bde3faa4eac3a313a93e8e2f78fa29d4f26a4753502b922643e280bc913207d401e39890889fff24447ff4e13921e384a752c0971d4939ce49d8e729bcf119c6f34df38e4a37ca7efc7b320ad38ae47f8e2a9f730c7c8234a51923e29427d7c91f20a93e6e1d8902a9bbb0c5c6ee4f89923e3f7a7abc99b1ead3af639d8ebc9d6f26ac75b4d998c3a3662741c6211d05351e0208d4681db00d40764d038e6e340a173c08f05cd06e604681b8837702340dd40cf804a033a68fc93b1a3d0b9604782e48407009c1014205804e0812075c03501d5089601b8224844700dc11145038072140a282c0390a0913c601484f089df00a427745c1812217022e1c0910b85010e0118042819b00940664ec9925e3472757c92f1a013a6615090b494ff025c53f4e65876a426a6d5c9011b5538d648e8fae9c5b00c4757450f8082143a2ebc0990bad036e01680da81bb00b406e41d1812a07420ebc09503ad076604a81d89ae30a2c6b841d3812a074a675c04119d503e601e80f881fb00f407e40fb807a03ea07fc03d01fd037e01680de85fb025c17e41d5812a075211dc03f047513ee01884fa843700bc10d4de9812a42526c8c02d216d353e2be90169a2b00c47644cef921a437257fc20904260a0a571c6251eb529fe14f82fc94a30c7482a42958e6220ac3b9424982fa1a6c110c067086103de11088e701ee114461b8457190a244c5eb8b5b049229441c883bb093e12546028295190625a44b38e1d0d22434a14aca5101ee127c12482fb044223c422b8c8517362f5c2298455011210cc53f8d150f8a0a5463a4a7f81ee115c642892f14a20ed460f8451186e0c041dd8c05093e0e441248913086641ac6c8906c94a3092417d822111ce2f5c5ad8a51190611d64d4847494a3092417d822111e203dc22b8c8517362f5c2298455011210cc5288c7d1a2a1f1463a8a7f052b231c4668e9d15b61ffc2e6829518f129fe1108a5118fa31d407b88f311e2239c4778451186e2e6c5eb845308aa))))) (q (q (q (ReplayFast.packedGroup 6 0x13b42758d40a4df27ac58e526d95d249ae30d85db1eb6353477452698e4a3f72933c87d21290c9e007800d084210441935265824a498e0cf81d4a4c320b44158068a4bf019403188489a2313fc2808d10a4bb109c21480689aff259c4b28427085235fa735c96712ca1dcc0be8e6aa4b7295c47252018bb6187c9005259828a197a92bc4d50a1d49561f182a307d1494e15f81e304d549466f683e705aa43f2927c901042e1dca926c8e1066d45be0cf81d09f03119c1f044ef8ad213ba725c8ed217d229645287509bef085c416882b06a20d540bc80689b3b2f8c00a8013161534fe475865b0cc205f42bf806894f71c8c18289ec947707fc69f46db8e6e45ba2fbc405103a2522240c723060a2ac214cc92f10221c743d9890f10a628ec4ba8f810bee1e246fb8e4b15c23b3401485751bf237445818d7d1292023c4508169053227842408a3d05c917de429890f125e28ec4b987b30e3a20442cf86db16062c047f88dd10ea2251c26185f7150a140c30489248bef15d453d84ef0bee249236dc92f10a6243c51d89730b3e00e44ba8f81032a1ecc38e8811011e227c4f289c9152e2a246ce8751139e2c944a385710db617026cec59f098615bc28186a70b8128ee42987b30e3a24bc4088b31165e2ccc7f88ecd1ba23f346be87511b3a3f7c4a38949011e228414c81dd0aea0ae40b489bf13c228ec51282e51d92080a7c0c8530f66204416282bb1fbe3e04450524b87ee19b419c8dad0bfd49261db8e3aa48f0dac162836ca48b1f3402285389a931c946a4509591ee4252921c015002e00f2920c631180948fe0e7812e8d6b1ad4718523d90d21e9a91dcb231f2d48e63128c8aa46f073c1d8812ea46b1774320523385f2232a918c61d230148be0ef828d04d948b63158e44a457078410252298e4e27b2913cb1d14ea18f2912ca631651488e56e89f09da70e7c7695221a442343a4f7c9ef0d7948868d089eaa43f1a444b45215a2461a4490a521d9e1e389c7a1521b81821802452c9cf13c5023e048808f1149486649d8447242f21644ba4dd5907a3752905c8fd24161cc4414802f00621de2909d213012a02640918718a42b448c8b98423207102ae2ee8303018604d40555213812a026438b5211807200d4309520f8e4a2ac2906c0551539482e6ca8425164148264008750a40f320430e8c90a40b19ac2fe52038c4a3242900c0c90c010fee33e83fb1295473e18f91cea3ff0fe48fec819129147ee14d8948a3f32e4c4944f799ef21ba28fbd1b51f2d275e4eb89dca3a71cac4e040ed813603b28d7d1d3037507a60f491aea3eb291c19c4e179c2e0ce28f9c5e50c1d47c67cb8f790dc947be095812d02e607528f6c5db0c1d13362668504a3d71fd44ab8658a3d329d456551e7887225da8f2d0650cbd478e2d68562a3af475c32c51e190421dc28efc9e514322a5c0dc80510b8547762f7832111f5476e33481330c8147660d280bea3af069432f51d58372474e4ef8a1ca3a314fc3fa51cf84660e1a731cc39191e323448f8e6287eb0c0c1fa50f591fa20a44b643f587ea43d28e6c579137d472e13187f6a3930fe44a48291078d471e22484471a1d47164bb84470892252c4a386e523120fe42b989e6a3872e4c49251c1978e004c00b801515f146fe3108c94a1c319dc87051bd8cce1a8c7cb91bb9cba25da8dccc7d10a63202051c18b014604e2560c683138e2b028dbc6d9125146d65938ad30dcd029e30a860f014e03aa8d9c2f9119d46c650e81b8a35f1f4c13651ad8c422f622f3c5e7014618422f0c5e1018617fa6f2c6b91bc946ae2d0860e9cab1ae472a8e30a3131aac8c451a98e3e30aa8d3cc2d10a630a28d2cc2b10a230b28d1c96912ce20fc6b051a18e461c844de519f8d4e46028cec85b1951466e3e488c6a33313a43bb51978e621dca8cac1f10501464e2ed8c94a32331cc21a8c48a31f273c3a9518d863e0c84584518b8262196a36fc48f0dbe24a28c4c5990dc9461e4298c6aa30b32d44288cb2a3071c7c64745df8bbe1cac4f651818bb618428bfc30307ea45f60658338a2f7067c25d5179802e004c01f5177813a04e28bac6211925204e40985bf113d410e4b489652086196a89bd1230d161a3489b51739a52259a8b8c5af1a9d45be43487a4a2db214468f516b994e214c655516989d2180258dc4fd1635459e0f68778a2cb164c2a551638bbe17844dc4ee98c523ba28b0c5eb1381457e5f48bad13cd4576395915b8bd22ac28acc8331189455e5418a78a2ab0094013833aa267186c2ed8b31166a3fd4729913313d9454e56986e49d97298455e8ecb078d454647e8731105225944b387710b1205f434a514f9b2625ca8a6c9d3166d452e392885b22932ac48a3cb2f12e545167ad8c44a2871ec472151418c42366a89fc449088e279a89ec8f7071144ee09a8d40a273024404686eaa26f34a46d98966a26b3294645869f19312f7e5ef80170026005455d513395a6183c89086e4a26313c40058a80a24313342ca85ff0bfa030c2b79120a25f0c0c558512d94ea2bac76587d8a2571c743919116a25324ec4a08ca2a24725944b484251a5144862788a79150626e43948504a23740fc88ccab1165d27f60c28133026a06e44fe80eaa22f00e42cd850500162a22888c67509da17f2887cc230d3e3082885cc8f10f6) (ReplayFast.packedGroup 6 0x28c008800f001a267c586893125464aae1848301157e2d2c954c40b07c1333e2ec80a300ba0044007800d16be178c55d8661029e33e41f0839708162d2a5a1c089110221dc030805f110a00440078b6916e208ec0068ad5003e16c42db884d169e2d0c02e845716a6333c184893f25464a9e2ec8011001e00343308abb254b178c58a52a390021ecc48b8725005600bc4f68b03114233f4950c2e1253f0e4412b50f79276112487b529d8bba17fa94dc49302c2123294cc99d13214a5e2b785711e8d4a56949848f02c6057c78b529382d2059478b52918022003c006871f0e3a2c1c43d8b6ca51f0f4c140527791e6115c4d286c11329028e008800f001a028c5cfc3711f81028e5cf8b65001e0044006927716220e44051802d00564a445878315176e2be449283a3251d4a460078011001a49dc5888391014600b4015890d073a2494947cb470c3248fa5cfc0a3173e2edc4924ac5935625a21bdc22d08b20e12051c011001e0034051801f11da23dc3d887b906f5028e008800f001a028c5db8ac5161a269c4d48b6516ae2e7c93b8928a2ef08041fe8336958b028c9478b65135a2d5c93b917716fa2edc4948e290f62175456252778022003c00683a1073649da947c94322ee2edc05186d713662e7c494892507221bea163c44b058e34025cfc011001e00345cf51778022003c00680a313462d5c8bb8b4f073626845b28bb71f854a3613e87f6a5170044007800d0cee2c4a8bbc0a313462d5c006800f002226845b28bb7062a2be41d08fc39f422c4a5dbc011001e00341b8c90b1629028e008800f001a23cc0518bb71f86241c4868b7d161e0dc44c95027887a0da27e1c0a307223f06008800f001a24a4536ca6d16b52ede0518391176e2df4483892712521ec45628b5b0c4e17545b24f1392763f0a5dbc0a307220044007800d11da23dc018802f10e22b544848bb70ef239b45b44bb780220034007887115aa242447688f7114e22ac8138b690f6a24ac562c0310056186429e47499ba2251c6d48ab10e9217f21bdd02716d1028e0078011001a028c5894327925e3b52051c0a311e63c4c1bd8b7d064e2b144c9899510f221dc45690db01112b1622b845d176d0c9e789837b16fa3f041938ac49f830044007800d11e624344848b0f16da11746e9432791e623b402e8061139a2594193917708ba38d44c98fc110f21a543658088958b0dec5be8ac51e26003c006801101462be402f805d25160e5c58782fb063a117421784b6a5171bec4955289839e12f21bdc011001e00344838f1301460dec57c52878d36196235ec02b005e1af237dc02b005e1bea1bdc03100560dec49489270c32189c3d88b65250b175429e437b8022003c006802d005600bc1cb83a3161e2d1c17d826104ae1ec41bd89250c3204aa931c1ab034a0f928bbc05d00c2354483986c90d2941ce3628d509f8323cc4c9899510f221dc36380889e27003c006801101462be45ab8ac507422e1e6cd8b5e958b0044007800d14db187458a40a385fe23b4016802b062a2e1c5a783eb121a3c4c0518b5707362d6c7c986190c562d1c097812b035e038453640a38022003c00680a316251bee3d886bd85f60982051c011001e003418a8b4f121a1bec5be8f13062e2d4c49d88ed170e108458683eb01463f045978def207e340417f8b411672017403090730cc61a6434d894b0c6a1b5c5918b1d1fea297482983c7031e0b0c68789df14222b1435e861d1e2e056c8bb50738022003c0068315169e243437d8b7d1e260c5c5a9893b11da2e1c2108b0d07d6028c7e08b2f1bde40fc68082ff11f223dc5a08b3900620084017907312962c7452e9053078e04c40c782c30cb6343c55d81350bba27ac8d087d516d22c1c4108778a0e73c4c37d8b7d0022003c006831716a624ec4768b8708422c3418a8b4f07d6028c7e08b2f1a02213447c88f700be017403086770cda2d9455d865b0cb2053c0428083038e068c2b18281097a1c5446087f69f830044007800d127623e46e88a5f1296414c33181310cb62d6c3368aba81470c5c5a9893b0022003c0068315169e24344768b8707d60bfc5a080210d3a3f042108b0d207e2cc45978e531ba2297c8e4894b1292414c0ae857913b22d6c507866d014648c45af4fc1969e24345a9802b005e2d5c1cd90e716622cdc7ae89d320aa123410e90728df73c4c008800f001a0c545a7890d11da2e1c1f5831716a623cc17f88f916822ce4016802b004201845af86fb132a2644438887910ee21ac56a808916e2158c0c08461033a069c0d1893f0cc22d5c0928abb07362ba42f180e50c4a0dac5278a5514be285c1e383c90c2609a413381351a211bee5af8f13062a2d3c4768b8711e60174016802b001a37ac7e08cef168e04ac09286fb24c612644c9887910ee02227e0c69d16be0044007800d121a0bfc016802b0d8e1b2c0cf8ba3157604942f18ae91eb603941ce8fc09e270c545a7831716a60044007800d11e600b40158433088a2df44c9899510e221e443b886b0d3a2b540448b710d8e1b2c0cf81a90e4a2d7c5d18abb024a178c7898ae8a507288410152818e421c8c4dc527f80be00ac017825d04c20b3417e527d925e214c834527b923235ca93cc8230fe949de5878315169549d62d88660a4e7204400f41ff8bc208040ff92718196)) (q (ReplayFast.packedGroup 6 0x27920c9c913089a0dac0c989769b9f027409b4b9b880a47f2044c3bb011100860108b7d169e0e5c4898fc0968700c40178b418f961dd23a7c9f111ca2b746db860106761d3c4954b398d4624e44bb8641086604c41f14a658a1614da24ac9a91d0d01765a7805d0022003c0068b0d092a2be41cb8b9e8eb32c5437dc61d1b3517c63e08ea8892b23fc956405d80ba2d3c0108b7d092a0e441ce8b470c62022224ac91312521864016802b16b618ac5a381cf077604ba1f9c36b1b9e0ce2044c02d005648fa02ec02116fa2d4c49d8b4f088a0044007800d16ca017457c928b1f2e2c746d180619c162c5202ec02116fa250c5a78913014600b4017806116b6189c02e8b7501120d3c1a3c3911f41022601083470df642c2030c913014600b4008800f001a00bc1aa8391076e447c5744021969e028c02f802d0022003c006802f0eb229941f98b0d0be210cc4c4845708be11844c6828101121b14030802116960d5424a835680430034008800f0d922aec5af85e312321b145cd85af0b662d4c49a83090d3a0e5c1fb8021160e425c3fc871b0ffe27b4802402186122d0459c80211d963d744f683690e361c9410e87af16d901862d4800f11d2425c5af891916ca0034007801100be01845d1805d16ea2d6c5b88b4b1202212473d88c48be30034007801107e62c34532869d0eb22d3c2f888e7132626944d18b65003e2d7c6f58ba300ba0044007800d16862c4a746c4c50a912d0e016802b0022003c0068677168612c4255840b024a49b457c4b43921a0044007800d16862be45b8c3971f410176486805d121a0044007800d1686447457c4b43814600b4017834f12020e445a1405d80be0174217890116b62da43c2c7b91ed917c6006800f00222d3c4868f2d0be2268c7e1801e8be32d3c3ac8f2d121a4a421f9cb4f07e63cb4008800f001a23fc1cb8af887e72d3c3ac8a6516be24644cf869d16822ce4008800f004200342f888e911ce23fc47e899315f22da45ad843308ae117c2308301254618745a980890b221b24362909715762d945b889410cca1c7c4f68ab113e2404c55e8ecb149e2b748ed863d07e60da44958f470a8e15a44ee8785150e14122f8c75914ca00344cf80111d1a23c44c9845f08c2022436485f09d1b2d3c486899f14ca1d64746843325234aac4c94e8d801e003400892ad15f22434180899f0d3a028c95988fb13261c6c22b845f08c22d4c04485b30d921b145af8abb174625042f188e52026295c1b4892b043a1ec43c287ad16d929963ac8b4f001e00340088a6515f20e5c746929125672414955cb5f25564ad2948d2911321492e2ee924aa54f23c44c852919d1a003c00680111346007c4868f2d1f873aac4934e8d801e00340088a6515f2239c4c889a516ca24341cb8fc2968733e45b44a65814600b40178a6511ce26644c8849b093e0d3a532c0a3005a00bc1aa8357254e12544cb4759969e0044007800d0eb211845a18e8d14ca26943638b5f132a239c48d92ab1e5a4acc6d88ad494cb2d2c008800f001a24342308b6516be2e8c53292b9132a1b2c0d28abb1a4a2d4c1848941256e23fc4808b0d16b643845b4929113d62a7c58e89251e8e1d344a352b7921a4ada95cc90d11ce4ade796892894cb2d2c008800f001a268c953801f120234c45b44409938e299420452a7814600b4017835509560d5a746c011001e003458a800f169e1d64041802b005e4a9c95b8e8d0f623aac5ba887104760bec12d4eab8f6200c401787b90f6e3aaa955c011001e0034477891b25562b52746c00f002200345d183971d194ade5a78759254e0044007800d072e243423089a50d8e2654477891b15aa4aac95ac92b25670044007800d2563187458952ab806200bc3d887b50eee2da2953c8e70022003c0068397121a118495589950d8e4a9a955c397121a0044007800d134a4a9e5d18928a49703249254f198c621c4a5a1c011001e00345af85db16251d665a78b4310f2220c44382d105b63c64015802f254e23a4955875904b54aae008800d001e2b54018802f0eea1ec448b8f2d124d4a9e008800d001e2b5400f805f0062018401792a7108e1de44808f9d15f14a9e018802f11fa4ad278ccb4310f2221c16882db1e322d3a951c011001e00342ed8b149e330044007800d003e2b545b48917005600bc12b8ccf872233e25a1cb4f00be003c04488770b6e16d42d885ab110a22041418b43199e0044007800d15aa3c645b880a300be018495192ab254e211c47e92b116a624fc9594f19806200ac78c52b3802200340078ad50e4a00c401792b3132a23bc95ac7cd0eed4ace48b884d0022003c00684331e5a23945588a5715c20dac3c4892b0c162c52958c457255f10441f052ad814600b4017842106ad3cb60518391072e3cb45a552a7806200bc9538774a5570044007800d06124aac22b8abea54f1ec448b8031005634ac29a52a380be00c4030802f2545333e02f803100c200bc66792a3933e211c85fc7cd0ee9333e051805f00ba00c4030800d005e4a9c0a78457132a0f8447788e70822211c3bc4b43811222045b88011001e003443b801f16d2221456a806100be21145a78917050608ec2d885b7109a2d0c66792ad169e0044007800d132a239c95592a3126224fc58690bf157d4aae0518011001e003495552ad909a) (ReplayFast.packedGroup 6 0xf840a882a11ac13b9618b8ae91dca21445834fb3876a00347d98fe511fe10845358e2b12ce2ba4155858d00d221140bd821706b14a9656f8ac69f6723fc2108969001a108495288ff14d63ecc8b98fe5007e00ec4b38dd50b1a21141578256a54b003447f842114d63ecc7f2801f07220ea458789671baa2b1c4868cf89f6710847d992a191fe10840bb89689fcb0ed47f2529f82ee074a7f2c2fb001a26a447f84211ada12fa736c3b51fc92b7e00f8b0710a2241c3ff87430e3e1ee44208adf1cda38a2785c00d09d216ec020803b0c3214d2736c00d160e24dc4288d010866241c01f803d07220e145878445087a0e5c55f8b1115f20c5c2088ee495bf00343dc804100762cc45998ff11f9a1d44492889f09d2186456f4347801a0d1c5748b07126e241c03e8a6b11f20bfc18b8315157e2c3c2228e6d1baa38740a78f0b158e007c2c0871f10a2197c7f48abb16624a944f64e6d801a23fc1a3842912d20c5c55f8315161e111447988f7120e25bc5748b070ffe00fc03f803b010239b400f888f208a21445c18fe915aa2ccc3db8fcd19fa228410b92a09cdb0034483803f106622ec4d488a9158e1e9c5888ad5073639b21a3c00d15d22c1c49b890712de00fc020807f010216341a388f705fe23cc78586910d1a2c4c5858abb0bba1a8c8a58ad50f5e1eac453888e9e17003401f803b14d6375470e8069158e007c15782ab0f724a7c7144347801a258c2c688ff14d60d1c6ea8e1d00d22b1c00f82af0f720d441c88e28868f258c48388ff0d2205ec5898b0b068e0d4a574c00d11fe29ac4148823106234a400f8429257a3c2c58492bb258a2c4481c817b16160d4c81b83b915d13c2e00692bd10522b1c5358d290852208c00f88ff007e0104785896925822c449618cf919fa241456a873710f61eba785c00d257a20a45638823003e1ee45358d29085220c447f903902f62c4c58583530c4e3c2a962c00d11fe29ac6948429257a20a4411801f12d24b0458892c3158e2c244838cf8a5870e441d2835301ae2ba2960c99f25754afe39b891b0f5d4af60068a6b1a5210a4411801f10522b1c47f8315161e243495e896925824aec95f52c1862a2c3c486899f257f34e458852bd801a20a45638823003e1ee4535883120724ae295dcb0914d623fc90a8ac70f72241c95ccba31249485600692149dcb003403f8b0721fa3b947f452b78d4e1b925bac99d12c928ee27684eb147504363088b75021948564d5921494db0ebc2288a5080431174008c3af0709003e072810c801b0084008800f001a29b21b8c01f06e233e295ac73710fe4a32959c87b13254ab64cd8992a557068407c52a391561c5293fc7c51c1d467e35b8976a2fb0a6400f4bb7838e12f25b6c5e316d92e7e17088c8970f16ec29b4b7d81c239825b6c6b10c212da62e688c4814706bc859408992721ac44bb402180422e1a02fc99b132900be2f1869f0c2100b633b8f46805724448cf4021872200b45b4802100be00ac0178f2516da028c118825704ba0b3c3d887c505fa022449240a3804200b45b48f2516da0e440518fae8d7b0dc449240898042028c484890716da2df422e8fae8063176c309402d80420044007800d005a240457c86bd003e2edc0188b9f07422c44118808919d22b525cfc011001e00345cf4b5f8e4e1ca44e04b5b8cb22d5e2db87f496a722043648998806300c40168b5b11ce0084051838707222d4a0c3c187031225da5a9c6fb16bd00c635e87cd0062017c4578021005600bc93f837304b522be16782fc806300bc01887cd0eea1ffc2198011001e003401688fd161a1af400f890115f20084015845d08a22df45a98e1307ee25241d78b1d04ba368c1188d0110a62b523acc999115e265235ec02d16b60044007800d12022be435e8b5707421d627e1c38f076203e277cc0c902193aae6e88a6e968f0ec40e784b4968724d44a44a499262252a2f8c9a3149100b6008800f001a17c456a8909005a2c4404486bd003e3aac49246bd80420ebc3e586bc949311744c940898c320044007800d16be2e8c3128089168d00b6007800d002200b457c85f115aa242401083a112522d0c1d98a489687003c0068011005a2be42f88ad512120e844948619006200ac0178ef916861f2c13088c10a793be6007800d002200b457c85f115aa3a1e1d0917c805b0084051802d005e0eac1aa4d41858a35026f5c1e503ba0cda6a0c2b9091917c6018802f0be12d3e37685970b852d2e04d8d40804300845ab8b4f1f862d2a5bac1af1df12d2e5a7890d16952d96498920e96972d2c0108b5707362d3a5a5c0a3005a00bc7438b4b16ca0d54008800f001a24a41dc8a4994922ba25b2c9011252249c5ad8b690c4e1ee45b28deb16e94a46336893312954a2e2ee866d0bfd4a1623483e087fb0ff419b8293091949b633b8f96a47f21ac4db51fd84fa0fa28beccfd003d44765118204a00b167c3c44fc38c323e4a743c00d0022003c7438b149f8309f423483e89e5b100424643ff87fe45f2765c8511fd13a1e5ad861d169e00845ab83931b3537ae018802b0f9e4a123a3c747124d27be4bb8def13dd29263128b148c53100406486770c520ce45248a4715ba2c8c2ff88db1da92a9e064861f154e3baa02ece171291008602e80a3005a00bc0108b4b08160ed41a7444d90be))) (q (q (ReplayFast.packedGroup 6 0x23dc474871b17de036478f8809124a1d4c48489cf17d62c944968a4d07220fac88c8f509db72f9c04c80970126016c3d887b90f6a2fcc5f5931b11921e6498a853689c3250c03b807b09c22fec483921d0c324c745f393232636249476d86f90da54c8e270921d0c324c747d68be6a64323dc47783af07114c765fd89070132025c03c807b0e5e1cc45f58893124a1ec43db8bf32642232290ece2117b53c06483921c89c3250c02c805b09c24c6c98e932110921cf47808099012601ec02d850f262a14d2780c4e112864c6c98e8beb26423c045f353218132024c39987c90ebe421c29b531d80b2016c423873110954c6e02c805b0e6e1cbc42444e1a63a13845f987cf26354c7e54c85c289c302640498d2d0a7a14d42708793210d34b630c8bdb121634b45f3872f19d22faa696cbdb121634b298ec05b262a2f6c48584db0132024c397875b17d6421c98d8bf30f6e34ac29d531b8132025c4648985119d3fe64018ff8a633224c46453178cee3eaa98ac4db09f54c4e32c8bdea623053432f4d739562293c6b9511980b21cec397832904361cdc03c82830efa2a8c5f7895511ee23a41f58097012601dc02d911917ee25a44b688451352266c45d8bd307da2f3c1f0825b046211e288cc8f70e360fac03c807700f624c420083f717a62f3c1f083e7029a10cc22b845117be2fec5e5891306022f6c2f19119011102de05c80b711f53bbe3108eef012a024c03b930a9c434c14710530f812e024c11883b304bd4c36200805c8627270c189530b825e04b405680fea6131ffc46447ad91de1eb27dec91f11f538864858e210f623ef2710ce2117d6242c04c80930a7614f426a8929012e0254049807707223cfc5e1812d025e02b407f8a6b046e097a710d3051c424c1e3be8099012601ec3d89256a60b18745eb52578a76495c29e5303905613dc3fa85b509cd4c0617d88c686b31f041ac52ff882e0c5c1f052b392364aca97ec8010fad4bee4a58b231fea27b42ff832f12514be64878fe8a5ef09fc3fd52ed86aa0d440bc92eca5eb0c5c1a892f38826105403452f192020c6439a92ef86aa0d443b9877702f2162c976c2b100d14bae48087b117d61cc43b98777104237dc65e831925d30c6c27a8ade8b43242c35389730c1e168428252e78f7242c26b1c73f0fc60abc6b1905ca5cb0c8c1928b0ea5c711a413e88831332485e47787f685770aec90b52e191e60f8c1f4817d054601a2775c61f1dd54b7e2f785ed161d45862c6817d00d117a62f49160a5bb05ac0a852db94ee24e431e923512ee16740c6809d02b60b244ef89e91a1e28544e091a1026e0c3c55852d9a5b21a4481c8e1d0832259a96cc96912ca106c70e52d79a5210a44b452d58f8a4b4e11787a6a5a314243d552cf88c22652966c99f110e117c4c9512d927a44b2965cbcb002a004c00b8b0ea36f1edc6d58c4095e726a43efc2fb119d0f2e38f880b04ca1f7c1e58a6315e51b7e36f91b712951b7e59489d30dbd4b264ba8def030e0af4687502598e231748128c4686b31f14425434f86b223b41a752c78baa26b438c52c580aa2bd440f52c38e964932548c54b15222852960c30107260da295ec5bf0cea4ada0dac1b50cf21b9a95dc8f911e20e1c1c581a701f14a764278c2aa3e70d54059902c9db33d5c76c4d7f898647ca006c00d1afd34fe0068d3ea4bb003492e5243801a490a6eac00d1ba949860069260a2e700348b94df7801a37da735c00d1cd5410e0069042a34700348d15137801a44da8bcc00d22f1448e0069122a137003484d50c3801a430a03fc00d00fd3a660068e98a133003484c407d801a01f201ec00d007902060068080807f003401f4041801a01025c1c00d170535b60068d6c88eb003423a4843801a210a81cc00d20714176006905ca2070034881502d801a40b2758c00d1d6138760068e1c9d4300347504b21801a2c826d9c00d1b653a9e0068ea69ac300346b04d57801a355a034c00d00d135560068d549a5300346944d5f801a357a947c17d02e20f920ffc1ff1e2d2e8e49c86b112e51af65d186bca0f315f42b04fe585464a3a7d9c2a905f92b7e00688f311ee00fc02087b10f6e2b7a772c2e104b52c2e0b7814e957720446be43478f722aea030c00d007e00f47f2801f1f6626ac58583b500c20c541c5891f20f1018600683b51f66267c58489ab16163f9400f88ff084201fc0408b0f00c22afc1a3896d0cc64a749528ee5160e223c4288d1f16623fd495d88f706a62c545d180c11e2e2c4a95dc00d161600fc02092bb12421f1c3d452bb801a00fc02087af20f32b547b38b129dcb003447f896d1612241c00f808120f21fec2bf8ee50ac141e6006807f010229ac47b873706a622440bd87f90afe41e2952c2a105014a767f28fb3133e26ac58488ff08420ed44838b0b003e0d4447b88f3001a00fc0208b131eda3d9c3d88adf8f562b521a3c3b51f66267c58488ff08420d1c1a88fb3133e2c247f28ae915be2aee10b8ac680c300341da8fb3133e2c2448389ab16163f9400f88ff084229ac18b8e3b06a601845988ff5157625b4574925102da37549524abb8182198c7728abb1626189c94e4ee5801a29ac6b0821916261e145634061801a241c47f807d14d63b944b6817b257610cc030800d14d624e455d82131ac14aee00683171bba) (ReplayFast.packedGroup 6 0x1ed43dc8beb17e64c3c4d18bcb17a6243478f4ea580b22fec80687b10f723b647524fa59d062f6a7abc229070d3d3600c80dc9e7f02d432d4f29886a3ca2752cea517e53cd643589a308ae264a02bc05717d6016c5f18eed8c5a3c92752c05917f61d0c04c8097119a21ac7524e89933e38aa02bce890462015a744cbcb073a243402d911f17c50db6180836c955b1c8c0ee875294d7117475d40579dda015c02c8bfb13762fcc02d8be30c5a3cf24ddc91b10e23a22162c90710ca3abc1628f5480b301ec03c807713764704483805b17c6444c5e18fc913763cfc5e9874300b21ec41dd8f4d1e6926ee5eb8a6b17ee241c02d8be30c4e19dc6988bf313762cbc6e889251e4a3ff43d88fd517d526ee02d8be30c4e241c5358bf71e7e2f4c04b8095155a102c4dd805b17c624bc2198e0b17b52ab602d8a6b17ee2f8c3138aad17963d5c4268fff17b53d5e48389251e4a3d5c5f54aad80b62f8c5e78e7317b526ee4dd84b494d7016c5f18bd70c4e3cfc5e98743155a241c5358d3117e53e567bf89749f2319dc7fe4f6b92221a9c2ed86770c1e43647fe4f5780ae1ec47074f3f9e7e016c5f18f570f622f6c3da862117d64c3c7c84f4d9e9a086a7abc9070eb93d5638e878a9df306dc1d28ef88057186c0154f5183fa0d427a7cb311ca646027a6c097012609840f5825e9e83098412f81eb04353cfe5e589131e3f016c7d38be29de7208c4b2405b80b62f5a776c7c71e7d3b76200830106713b4644887f69d9f25dc0c886109d2f241c4978a9f1fea368c5918973124a225c7fe4681921e249206cc6811295016e06c805a9a5b18f44a38d2b8a7e1ffc3fa4aa9923a3a5a02dcbdb1216016c5fd8d2b17862f6c30f86ef1552366a02dcd2d17b6026404a8d2b00b61c5434e89110bb62f0c30f8b311fea394c308860f09fa176c5e1861f0132024c6cd8925020a1ec4767860080b7016c5fb892f17b624446958bc30c3e025c04a86631a5a2cbc6e886ef1b363b744a54d2d9a562f6c6968bf300b62fdc49789111786187c04b80950dde366c4928bd307221ec425e9077086621346804d2d97b624445e1861f124a1ec46964e798bda23ea225c85908963aba734c467071139161d78fae9c43025c0498f949bcb168c8d54d879c9a368c6f24cff8bde33fa696cd9b124a3cfc3db8bea9a572f6c4858bc30c3e025c0498d2b135a2fcc6988be71b36249472283910f623daa695cbc317b63d3c5e94cfb966225ca5f7cb31165e3fd46e885fd17bf251c2748e78954724d41f889488b2f036c1ab43418b2e168c44f405b8682267402d49558abe19623c9c7c119f50d065ed83412425048e26c88fa80b72fec02d8bc301b32f6c3188e2080b726ac5e989070dde2f5a02bc05715462fac02d8123262a0264049853d0f2614d202bc0d915462fac0918be70c32016c98a805717ee026404b809317b6242c49287b10f7214dc5f98799134e233206ccfcf0c322f7c5e1812315462fac39b80d91a5a2fcc4948aa317d6255402b8bf7012a024c1c88d87024a03c45e54bdf820218ca5e3c355015a40b2551c1231cd129ae4d48e2a8ebf0e8c49344e1871e09341c4412397b6015c5fb872f0e621d7c5358bf3024613845988beb12122a8c5f18bc71a56484a5e3c72f17d6242402d807b0e621ccc2b18bef00ae2fdc47a807900ee26745fd8f431c421a74358870326252a8e397875f02463f6c5f54a6b8132025c03c807b10662324467899b11251d7e3d8872f17d624243aecbdf124913863978beb12121cc45f7871b0132024c76684e10f621d6c49286190f9214d45f984fd1fc11386766872f17d624243988bef0e36026404b80930246249430c853d0a761d7c27e8789109a213c77941238e5e2fac398805717ee026404b807900f61edc5f98f5710664c6202bc099012601ec270866317b6242c5ef8aa317ae3c7c399850f00ae2c8c7fa8f471da2249202bcf1f0e6a1ccc53584e102463bb447a805b00f61cc42b18661015e3e8c5e78bef1262015c4a1869b0cc623dc4748099012e3eac4a589471f2e375c5f983eb0ffe2f1c5e98357135a1d744674f1f89c22a8c5f58e6997be3d52551c77d0e5e2a8a6e2c14d07cd2f7e9828bda89c3026404a84e117be1c445f18fa517ae2f7c6e2872f17d6242498389249b8b138404a809917be1c445f186771b8a030402d8be7262a3d3478f8b23124a234473489469e3f3fd47a085fe9b8b138404a809917be1c445f188f711d21c6c02d8bd70c4e19dc6e28bc31db60e441d183a5178e2f4c1a9835508160fac0fe8217179e2f9c98a89351e9a252c7a88b2317de3fc4777c8090ea53b6e5eb8e6d8df62f6a734c8091ea22fba6e2c4e1012a02645ef871117c62f5c3138093025e049c1c88e6912aa37145f54e6989c2025404c8bdf0e222f8c0788eef17b52f7e27088f500f201dc03d805b0c323b6c39887330ac619645ef8bdb1cd22f5c5e185e30e661cd4535873117de24c43978beb12123c7c73689289f5b27dc0664e6d812e02540498079072204940788bcb04760e6c1cb8bd31cda2f1a78fc66d0e3601e403b807b0182034c945892923822a7c97d832b13d539a676d809701263c7c76d872f17d624247344f1f87220e8c5e382170f9a098276dc61917ce3c7c76d4f5197ce3c7e39b8fac9db7250c76d8be70c32)) (q (ReplayFast.packedGroup 6 0x172c60f86270cee375c5918ff51ca624a4377839117fa01149aa853709d23d1c6105355984a189c47584fd0b5a30842ed8e210c1e184c060869f01c242cc61181d502ee19629a9c7b111ce23a47474dcf92163082321c6430c7a063c6e751c391ce26444d091c2a20b1b1479dc877132136f63d887b5266630a26d8c0450a692306230845f23811c1e9a98c290e0e0e4447e8dc1184d1c1e02b8db10e0e23044b58e1d039a36f2460c05720721bd417c84be8e0f36c438380571c3a25740e68715118212fa383c0571b6225ac81c82f9097e1c1c77ec7cf119d36c602b88fd184e4d4c61487b5183e23b4473896112be36cc2e98efd039e071c24c84ad09522ff446788cb0c5636c43878f3b18320e1c89085b126a93cee60f862b11fa3cec6134db191da239c2db9121070e30641ce8db09dfb015c6d985d312be258447e8c2726a630a43da87150e32186417d88cb0b6e3bf425e910505ba47029aac5290b1d4d4e17d935310ea21cc8e081c70f861754467895f12ba12ec0d58714a20b015c0e384bf097a25846d981ab22094d4e3e185d505f623329a8c1a7017d4d3e32d8c22a69b2cbc68f534b888a0c241b7534981de01f27bec92f1ffa244c7be5347853230b29a2c8ed11ce06a40d58388a687015c37f81cd2206232a9a0c22d1d754cfe2ed8c20a67b3c4c72e8aa2a67708ac12e533984721e9a99bcab1165e25f299ac5b10cb6068c8e053338356239c47487a70f4a4cc62d98078a65f383c60c4d6380ae157c2ab8145029a01a46b1807ea65b1afc8e0532b9cba40fa82bc71f20ad4ca660d830918314c9e2bf8562a64b186c34f86e4a647176c98ed26f128d4c6e0d38470a63323ac989c6610cb205c40a7530f80c61a6a983cc5b10223152981c0b5029d4bf602b89952392264297cc0570026490a7fdc71d1ff54a76616929d185143868708c790cda325a97bd2d50cc219640b885850d354b562d2857b0bad4afe68a86610cb205c4955c5890d354a961168386a49705e4218421f8bb6186c80988e50a0213fc52b821ea46311b430f51ff88c211ac63883ed18b9295644089908c3f220c4c9410d85ba2232072c3010bb60394064861f072a49ec5278a551b52283450b85ff0cc604328f3c057002a005c0098b0ca3b7143c8eac5390a76160c27d51c9834e33aa8dec04504c1452e022825ea2430b6c03bc05700ed427646f9120a0b7243c8a5454d8e7a1532801c7d120b53cc6316909c95770e54801488b8f662aea444c90f1e611eb602b816d00d11ea63d687a88d2f2224043888a8d271a4c0328696a32b20448344ff992623fe251dc0271475344601c8d10a2f324d48e4515f926a46f28a5c937229541b649d906c8a9b153498143cb927e0f2a6c3c9111b0d4576181924aa25702348ea511796d6457a873c3bf21cd414649d9050a13b0e94496500b9222402a84bc90712e5414e38f92fca07f24ec8f350279226409a801c91920052dc64868b708c530e7c31443fb926a0fea7f2c93523fd3f864a091da9f93132488b44d189a244aa7d4c93d22b93e962db90969e631c947984f81926a3f2277ac85b25f13b6e43a92d49c43187478b4089922202225b6c91116d91ad649c86b49c03242c9184bfb8e7642725fbc93b207d2fce49d905297d71cfc97b4be790f64afa1bdc3af06f513be26284ee97c70c747c041e9852207a25edc2d323292f5e0fb8fe497a707b49524bcb89d214ca5e1c5390b4e14f25c1c057002a004c00b8ad49703015c00a8013002e2c4259fce8f00f5274602b88851a8e01e43d54097816a4aaa03dc0570026005c00a8b8280f3015c7004077802a45e202dc31d123a23ea02bc05b17c6015c03d807900ee2f0c7d291c0812710444b4405797ae015c5f387cd17a601ec03c80771786470402d8be30c4e024c5fb8edb17e6025c1cb89d117962fec7108e42813323644b9409797a6016c5f1805717ce1f340498bf71db62fcc3138fa917963884496409583fa13a43ba4093812a1ffc02d8be30cee189c02b8be70f9a01ec03c8077178647045c08099012e024c59f8ef507220e5c12f8bcb04622fac4848f6717b62fcc2ed88cf1192268c4268bfb1ffe24bc3538b3122663fd419785fe9deb24a46df890917963f845f54edb8132025c77a89a9119d2f0e5e18edaa60b25dc2198dc8a5f70ea422e8386a43b19dc8175213843a41528d5c901003208448164bef8cee176c5f74f7588020e4c7ba511f8f96493a88cce832381403635186670dc9402e3538f429edf247418e8467070d3c9e30a8d931c153bd602b8be70ffe20cc04a8bf69bc723f44b246ab920e1aac6f14e6d8036053a5e7c9071f4102565eb8e6d012a2f0e1c8805717ce025c04982171e4e3dbc13040959db640341c8807b00f201dc8e08bd700b62f8c33b8099012a024c31383a317863dbc5e78b231fea394c5ed85db1e2e40bc06084e9024a402c29b4bcf87422f4c02d8be317ae19dc7cb894f179e0fac77a4f6f97ae016c7b78be29fc3015c5f3809701263f82806c07b00f201dc8e0805717ce025c0498397074224245e58bd317d63f863e08ec29fb703241ca83389fab1aac7184fcf87720d527e4c3f712913e9e1da83509e3f246c47d4ed9887a4b02752c621005d1d7647f841712d9016613f87f680af3f3c3ae8ea500ae2f0c02c8bfb0f62) (q (ReplayFast.packedGroup 6 0x49740be8963207215fc63b8c971ad24dcc9b8936926de21ec7b38c9aa6df1fd49b787f8a6e723bc4c587f49ad344a46b4894122524acc64d83bf10d63d9c9b4537180ae21ac84c87f913264dbe39f936d85aa0a029b5c05712824b5c9b291730d22325c63b83bf12ce208c9b48d95193223443c2536998b6250464f536580ae1a2c346925d22e54b5e02b92d712c94d5602b841722e625a40bd8352a6a7015c41990611cd52fbe30d8beea3b323dc47a81a923b14d3e2d684dd0ac14cd647586890cb54cce00e855b05054cbe02b855700d21a2409f865aa65b082c8505303864a0c8c57c5259910e2662929c7b50c4e390a906c1a12605431e0b981d0a01b200c6154f6b8cda3ff272bc7bf0f4d380e4768dbf828a0f9a6dec7b518510f069aa83c09573216c61547698f9e452a383c04526150f061e08c2089870e7460c43c18ed230c448389250f6224a42198bc5169223b44758dbd109a0b741e08c29098630943838c2f125e3abc5988b2f1fea374455c87b9184e36fc60f89471e2e3d1c4a58fab0ffe205c40c80c109d2059461589dd0eea21f4863820b238213c40d381a3098202fc57c4ab98ed230c4219884d1852130c6128707185e3abc5978dd116623fd44978bc5169230b44348c2b1c06309c6df8c1f128e3c5c4a5880f101a05944ee8ab90f75380e3a189028e0f0b7447e8c270f7230b443989a70baa470438381ab033a30747e283a50c622ff2261c84d0f621da461889070866239c47486a712f62cc472984c3185e23f460f8c270bb600ac3dc860f185a13f443487ab185608c449b871f18320d844f644c38ed230c44838433109a1a9c4bd8b3515a62cbc6e88b311ca63fd45e28b49125e130c60f47e18356068c32d44c38bb619dc30789470bfe17f4372894b0aee22742ca85c3053a059490643c19b7a21343b48c31120e24942198bc516923c943db8c2711fa307c61785db125e3abc5988b2f1ba22bb41e086771b7e30921e0cecd1fea251c2ff85fd129615dc14e816513b2277402a8a31218e2bd4278881f0e56177c26184c50fc21e3c1e092529b7f23f46178c1f05ba23ac331866d184636fc99a86589b7f06ac9964dbd80ae1da461889071252249421988eb1b7a36fc3ff8e03184a395c6148f25184e23f44108843183e30bc61585db125e3bd442d872516622cbc4f68dd115da3ff44a487d70fb2198c336853f0782308c92c8c1a9caf1ec44748e5705f641da72bccd9265d380e6df87ff0ed230c44838925125236f43d8843311ce23a43538e0318521e9427e8f6b185e208c60f8c2b0bb624dc72b4f6b89fa1da46188f6b183d380e3ff8769186210cc7928c2711fa208460f8c2f185619dc4978e5f1de936fe3b48c31120e24944948dbd0f6210cc6df85bb0baa3094353900d18523c9461388fd183e30bc33b892f0dca380c705500d8b76239c47493330f4e1e9416c85a72382383c0d1876918621a9c4758c1919b24c0422a89a9183630bc5fb8b3515a64adc8068663269d373e4d693009b7f015c3b48c31120e24a41c889250f6223a446288c90946307466c83a518320bdc5fe8e0f18523c9461388fd008a26cc318853d09f21dbc034825d03960df40964dbd87221ec43b48c3111da23ac47388e9185a33943dc87a70f4a4d4c613822b00f223f4707850915f2069c0d1819d183e30bc60c80bf0bb60e740608bfd008a04b43188c250d4e19dc74b85fe8ed336fc4c789891b9e1b142d48c211726242c3b489250f624ccc4628ce48ed34d9460c845d183a36fc6e78c2112161b145c985a90b66263c49289290f6236f41d28c2717fa1da40228536a6cb36fc6e78c2112161b145c98989131e4d9449287b1266633949b3c2fb15b54d966df8dcf18421b145c98cd91b35373e6df898f035623a474788c12382306466c82d5121a373c61587f7124e1ec46de9333184e20846724dcf9d1e30646df890d118233644c78dcf185e23f46138dbd124d373e7478c19121a230466c89271b9e30b46df81ab238211a460d893f1d1e3064184890d059e230460e8989131e1ec499988c718521ffc3928aa3183e2c8c99f89ec9b9f36fc7478c19121a230466c898f19fa249c61487b1266536fe6df88fd184e373c6149363983e3c94514c61d184128865148a209b9f36fc4738dcf183a267c230845f132222148e04dcf9b7e23f46138fb7185a1ee46e78e8f18324d864868d0c9d1f11bc23691c09b9f36fc47e8c271f6e30b43dc8c1f11ce22144c88dcf133a3db46124dbf9d1e11bc23691c11b7e2214474935f8f8e383a6dfcdbf26bb30a4672890926b724949aacc210c3a307a747cc1911ce4d6c4c8890d1b7e30b49ae8c2926aa239c4c888e9134a118422f91c1172624943d88e8ea6bb24343db8cfd124a33644d28b92a6b724346df8c2d05ba261c9aa8461238216ac4428c2919ca24945c9890d19fa24941ce861917fa4d660e78716a6ab33648e1cc1f1b8f1bec6104dbfa3860b7443b8987238211840ce846f183a306466c8dbf184a3e4c30c8dc69b7f1b5c5c98dbea387239c4c889a113462e4c8e1846f183247e666c8dbea387239c4c889a1134647e48e191c0a3f311b460c890d19b247e28e1c8e71322268c60e89a1185e373c8e1935518322e4c7c95357808a18ca9aac7b11b9e239c4c889a3183a268461284671836) (ReplayFast.packedGroup 6 0x4fbc97c86c51e6232229f9c90b121232349f6c31527d3117472253b7a76e24144858909191a4fac4cc837d0f8e1ea29dbc90512162424646850b276e4be29f1c315120a0eb49f093e327ca4fa407993eb27de490c9f68081046e1cec28587aea7e324041088354a7db4fa407993e3120a0c541d693e127ca4fbc921850d27d94fbe11c846d070d4fb69f2873927c24fa407993eb120a08c43d753eb910a221c97c4e9191fe3a429f4d3e5075a0c549e753e7936e26429f2c909121632329f1c9091216323448283ad062a03c4118838a8e1704ac092816b03aa1c2c4c853e1920e242c64a532f998230c46d58cb89c0b119c4cc47878d864cba15fc2f1119107760ee82bf051a1e1a374ce050dd14f7e18d8319161142f63da90bca7bb176c4889012a4d332cc65a8c9918f632c46458cb90bba214c93453db8ff21fd40fc8280889b218422653d98762376a9ebc46113254f46810899310ee4be24b1c8ff12c64f429eac0d706a54f4e47f84170eba4f461a980d71c394f3e118891f071511fe310892f0cee4f3c4a586fb0d4e11fc2448fb11c154f3e33b892f0d4e2c745938da315a61bec70584850dcd4f3648393cb9ed2322a964c8410565473620f841d00d13b262c580689a83196c32c81450aae01a2510c4011a820cdc1fe8787844a2884102436b925e10f448987870e4e0daa14bc401125e29c45918b311e5a123c7648ed5052e4b240b191cca79323d43fe93c796762f6a9e2c5ed0bde2b526fdc48d1bf60cda880c41922012436484890d18814f0e1d5831525d94f069e08c0307362ffa9e0c3a5073a30d29dfcc11074a31b28b7c71922de1c3a9dec93f127a31425a5d2bb045200fa1b5c40107260c044ba8b31165e2cdc5238f5d1ba2274c1b4836b1daa34741fe83391bd6059c2bc8b4aa77708c448f845d00423aec07988f71a42351c70753b9923e4ede2369258a76b071423780f303593f5e42d8fd71e454ece648885319194ec64b48965275f20e492e53ad99fa32329d5d36118714ea613d80148e8f1d1c4f653a7910e264a9d2c40f081a01a29d1c7bf167d4e864b6939f88361064034539d8a86279a9cdc4671ede26641c783b31be54b664d392d8a733082c3bb4afb920e34046f78afa9dff30a46728b931dfd4e5e1ee936ca2c321b443780129b3f18d45d78d9e80af015c8b052e180ae4b82976c05725d94bd602b92f4a5b3015c96c52f180ae4bc290ac0572429003602b800c9a7f015c69f525d80ae4972921c0572485375602b8dd4a4c3015c930517380ae45ca905c057241537de02b8df69cd7015c735504380ae410a8d1c057234544de02b9136a247015c891509b80ae426a861c0572185426602b9098802b015c00a401380ae004a00bc057002d11d602b84749087015c421503980ae40e282ec05720b9440e02b9102a02b015c80a4eb180ae3ac270ec0571c393a8602b8ea09643015c5904db380ae36ca753c0571d4d358602b8d609a8f015c6a34d5780ae355a675c05719d501a602b80689aab015c6aa4d2980ae34a26afc0571abd102614e840899a31864668862b180e01140e783bb26154e563e188732727142c3d4539180ae01dc0098017002a01043d4538f8e3a1ed43a8538d90461fe29c5c3a5271318944965387874233f2777c71f1ddd4e16156821aa7070abc1ab5381932644841c752ef80ae085c48092eea6ff332c21e8c6ea5e7015c979537d82fa10b29bdc2b1055e0d3a755ceab15454de647e9006a6eb19dc800537180ae34a43fb536980ae17b40348d610aa619629aac057083610641e880691ac2155c32e52a391524a8a8e4c057123e0e2c3d591c90f4d476630c8ce9112a31ac7c98c41191a366c4858391074a0e844928c0f19ca335c18a8901042e0d441aa92eb0c620fac0608cbb18fa329c4988803165944260b8920c99d324246745037988230f47b38c449ea706ac8844eb58036006427d806704352c366b485ef0bda2c344978b089ad335a46668933194535a649789391941236e664892f19950d1602b92d726ca0d14414882312c634a40b8817b0d22236c18b935507ce0f7c1ab83910fd21f941da83b9047e09546b48eb51ea6332c49c8c9e9ea7234467c4eb598d232e481b8c0c9ad3208c4148d6919ae246c3d34d6991a2334c49548db80ae4b5c1a28d290d22208c4148d6926ca23448788c4d18a6317c31388db12362afa46dd2d726ca236c7dd8eb491b7015c6b492d726ca43c462f83451a521a4446d80870106220c367899091b7015c6b492d7068a34a4626869118a64d948788c5f0c4e208c41488d111b6264c4c881ab26d63e9439b8abf99ae249246dc0571ad24b5c1a28d29189a1a44629936521e2317c313882326d220a462a887b18ae1ecc4688924868b015c6b492d726ca198c46d8967084e497420b90390afe43c46268c5318be4dc4313937526ee23bc47b873d132a264c55f869d0b6e220c00991d9035203041a280d30712313c2ff8c011ea630ca9bbc7fb0fea0b5c140537580ae35a44b3841725ae109c81c8c5326ca43c462f925d0afe1cfc3fa886b26d231349b892b326e73d9c62b537180ae35a44b3841725ae4d948788c5f084e40e4629925d0afe05f49b9936f26e221ec9b48c571ece31329b5c057002a004c00b8abe9ad3015c96b9365077e44a44a0936b084e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e40a782d50cbe23e40fd54a188de11b400a549f82da053a71bc3031c6d5276392878aa93732346319387184152662ed8c8918722dc461054979902176c648549598fe1c9463e53e7923a11749f35493a39a521e1d48350a8d3313c2ed8c4c83df1f340f74681a90e31ea0f7c1ef010e021468a8019003a13ec032814f291611dc23d851500ce13a43d894690cba197c35f85b711ea23ac2ec88f126de3ce4340896d09362592a45c6c90cb951a668a87b10f8651a432e86bf19ea4126a459049192907be3e781eea92324bc49b8cc4a91f46fca29548d9966216c65854899d0631c2a34c6c910ee51a2a40c65928f71afca385477999a324c3538caca8eb51ec645546b994e1a9c64653a1999632443538caa9faf332c65e8fd71985412648790489eb33d64659872519611e5ea468c9486ff24bc4988cc683df07bc3b387650e6a51ac19184e90f624e842d985af0d7e16dc5f594830f2e1a042ec88fb06fe197a3cbc7350f621e5c47887af046e51ba3cbc32311f6197c3cb83dd03f54e860f787670eca1cd4a35801d09d21ec4a3a85290a2a14943df94810aba52242ec93a10d03334ca3b8ccd0d0232faa3bccd328ee522c492548d995e4874642548b922a4122a44c32311f6196c1bfc92107ba0dfc0fd548197d61a5c2dc53a18e1e1c4425293a0a37f46fc6574f0d9c4e1d420f7d46b003a13ec68a806500ce14b428a81ef11ea23aca4086530d7e3c34a41c96d12ca10444da4f0d99a60c8c04387b121621144114948307ce07b4786548388620f3c1918087010a102c1048479045207eaa40d46b1a2a00745f594690f8e1a5aa3dc6a7194907be3d886590cbe1afc2db83dd07a2334ca4081ef12d626d4228908a83df334c19187b128f607bc1048903290623eaa3dccd30646021ca3d8903291207d4114892111f55226786908aa90f19dc6524f0d88a20bf4786547b8032521447481fb045251eaa42c35106ae0ee406d548199a61ec439d948103d61ebca41c9051249520639d83230f6207ec11b947aa8ff33246668cc51e0232daa3ecc7b190a31fc7808c80a8f7413467a5479991632447878c8ea8ef322463a8c91191e19dc7fc5475a8e6153c9cf9464a8e7196432e88eb07a225b2a35c7cd28d551c66699452a8d71b2423387b128d61494294870f28df334c845546d8cee319a704c91b1c1151ae364801d130e3454a34c4fb0b0614542dc54678c5230646168c2719b233e29d0c54f003a4e8432d83d1136251964b6876509f54e8647593a11361518e20d8068a8c30e441cb838b259545f68be8ac6a8bf01a42ab90989b7f4bcc6df545d834e06841f4545b834202d407f534b92264d2aa2cccbf0cda326aa2bc06500ce10baa2ac61d192925563148926888717b44aa44418882110c687521f842e0ed41a74b219356487c5904fa18c523e82a0ac0152829514e3148924a8a30bbc22c84bca89f0bec3e2825ea89b109c41d90fea8974f7c1ab54498f962312a23cf470bfa1774643544589e614dc2bd84e6a7ab01a48e693d4a887082499d54418c3a30e2749c5d51d2550fe2ea8714a87b1f2c977543b8bc61a7c310860ea8730114318812ea86f188461c543590f62662a19c90111f60c6418d8040a86323a447b83549b171cbc1158d8aa85f1cbc3e087a4a27713a46d5504b84260d3a72bc72f1cad04ce099913a8c5318a4825542d9a2a14da9f2c9a313254e8e39793a2a7c311bc3638998a61b0fdc7c092fda44a0f22956c31f00f9365e6cb8969084a37528ccc8792559442e236846f002d3be61168384962f1f1c2848d2092170ecca144629921618a463a4a0b8f8e50aa483c6c5253118a6483890b18424f84485862907420e8c9f28c63180e24263e393ba8c53242448586291919235617782568c534f84485890504621f1ca15942d110e4ff42378629071e2c5c1908d210a122c52314d3e11216241411887c7285650b444393fd08de21c46488909221603840d480f301ea301c9db80c90f56142458a831f1d76318c9868c9325fa0324315890b11ae23544ce8c891df218a45058c8b1b52082c47e91990c014c3646b88d1261950b69f082310f8e50ac482890b11ae23443d487a70a1223dc39d87370e5e2c546478c8b285a4ff423693ef1d76264c1d98c63180e03243148c89134226746488c93261b200c98646298c5618a4649899b1e7a3242a16c46f01ea0e3aa15c885272550a6237942781e60e12a12c401091d505ea0994168f271cbc3c95423875e4f3aa10c45107c5507e11883af0f8a506aa0ecdb312d5506e8e48e449e630b3c4654907920e242c7988c94a83305cc0e95417835616dc16e94158026005c58454138b6e06ac16e8014a823116c03c831507521164a07d2f90715503643f887d25f1502e439887525f1502651189dc9e633cc423789091216500c646540790e2268c4cb54058abe4ddaa01c31507563ebaa00c01300814ffe0ba81d09e6324244858c8d1e624fea9fec0170026005458a53fb862a0eac9e753f9883e074a8c5cdd70792198c8c553f782f6036a9fac25f04ba0a9c17e53f3910226629f1c31507564a929dbc73b0e7200f2798c9091216241464693eb1e621ec49db8c8b0e5e1e9c11c8b3ea76f0c543dc8c91075608c49ca93ef25f13cc69f1890b180e4fcc63193b71212323448283ab062a) (ReplayFast.packedGroup 6 0x543ca9281ab2a5a54bea3d8016aa5b53648ddc69d23761f3ca3f51bb859e0b7404381ab0d3a198c21987b10da618a437988cb23ca51f44a391bb29c154ae63f95298df6323aa93cf59128e2c8c58e8ff11b4653243a8948d12e954960f78e2d0bda345400d951d893a1982a87c01b093a17b43d886610356263c4c686c90d8201e400b910b0d361ebc22f890d01fe05ec0bb9209824e52f2525cdf91ba2251c904449d82e2068c0a741ef893a54743ad94a3149607bc3d895250356544427a950eaa4b127452581ef0f62110c67f950eaa474bcc1ab551d949612740f78d15294a4c44a8e95232a4a16dc00b87b12a1d54963fa87f911ea0f7432f552385ba342403f551d8cb2197447a83dd0ff5542e5978eae94971274a8e875b294607bc3d88a4b1f4a06ac00986292a15292e24e951d0eb6528c0f787b108865484a8785ef1496004aa90c1a300fa17bc32d551d83de547424e551f987e0e74606551d9a2a5294869951d200619647d285b7262a019c9b7551d9a2a2e2c00b865f09f623d40339376a1a70b74869936eaa3725b420c841b2a3313e403455179dbe3bd2a8acb131ed22c52a89ccff29de1962a88c0130b5e4c462f79310aa1f2c4ca408b14aa1b1b04a38550b802e54269fe8f6916254c36181930caa0f317c6668c3129fe3e02a82c88f00f546968d28c30aa0747341ab5501862a2f1c1c554ff998e200c66554fda8d2313c5718c00a9f70c0c1f683c8a9f3320ca7bc6fb192553d61d086faa9e733344878cbea9e3021c238449d8f9a1272a33d46719b2249aa77cd4f09ae0202a76c31506a92ae655c8c289ebf33146238c2f192632fc60a885b15763d7c4be54eb98920e5c61854e9874624a63148928a9cf021c36954d1816a03e2845ccc510b632fa777cbbb1986316c65a8c6f29a23bba671cc5519f2316a667c3b906a51276671849d03de333a74cc013003d333e74c8d15294a13a43d88ccf0f9e539c67f86590bda400c58993fd0c3a422a667ce991a2a529427487b10f9e333ca73c69d28f6505400b8013160e2b1c780801e999f0c7467f865911e217b401e803f158e007c3148ccf071552063148f689d333454a5287b108ce5374965801700262c4c9fe89191ed1338e24e8d150a2a07bc21982dd05b2114c234846329aa197c32c814d07a201fc26d8e990eba25b447383c10f5e3364a568e7699b333646714e9989d21ec43e78e6d8d3a4134a3794e6954b31841cd8c36893b3454a52852503de13a47368aa51d3211ec23b849d1716400c32c869d0b6e5204a71d4df08661ec4a7154e7a96251f2a72c3151d2152064d494a9092e25aa74ccd15294a53745c5865f0cba23ac4c48964954b3454a5285150f622a9423d8477093a2e2c8019480893b149468a865f0cba23c447c85ed0bde00f474c803f0a5212741c54aa59a2a53742748b8b154953763648659200717b42f78080954b522c32f865d002e004c03c91e711ea1764478898f0d822c4c58a8d9d160e2b1c3d7861b0cee2a948014b8b802e004c5c584faa95326a44654e6d810634540f794d50cbe52a432c8e6d29be1a7416782dd010e149421984e90f625374a71d47d0c5252c6a5894e19ed23252a6fd4df127624dc62c54df98be24fc66354dd9196269c3694e6d8106117c4c4896512d623fc819816f1cda13eaa54cd1503de535432c87cf29b65374a6c80830a5a14a416782d9010e149421984e90f621b4c24e87c7295207f412b5083a10630c224ec49f0939527e057949ea9bb3454a6a865929b6020c043838d1a2a197c29685290cb214944d886d30e3205ac0e8814f241a02bc1d9812aa9b71b04a6b54d9a11a317449f8cc4a9af1ec4a3854d58bda17bc03f449d893a1c62904ccb7198a482466454d397762522a68cd0b15453f467e88256a99f18a46418f6d1959533663d8c3f194a2dc461354cb99063da464954c9a0c633329e6d3cd18f5531e0328067085952b6a568c49122e3302106c20d0565531631494bca9871864a60c7b128a5420e3148cb91996420c62454bb987e39d461351e5977652ec65b4bfb989239d461841ef83de47945fd87350ece52e4a608015029606ac32e8d4f04fe1fdc3df87c91121530619182d9297f09e40fd54b988d211ac00a4bfba3ca07bc00e84e909f6345403285830a5214b428a8bfb0f8e52e2a5dccc510023322a5cc1ab002a118c234845304f201e419180190f6252e43ae80dd297607ec12a80ff02564124a5ed3c1124d52ee47488f512da0f4432f54b997d61a7421987b128de18a43e7947d296234e63148cb918e6332c69c8c48a96325dca39cb311fe23da4a3c4bfba8e6197432c814b11e2005416e845308d22fec82487b1124a1f3c66989b10e1d51be1bf94b0a3cb007400c946f11ea1d6c27d8d1500ca479432c546f8f9a51baa5bce1312763172a5ac97712ea4e84429946aa96731349168c00a9470b7416a87f6a8df07bc28a801d09d213ec68a94a500ca528c00c8015029e0b7432e87f528de197c47588f117f61b4ca59896d12ca26ac1049032a96707f421987b12952384ca58d491199952b64878913188152a67ac94ad295152be4d688caa95b18a434e8755124a2b5c6d189772957515464254a9a092529e9e58c7aa8df00640a7865d0f625284360946ea947528ca52c1ab03461972a51c019002a)) (q (ReplayFast.packedGroup 6 0x56de2ae86bf0cb154de3fb91212a6e2242016cc6118e2319c0168c62ab6b0f1cad9c18d027156c666d892caaff2664abf865cab5f2494ad6d53518ea1894602426d879a0f24160826caae724d4ab955ab8802312aad4c86b132d569e5c09361259544960b79124ab4b0e8449440bb8f9a02eaad1c8f921425352ad0c0d52a05567e89c8be0ab3b319cacacf931879559e644867718e952ce25b84bb077637a29d4d4b318354196a0482029c4f31bc21a8c44817738b405d85ef0a4a345427d80650a5241947134ef98f622dd4a384e27817613ec03380651a2a17bc47a8e2d1c4e1fd43fd93a926ed389e71380bb1a2a38b42f784fb00ca053c32e869d11d625944b688f911e21f3c0f784e90f62535c36089ab0d7e51f48198ef924130eacab640bb9c5a02ec68a91d6817702eca6b8e271c5a07bc3d884fb1a2a019403385290a5a196432f956f0c523f8c0a7920d0d7e00649bb88e911de259490a92430e024822571c5db15c553f6a7e8c32971702b401e40bb9c4e38b43e781ef09d21ec4ab3869d29ae1b0435f8d4f0cbe13eca3e8b8b0f8e01940338fe3029e02ec47394b1a4863be631494df29c252c4869844518aa31647808c5a817748344b2896d017626ac490842b07563be2869cc3f18863c046224e279c4e434c47a85ef1c5a13ec2928d1500ca019c29487f50ff64ddc9d49065a9ae1b0c83255818cee329a9d4c14f275216dc32e50d38f9e535caca8e2d0f6218a486985290a5a13ec68a80650cbe55bc9068925124e52ac1c8812b2a6a31ecac08c82ab371fd416b87faa1a7434c7135599872e0e8c5ff559798aa347c61f55959c5a1b04ab3559399b6249a8bec01323ce2e0c00a917d28295646138807f044e07eaac7c01323ce2e0c00a8ac7003e20449c75437a86e30f2ac6c20703f5562e0418890a60f253c4a58935260d562662d8f971859561e44182710fed51ce0a4807ca55b0c849565435923650d2869c73714fa38b427d8d1500ce1fec8eb93a926ed389e3e784e90f62536471385ef1c5a13ec2928d1500ca14a43e3862919ea419434e86c128e5419632e87110332053a713c7cf03de419471690d32b0e1a74a6b86c30d7e353c713865ea48753449214e278c5213a4a3f88e729b21ec4481947d17161f1ca7093e3149652c47138972ab0f38b4ab354d1845a0e1c1c783b329a156164cc957f0cb141963e781ef1c5a4192ac1cc3f05323112823c29918dd389e7139046a2df3e046125065a1a61ec427d85251a2a019429487c70cb2197c8eb9065241a02eca3886bf237624841bd822d136245bc1d98384a8e751f4a708a4b28e55606640829918f955fe2d88d4ea8e751cc4b9557da95642c2869c7b121a555ee625843d186555e6435899b1dc255de4738992aaeb071c963557387ee0f32ab8c73f27521fda797cc7318c6319ca5b8f2eaadf1964ab4865ea653527c1ab5019a0324ca2ab6c389070e00f411992f8aad7111461b5569834a527aab3cd150cb153260e792c69dbf3b7c4be52438026490c03b838ea0af31742228c46a08f411c22290569a1732e46638ccd2992342c8005057a0ae3152823d047187d415e82b8c58a08f310c85a9046aacb315421c8c68aac7317421c8c70aac3216c789555f98b210e4636555385e6232aa86c6c90d964ae28ddc013029d434e7168e339a2a543432c4df5886a31a2684d52d129640048144a4b9496214c4288cba949732f442d8cc2893b1afc2dc43db9c6602020f7d55309ea1274aa981ef09b6135c2f687fb294634241ee86610356434a0f7c1ef0f620f6c343947087b71274aa985ed12c207bc2c485250f9e136c26a84d70cc610cc27487b123ca46ec95f868900d20f6ca3787c70c523d64a938a4b197e33246668b2f1be90f6e2f6866107b60f441ee87b108d2005c31485b9109a262c44288fb1eb2240c10982b305c255768f294a70ea2273c6fc8b25160222846649001198546ee8dd84690d92005aaadcc3f072e309aaacc2770ff5555e34394d6a37706ac3d8946f28f646ec00b4961835625828c1d183191555566498c2f188e2aec60a479d8d9222043ce5523862e548aaa9c1ef2aa31f34716554f87ba1982aa6cfff189d54ce49a95312a663e5aaa5c351069e0c6c06d551d8bda5472aa4c91d1f95547600d855f2a39551e3448068aa8b320c2ed8c92aa7f31fca9f8c84aa873e5c6168fab185555061ab8351075a036aa9fcef518f954f60bd817d06ad538e04294e2a9db0eaca76553b9f563162a9cd1cd243d12763e6849ca9270c54a49553783f601faa9ac62b0c3a301a750c99f1d414d664d29358aa4b0eb4a7650d38b6e005a24ec49d03de549432390d3035616247169315003a3e9400b477b84ea005439f877aaa6748941e3553187ee0fc460e552d98aa375c634550fa39a0d4a798c2dd1e61539e1d48352a9c7021c23d52b9802e18a400a8013257145d618f832101013f668ba8cac949747945254961810a068c6a78660893b07bc2c484e91a2a14542928e2d262a006c2f6849d2a1e19843d8896103561a746b08fd9002e11dc2db94e305f252a27ecc1ab0d0e539a4b0c1ab0d0e17b400e801b1312263c4c686c9002e442c03c845f0f5e24344b090ff12ce0f046698cd9125525864b0925d1fb1543e0f785890a5a14a498a8e2d0a4a145468a84e90f62) (ReplayFast.packedGroup 6 0x2cc47e894e09df33fc43a893ca9da313d40fa4e3398d2396461f4ae395c6300a57cc22d05bd2b5663f8f69191d261633b8f7c8ecf09bca8482b28eb716a42db88ca8d7b31b472c8c428cab17b48eb8b5b2b36005a1e9c7650eb623ea0fac1f50f8e261405d8e6d03de1ec43b390a30f9e19541e98ed126222b5457c43d3a0c615f485183d30d8238cc35e465583de02ec0fa8767214639b43d88fe70f8e1f3c0f780bb03ea1d9c85189850f622d6c32a93111df2579a32ac1f5130a2d6c3e387cf03de02ec3b390a31cda1ec432a83e321620c9477c50a397d619547434fe791de23dc768931115f200fc01e838f1cea2c3a768c8f70caa3f9a73bc32321450f4e83186551d0e2d6c1e983e904ee09f403481792c0639dca8843d3864a0f4c03f8ed0a16318a4af3865507c60c94afe9302a0c7197c1ebc3d70ff53a1e191957e9cef06a405f4e338d960c940a68fc12a211d9e0fa87c7130a02ec73681ef19fe196432d8d4122fa157413b87670f9e38cc1f0832326062b5656a801f28ca33f2719c277029633fc1ea840d055a38cca9b873f2bc538ce0a592e3002a2e0c8e09605003e336467e47679cda07d405d89851a8209dc67f87c703de1d6c3b387cb1c660f841598323063a0bd456a801f19b633f2719c6590aba196c0a58d4104ee1fdc8908cff07aa1034ac8958d16222e0c74391c083eb1f3c3e387cd1c6602ec73b8323130a39b40f787b103ea45c48eb9063248625b44b583e103e623a4473808b24921afc66989b51d7642c2921c7b103de02ec73687c70f9a39dc719898503ea45c48eb865f20c61a5c19183d7248623bc47394830d7e00544908227278a53ba921c0bb130a07bc73687c70f9a39dc71981f522e2197c3d891d720c610441eb86290646490ca4188e928ce08a41c3825503f5490e3d886bf2486519a831c69d0c520c8c274946f28fe418ca6983eb07c209e4a3d8014a0c72c8c58e8ff11b46418c7e8ca4b12e507d631483230f6257a413983e1055210340fa88ef1fa107d6103852d0c521ec40fa88e91fa35634114946683eb23ec0fa8fd0ac0f239c8cc555390f2268caa94e33930a1f343d88e32ac0b2474921560395f218a4afed465124d57a632c865b0afa0514034550d988610f46364e7781762614a899171262218a40f78e6d15f239dca32c03d007e0e441cb8385161d48260a583e8a2fb261405d86591a8215f420c94649f073d0c4288f82a1c716cc2db87ae9df31b0403f950c99eb09cc0fd4cf19262200c67890e2930b23ac05d87b10c5245f44c292d919e9261647580bb22fa25b44b287c70f9a34542f788f51df21fd43fd95e9130a57f277cc7c70f9a02ec475917d0c52145468a85250bde23e44788e6d03de482477c94830d2e57d424e957d002a022c129950984860b7a77cc8eb1df245f2904caf9007e00f403f8ac7010201f400f946119f145f63e787c70f9a14b429485151a2a14942f788f51cda02ec0f787b12412578caf4869728e257d424e917d2afa09e411393c584a60b7a904c6291a2a17bc90488f109f6019c0329509278a18a447896032afa021c364899519ea269421882fd03e63f42b01c8f9011633d41f086c10862269438753c58bde23e44788af9007e00f403f8081278a007ca308cfcaa0b01fc040807d2a094dfe9bf8c44ac0331ac21e8c40abff577464055fd87ae1972afdcaed0fb157e620090e2aafb23e447a957cabef09cc03455a38c3a33a2abfc27f07d15546634880918d939b6aa894c31cd955f600a82272491545633b8c7eaa13052c365957e8f0b18a43c24e6d8f8e39b2a77c015046649227b6c6291ed939b6a6b87cf1cd948265f595149cdb02ec0f794ef2bea1f3429684fb00ce01943ae85150a4a4c4418b84e90f625424af18beb04124794a378697093a45f4ad18279044e23a447788f507c20b7c2cb92090cb20fac170957d1cda1a7452590d328fe41a49bf55f582961b0c32e55a3a492089c8be55098c524c443ae86c10cb21974388870f11ea23c40a589a513320744a8495a304125354a6e888cab473d648f283b9109a23d431495a305fa095c10e95ed0ea22b5c6c08f552be72494af8cc7d2bdf187464655ed8c52529aa84c79d2b362faca8455eb997a31f465d95811ff152fe5918ecd1a914926a5f80148b2f0c5c20592490b2d57a65f580812bcf1fd4acd8890a9df0c5c2be8d1525e61d943b383e11bda548c0a687ad04ee09cca7755e5805632327dcc0871f71578e03f808100fa45f2af0c239070d577eac08c7cabbb332433b8caaab03560465f4fe391f2197c8eb8fe2aba7109cae9532ba656375aaedcdd71cba3c4a193ce13129654c462f8c1b064e312aaeccc4d1ed2313aaebc94b2a62306c76a8c4aab5754c4ad58c1aabab03cc97c50299296251c814880318b6375c63755d3923a0c547e585ef2a8157461c8812c954b2a9449655938c52564aae6c9772b9a557aae7c07725f20e12ae6c85b2b85553640188a0a0db41b4aa68c58ab97318c7b48c60ab9302d401e500da01a30b28c8d19118bd571e47891d6ab8b317462986771899570e62b843918d5464e8c98c84aa9b3d0c62d4f2f9e5e3c4c62e954d18a52d6e2ae8b5aab8309c417582b296af15745ab55bf98a61a9c62755bd98620e846395187a30e31baaddc31507560d42adcc2a9085d))) (q (q (ReplayFast.packedGroup 6 0x52ac4925687ad0e329ab47ccad0c5a3052b46c2991955235611388d4969717b42f78b4aad170e5c784568984fe07eab43c62119195a1639f81fa9adf31bc6b78c2cad0730a46b78c6aad030e845fe54a78f9e1f3431494a7197a32c463e95ef1a6159fe0b9817506a5529e3e686290f62529c3e786290f622494b3d861d2cf159f634285cf0e1d59ee6408299190559e66488299192559de208845329660f8ab3ac9a912d612fc0e48e1cace70e8c60b5671874a39ba67ac32319e959be19183e6a2f706ac8bd566d85aa0f8ab35c30313d53c5632c8f150cb959a613783e0accf176c61b56659076108c4b54d9d802e3672b31d3a508a612eab30c34f0476597e00c80daa14f24dc853565d87da0e84246565b989e0c0c6105659812202343764f57863e3d5ab2bcc1b207e3072b2ac31d08a2594e9d29620ac4f0fe4b13565185f60ed44d691cd096d58e64139638ac9f30ac1fb8c5887f320741fc90ceac9b251c7c095c4a80b007439e9404ac9726b471e564998a63e5c6125647872e3092b22c3bb039e12fab21c73d0abe2ceab20cc571bae31aaa97c1451efa54bcb1fc1750e2958f62ab8beaa797155c0bd8068a6a30c949e59351002558ee6df85570ff536fe18b8dbf00d158e620982f704ee084c1595637a4ba25a2b1ac2771ac1430e39f8323218558ce5f58e772c63155c9d2562f864a4f2a106c275041958b618b92f32c41518eb10910128c558ae47f925d12d958a637d8c8aac4f0fec89f5625952e170aacfd59f17aa189c5f05623a39a12e29a1c86f05e6114c9a184baac430f8c1f081452c392d8639e8b60ac3f1a14387561d84ee01a2306cdd11bf2206c9c785751ff9167e6b08d40880f155c2c740d9880e0362265c59f0c1a132c281405b8b16016ab0dc9ad2c33073c74956178c6258560cc961382d60742b08d41107114f0e9e194c72b75583eb0782191ac243d2b07c2ad10521cc4108925d0aae4ddab06cc4d1e263182b05cc5b1a3e3112b04c39d17f93c168288f04ac0b021436184e2ac0714fc3eb55fd95e22ccaaf1c8330d0e269c6f155d18cc205c49304df7842e24043988df70ef15736078803c9ed330dc7b48c38ab23035c1a7558d8e4e1e221a0c3410b3e2c0c7668888aaff05c43304cf3948a37447c08d830ffe33caaaecc1f072e30da7e3c5ef1f8d555e96f8fc7161d551e1fb8303078d417e219905eaa831d8c02d5537a74a5082a97cd410cba23e43f583e6aa4f30bc1cb8c46aa2b103415283e0aa2326bc25f5421863a5082a84c5632621436686c8ed4a9df544467f48c39186537279dc6c91e75536e43b88caa96310646b0547f88ca118c00a4dc5864a3712a3ec75d04323582a3dd2f307c5519e72f89748a5b0c5c0a6852d19fd4f562f6865b0cb205142a98068a797053467f925507c619847be817d0afe1a6a98ac8ed24aa4c529e2cf7d0a5d346e68d8080a74f1c3c2588710a62b23b469f83e28a5f1c542978712876f0edc9ea530f91f20fa2972c31d25c94a36437928ca177528c85d4f7d8d0a551a78ec55d10da1fd2685c4531ef9273e42d8fdc9187156404047678ab2005a34bc067261d14b6330857f25e614566f683e705aa0a0a174c7330e6a00f20fac5ed002e052c33041ef8f8e016a05dc99511ce259a02dc1f52aae1f340fa858909f617b400d852d0a52345405d87b1257e1984344862900b648340a78199124a249cae895ac80b707bc0fa85890f9a13ec2f680bb257e145417486290d1201a468a8661003614b42948525262a198c27487b10296556434b805b134a4e949ac82f5096e56b478e405ba3ca3d64314806929962494ad6805b25e6084c18b83b9290a0f84473829f1332095caf6884d043a1d4456b89cf1b022c947aa90011975016e481805b28cd1a5e46189a1002e21e44cb42e983ea16243e684fb0bda02ec95f86891a2a198400d852d0a521494174920d029e066438b86290f621f3c49289b11d2a56b2174c62903ea16243e684fb0bda02ec95f868900d234543308525262a145433181ef09d21ec40a595591eb251bc3e791e50d2e532c6858ffd2a4e16e45258b23002e249caae8ff105d21d9c2418751274a31a283fd07f23213c1662c8c5f18ae312c7828c32a65323e43269254a60701fc44648c390ee265c46185b89e030a8c3fd4e6da74a0f92550caa11e8d003647f800c817707d4aab80ba87a70c54aa040bba9ae0f4c34e81f50cc613a43d886c10c521f3c05d947d1a163da46478c911e02322a05dc4f50175191618a88fa87a702ec26d81f50c8e1ec4acd924928e102ee0fa81ef017639b42c4864925c219143d884fb07a60c941919602a5c716dc44752498d7e1b0c00b5243862e23ea8becc3d0cee30da858d5151951428e1f082cb096d3df617984ba83eb07d43b284d70bda1962495c62912553b4658593288ecb07d426d84d70bda006c0f78f7d1da2197c8eb8655161625b447388ed0eca536c27491d70cbe1f3c34e947d29ae1a7435f87b12961418e48d93a69beb37d462a4fe7ab9a25ca7bec1f509e607d426b85ed0cbe051476891d703de1ec4034841912da23b47be4fd181c23802768d4db0f8e3b4235ec9770d7a3d0c9bf4ef999023da46484ed18f9e07d426b84db0caa1a7427487b11da23be27bec3e104de54ba77cd47d1eb24794314946f1df2) (ReplayFast.packedGroup 6 0x239c4798f690106071444693c50a5e1c5c097812d00c6198c2928519015a2d8401e80dd040e09d4a4281fb07d6107410e93072dca3e2c7aa4f698c52249c1c889250c323be4890930b039e072c9ad95a700d2220c16b82d1213e084c9644f0b85ba5b7cb7081cf08e13bbe426891d1dde26545918b2505ba442ca50846f1fe23f3400992732b1e3c2c44f4eef923a2aa44ca82dd221611bcb6e4d098c521ec444085ab0b6a21040f78d089a1b05ac78a470d80b61f3c24e94d70c521ec44cb899111ce23cc38690a5124a249c77c86192b5a0e44b3e80452dc25b7c0e581cf00f201a49ad8213213e0d42386c05b093a264448e899729ae18a43d88085010e1724b5e84708a6324744ca82dd2d5514862ae8b78893b18a43d894cb00b6535c4d2849d0f9e18a43d890a51ed2536442091e503de2494290891d1a1914863d8862900b61f3c4d28927072218647ac90a52b962664426888d05a2020c16d85210f3a3be49ad95ad0a621c349f1930a8a431ec427e85210f12095c57081fd1bf23744777888b29a631541f88c68ab971ec431489270722186402d89a50f9e3be4aec94bd15aa4d6cad6884f15460114b4e96e1164a5b7c3848af12c063c52852c6292be53da602d94d7134a12743e786290f624294441898712fe249449383911df256b49ad84e11a1b52f46868f68a97b18a4ae544e1ab9e03cc18a84e0a14b016ca6b89a50c521ec4b7188ef11ce23c4479891d124e52f41c88cdb2d3a5b9c1a882131efa429403456e79aaa0a8c21656e598d24d8461f56e380b6535c4d2849d0f9e18a43d88999124a249c77c86192b5a0e449ad80452d3a5b7cb7087090e1a110c78a850f1a2a1e72b70d6df025a4c2c23692f8adbf06740d3812cabb318a4aec56dda6d62e049398aa2947b28f41725273802600549398ac6adb70ed4104834eaa1f0ed4a8756bba92e5aec6224d178aae345ab6cc88d13315b5e5c98397286d56be1d792ad070d36c622f846123cd1c1617a84b4893b1f3c31487b1093a21040f794d70b921c142da8d088e0b016c3e794d70b92269424e884103de18a43d88f450e0a36c42e480850b72522c78a851d02d61c427a2c629299536c62d68d09924a1e7630c8db12b591c16a6c86290cc61c0c6848b231d9a249477c8ad52be656b47bb80451e89127604287cf00b622042ae849d241a2de442588f51a4e1c144d286968e0b016c2ae88810f9e021424e920d16f21ec44db85c90f3a14742908704a61b24d4986520d80ca163478a4705810a26dc2ae862911ea349c33086890e124834a4f95ae893b157402d8881010e021431487b10fea1fe447a873f0502349c33080630d2e1c14906949f093a1c0c38485212b5f049cad756d59906324c7758c2eada721e422f8996ada311ac03e962f8bde58ba78ec7311e395b3e63e95812c815b3632d8715237706640b591baad9719dc63e56c98a9e01a2b63c57f0cc1551e49a9546ad8b1fdc5e98778aaff1574b5f957f1a4d5a5e4119696ad870b54411938d2946191c4748ef2ad83266c43588232d2e2642b5fd1031e39472e1f889351ba2297c55183c70ffe472ab35c93f2cd55af6492861926b256b2b5dc30915614e0618e93808be324742f856b999061874649538188ce24749e89380ad6f005400b8ac6ad6b18a456a56b3a1623312702c91d1c095ac66a8891d2d5f0214043887708e2265a778d1bb002e3bc2b56c46d13255aae23791e6ad53536468495c50d0242c44048aa318c24dd463356a78d821a24b52c1cd0e295a8e1dd84bca46311a4861807e968724749184a39aa622d0a173c13914720b9ab4bc8e72d2e358477046558e7a157c32a56498dca5922b4bc06310d623bc473937105462732b48c8e711e60d4aa70c4610d96265a5b0c5ed16c14f364748352a72f26249cb86609c0709dcb4b8d451611016e02d96909adf321431494e0952706140dd405b80b61f343d893cc947b2a4c51e475f9a521a346af8e0312d1016e6b7805b0c521ec43af8d6f2b5a3c923afcc290ebe303ab50cc250c5a2ff2b4fcc1b07463002b4bc2771b8955be16981f10475529e49d912f228d35bea538d6f2ade535ab41c14d010144be49d912eaadf0eec02286871356073c3188e950a5e1afc361930b28a24be284fc2ad0552095a701c8eb028a427c7014d6f80b61f3c31487b11ade5a0c02d86290f624d6e9ad93872b9535be3d88d6eaa9731ac1d08c28880f2a4c512405ba94e23fc02d8421080e535a7f1c42111fe0d441a78319084223fc4b6882f1a5220c476480d52ade157c0304ec9828a427c6df458f876a108447f8d610d1a084caa5440793563cda02dc7b128e2529c3e687cf0c521ec4ad787b1077218c4022969d080e3d64764925d00b649742e784172d3a0114318868711fe14d4782858f0ffe2564b4f967d210e17b47f1956f1f9d3c162a785530a1d3b2634388ff12da1ffc78282131d925a7a782ca4b2b760d44b4b83171fc63c1429f8b2f15da537c8298ad4ad3f07f4109875300d22b5c2e78d810a6a3be458d95f2880f1a1c47f8d2903de101c4b6569d8c620ee406b81cb20e1101e47f868725ae49744ac85cf080d5a6e47f896d199e035c694536591fe4d9496b5699842601a2b4bcc6f1a1a3112b4acccb19725a4e31491bf1a615a463149690a94f18a4a5396918f62)) (q (ReplayFast.packedGroup 6 0x5d2631885d515b159de41089a110d617544624e238ba2388aae9c1c30979568606585feaaf320541008d7c9ebf17747af490da92224320ffc61d03fd52d647f94b4a09325bc82446df8c521b7a270d3e309c14236194908ca8c34be4a304e55922a39529a9c7c926a54b6e18d95a0a38b208cabc4dcb8c52372a79cc91f1e713ae647f89a7289a40e49d84b2191fa26ac5908eb91b6544e689c91c49ebf009496d421f9232087a486c90d1ebd168631085a083ff00a40ff54b580c6574a3a7c6290e9d0fce48c83f29d933b2403446bd92de1af29a8c14d26a1412682494b49e5f25bc797436b806e0daa9cdc91d2735039648c80e4a13b00e484e553385de59da270c3b909c154be031952ea11b0c0ca995029a11a40a2a30c07728c14bae10b92ea9cab140472a4f8592763e12816c8eb205921563d98854aadb0ea4ab655f9926257e2851c4532145145618b8514a9a3020ca684e198c42386285ec91721794f4e18b93d29ac71fac6b1535391fa4d4a668c61d19a10b163da82c4a57b186c95e5251862e4942735c8fd1cd55d064889740ae6b2404b9a572d91fa5cb27b4c6c31ed149ce4a99272aaff1b24abf56b193365ac2ad7c45b2b5d346e8018d1aab430194ad05521835654826e5c9391b954c96332932493a3246c4e84d318c5234c24eac62913a93b9e3148ee6ae0723fcb8156a7934a5a9ab79c9012de55a2e314968aa14f243c85346d192021b42918c88324613fae3638feaabc3247caf05573860655caa8ed51d088538de49a8e36a87718a4a1d53e1923a4f829dac6c7276948b6314922c964323f45904f398e763ce29f7c91d27dd51461d7945094d72474535532d8e6a4cb292cc91b24b14b5e47f92d6a543129495051138c52444a84dc73f21351bbe31486ee99f318a467c507f877e41fab90c47d2e415c064809700accb26a4b3256d393465b4a94cc6c1253133661948cd89d4323f475054e5875253923c9c91f0f254fc618c93f0a667021c999434591fe0d12746c5691d194b3648d92cca41726ac90551a391fa468aa5bc96f296d505e4c79416a5bb066496e507989ae41e202bc2b100ad5d1e1818677126a49bc7cb51bd877646f2ba2c0cb0cf238828cbc829232d1aa6354974383621b9a8cbc8fd232d5d0635390a6ae7f11bc9b5573d93365ac448e8e8f00bd3c764108f1cae7702741365739a4de575a385c53709fa16b430980e1024a1c2c0ea81770cb95cde48e8999071221e443b95d4ae6b1cc4414960f0ee55cce4ac90ab24b945165d394971922304c9d09144ae6331d46308c0524f630dab96c7312e595cbe19c966b14855cb6b6288331cd55cae978821704c20974177823aae5316043b85727842e56eab92c7311f954bc610892f0979713f45e553df842e4bbc3bb84f527bd5c8e7cb8e151dd5584e38a96130cb95c86b8c839917f95c7eacd8bd30ff53fde7fb95d6ae3b53c44cc527b86120e6493d571b89fa16ec299571987260e54601571788de4ff2b55c8eb0026005c98c96ab00ca15fc0a7865aad1b32b46528ca72d1a32bab3dd67b18f55c564f68296a3eb47d414b502d862a17bc2f692bb2dd640b2b89c84d1ffd5c46057816d01b55c3e17f88e31a6e0d4ab86c30924dd5c2eb84970b0d355c262c69708ae1705f40bb84beae1316144675707883e05ecb485705803617bcb558660ae071a2c6b0925d055e259ab80d1a32d8a4972b7fd2230bf95bf6157937b2dfa0d429d7d3af12d15bf605880daadf72c744a656f985b208eab7bccb510a632e2ac5c0852b155b56b6a8c14adeb163442546d18e6a1b42b79c21928624dec3bc5597ab2e32e2b78c0151d3146ae18c91aa9e2b019403385570d0a3e2c78a4b2d992232045968caaad6f004cb5b56ef861230d286accb5196632943408c8b21aa402ab76ca1713e15bae0f5803eaadb0c54a08956caad755ac62656e9957230c2a46d48d19715b8e63f885b19095b8604280650d0a153c78a56dd9efa5b32b62c83d0d16378ab5ec46f17014c8e84f94e0a2131964884866087e7039c06183f296f3345c5bc52fd8cee4c8a8cac309126a0fc4551843525f9191648e864490ab0b8c42a9194ad5716c42b1452f842e53b2103c7cf040e14bc02d810d29ad580e069807c821b26743439299213e580c47588f10bde3cdc4ca8b0b2d560432b01d2990d0e2674b0156ab8b621972981c5ef0bda400c98156038cb2410c2d888e7021a2652af9c62918aa34c462d55d198da0e6c62155cb991a213c648558f98c2550e37d8c62a9e30214a78553b923a11b44cc4559810a006c2ac814f0cc1532e1d28bfc8a5f081c02d94d7133a1a1c29792991102220c8dd865b0cba4f9e47587e316e94a66343899d25324a9c4739042a4f710d493d53c5987a30dc60c8ee917fd35764cf8d5d226d4b3e62692c98df6313a939cd6112b6084cadd50a5875a03e284fc08501062232835c9a515513fae4d292ce9ed349843f186891ed13a7e4408e9e9f173df43c386589ed304fc32e4f0b83961c4277cc0b51fd619842bf865a9a8b0a846a24eef8abe110cae89404840f1f341034d098e625b1259dc72520d5249eaa1953b2b111c362ae8b3a893b24749f38998840f1ec47a2805b0f9e1274a6b86290f621c344268d09124a249caf98ef90c3256b41c8967d008a3bbc785899511de) (q (ReplayFast.packedGroup 6 0x1482c05d7f109ba5fd2571cae318c15e9e43f87fcada3052c23586cb01060214b6897750bda0c5c32d980b0d2e5e9ac15c73b06460054a5c8887244560a6443807f304f14245df582588d24962c11d7fd3042600c92c8016b043221428687a4aa1308841249508b03f020c03e83252ee93dfe4978f7f12e56076638843d188d606e61c96670c1d60662d985b70f49605e64894970c1d5dd6bba83e8859b0b4416687a6b02b0b4c16b87a6b027322c61f8abb181960469948f7ca8c7518c6405751990a5d4464a580f84ee209c3fb5185a30a32e27d1c14d1f4633fac06c7a11191602e12484e3044301941105679a09a30c46638cb90e3e59e2c04c55d10fa350ac03c27307cd5b1e28684e69f475b1c7d158058bda17bcbfe5803afea01e467587a6a6a359b49a8580185ba223a7f4c9371fd157f6428893710021c7c7f4c7d72bfa3fa2bffc0fb03b206b2bfec03f00821eaa3b3c087010a17b43b38658aff7309c1808c3eaff31eac3d282db111d518e4288c7ea4471e9c11a81f124124e421ebc68b273e35843468d2904ee488a1eac3d511f2518c417855712da0f5c32e43d591f6167c1ea883112d95fde63d8c8b197251d48f657f58f5644843d257f38a1213d45b057f18b6216b43d2551bae5205146ea951b0ee15ca632e84e30afa5ca26a0c0670d0a350214cc29918295fbe1528dc4afdb32f466197eb8e4a1f62bf4d66d1b8a0c8c03f557d8106021ca6a820b2af95f9e399873500fd2b8e6318ae318695f96399873501015f8e68d84f5010138be1928e2eafc3173435f88cd05f212847be8714afbf24bc4bb97dd9cba433a7cac92f1f295f6e157821aa7ab3df49ea530fafb24c3c32d52e191e24b8432d528d90421cc494657d999fe09e413793d500fd5f5e39891cd083a155c4159376acc70bacb3157d58e6209dc93087faafa75f1c3b8858100d1599eb338c38afa324bca335583ab0632327edc3011fb50a666078c1305323032be7cf7d1a81411e8238c6aaf9b292c4ba57cb80ae0f9abe3c777055e1dc2afac14b2f8e57d2be4cc492a8231020fac1f5029658bc743807c83eb020c04281f4af8f1c442bd9604af8b46f460b4b97972e5622a07c077281d4d1e6148c31185e4d1c61357c381920cf2be0c06500c6212ab71d6e318f95efe5b78bb117da279abdecb6717522f944f357bb8b1a211a7b1c045237a097c04581eb270a0f821cac3951ec55ee617897b7845a097ab67d6cf197d59b6b3683e6af6b0fac4e54b138e661cd458957b38d1a3872bd8c80918555ace4a590cf2d66202434057af85e2097abd6c2d305b20f82bd5c53b0a72160c2eb57a980ee4fd2bd3c28307c94c9e33093270cb55e9629c84db23a94a9618e84632549545ea8b88889e130e4c78457a3842a1dd2bd0c68d1ac23754bcfc2150ee55e76168825eaf370ac42185799855a42eabcbc75f29615dee01e803f0715488ebbd95589ec33d844ba4e179c2e252a774d2231dd15e562ae90030cbd3d3e7a790a6af2719840a2869aaedb5dbcbb693fcaf231e0c7ff4b2d9992330c4988b2caf1f119c7ab4e4f8bb6393abb7d231002a52e4bb753afa75e31f2691c84b2dea348ab68c6cb2da15e3641a9060af1701940318846af131cc418b82112d115e1e03182191aad5e169798069028a1452bc1d31116115e0618b92f325ea0d4c10c80d700d136fe4158dbeaeff105c3ae8dd5107a20fc0a28dbf1bba494413c847903560214271547d8e6220a4a3e977d8ef207bc3b9577b8c9e0f92bbcd23116a65dbc5c15777860a44c2972cf3b23cd402603b801725f24b2c9729008a72f1ff48019396aeeb4954141443b88760b8c24945a7808a491429e85a71d7e175aac6c91509fe56321b5c30107260dacb3d57738d965b162358994a347468cb62939e836706cc37341b183621baaa58c9652962259abb8c46b2edd48c69188325029a3f02bb7c14b1d0e5db604186cb03ea5b42bb5c46908d62e020fac55f03e948c6441827d24621cf42af87fcaed31a5cb7a57678e7a5afab8ac55d10da39e46a18080acf724bc180843d07265c5273cc73d1cf159e6a378c85195e464c6668c4920fa19dc180931cab0759e46455541ab06311a9d7d67b19094a5e49a893b1999411e8238c68a23724ec184911a97bf19dc6d48dd117be4872504c21725e206da1ccc8292c1e5cd4aa08778836f098412e82cd0475003e0db839924f6282400751e1933651346b093af1dc1234e39891e08137186c39487270e3a237c46988d907e219dc4a58b23164e3fd47298ad3243a376478b921123021b9404d929722615d965988e5300555d8e23693e29f3336a46e88ab11f325c3abb0c61b0cee176c49a8dd716462c9c7fa8e5313da2b4c6ec921d1e2e48446bf8311061e06d437389b9036e5d7e4f980ccaebb0e1cbadc32101f146d60db91b4a8db24d4551946d128d5d6610b8bc6ad8726b4179882110de231a8cdc88313460bcc410919aac0f581c7535027ad8646621b5c36b204d3b4e6398ed3182d1e463c88abaaeaf20a48cb975597a61fdaba9cc590c3e4daa7fbc8df11a62364194861b0cee575c7fb91f1164600a47fa8e53213a183a30fc45f0c3d5d467758c169eb7305c7ad8c48ae9f004c00b801516255d362c385d6a4030bd410a91bc812b0324900809506795d2e31881c50e25) (ReplayFast.packedGroup 6 0x22c6448c631dce301c7c998cd1871022e0458d6b0c52194c3e78cd30d3a4e6c6f983292d5a1bec1c898d31e4a644c377839b322263dcc87872501363162c89cc6905e2085c1308259008a08b4c2d59118df61bbc1cd98f7321e5d8460098cd18653e66a6c8dd12d5224047cc590f982a633462358f79816633461e58d398d61bbc1cd8c0f319a3102b56cc6112523e4c1d28c37319a30126f9c6530f9e21e48f086fb0722336c48e98cd1be64e029cdc65319a621e44cd83bd30964e0648e96aca4cb312cb358c1c9ad7194c04587cf19a635ac6468c632b4a30849cd8ebd9e4a322a6b5c65308d2022c3e78cd310f21b2c9c083171ad64e6cc3986fb07220bc475e985b01fe01143b4988504c20b4c113978507c201941a69264a0035604800587398fa5d8e7928c7aa73735ac36586c912025f9cbc6978730e65e129c0c6530f9e1b2c36491e10df60e4466d891d270263346f951e1b1ee31e275ec31d045a4e6a045c6531236022c3978eda8117246c329869d01160ef43e78ebd30520c6c6b58cd323c221e448d98f309fa5d8cc69990d98c6642e7c98c38b1a718a48f68aab1ba25aa4a84c6fb27df31c41cd8c46a3c33184494839107364fbc61b4d6b90f211a40a68e2f1bda0b2c97985d11192015c2c09310877b23fc8f0408b9236194c36487cf1d7a60a4a84891b1d7a21e4178822f31e6022cc69825b31360ef428d846d15f235ac464408b90f2022c10d82df055e26244635509803611a40a6832523325424b3658658612246480946538ca66194c84cc8d320b31d4c80cc8931573d9c64858658ca661946699901320a62acc83ccbd1a0e3112c82c7b718d662acc405901b202640ea408c80b203520432998ff99a663d66748c7ca867334cc3c4653b0ca194c443891b19a61b2c36494712d7632443dc943319155aeec50888712361b2c364869d0bb663fc6618c5b2d7650cc65a56bb927e18a4443871f31e613f48f68aab31ea5aeac7fc7b10c52221c48d86cb0d921a743dc9433110e246c6598c55045e63cc49f87a709fa1c6c8098309187e63d62369402b143221c48d86cb0d9232043dc8c7b28671cbc72b87bf046a5fd4a6a85092865194e443891b08d20c5c4c98653136e23fc6ee814d31416196c7a9864b1fb32347b38c88b1f731e463a98f798c23a0c60f58f5b1ea51c467287b7191a329c7418c6ab1eb221c48d984928e26294c7b87b931ea3292c7cc71f2cd563de6558c911d0631bac7acc8b1d0631a2c79c7c7308563c666989289ad70a94143465391f2194c6b594d4b1df31e47008c88b1db246c39b8b3eb1d7020c043891b286a1cdcc0158e9b0be0d42c73c91d30b53bc60e196a28293052477858e59252552cc6d98e39e4a309ac70c2312855637ec5a8660b1bb2e4c49458db9e4a53a46064be385062f8ac6cce0530b5635e48d8bbeb1ab0e444aa892919aa5a1e3da9686b1a708bcc68c04504b5633ec2f8388846724742368233063e0e3ac66c3b3008a5ee2c65c25901160b7a57cc2f115f16326473861eb18f115c93b9652b18b335c4aa538380ae4e0ac61ccb71c2232fa8eec91d23b96306042855d262562fe0229256b0a361444cc58bd877a09629ccc7cd2731130eacc84c317f962ee6748b82b173085412c58b78f7e1cbcbe358b58b5a137499357d9a13e068c4cc4553877636820a7c0650aa601f40a7566988d259a2942d7d9250962ce235814b24a962c66178e75188d3c7e3978f1eb0d361a462b58af872e31023eec91b0f7e5fc23edc7db0fb935662778d591d1961ce9799872b15b0ac442258ab923a5d8a2bac5750ade1b92c54ccc50e3e32dac53c50909cd604e38d8f1f1eb137d661f8df53025629661687b9184d628e819896cb1433c7c39c873b00fd627e6158c2d21ca30bac4ec6191251626e3e38258b133335c496589788be220c4cb5895997e624e6748cc8ab6756cc1e6589198d632fc62b919518814026804891d2595623eaa58928a23336749fe9119170161b65c1986d16863102c46c3ad0711622e6358c0f31130e94494588799d2330ac42c2f704260982c41cc6b31033e4c6204f498b763d22c3fc4673095400665d90011961083e39a820f0ee561f6702984ab0f73754034896d055a1dcac3cccd728a561de5c18f252d6d61d617b8261055e2322c39c323002a09e4a5c83e0b0e332fc7928cb6b0df0ee4977586d9f2631aac35cef7185161a661483f7197d619e6748cbab0cb3244655986398de61867418c2c82930524993585f872224a23edc8d90fb56176230807aafe31cbcbf88d4f0ee25e2cbe9585ba78224a2c2cc91b010a6102c2bccc90f7232da159c2f5096a08fc15947638e721cec03e41ef8ec607bac2accc91a6232dac29c91b110e4964c28c99108be26dac27c9a3305d45be8b78c52b09b34c400f57ef8102053433085a505ee232415897eeb043246c39c98209d8b070c762584b99b624a2c24c22f1cad611e6988c68b08b14242995843845e1ea2c20c99903464c9c33084dd177d5c76442971cb07f1ce404057ff82965ffac1ec46d20c560ee04b838eaf5311bc23697a89be71b2436589892b9e08b41c28387064237cac1cc6c90d96005ac1bc013002e00eac1ac013002e007ac19c931109e419abced7a922425e72c18c6c91c1160be22f9062a5a721fc969582d90fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec465f95eb09d224a41c885a718d63994614839718825cd648e92a48b4f32f423e86ef23b2552c60789010b4d59a665387b7195540068008cbeabd3022c8e78cd323c3194c43c96d32a76389a6abcd57042a01a28e7c95b19a6022c92c985308be11b416c82cf1252616c1c8876892b7022c8e791e1214a256cb348ea12bd159a68e7808b214a50caaf4cc6b18ce3d9c63750a590f21f3c4cd973513224a9cb34495b88fa47848e78cd30106021c045895b040e57a465e8d0712521bbc6228391214a304aaf4ccd3239e47844ad9763011633a447e82072bd25c0410b97332b765ece6b58c40abd311f4942d54b0df54296022979d2a753be618a8e2f071e17bc77c4e2f862a0e1c852838e92b711a4918808701165d8c4ad82d71c5e5f9cb03495ba34623f42349231010e266447788f111e63e8c942895b0836256420c95e926d21de4105807eaec7473ca195669859e239c46397b3208547ae4cb899911de23c48f5542da5aa50b2942d2852cd23582b03c8fd0f9a5e84a8d51e1a39e334c8f08c6108be581c32951e1a39e334c23e91e1154a247423693e331f547861de91e0ae6b21e44cd8996a39f334c045891b24b2221c7db92cd05b2395c8e796bb98d234c463754658f6252028e7d465239e022c92c846d05b23edc443891b1cae5aea809c93f0e3e404ab5dccd32ada5ab662295959a6230faab6c39b1f415196045925908da4ae66699594a39f022c92c846d259a1b266698e2681171b2c364808b002a60e40098d9d27fa5d3c34e91cf17064ae48f3939b2596402448e936b01362e04ab6845d238251947d0409b8c52026c7419760a7372e0cba7861b002a004c03b913717023d9c00f87cf27365adc494839723820bec6d3558792520e5c73291c0a737186c79252b981161b2436591cf17060054c1c80131b3a4be403b93fd2736247495c801f077a47047418b8108ba3a9c476838ea573022c36486cb1b3a473c95c8b829b5f36bc8e0539b8d921b2cba793fd0c360054c1c801325964e6c00f83bd1dee47029cdc6c90d964ae67b3974ea39f022c36486cb2e9e4ff46ce861b002a60e4009891b2336007c43893910f624ae28cdc013002a010403b8d311b1a5ada89bc61b1f253fde5c08d6b87361bea175c01500265d3c03091c105970e5c37d421f806a403a045c08b1106087c1658ff705d617c46b59901191935ae10f808b11060bac2f8891d1fee48c4165862908be334c34e85db226e35ac33b94531252335c1c88743239e5354b928ce526e63e5cba391f116463fd47298dd9213a47b26b5c08b19a6087c6b582cb1fee0bac89b88830be24e6a89bc8830be2401e6538ce919550bae7fb808b0596087c66982eb191a32247b38c9123363af2175cff7011648c4165821f1ad6117c66988830d3a44dc17589a305e61f3c8cd90df118e63546f942eb8bb618a423e82b5273619dc9b9893528a624a481b87b119ae0e441cb839d0e62339448092f117be401cbeb8aab159a47b470092110dca1b9c0748595035e44ac25a815705d601a29b9d37318b54e6e6648f67197d44de04582cb043e334c6538ce91e4a32ac8cd8ca49fef0b2c6698c7d1fee33a46404ff78116087c1658c7d19a6466cbb14d6b933e632489b421f99a6022c91886cb0d921a7416586291ad6087c3e796ad2736319c6318c4b18e231ac2ed8f252b0e30747fb9746a737334c16586291ad61a7436486cb011648c410f87cf273611b448e96bb2b4a4f8c61056bb99a60b2c3148d6b0d3a1b24365808b2462087c3e796ad27360d6cb5d973512520e8437798f7321e026cc88573598a63c947418c5518361cc4410924ead77334cc698928ad5b1a740459231273611b448e98cd27c65a5e60294e9183d4e6e713990d2736319c61a8c6b16e23074ac3cf2512520e44c89539bab0e62049cd945312521e041d09910a73747b449486ef15560e6c6e8939b321d561e7c98c329c4f31847c98c36843f334c4db8b4330da2a94a2987b717e22ed45b98cab192231bc62d8c451c4e332404d839b061224d410f539ba2fa375a552cce1154935ae045939b2d2e35aa9cdc08b0596334c9cd873130f14e6e04592310596334c44186cb0d9251c43d88cd710525cd447e95712b0e501403f91dd3095409e41488fd232e07bc3bc4d6b9106266c81342cb81161cdc48d8cd328a61ec4969408b99a6022c22f939b1ad631d464482cb315632326b5ccd30116117c6b5939bac0e21e44d182f30f9e437c46391dfb0be37ce25b84bd274a47341588175085d35ae165862919a6022c23e82b50d3a194c6b58df317e22ed46558cc32bfe332465e948119ae4e6c5558acd1c0247b437386e50df614040c2810723bd4e6e2ed8da91ba22d9478b8a4901820fac198921f19c937ce6f98ca91ece32ea6f9d4810f6e329c65f9581262e2c8c5938ff51ca62b4c78b8e010df61b9c060810301c20e440d790b3181d35ae0458cd305963a84c3c4653b1ea3202165ccd30116246cc27888705963244698984919150b2e32982cb0116221cc27891b19a6117c37d948107225aecc2487b105de08bcc6546538116221cc27891b19a63204494945331421ee4aae8c7b0472395a165c6530116117c443891b0d961b2437d948107221ec4c1598291c5e053416982cb1a4a395cc65465381ee022e3298cd30f9e) (ReplayFast.packedGroup 6 0x514c3db988285fb044c44a89b719a6022c48d899505d6490c17e94710f620dc41decc6d1f26310a1b8d59d1c4e176c1b88c71186a2dc433b8c1d22763fe21b8c5a708e224a41c88cdb07364bc46d592df12c10bf6a2987b92a250bae08989b70116246c4c88e090b4e5dccc1183708227334c2d3808b02260bac4cf8ea1017661e475388e7132226542308d512d5502ee4cf84570822265405d88e711e654546b0809285d70bf448e85a701160bac51583bd1922017c6a8971694572474637805f1aa25af21dec11305fa0bac045891d19a60ef46a88cab1c5e081cc3094531456335a717c2eb05fa24740458113077a354465580850b4e119c7179860877b022c2d3973d316a0ef4b6cc91d1d325b62c5ac91d19563674237805eae7b2474702846700be2232a4dc46f2e9d0ef61de8e832e790bae089949b05d528aec5a9700927f24fc51589eab14723dc18f83212fc5526e669811305fa526c67498a2b16b23fcc5a4a2b927e0c4418789bd001628ac54a8f0704ce088ac51c08b040e2254a298cd711fa628c6149701316b085cb9995bab14731acc36d4f518f9526e44a82fd123a044c2d3808b1c0a119c84f8e2f30da526ac46d387191961b62d382fd123a119c08988950116381484f8e2f19a633a4c36584791f6611c330586da50a31f2717c8ff082e4bfc6ee8145029a38bc1e981f130c70a841415847829a5f92a5ac21707720d4217ed24305fa334c71394b5188a0ef4bd9ccdb0df552d671386fb19b60e6c1de8c6e85fb044c66982eb05fa514c3db8aa5af6631aa17ec89515490baec7e8c748227169c045891b0226267c71a89951c1211849fe92cb002e0baa089c08b1f6e169cc3682fd195632440899862a4e7004c03b8e2e9d3311bca50910b1d31351e18a92728227500c237811285fb61b417e808b19a66234c2394b512361e4cc5585b53146351ac46d86d311a52d4c7883a50742242c5fe54b5b0da23f439791dd05fa022c2d38f890bda52d4801807d304552d618a872f046e08440fd94b50509242e48d8793046262ac4858d46b15708c472b588db0da334c2d3808b31e20e941d08f3f08de3edcc468113a7f6044c97c588db14a514a79fc3911236266444295cf28063cfc5fe527381e6623279fc231121500c601c803500622e72089c8ff30623edc9fd927302261d9c104808120063cfa7d9c2311415044e18a93fb046253b4add83ab178e044c7d98256b0db022c2d382fd12365c74c36982331e262ac66d58238e5e246c00980150f7e608ac55c72f11fa1f04bd0924f31565ca2c51c72f11fa1f04bd09729027e3754c51987ab15704fc6ea58a187da3becc40c1dd078d61b60458fb72b2b5654c2ccc81192231bcc1fcd6b18895656669984719a663c41cd9594b06b0e6c67c57ffa9022e72b03d3fd0026005c00a936b2d6e47042ed98f9160d546e48d87c730b23f4e47a8fd330090bf604585a705fa0d6c7028467063a2214804814b07d25dd40f883db9ede0e44c7842fd9236169c17e846b07b6468c4c393a287b70bf4235808b1f6e169c1ed888506e3004c1b843db81163edc17e846b07b552e623594b93069346ec1f8d1a87b7246c2d3808b0f8e4e4459f98210a164ca447a935707b54ca639d822b08e53e8e6408c7b1cf71ee4a3842fd9236022c4cc88851cf623d447582fd0f7e546c9948d6085fb39ec2f785ed11f2246c04589991f6e169c1b8814b303e62cc1f483e305fa07b40f8841b2ffe535cc684e7b9236022c4cc88851cf61cbcb034e7b9236022c4cc88851f4618a47db8cd30b4e0dc40a58661316a39ec9ab4371910a2e0400b801520125adc1cd8370b0a731c461a830918c6246497e585198fa318461b8c7b309f1ed49b05735989a189c629518b9ba2297c8c545a7ae6a169c045984ea3170fc48c55839b0723132c27ccd3309e21e4b69953b3219613ec299908b0734dcc629582b98c25d8e9b08c36a6af345496a942d26ae14cab9ac08b214a169c0458cd318ea322464897351ece3232b9ad259259a11b4c86524398c6334cc8551e19202490a8e7cce91921256e1cb8ce48b4f473c669808b0b4e081cb9a895b10f25b4ca9d892930b60e4466d8da5808a28224adc08b19a6256c8e785a723c25cd410397631b4a220c398953b30a223cc6748cab188a2dc461697e792520e449774da58116256c8e785a7040e5cd4669862923c25d8c2ed8083010e5f9c89082d1312660a46558c5b19861c94494974707223694616582999a633a2bf3d76319a654ecc2888ef11e633a4494903707220e5c9778c2caec7334c041808712520e44bb1912105a2096412f8217008a30a49168c0eaec754ecc288c4111de23cc977986aae6b473c0458cd32e6a5d8abc9c39b18d15d8e8e79432a61f527c32d45a7a39e256c6698087011648c423485a710f21f3c4cc88ef11ce23c4bb1930f2fae1dc46a785892f255f5e4218835028a4b82987c087261e19640a28d4f2fa55d8e045973590f254ecb6995eba8a657a6c4187b52a2731a47c98c3e8b4f57a42ed895b011611a4b179231239e334ca1997e728e2169c3db951318de39946168929072e0e44b9a8c44aa27022c4ad91cf246211a4b1795e9286651c466985db2fce169c3db957d0f6211f4ad289b7185a265c4808317249e085c16b932d07c2015ca8987768b4f)) (q (ReplayFast.packedGroup 6 0x1cbc48085db0cee246c98b8ff9164613a47fa8e2128a603043d887dd316e4fc43b888472f7660148eb920ca5d3176ca6c86771a62022c142891b0c52169c62a91e5187e32cc18492fd128e24a47fc871b16460e441ce84e91fea303471087c7008a030489b9443110a60148cd92f7038614dc859850926914a1e48d808b1a623294480872f12520e443e08dab25de362e92797f111f25e2c2c59286924f536404582850c5240648b38677124e2c8c7fa8e531252514c3d892430bb648744f6871b0e8a556c939891b0b4e022c6c59137110a466a921cc39072e30826c5c3910cee18a42ed921d1c4213a40608d8b278a5664b044d8b8e5e0a1448d81c3008a42cc070861309fa362c29b980525ed44de48d951b167d38be74783bd0116002c142891b0226334c2d384571dc658bc442913708160c5c7178017002a466c00f5137a26e30e477b8c20a26f022c22b82851236169c89b91672486310c77b8c2aa48719dc2ed89290f82490c939cc45072e30b2921c72f1ff213a4921814b2337005c8cd5243a62a1c2c3b897c72f75459e61e8ef7184944de8f2913722ce330c6988cb2a2cf19dc3148931128e2c8c7fa8e211252514caad98a50e3e0cbc97e5137987a0b2c6124e8f8116002c142811319a63a3c22e9137280630ba89bd85512520e8c4858c149f33117448d831d029638bcbba823720693a3e66981130116002c1428e8f30aa1cbc48d85a71f3222146d8892907221f046d592ef249e23e4bc5858b0d3656127ccc91b133211849d14e8f988e386677b8c2e949304e41e6470ba62a196cb94865d09c623e40f785812eea459c1f443bd8116002c66983bd08ba1c2ca018c1e8e170a1464089291a620e8c63d890b18090ef6175808b050a32046988c7b0e5e1efc494945307224bc46d592e925dd0baeaae8928850b246c43889a31321002e0898cd301160bac1de8e19226e081c0058c63191a5694c828c21062a24a43778f250722301c645973708de3e62005c285077a022c89b82071c320bac48e811319a6169c2ed892928a60e4474780851492002c792870b0dde3e64634470b810a022c103891d0e163e664809375042e1a5c9be95ba9407304c069852e8e1702142ed808b040e18a47ac8cd72d521a046068f9910ee2c8c2e5804515563fd4385400b923a29242c885db29b20d6c3148b6b175a329caef8c6b2d9e315c92186ef16462c745558acd1fea1aa47108f47018214bc7ac8cb113d613ac188830f0016270c5448a030a0a03ac3094a499252176c04582070c52552c6748a4918ce31b46258c1d0e4a5d1a524c08512520e442ed862901161bbc1d08bfd185a306c6158c25008a21dca9886770b9629245918ff51ca61c2e7108f47018213a43854e8f99a624a41c894d9123a581c747831512024bc493292731a8e5d641c45265923a11bc88580132ef53a3e494954b19d25b64747867718ce0e846124e8f8c52575c58e926507423a3cb68526598da1c9493256d1872218a437783a117fa30acb9b872505fe5ce2b03ccd312520e44a2994d90c523d6466b96a916462c744f682ff2da2581cc72846f2e6d5b4648e95250a5a3c9437796b7181a5af62378d46aa4b24746358b830dde11bc6a38c0ea5bf329c7928ca4a4873744b548da91c4203042974285877a022c89b82071c320bac48e811319a6169c6498cad18e232fc92192df10ee266479286ef1d0632dc60a8c2f050a14bc1b9c0d32fc90a1648083152a925e1c801828504224bc41b981faa9372404aa487770422400a9bac31507564bbc29788f5261d14be480852ea5bf044c6388cad19263864175891d0b4e479c23786ef1d0630546a38c2ea48732fc6568f67199144de08982eb19a6169c04594c1226e169c438891d011626642378fb3272144de48e89b71c122654885846f23363a6270cc113077a0bac669808b18ea318470c8207226e31f2589c315162544dead28c1f062a24a479283a518f63014589c901042e61bca9280d3162538666308c790b4e022c51589b710e2386460287c52b4a307c9fd8e0f01e24eda515c91d1c12526c4ca43bd85d624741ad811319a6169c0458e0508ce0c744ca89b710ee4024b68814b07d20bf60f8985f1edd0bae0898cd305fa0bacc8387cf14560ef49218cd31c4e176c31495eb31063f4ca6c8725226e319c61a8c4b0cee614c18487ff2dfe5ce489dc4e9042e1dd289bc7250bb618a47c9917d1866375cad28b2318323fd44f6892930b6388417f839130de030410b94309fa754246414a2b99a628acc864e2f829611ac1f14a2b99a6044c17e82eb320e1f3c7138a2b0b4e022c37d839119b64f049788a09062e2404c3796d1306e5e0447788f50a9e611a515d8830a5a35ac7928c3e8a5b3c946344371828a5b22175c2fd19a6169c045891b05d65c74921837110e22664238891b28a61ec47e9984086e332046558c6f226e3112175ccd3321a246c04582eb10e22664235811319a6169c71394712746169c438891b0116266423587b127220dc41de85a710e2246c045899908d61ec49c8852d18ce30d46348cef26ea300c59180451fea142c2e5853709d24872296c5a710e2246c045899908d61ec49c898211f26569460c932925be0204bf7852c86e31ec448d808b188e33bc9948c152006011428585cb257e14da17eccd305fa) (ReplayFast.packedGroup 6 0x169c669800b0226357403d87311b163a841038ed108c200546ce92cb306e2dc446083b514113b46669800b022601ec6ae808b0b4e1cc46c582071d423b4458a9007206e2c543988b7128a61edc6728901249e085c1da92610eee4bc496d84f5003d3b466538c4116e230a4494945307224baa750d74f08c22c543294d8b923650d443d985c9abb002c03d873105d6044c669808b1c4e357410398831b163424a8e959d1d4230d45b88c1d249e20846834ea192520e4466d839b25e22404aab4e8f9f26311a6c5c08b040e1cc4479892930b661bc66d4d5d99a6002c08982eb00f61cc42d3808b123621ec4c889b730961ef441089012eaa1dca03dc00b0b4e022c03d859f1aba117458a94329abb022c2d3800b00f6167c48e82eb19a6342423798769a13266491f899480f7334c2d3807b0732342423098769a13002c03d839919a6022cc3c8b15934656a21ccccd32bd501ee17581130016334c2d3808b123650d443d873700f62644230951d263606744db87c30f4e612c494985b072208acb0190b285d7002c17583990e6220a474f43998116002cb6083992865249e768948a8733002c17588810116044c6ae855d23d653c439b870d0ffa4db42858f3885d7002c04596c119a6169c1758c910732167c6748c8c87330bac6698c3907323a847c98c628b2f246c43d8e5687330bac005808b2d8232446698d3119150bae005808b2d82044c66985a705d638d42cf82070b2e23f439888290732465c8ee877109ea623ca2987b70416007a2cbc00b05d6022c2d385970b3f2474a1a887b0e6e11bc03d42eb8016044c66982eb10f6167c75088fd0e620e64c25459f80160bac43d808b0b2d0bae089800b0b4e022c17582070b3e1cc4bab459f8116002c2cbd6c128650bae089800b0b4e1cdc17588fd10525d5c0f78d0885d7002c175808b2d82334cb56808b1aba5b046b596ba85d7022c0058d5d0d91044e00585a70116044c1ea82eb2eda22042ae8d43200653743308697028a05340348b150e7a345a1eac35b123a119c5a981f520110bae005808b05d6165c47788f113160f542ae954f0ff9165e089800b01160f54440855d1dc6350c801957f0cc223a447b814d2e290f56175846b08ae169c66992cb1f265daa175c00b05d623bc47888f307aa220474f8d2700ae345cb1043d58226022c00581f50b4e00849658017273636721decd170d350bae089808b2c5e002c0fa85a700425de45a989992e9e005c00a8d9d10d63d9c00f41138116002c17583bd022623f48d18731130e0f5c1ea43bd8116002c175811313321cc441493550fee58d487a42eb91ce23c447997970b3e260c88041138116002c66996c10b4e61e4010c91b286a21ec39b846b132201ec2ae98090e1a4e5a005c00b19a6169c045802105d6247422e8aa91332268c44685b1022661e4494839131460e247ab93032211044e00582eb0042022c55489a308ba24744cc909f022658bc1de85a7111a334cc3c97e504525f8a1dec31d08ba24747e18f6e85d700840058cd30b4e022c2cb820705d631d46448c39191a64145b88c21124e38bc64642eb8042022c2cb82070226002c66985a7077a0bac2ed895b1b163a3c6548c4316e2249c6154e8f8bb618a44948e8f0e4a400461e8c33124e5d1c60c5001924e0e741cb839117fa0bec3b48f63a37a07ac11d4e8f994e31045b889271851362e3148d8b1c5f268c494945307220bec3da8c3f1d360e74b5b8c0d08c2574a6c5cf5929b2310462b970d2001256e65f8c470df60e5c7928c2f124e32da175c08b040e169c63e8f2518f60bac493c2fb076a369c24ed2f104750ef6a6c862919a6194cc1c85db312a0ef465e8c4530f257746618725061238bc98e96ff0ffe44ea1deccd3077a12744938cd312523d9c81b8391073a369460745978116334c089800b0042115cb1785a71b16256c3e789a3132a265c47788e711e221dc7b185972fae1dc22cbc4571346265447988e71d1e102c69283e1028a2bfc2cb4f639a9e198432c814525553a3e49483912ab60bec7928f632b3230a24adc4571c5e102c18b8d2507c20514c3c890112b538be6228ef71859362e66981130016008404580f708ae58bc2d3849d124e102c18b8d2512020f840a2895b8b2e084410c8282924f2254494945312b640da24ec89530f10ef66748ca68043002c08985a701160a141de8e8f124e1174554849d110a362ca6c8021192257746558c5b1c5e500c6164e2f8c520c0cb9192e91216304a010c1130b4e002c493808b15520a1424e88851b163a3c1de891b19a638bc698919b27da4a1c0108c8aa50f19dc698828528a64a1c010c45d1c8a08c43c988f9255a008426e9108a50f1ec462a98a52e464eec6064e2f8b4e117448d8d9d1c5e0ea46a3902d1f123e666988ca49c5f30946988ca5245a242c6054d8b86b63e6480449279d1e0ef4045800b050a246c314811319a638bca6c8927250e31146488cab18b60c2497489010e5e24a41ce8d8b18254ba666191e5196a1c7c97e528799a6044c00583bd1d1e38bc493808b050a246c69892871916240439787bf0fba24a41c892f1300a493c32c86972f754a1e66981130116002c14283bd1d1e38bc493928725d263c41c8931725ee310a98bc3910e5e240448d808b073a4bdc6088d8b8f8236ac6c5986ea5ef))) (q (q (ReplayFast.packedGroup 6 0x18746408c61186e0e6c9d18cf918f5138e17e800b0d8222147028085134a138c384870312520e4438393c089c70bf4045808529de230c48d87c726510bf600589a51342022c36082fd111a0dc4235814b0a6226621b8d74f27fa40246838b8285fb002c4d289a10176022c360837108d6052c98a82fd0c3256b49da81c52bea3df4c0898b30cc20c5c66d84e28ec731fc30e8c8e89c7250c2718c9119f21f7464544e3928618746408cf90fba31ea17ec08b06e211ac0a584e3063a0fa417e977489c7002c4d2990d0176022c27183708e173e4c63644e3801626844d2846b0296389c4a186c12c5e1d8c2718f93188a52043d887b90e1630fa271c94300161b04235962f0ec6052c4d289a118de52043d887b90e1631a21b8c00b134a5d3c9fe8ff720110436b668057119d02ee04593170176043400586c106e2081c271891d0d964b9495d44e3997e5ae46498c831fa6256c942437181164c5c05d800b0d82138c3e78b0b23ce173479d8877119a231447882ab1efa19641b8865a9617002c360846b02965dcc298d2e111e21a1432d44e3a57604366498c8300161b0448d9831132226542988db12a1102ee9be90430116002c36084e30176043483995e317064dd4ba740bb89c64df404591a301762c2c5c19375a7fa5adc79bc61d1e492c2e00586c12086265434392990b621964a4588eb07a23cda05dc00b0d8202ec9be868725325d3c2d885ab2c2618c438744e3a6fa002c343929901161b04c18937500265aac79b8b0b0cba35ec271537d80161b0482189950d0e1f840d194a511d635ecb02537580161b047db98312086265404597730176468cbb594b9201260d4b5b5317801626844ce931725754cb63159452a4b3496465f5317801626744d08c83134a324ca849317130e320cb5c98551216500c60a922d185d4c5e6418c932d725424c2a8da7923662aa385c00b0d824c5448d899d13421c2cbf898110cc1357600586c12532410c16e89948117002c3608d5d01160b5e48e846d1329022e00586c11aba022c955820705ae4cb498b845f2da6265c6228c9105a20b6c30e98790df60e5c6d38c2ca62f4c5c6bc532d99024c5e43c899726270b3c83a5303991e568c65d42d79aba002c36092ab011622546bc845f132e0b6c168899511e623bc103808305ae4c0c6688ce8a6074ba46d383b504be31ec02292f7ab5a34c2974c7b7214a4ab667e9287a902490a852d55d19f90b5e63e8c8d18821874c3589291a620e449778cb08117357400586c108d2265c16b899511e60f8443c891d11e242944a1962f250e4e94205840d0d0a4f5432c807f0af64e9c30c8631255a022c64052ad9a6224a4996955aa50f357400586c108d2265c4ca8879123a4294c2c800b0d8211a44cb82d7132a23cc1f0891d120a4aac55287b72d6a1edc1f5800b0d82200cc1985bb26b64764b0f92f2954b31f45528c8ca14b002c3608d5d25564a1c85292ad25765b4c96dcfd319254aee9428cbea55b021c298953aa557246c4438990a14b002c3609299214a221c08652879aba002c3608469132a265c821800b0d82609465f8879250b332492cd6b919d148fe2e082e5147e2a72821c8f111ce002c36086872085466e6408c6f0dde304a7e1cfc3186d3be667e8cbe9abb002c4d289a11aba18a48cd8ef923ba320464891eb98de53d461651dda3ba1edc9ad51dd98fa4a146464ef980161b04a9d82db08da247404180871df1466e6ae800b134a26846bcd19b1922318c61c8d791919466e80e861d3106341c89dcce91889341e30e8d06a2334eac631502d91ce23bcbbe501d986e31847e1cce126c13576005899d134a2684360891b304a221c92c953b05b2395c6ae8ed10c3a32446318c8b306a30e2768cc3718c23204c1a8c7a9abb18a4713990d1a13176c6848c45187e349e3dc94809a135364c2a8837061257ca41bc83729a624a459195d1073627b438f8c68906f57cc1f896ba8d972474365901c8b4f21e49c045218e6e50d42cf846f0aba29f4906982c829f004c99393130026053c2b142eb906e2322089cc811a6231ea045cc13245a30b203dc22b1375002e089800b19a6169c04582eb00f622042ae8d3716a62644290845d136e342447a85ef27923a7c45f892907221da495d4d098aba2204c608d270cc21a5c0a1910326dd1486045800b02260bac03d8d091102169c69b899116a6128c24f8521040e15746ae87310e1a1ff45e98bdb04b13576669800b02260bac03d808b1a1214842d388811a6e26444d198789a6f157447788f10e1a1ff4c60801905011486045800b02260bac03d8d090aba2204042891b0e6e29f4142870d0ffa48345ed8e570a41342644094f116a6265c47788f12afe26da03dc2eb0226002c66985a7011601ec6ae891d0b3e342422e8b151a6e3a868e78c8c9a6f334c3298ed13126401c9b9902d1d4219dc2ed8cd328a633a467295892e462c8c6098ff51a6e3f0a816d5cf20030e447d04fc3876203cc771c1c321653b462ed8cbf2bbe315c5c189351252514c1c892eb30d230a44a597231646303c7fa80f3038617fc06090b29d435c941d48d472059362e09c81df0799342604585a7001635742cf891d05d6044c68484332a3a528423793fd23ce4dacba780131b3a2e0c5c0893507e2026c88c86df062a0e44bbd4d5d8116) (ReplayFast.packedGroup 6 0x2e02515d3fd1fd6318a4b0c00b0116246c49886c105fa265405d899110e20dc430e89611fd6005c0098015003e053c69888f52d6e1f04c0149618c3a250c3148b811a1224a4397839119b61f046d592f1300a2582498d74f1fd631821b9c0bb06e20bf4045800b0d820dcc498891d0d965d3c00b807725f200549fe814f11f20e2c1c886fa9263002c360894308fa24c4a6c8629145631d46278c8d18720fc4184843516162d942ec8ad496170e6c537848f0dde06bc7498c0695ab002c360918a9457002c360894308fa24c410394d914561874585899511e235ac6198c410e4a5ecc75091bb15a92c2e00586c108fa24c4515861d161636c278dce9327813a8630e85db08fa18a400586c1264e198432d84e50cc6375c59189ed30b63c9417f986f187d36c600586c1002e0054238814f162323c44ca4b0b833a2b56749985a94575d3c71395ad038a3a4a498c88d1af224744c8437381760dc417e86290116002c360891b13222654438843306e64ff46278c910d9606741f88c3921ca0e6c7c9936116462ca430c95ad0f621ee47ae89d30e26322c82a90c51efa0874170821531a10dce04580bb05fa0dc41b9800b0d82246c4ca899110e2187449886cb22165284494814f072223e493249318c3a11f44a186291a121d0c49487c111850dce00586c1123626444ca847d2e9e28ac71381a3034e067430c95ad2cfa1c4c02297050d1204b409383b901b90dc617e8b0b0c52022c00586c106e2138cc188cbb06e631b422b899710ee330c3db8ad486e70dc417e800b0d8220dc6218c7f1ad6323a1b8c931011602ec17e837106e6002c3608b11140632046488c6f0c3a115c93b8995132e23c42d898790cb21a147be93a52a2a0f84150902c962324c404580bb05fa0dc41b9800b0d8220dc5858b8327fa5d3c8048017002600545c0861d003e1f3cac38e2e9263022c05d82fd06e2002c3608837161624c45018b07990260fc6484a0380161b043e785cd1e7621dc46288cd11e20aac7be87150cb2196c0b596c892634ff4ba78d6b20111c26406880f13b90dc61b9893100161b0441b8b0b10060dc43848a0308ae49dc4ca899711e221342d886590cc61a147be8fab274a545459283e115e2098c15097eb20b240b46584a03912a4074631895bab4631aa384c00b0d820dcc3848837923a119c4ca470988fa225480e8531073630e430e87028a631bec9d64371912a22341b88457132d0dce585800b0d82246cc18899527fa5d3c80480170026005422b861d1f262c4217ec00b13420bf463f8cc3191e18741b9986689c7005c0098015160d0dce00589a118fe269463684e30c3a3e4c621837312164efa271ccc31a4e32ca1b9c6fb18fd0bf617e800b134a268405d862901161b041b98c75189e318c64883f1100643945918b251eba3b347e686ef180e138c1038d7923ba3234ae583ad0f6e3524aa6821d05c2452a271c00b134231d44d28c630dde301c271839107420e6c6108c3928063ecc02287c72f51138e48d800b1342324463a89a518c61bbc6038c4f0c521b0467c895519161ec4397890b226e5c7461c898727fa0c248ca81c509c50dce00589a513420dcc6378c610c3a256c04580bb05fa0dcc298800b134a318430e85db0e1220dc7d98b80906f0e442379403183a0e8c118942918051c2648d8391001626844d28c6f18c2312c4a194d90c521b0466d8c35061220dc3e08dab12021cbcbf892f109d260148648ff88a63002c4d286fb18c10dce17e800b1342022c3608373190214c41d083a5073630b46228709040e5b643ee884f99ae52023eec3151826280c3ee4709a80608c45058e988a63002c4d086fb19010dce17e800b134a268405d862901161b04384853107220e941cd884f0c3a36c41038d7923ba0c54a408ce919ae303c297837325dd36c6384800b134a1b0448d8fb32e39213e2c8880300162684314863516b22e646268c3715462c8c5928b1d1d9a2bc47d98653292a31f4670884f127f35247bb958d0c0a24fa298c08b01760bf438486fb125233f463e8fb30a611c2600586c10e120e441d083a507363a8448d8db12e9e307c60296bd186d3a864d289a10c5222346bc91dd27c2247418a940e9b630e941d089a529021ec43dc88c31e7e261c237939091870e6c1c892cb19b64f0461f81c5008a18c46d592f1025a04bc27a8b8a8e13200c00586290d8224a4ad6861d189a5d3c55181c516463d7467e8cf918fa31eca8d890b130e30dc184919509c73c6c09880e103590bf600589a109c60bf463f930319850bf627182fd001626944d080bb0c52230c6d88c8d18c632443db895507220e6c61c84670e1136c600589a5134218a430e8c7d1902338480e846712aa0e44384cf6f043a52fc38448c389c6002c4d08ea109c6002c4d289a1118631bc4adcce918d5230e27182fd0016268405d89430d82230c494839107420e6c6168c45123a119cbc7962f20060204c3c873323c1230e00580bb13420bf42718653010a250c360892907220e841cd8703123a119c18e83892c5e03e4a4087b119ae33943eed7e530dd1c264a1800b0d8258bc7d590e50cc60fac0f988c28e0733a462044e385fa022c00586c1110a38142718531910a246c042800b134a26842988c3918c632441cd93a319f2322a298c8850016246c04289a51342)) (q (ReplayFast.packedGroup 6 0x231a1eacc81192232f46838c448043148400586c124620f54010886b13224a9c477980f2f9d0dc6045810d00161b0445c87dd11861d7c44a8371124e23c478a989712c2262c501893114562b543db92ac95ab310461483970a6128ae00586c11f16071c8e682f50975280e045810d124e25844c5800b0d82225445c875f0fba230c1b8989711e23c5463e974f038e33f41c896232ab9086610c877292c3002c360889511721f744618371312e5384ba789319706568c9fe492780161b0444a88b90fba230c1b8861f14563fac498861d3175230e5a18ad48fbb11f400586c1117222541b88b430d96230c5c1475f912a148400586c124620f5401098c708ae2c446a0452180161b0494c86872d82410c6ae89950a421d7c009859f0fba2e0490a88eb26323c543f1941c9173246c7f947dd80161b0494c93652086357443d89950ebe47049c38b828ebf002c34392990fc24f9ca5245218ebe4d544b5410d8116002c36089a1134a26740868085010e22041b98d3716a611c42908c8118de324430e88b9040e1beca2986ef0742335c3ee8c2c8a43022c005899d021a25844d289a10a42280c3db837300161b041038087010a220469b8b5308e25474b70862919d247649ad95ad124e13ec56cc5c92109280e045810d001626844d2899d0a42323463e861d011604341b9800b0d82081c4d28087010a220469b8b5308e2268437d954b124e61e2290c08706e6021400586c1110234dc5a98471274614824b0c37300161b044d0899d134a021c04288811a6e2d4c23888b924b1249e1b9800b0d82021c4408d3716a654748ba855d010a1cc4b9289011d3e1c34a4d85ef0eda3df449348b986e62204043800b0d82369c29043738aba220400586c11a86400cbe786612c865a0a086c00b134a268404586c1021a24743858373192232046378e990b3e1bec1d083a5185a351c609459f802e5bc21b9c08b021a002c360859f134a0dcc005808b021a269446188b892b74be403b8dae9187230c00586c10e16247467e83a1074a568c9fe8c212d7a301a49fc13904d9230e00586c10e162474ba7846f19fa0e841d28c1f1a8e301245cc00b0d821c2c2cf8c7d191a1beca92954a8e17220ca9d459fa86a11b42cf410d801626944d0810d30b2002c4d089a506e1194e1cd859799fa315a2acc39b1df10dc61b8849d98723104ad18c3686e30dc41b9cc6312b631821b8cfc3073614c2086c00b134226940869858829f1bec648410d8116002c4d286c1021a30e461a8c37134a1beca4087b10f7263ac461410d8016022c4d2899d1342008436092db021a318c630954307224f040a7948085fb1f04927414f8e6e50d448d87b131d6600c98d819d0c623682086c39b021a0c24967410d8736002c360943508661cdc43d891b0c5204346b58c4f23964d8452787b11cce4152086c39b00161b04a1a84330e6e21ec3148c4d1da2472c2cb8a4f2425008600586c124620084bb79771002e004c5c1801f0f6e569a05dc18302b246ba045c08b191e31fc30e82fd021a60c465d8a03310d022e1b8800b0d820bf40869831040e02ec329837300161b0405d906b05fa0434c188c8d18ea0dc410396e1010a022c64892e9239a33441da849c81770bf4086983106e632341b88c4f00161b0410380bb128653643148c63029e0fc448e8a0313223244ae5870b100647743db90e51efa41a4591895505c23b341c88213215235221b9c37100161b0417e810d3062081c1b985590ca721dcbf089968ab3002c360837320d60bf4086983106e2022c2ac86530c3a44ec04582fd06e204341b998310ab2194c30e800b0d8241ac10396e10df60e441cb88b9239a127624e808500161b043858991254e4c3cb48449d9efa61e417a849d317122e69748c2c8ca7002c360906b3062081cb708c81214a47342e483b52d4e01a417a82132c8a598412c455980161b0483582072dc231f46208cbd0c3a61ac4948d3107220e746588c0f25e254e4b95900301a6035c2ac803a86e70dc400586c105fa0434c1882070b2202ec4a194d90c5218d40a7835b123a264479d884d0b5616d41b987250e16198c7be902916462c9458e8ff51d9a2bc445c83910ca6176c30e85fd0bfe27b4c3c8ce909d2030419796f31859194e392862916b22e646268c8119c224fc32948b98df62c7a385c5ab0b62021400586c12916343438a437398fa32f430e988b23b22b620a7d6af1af1043605d837105fa022c005810d191e138c365814f1fd611840e394e1123622341b983911bbd0dce27186cb029e138c0058feb1236538444688f1038e118462c86cb18860c2463f86c105f638fc778964f1856304455386630baa5b320a7cc4318fe1874385410d86e20bf4045800b0d820dcc4b08207029e4ff46318a2b264623c49fe800b038e118436082fb021a12ea0a7c37112c2022c17e8373029d04362ea810c829f002c3608ad5040e2c2c478814f11e623bc6848db108c24c8c0e394e10df60e4425e88b905f25b720a7c00b0d82005c00a814e9b63002c36082072e9e4c8c6d896192b5936c663e89291c5e0e44977955c9a133184635861d0df65ecc1c892ef0a592c2e4c88931111a26545858feb00ee0054c1b86fb072236d2585cb81033a3c6c37d496181160bf41b98ad50016246c4b08a2a95ab002c360906b0d96) (q (ReplayFast.packedGroup 6 0x12642588cd1025618640108d0d010e08b416d892100161b3c4cb4d0d80ee171468385370b6a342686f98789a0f162c4679432804301141dd88e711e6543c1aa8209047a073c0e19691096233440958619083e3a4447792ef083a102c5ed83eb120a246c48f822f0f3e1e8c51380771aaa437c9ab85c523ca16e429b869d0d9a13a401090d32fbe1114af94cd1808a046c668822f0f4601dc2e2853a99a30e0c11d808705b6437cbd58bab8a1e006c07f4b538776011409290710706186431889210476002c04386cf2da661e2588c3bb2d2223cc47792ef05f612b4585d0711613335c5854a2b8776011401e96eb216612b412f4a27877601143e3944314562d4c5138b0911de23c44798509288a543a515c3bb008a1f1ca2188e911ce28ac285850916122b8c58894149457240465c88e711d20eec02287c728861eac3d2823114562c248ea8ae30c325fd44398a02945723ac47483bb008a006ca2291cd069e084c11e80690392049425a81a701fd289e1dd80450f8e510c5a98b090e7214243d287ab05b608c451383bb008a23e418b9445239a0d3c109823d00d2072409284b5034e11ea513c3bb008a1f1ca218b53161214245158cb92a1e13cc29b8c85192a17445134b5387761f1c5158cb9008a0c6c5718e9106a6543c66683eb0816384c5a9822f282a1714285853b0a6e18c42748caf190a1e5c33b8dfe96a733343e3944f04be332c17082ef10221ee48349415109a4e4a588c22f1d012c2e318947095c703bc7714ad58a125112552cfaf0462472251ec72f1f3d28ae10b943127bd289e30e8a039a62332a4c5c1fd2e3e1c6c3aa492d92ca161c38c47538b5616dc38b47018bba328a324c68f24b915667ae8296880f30cc7c08c18821b3514a024021804211f434e800b0c5218d42038ccd198a332465b98570219101e0108753080e335c2ac87011955156666b864919ae11f434e86290c6a156466b800b291d1f761ce892c8ea7008434389ab1c561d4c6228c810fba32423a9c0210d0e26ac715869d0c521d4c4c58c7b1916556c37d498b88fa18d43dc810d2d691d4e0059082880f00843148407188a32d4661871f0016332c640869d1f72525c648911b18b610441658c2d11fe0c5c1da8f531c761b4c57f8213041237146b097851a36162c3ae47019eda3202203c69d001618a420387b10f7232e46598c3f194a31ec7a1862716622cd456989292ab610841c88e531fea31ec6528627197232cc49b8b6717521a747dc8c8b2fee4b8c70085db257a13f4073836113da177c38d872d0f4a44c490d9690880f101c324cca51eda31ea203c40708fa1a7431486350ab31924086c93710a23d0c086871f10022cc45978b331f063fc45768fcd0ea6414c699889f0526164c74682b71479101e0058cb907ab52ac698402180420f5420380210e02311c2ac8c708e031c043db8aa492c33234461c6fb18f9101e0108cd7080e31bc9b08c44880f335c203985119f2514ca408927073630e2010c02130b11bce0a78c8080434b6c01086f30e021ec431489610d7e1b0c00594df0d3a230c8368b311ca6280c4c58c3718721bec30e8cdb2782606c27e87069407394c6318c6117022b8c37d822f008a0e447288cda93172cbc52f8b311eba291c3a1877d087a0e6c49495ad140618749fe8c4f045e011418490553142262c6104a0387362cbc52f8b311eba291c3a1877d2e9e3134117830920aa0114c508c1f1317085c1dc825c92c3002c4da970119b663c2383c72f0f820ee497788f32fe91c0600595932e0226d438086f90d862554a6283910e0d249e631861d18c11bce010800b0c52468c4da87010df21bf437986bf0d865dfcac987b10d3a336c1b8892716623d0ca95492799b60dc44938c3712631bec61c4927925256b47ae89310df6318c9fe8927184124c6630974f183e249e21e957d008a3c2429e80e122e2049c6c8865e86e3002c101d4ab12510086c2c808b080e1ee41b884070dae0084b5a800b29be1a74314871f1002230c8368851021a3e0c5988b2f166625547f88aed1f9a33643a987d70fb2227c149856903be164c2e08203144e2a72461c00b0d973124360cc7329563e4a203cc69187e31ec6b58c8a80435b9431480210d3a1c7c40086c11e862cc44aa8ff10722336c3a988ff062e105c7a8437186e2101c3dc8521994a31a461f956d18f5101eb7285210652192431488010e3e002ca6f869d0c6a1b048368851021a3e0c5988b2f16663fc45768fcd0ea6514c3eb87d9113e0a4cb9a8569098a09a42c98203080e1522360c00b1a71192663f8f6d19510dc6005837111d2239c47688ff0a421ec4c0c97f90a121b4c7dc81a50356223c911981e86e3002c4da94b106e225a420b85210f725332290d4bb06e7336c67c4371801619246b08057054a498c1f28fb908f1043638f88011e1a3d0a045cc4718e2615c9b04021aba22552005c08b00161b040868021010e22041b98d3713210086045810d06e21b2c00586c111720084c4b852110d61f3ca70974f17064ff4b3b861d1c5d148600586c10a42625c3658c81192231142cf97711fd611844788f1514561f761658c2c8043022c086837100421b2e00586c1123a2d0c365899110d6167a010c00b0d8222e4010820707aa21ac4c892a7132e23bc3af8f8b262611c23afc8271756) (ReplayFast.packedGroup 6 0x70c02283bb0f8e1c1c6d8801723a91b3e36792570a725eac2c1988500d11b3e3e687cf286506de07780451d2a535c0778553008a0eec09580d31d2a03fc1c081c3022a0104284801706f6495c0db972b042601a42e8943287030e0407f80450f8e142c29d85c500d2129e10982f523790e060778045077604ac0698e9529ae0e04a1984a1ae565f9418a986e87030eec02282fb0b96097c8de853b03d6141c01f41158412235400a41138d9e002c369405b80164da402d8213036d04462c6869481ff0eec06b81c920e103be1dd84a101e6343406b81111a7203bc2e485cf25f2116408a40ef808a0eec08980ff094203c468680d702220e0469c87cf0f9a1ec40778b5326b2247422e86c509c10e0621088ff067e0f4c5c5821304a601a425a84f30702504428384a69a73535c07f4d0d81fe1ec408983bb1a1a41c2250c0ff0f62044c1dd804509424c2c686c1cf28e12eae005805a894303fc3e687cf0f6203bc08983bb008a069c0e181a920e2035c08a8067094214645d594d720724d645a94bab83521c44a6b44a1834e04543d884a1171613cc29a85cf28e112860d3811503521f343d8801d094251c256aca2b1a8217fa515c5dd0bb6321a259cf99195512862e785351c5a1c4219fc2090632108447f948481ff03bc08983bb008a03fc04280f32e560cfc00e91da867f03fc08983bb038641c402280ef01ae021492b80f3036e084c03481a7069a173c71c972b286503fe07781130776011407f90711a1a2afc19f92f92196141c2da8ad500320c6c0788e910476097c17d84b30942265c668433f8226343407783bb008a0bbc8de825f041208b45d540ff81de044c1dd804501a6035c0888a2b17160cfc29c850725f203fc17797b6867f2e2c27991cd00d20bd469c40ef82260eec02287c7288636c407792f90a16343429d853901a62e2c2d584f52f4a383c07f40ef8f8e0eec0229443022603bc0d381c300fa41c428480d70a7614e42c18115a39a1c1403441138776011430c8631022a0cfc3e394430c52351408980851b5e0fac210840b239a35746bc4113808a0eec19f87c71b62044c08a8021023618c497c850b1b8a4734717834f047a1eac47488f72a1d38be8e687c71b624be42858d451d8603fc00d831b1d2213ec25f85370b9626ba6e2c33f0f8e01146ae8da69b6308bc177825e9af30384077807d276e1424a2285370bda17446bc4daf822a0cfc3e3802107760114a21811b069e346c97c80ef034e01f49db84b50a1208f43d54da78a1636862e285369abb045419f8d4502261f1c01083bb008a510c08d863109e6144c2c58589007a0c6c57180f1017202d47488d5d069e346c1a992f911d211cc3d2823d10e654426aecd150c521f1c30c83eb0816357412f822f08f612f44d7940b216d357607082fb0cbe35e26a2cd452a71044e19f87c7022a18c430c80e10776002c3148113069e46f41f584210816473417d8d791a8b13e46d54113867e1f1c314811500420eec02294430c62186410b8d5d07d6108420591cd02260bbc11e8d448227002c3e380e104be08bc08984610352501c6bcd8550e822c8c7298d791a62327c655802f192135e664c8ca5005e322a089c00b25f24fac28585c50a6e13a42c588c930aa43843a0811316463fd4a234d5d867e1f1c9dd811500420eec02294430236346c6a2823d097e12d44c3846101fe2cfc18d93cc9a8b50ac97c80ef00fa4edc968433f867e01141dd8115157e046c30c94c130f20bec4d18e9b0ed238fc23080788e834384983433f808a0eec08a8abf0e820cfc1a7842119a12afe29787cd2e550cfe1dd81150e82351410b833f19a2473474894e5063603fc0d38ec504a62afa6a2c8f728623a4410b8cd08e83046c08a83bb008a0bec3e78769237a07ac10b8d39239a107c19f85d11aca00f43a08ae322064584464433f8412085c08a8d45007a0cfc2798d5d19a10cfe1048d45007a04541dd804508423a44a7288f901fe069c7628253067e51126aec0450f9e174419f85369a8b085c08a86310776011418d80f11d2233443e785d1067e082410b85370b1650cc17d88c904be0b6c11d4d41a1c219946504abf8412085c314811b0c320eec02291cd1a720bec55f4d399a36097c25a837d0475346e043808305de097c03c84b49a1b0eec02290710a7614e40e48583161747348258068867f00841dd8045067e097c8de81eb16162eac7cd80f1045a4be42838ad4975708ec043808317552c2e18d83150476020c07f433f87760bec19f84af0966487c585433f87760114686831b062a0c640db80ff067e069c0e184b89a1b0bec1dd8e9130de334666b8b53962252049d74b11ab06325256ac03d145703fc1c1c20904520972010c0450776008412f838316212416a408c9087070eecb4880450042097c25690710c62049417782fb11ce23cc1aa820908160faca878e9111de4bbc48288f11236289c1c192f901de2b5401e43838a1650b43d4884d0b6e4424a3890dd30ae43847bf40218776239c479835504125a44205950f1d2223bc97788f1008a08f4010812520e20e0c3188b53123608bc3cf87a3288a28ac571847b00ee12f42e289af0a6e162c85b4b53808a0eec092838311ce23cc1aa820916a6020c11d40218776239c4798355047a0824b48950f11de4bbc02281cf0386))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x513c76191bd045601dc0e1805b01fe018c15782a1055a085415984bf2dbe069c22a8461135226b430c8125018203740598eb5022a1e8428b9874822b006c34d904d203206ac21985370b7622d408f908f0db61c6cb3c814929b243744bb8b31165e2cd44f68dd115a628ac08a8c82823f413421988ef0fee5484b3c94d921ba25dc5988b2f166a3fd46e88ad3022a320c56a8cac822b4384b2440ff808a008417d83bb289e46f4115805b038601a410d80ef2dd6142427a853701fe3bc425f81a702f2049207fc8b5117a50bc4738a3c81df0eec0688ae280b7019403385d1043613e4421980d0a6d00861dd804501de2d4c02d87c71b62510c1c0806900420beca2791bd00c201dc0e1812501a606dc28496ea80c317446d388730b162322010c0ff00c22d4c1c0806901de016c9fd8629008a0eec3e38db10c62186408f831b01a62b8c0098d452166008408a85c50a16369ca16858b05b2097c0a983eb081612642588bdb067e1fe42dc94d90d3a264cc2a8a2729a63974836433f82a6102c1f5804500b61f1c1dd8db1023e034c57180131a8a03fc318806101de4fec30c884d110a21f4513946f30aa534c86a8b1d1a62368cb05415396a60e04034804500b61f1c1dd8db1023e034c57180131b4e162427480ef01fe18c42858d45285a008418d806127f618641a988e911d660643d280bf0cb22134442887d02a612cc51390dd23ca03dcc2a898521a50b66256823d06a623a4239411f96a60e04034805b077601143e3944301fe186416c8dab023e142436942d989f213cc369411f96a60e04034805b077601143e394431b6203fc30c80ef1b561b4c6838ee301fe047c0608b53070201a4022805b0f8e14dc2c385bb0c6236aca168061077636c439c8d07314e0cfc47588f10bda2efc3d5884d05b20d3411e84b5097e11844d742d981fe1864030863109660e0402d83bb008a1f1ca2191bd1c760d44170937707d6479459688a316062c047fa8dd115aa1d04641406196a60e04034805b077601143e394431b62147416c80d300c2142427985368703016c3e384a680b703fca61805a867f23dc47c84e680b701041e98b5301fe18c41dd804500b60bd4177806905b2034c19f80610a3a13cc29b838128651c1e4cf846109710b6621080ef0776011474890b32db60c6c0e18d0700c1016e02083d308422d4c07f86310c3203bc1dd804504be46f410e821704260824034870729ca3a4485996910d9e23dc47c831b062e070c16c807f05b60b4c7dc944509fa4dc402d94df19ae18a486e8fd71a6249a2383cb53237a084c03482090776011412f8041084203fc069811f2dd6346c3838d068a3b23fc21085850b0e25b21e9c8ff08422d4c07f863107760bec3e78ea71c3a59d457985850d29010607f862916a618c430c80ef07760114020802501822afc58590b3035e070c28e831b2982008456382fb0ed20f4c1a982d911d602fcc388b0902a6376cbd686ce9613174400d8565029a2c2434e92bf0a6e143c78285b5241a2322584ce1328a634243da8be9175a31f46538c8d1982315c58485db159a2b2c6e88da31b0e589c7054d09994a322c6588cb90d021b9c5678acb1ca6368cbc897f69613577c3738ca6958f01141dd804101822afc58480fe8a3b03fc30c94c10a391b4ec268ac68a3b0eec02080c1008a2afc07f8619022a082428e86d29a0f13cc68380168a3b03bc1dd8041018242cc0e18b531616011401f84f30a3a01e4683c5071b41147601f80ff0c6203bc1dd8041018242cc0e18021022a08f41e982d9035e2d4c5858045157e18646e484b70d9e26bc16d8fb9036e174446484df09ba1ffc412858d0cb251bc86e987121c2251c5938ad30dce4b7a16cc0ff0c6203bc70d86cf010e0b6c16c811313310f4e02080c1022a08f401080ef077642cc5a98b0b008a2afc07f8619093212c46e486cf05b6342208ac0ef077642cc1a784ad2379010607f86310c3203bc1dd8045022a13f428e851700822afcc3c82fb07a6386c4d1901f0d9d0f4e1e988d59d7a32321e9c62907a661ca250cf2518f90f4ea2992df0bb60f4c5558da90bfe577c33b87b5196d0f4ebfb91ed1e4a1a9c660404181fe045428b85130a3a18641dd804501a6047c1e98381094208241a680410a0e005c38386d38da6097a383c23d0e0e08ea250c6190da646f21c0c21712024bc43bb8d65008104565a983bb008a235408a8d0701a60e043e684a0870303fc683811f01a62d4c46a8115010e18c430c80ef077601141c086d304be1b3c8de81eb1c360d340db89af1e41341e5a988d5022a021c07f86310c3203bc1dd8045157e2c2c85983810da6171401086cf0a6e37242528d0696a703bc1dd80d7039242ca46ac0ef0776011446a87cd2e560c5422d932125dd235607780450776070c092808301fe18641c086d3237a1b3c1a6870788b63b12369c2fb30f11b3e1dd80451ec6097a08ac0ff0c320eec022811501a6004c55f8b0b05de0e0412f912130f21744464858b0a6d0f4e0778045077604941778d1b069a46f208ac0ff0c3204543e683818f9e61e208ac0450776045407f861901de06dcc3c821712025cac8de837b07a6125cae741b787760114c4280690776011417d85d10ed214dc279803e81ff03bc1dd80451d2a03fc1c081b70d9e06dc1c080ef0aa6) (ReplayFast.packedGroup 6 0x20b49a7936d0ff93d4611f8ea89e7f25cc16489769e7719b4219818d097219041f58a41164e4a42793c3bb1bbd3c6e31086e6946728cc4de813504d9295601d86c514a9106620c8dd50d22106c4b449cf8d62273a78acc49187241345d14f0d8b1239aa784c46f00753c164b4869122e513963fc8d55119613942e685609e032dd43fb87f90d1e1cf42b04ef9a9e2264c2db899492f7021c23c412382461dc24bcc97b11a225e2771c317082e43fc4b48d951baa20fc0b8953d04221452768c6a3207d3ad621390fe9d57203c20290ce9d4320347fe4e9f8aea17f274cc99d16ea19244b34e81927a483a6c6c91b1b1912c625884189ccf18a41d082969b6b34a44b64d5fa2561b9a5c1c5d50f9e14ea00fc2fb0f9e41da009c013003e24a201dc013007512c66af84b0961f24445b686b1229d2b7e22e83848b3f199434f926a868f10f41c98301067d004e0098015002e4ac49fe403b802e0054009803b00ee24a4a2983910f62007c5c08e6707422e0c8e087b504ba085cb5b401fa8a61ec41c88017002a004c01d8077003e2e0c6748db50b3d007e3d88391002e0054009803b25f201dca27825d003e0d1c56f91c1072e4f3c5874e67802e005400989291f260e84587891f12b5394642687a89c7320cc7704e2f8f7e1ea2695cd2b0c7937164d48f868bcb17943958ab09b5f05f434c45838b06162438a4da1990a19dc6664d9d862a4bba6bcd02518ba0c2462340c7818e17fa6b2c9391ebe25ca6aeceab2189351647988ef076a4bba6a0c8f328f534e62da853a9a13015c0be873d1a11343602b817d0e7a1de4684c58909ae3c04034457780ae1de224bc6552f050cc60058c3b18ca327c64e886b0be10a765ee800b17f100266e88da91266177494889470bfa0a740b2857713b2271c02a89f915022bd400480cd0662342424b8ab08013002404f874909e134266d485fd0aee178423d89b896a724cc5a94bbf8d4e1a7c5a9cc49001630ea596d15316690fbe3f0800b0f450f2e1f783ca961333343518ca0960731a460691b52a592b8e9ca92f8958f24447934abf8b5e086a556d17d188d28ae64485db18f1289e3538e0b1b2647b24c2d19300161e863d08a2b18e922d68c8907f2af5207e85a8c468fc341f466647a3993232844048c9c8f4328ac83d479f98e219b463042cd859a3ab23cdc0f3037a035c0924741845a29aa369d25524960f8a334c1750332075228ed0512af625d228bc93712723272259c323300d12c64b48831207106ce33481b2895b35f44508aad05264192253ccb5197a494c65544a3a1c232846568665190510664b38965083240e224bd2810e56207a23dc481060a207c1b4c72d15610cfe20091f485b34614acb421b8352044a07fc9c91512176c8c0860f201e002428240efa402546201fc045077636c407786190c6200fa077c53b2dbe1424a00403f81fe01141dd8db1004203bc0db8077038600fc17a91bd055a12fa01fc045077636c401080ef036e01dc0d181ab08c21154118821d0866016c01f88f50e721cdc3cd9327043614da01fc02101de01141dd8db1036e01dc22a8281034606ac2308231043a10cc02d803f11e21e8c3cf942d0a6e1ff4330821b89d2437480c8629210641b48698b311eba0da4a298397314900fe01080ef043646f424b8045077636c40db807708aa0a040d381c3024a03040d181ab08c203fc11886290866016c16c803f02f614245df942d0a6e5fe4426865d09d24374251912309660cfc6d48ad508f6307a251d0dd08660f0423dc629067e36a449483972aba599c30042d9818240640d181ab0c5210cc03480dd003602cc05882d90f4a13f423d9371094643746b087e08947537c1e98cb9192a464c62f9013198d11ee48188fa87a704545988976822b394c08a42d98c5221343d0942d0a6e162c716896b0cba12cc86e833f1b522b54af98c1f18ee320c8af8c84836f097c12e82f5043503be39780ef12361184c0140efa4020e0402281530e5e10cc02d83bb1b62008431483d32722070c0d384550356068c03e812520320b6405980ef01820974034811f043a13e43ba853724c213f499390dd036e293c5558b2f303641b4a75836887a748041c0804502a603fc02d83bb1b6260041e9853709d213e4034803f04be097424b82d91b2a115407b91e71b3a4ff42cf94150cee48743538e96807f01dc077803e87a70e041dd80450f4233ac12f825d08aa0bd416c43818e5e383c3c9845b19d50b660fe80ff0c5201140a9872f0866016c1dd8db10042406423d81c3034e06ac0d18125018201f40688069023e10bc27c84bf0a6e08f427e82d911ce1dac1e08e57109a60049bb855721ba0cfc6d48a4506760e5caae8ad518790cfe597897b05650b6627c86290e5e28f4be992610b1a197486e81b7165e41b4159d4eb125106de86e86291b523744a83916720da2b545988c7518ee394ca1d40ff80b601141dd8db10042128c2528ec304be46f403b96df034e115423081ab03461864318812517a626bc07f821b0e5e047c07796eb02a714240a4c4f50a6d047e47e80691baa418207fc0c103fa019c031821501ba006c0598eb5016214dc27e879b0f421e8c9b88563209a406447d86610782437407f8aab022b605c97397f681ff291419d955b072e34c4622405b808a0eec6d8802105f6)) (q (ReplayFast.packedGroup 6 0x22b445587e310d600ec0d181ab033a2c2487094ad23ba32dc65f91fd14a60e341f388f90cc235a48f34a53833a12fc21983910776555465f8cb70f6a293c5298df915ca4e3cc61892b09d213f4901c6190a6547f68f08e3d0719478618b83e6a3bb21ac434882310421f8c437886d00762c24870819d115221343ff91e123fa0e3471e8c5f086630c470991dd1f0147f6411882110de1f9443488a7115a21ac436803b03461f8c58490e108aa45d41f3823b062e5f6c7f951e190d621a441188210fc621bc436803b21c252b48f051f5872239ba8f0c92f109a1ffc21991e128cd47ce184925b20a947860ce81ab0cc6529495184a2a1c318a421987ff109a229c456846523e647d48708cc123c232e28fac46521c2317a8f0c71d08ca10cc3ff884d114e22b422d91f321c231cc55187b523c22c8a870c4651c2606740d5884d0ffe10cca338663294a4a8c87051f3999a32dc65f94f3296e479e38e8ccd12ea1ed459891e19fe23b346be878b12aa07f480ec21d07220962584c19d035621343ff843307d6015ca5292a31ad218a48f08949199a32b4584901ca3c318a458e8da312ea32e466087b5291d4776a568b1d1b4625d4acb8cc10f6a2fea8edc7f70b621fea8e5c7f70ffa16042b051bb875e376a8dac46323f946be042808708ed205669093ce895b1eccabc88150959468e1f383e1034611e2548c5931521464e2358469007533fe1f1951502e201a21cac3010729110e2218cff00f946466c886d2a3171cbc75487730b164bb26dcc5ed1b7145d613f966ea2cf21942238d00a2c3199c91390aea2bf26b4b52515b8e4e456a8a9c46108be00ea882c9a111e244128a7c49927fd452e9fa80832f3945160cd8710a277305c4288c10a26f480c60950a9a0721c3c96b89650b0e2112128c7c104a141b647588f923e502b60568c989fc71cdc2c0934f21513cae4a38ccc9a8b4a2c3368f2a99f706a49854aff91ce23cc1a84ae988aa0f82383c4550075107e0328063083e035c90f884a8b1f008404043d380d21a540e9c2f52c89020647f8421076a02040e9831b1d220d4406a82af00d2163471541d3810223fc21083b515d24dec1a7921f06a65a44b6d94e511ee0c5c715807d0b1a163c81c8b0b02ee38f425f84b9208a0bbc129823d08660d140e987ab0e0e13f486e86292b5a0f4a574c08127ee38aa3d3cc17073a3122040c7c701010d0e2f782df8bda01f2040c9ab1352267c040891f1a8a56b406d892925ce0a1e6228115873a304a06dcbb3050d02b63dc8c9e8103255c4d589a9133e23fc21083b52b5a18a406d87371a5220a496980ad069e0d4cb6d94e5062e0c6c57481d3037e05fc0d1813f096a437411e80810f561e9c87884fd109a045467d40ad81b620a439b92d31a52267c31495ad12ae26ac4d483b502da03540b980ad11f20c6418b831506862ba407d8fe30d9a437404090f103a606b421989771662394c8a282d9a5ce0a1ea8f892883a71cdc01d980b24cd02b606d8d2901aa1cdc05689ab0c6626a447f8421076a0d4447d820915d2136426f87a50f5621f412085d70a79036e05689a9133e23fc21083b501b6074c128c72f25dd074e6d584f5226d036e82296fd108902b64d4899f0b1616044178287015a23dc47c96c7226d02b6143882f2652161c2c58065135618cc4cf88ff08420ed474883512e22036c92880ad2846074c128853c850f20f441785870b02162c0338065135618cc4cf86292b5a255c4d488ff08420ed403f853d0a6613f428491371d220d44b8880db0412090412880b305b2494447d865f29be0a1c3cc90dd05be10cc1e9c3d301010b6631495ad00762bfc1f391d721ba0454598906d14060b6289bc8f706320c6ca8250d3993234c464f50c98f8a0bec12c407f923e5044a01407d80fa01fa677c739314d020660b8cef189101fe040807f0075074e04294e3096a12dc4d581d2a1531f8c3d25075a0ea41ec62490a92192434a86acc4921aa31ca871cfa1190943561cd90d3a37e24a2864c39d29d6008460b4cef99de3252862c8690e6e2094464857b0fe942de09f865ea0eb325483a907b189226b4639839b214942d67c68c94a15341ec3655075a0ea41ec62482fb0d81429637d8c84a10b20942e988c4a0eb1f144349074a1074e9422a84ba9a6b23ac47690831a062f6c9d284551a69420e3c3934ea0fb073c3188552a0f7247c11887c5205941964a18caf1b421e5c7fa923a9a9b261464a97511a9a3d6a830c87510e600ea82cc62529d141461d08cf8a09b239c9f24e8b935636cc25c470d8e621574043808510fa29f4285870d0ffa4e8c930882b1c5e23c44798bdb2ca605142198e8b0cc1412e39b88731346246c45c8f350b5e438c9e38d02a087142c847502d8e6e48f2814cc5718d6310493d8c0ea04b1cdc84c501d89463dfc6568cbf196e494c6415009897212f489295b89607329465b913516053fe64d2982e9fef31ec3dc8c809fe76344c5e44db89b60074033858b26ed3f5e627830918713f4e318804517053ece338894c9f3f177498e4f998112364c5b64f8b838a1c427c3cc73001631927b1c46d08de638401d4a09877201143e68901042e61bc9788a091d5223cc7b14f778722300c9e08d9d074630727b1c31b09ea5ff27afc00b1ebe1fdc3fa936d00ce4d3a7afc00b1056) (ReplayFast.packedGroup 6 0x1cc4a9787130a464e62159ccd3056618a4bef91f9177d254693081451b720c9441688290886254403e805702f617bc9a84377a4c20514416882b25e6254c8ba87eb06ee19846dc85ef00f90dde4169261028a20ac9799175062e59b47a9803b1cca0dda4a9c7311b7e58ea1bbc73112020c5c005900316ae391c415926125e658b4764817b2d220ddc45449518886400c2ae88d78cc205c40a680690a9a01f23b3c5db0c3a361a192c32306491d963188cab13fa3242152c4f53089045e0e792a6816b00ec43e8b3e810302d461688ff0842045c5628cab1902045c17f80b5185a108447f83511eda085c21088ff19ae0084040896c822f0bfc05a8c2d2726320417f80b5185a3a440bd866301821084655811b153e368c7b681171996002c4cf937d0d29045e05a8c2d05fe3a4421088ff06a2045c62d8309188a0a9410b84a79f5e335a152cc5b0612311456a8c90822f03049c889ab133e32ac665811708a23114640862712520e740108c128237238c31385fe822f198c47182ff11ba4abc69282a10262358464f8c810d46190431390f8816b235c47182ff11ba2fc45da830306020c1c62d8c450822114453f92af02620f5c4d5899f1956332c05a8663022e0a7c13784b5035e06646f4803b0202164464893a10c423c6c5678acb1ca6368c3088f3f258225da08bc66311c623746b08c9f19021a8c3139235157a3fd42ff832f125102d617f830318b60c0462280b507ae267c66589ab19561144957841112da045c4148a6d094e320208bc2a50ffe098c1808c4505fe237466192bf197a292cbf68af116665d0464840b587ae267c66589ab08a24abc53f841111d2239c47588fd12a625446ed8387190202d40d081f305a600ec03e89db0506018c14f8151096a1d9c6f490890236045c3b290ca93b7156c4ed84a687af11449578a7f0822428c25b84b9224a0a7c034939711d2239c6ed8f57016a01f414192dd105e0f5c32a53978822024c9c78966a727108447f8351042640e29c8c4211c5643fc0bd97031baa0abc694858d1d621a529c7c58d097212dc0bb82ab00d1405e36b869f202e4e829bece890b1a43fa9bac6210c5247b48178f1b0dca35fc0dc859514322a0c2824ad588661144705893b18b527f664086210dae11f4314810119924dd40058c9f15aa1a7c5559181125203841c8937d188a247470d8ddb13fa30b29bac6d72bfe236c664949719021884314810117e22ed466593a11eda24a49be938f153e2c742ff894b066a4dd29c7cda31c9a361c7ff89771e7e47b401581910f0603fa9bec39726eb0084616530592764c120b0c16102d23c6a3cac91b07761e549dd52c18322403a46dccc91266236c80bc00b193d27f64fe8c5a8ab315649604e25965e25da6afc6a7153e36a47fa8da31b0e2b3482090171e7e357a3cac45d13261e5444294292b9d2b566408c9f199232ac3338bf1176a2dcc6d4800915a90cde71283369ae306acc0145eb94f22a0451889e5137201546b886a50bd63f828cecca7233a32ba9aad0610f510e7e9aa8bff18320e7c61a4bbf987a2efc61c529f897e12dc0ce929ea6db31b449b8c72a6b730ac49b8c30a10342049ad8cc4a6d30f9cb368282a6cb145c663893d1945411e8238c7085330a6460b535b927a32829abc881110600ea9aad7212e3230726e9c91b1ba54ca62a2939ca64f1cdc959887b117206ac0898ef91f4a16cc79c5073a0e63c248cc53238d1e36ca6b6cd6d097d4c6e80a84bea4cb5284932531980ce018c34a9664a62f55ac64253159eb24ba455844e585460aa42725313810a020c449530fa0e646642d38f08a60f02fc03e4e7da0c239f401d5199a332479c02f51a9a352309a981c99303562642947c461097507de0b8928f07c607dc14140f598be0c0c618403d81ea00f2974d3bd18b2250464e47018e023212786cf0d1bc54b964ca846100754b860e789ad097d4b463e4978ca597169c92c49fd8bc61a7c4a0866723ee3e5c5918b1d1ca629d401789fd0c814afe48f95e1070e08dc1414cff8b1a015c67f52b1933e247471a8f9b255b48344c952a78c621c4294cc6312991496648e8aa91fd64962942c91d08ba38d47f589930d8a0b4401d5281839e18c438c4fbd8e6e3ef293dc8511f0949de1dc9590a4d7002c4da9700a4d31084933c9ab12d504464b4811112cd4966362803a965b2cb481f510f9842443c353800b1861492ebb2900a85d31cc46ce412398ce32bc7898c5281e303c4174812300f948f6397821705fa37544ac95908da33eec368523b8356044a7dfc72f1f7d486e18c831b00f9109e90d842708523754918521b933a486a913c0d7244d48c681c8b74a44f0eb41a952238016267434a521ba1fe25a4909c83f2071483e06a807c843320fc10c51e78d8a479a906c5b70225479e363803aa3bb5fa4b3681f7064b0c9403e518d8b6606a401d50b5a3ba46348f391fd0766305c1c890b4a3fb08c43e28faf279e069c8e4940b0e7608c43e287a9272a00ec17897b93136146cbed88c8a3cf47748c682310f8a0eac9fd9403034e4724a0593b70f5203c464a8c1723ce142c03f51e78c4a622463951dd8f8a247c118873925a143861d99426961321b4437803a94a71e1c8eb497ba44e251a454c08512f5229e41088230ffe10cc426886f0fca21b443488a71152))) (q (q (ReplayFast.packedGroup 6 0x2c745938da315a63db490c90f70d56279452c870d17fa01143c38c191f26347c89588990dd91e1e1c8835b123e08c41d392d308fa4fd2386d7f3001630c431487310dde0e7460e8c190e1a247c11892d32b5e256a239c00b002a20a4314812305660704416882b0e6211cc6668cad1906189c1ac8953123e1e4c70792d30b6a00ec3c3922d18291e1e3c984fd0462324c513843321c111ce0058015105220844d78123056649842398c5f189a314cb9a95a5179e3db4625969f072e1ec40e48925186511ce4148015024620b4415873106b211cc5d389292b320e8448f82311eee4b4c05a97f32b5d11ce00a8cd30246002c41480150f0e20ac41683590ffe0acc0e088212c9a2c9c5698b1d1b4626bc930873112520e441cb83a108e607244928c49072e07244928c3d22fa18a490c918912a111ce61a891f1c1e08c402284732295254631490f707420e5c0808157039224945c6912b177e47da492c731123e0e04118945121c202d23c3c82b105a20a41ac801510421cc46558c8122262dc431395a518263114637891f070208c423992d321c200ea091c00b1052208400a82b30382498441587ff0c52048c5da8bf11992332c6558cbd18b630b464095ff1f022dc43138b23163a2c9c9168ff51ca6368c56985e122ce43dc8c4900f00563242091c123174e33a460794e91851048e31481c10ffe04040918c5718fa32fc6608bad17d256046538c291f22189c5b88b23163a3fd47298da30bc2486435590f7201e5792091c7b7291e1e1c3db89af03821ffc091895108660eec492495190a618a44ba9467165e57146e88ce91f022e3c8b7412390a61edc31495ab1292419c58e8da319d225cc36e8122924b1ffc0e48df309720b841f5927c8f0f1edca67441f994e0ede8898c0e86ef3df45294015801600543148bab1052208415981c124c21ffc3988377076e33246408cbd18b63244a4b861d083e30b47c083a107460c0c5918c6f1826394c4f681cd28a61e04309863101c2154a20fc3911b3a31141cd839d18de107c60943b786ee0e4400a8629105220841599261105a20ac3ff83b718ae31f465f8c8d0bb6187449292eb19ca623c7c083a3039a2c8c6078ff51ca618c42a9907101c20304309860109fa13a492243b780163df40e086350f6e0edc203c00b1add0ede3db86d70ffe101c1db8f44880f214c3db8b25163a3f346d18ce9113e25cc30c95ad0b761a7478543b78f6e57643ff894710a61edc99e8fe51f02101c33f857118c2307c7c28901186e0c5467483b72b59101e3db8157080e253c3c3948117a9253ea408b588f0f5204560440798ea318c6108ce9083e54d21bbc01510421bcc13dc531160908d60a1807c83834a5c7098c5c817f0e447c640158e6202fc13d855d0fd61f8c0e08015046a395c479820b03f5070613d87e3017e20b47be92610e6204fc0e086c30f0e4cd44788e5703d61efc75487a50a22144c388427b817e20b47be82b30e6209ec1bb87fd17b6101c04286bf1a6e4e8a203c0152b8e395a1bbc0bf10fa3da400a427b84f65e9a05fc0bf05bf5fcc03e40bf905a3df42f795b724c2050c32f87e310520acc3ff87310f7e050c7be85ef0cb61b0c01d800b0d3a0b7c479891f06ee035405f986f01f90ddec2184fd06ee30bc6498c470596320a1bbc629129e0ddc30e86fb23da0e44a758cdb1556394c6d88dd1166201142038bf72d3d0dde6268c1f190a4c5c1bb494f9842325461c8c4f088a0dde1fb97de85bf612401d42b385660ddc9308145001620b416f8f7d0d861afc01d894f0abe0c948da8951192a53ac852495185660b7c36186bf24c205144168f7d0076253c2af8325105647749d291b50c520ddc414869d13b630bc66c94f8929f27f4a6a865e85bf2544005882910420ddc159869d24c220ac3ff86291b0e253c16f97df199652ac6578f6d0f6e24a466094eb14da56f216fc62900161a740a287ff07d645d4c7882df29d624bc4bb8b2f1ba23ff47c8964715590b7e314869d028a002c3ff953705be56f4bca8dbf925e25dc3318e5e929f208493083771052002c4d781450866253c1f583e507c61fac47c831d0cbe63c41c8938f19b5253e410837705661a74414800b12a2361c31487ff129e2c745938da315a636fc6168c31184a24bc33b86271eda376c4b9494f9292433c4a78da107bd36fe410882b24c20ddc159869d1052002c4a88d8702ae1ffc6df8e91199632bc764cf6719813a46314892f219e2c746d189731d2238a45e796689d230e841cb91872caa40da6dfc4330d3a3a448678b23163a2c9c7298da315a636fa748c00b295624a41c88a5129d536fe9168629125e25cc79f8dbf176a32acaff86272b4a1b9c8c48187225536feacf88571b7e19dc3138f6d1bb722643724dbf8efa48b43148ba519a633b464498ef072e064407f4d87983e31e407b8c611d0631d256ac177097527f674394131a85276e3ff855f0fd60c941f483e708660facbef495186ee20a4930882b195a320c4a88c2e92a73bdc6234951828a2dc462395370a4731c41d094f685bf051418e91b500763d4c232817d07d21fac85b931105bd0ace1bb9261028a002c41588290ffe2544743917508660fac9d2817d0cba1574a3f852305664b6a291d261028a25448ba817d001620a4410882d10564e944d881751a7e) (ReplayFast.packedGroup 6 0x40f21b9c00b175e3174272834518963c04414837300162ebc62e8fb91866315462d8345183642561c98cf886e7315462d891d06e53c06782800b12ca48c434882a31e024dc4477890689cb002c411875f10d6425434890390d1e428c2728f04a1471d7c84a903910d6208c47488e70fee4664981827108e1425643588231de6471447488e729464c0c2385091a902396e3d887b90f6a316c62b89a71046396a81dc93b21e252dc343962b183631344d58c4b074240ea844ccf918a9421649d94b71356312c1d089a7207b33e462d503b9a6a36ea81bcc01074a33e2812c39b072e312c60d8fcb91fe48522d1c5a3057a27920b2c16509120cd42044e3f89e242442e1419b85f6268c22e8e1b1e7638fc0cd93f89e77117469fc3af096d2a9617d85d50f9e007c4678823106620ec70e8eb122be07342db8013a2f612ec16e801293cf085481c47919d721d7c80c8c331836002c6288b21189a31543c88c01154a4ef44f38d358c3a313a552cc59242a21ac473890726065d4a4f3c1cf0bba0e5c38f874f01820eeca1c47918016314462685dd164231543af8c331d72306c1cb9019020218ac064879111ce23c4479921530264ba43a7479198020324315875f1866466421989e70d3a313c3c894fc93cf002c62885dd0c523edc4c88c5710d64ba462c87250e9e27c462a8add11fa20cc2ff86631dc11d7e48e930e894f25bc0e0861d0bb6349c314876b186623b447388e90866129c2c886b91caa25cc62b884d10ae217c494945318b631641c887b10ebe1b6c84283872bc201a469a936a894f279c693847d179a2e442538a6693cf25bc0e0861d0bb6349c61988ed11d21aec37d945313ce240462a8f250f722a924f3c391030210cc62e876b18665a7c0e78f3b097212f480494510076314415486bf1a7d129e219896f0382187469386290ed630cc47588e711d23cfc34e86b118a21bec1c884a71f965a7c0e784b9097a40241548d3e894f23b462a890328a63c9425389e718ad349e6268c4b1866349c37d83910742306c4808c55189a18747f789e791da23a4a0182310f8a4722162c60d058a279a693cc4b18b6313480783a1183624046938c54a01f1bec6264fc7887e40f22d3c76b1866239c2d391e7132a2644237887726d52a9662b941f18b51dae6268fc718a630cc313876b154a315c80789011e4a3152807c627201d2a963b58627154a403ea748c1a954b08c447688e90756500c8e487b11ed91dae5528c0112860ca43b589028edf1f047f2476b8c4e23b4473892928a60e843d88c4b1f363f949b982fb237a6334022876b0ede51842e5903b0a6d3f961c08e44954b30041d9862711da23a460d890118aa514c79287b1154a315a004cda900124a2a7e3cc331f8e3f92801c00b29bd3f9662d8c5d189a314c31388ff183623f462a88ed11d23f941d08c4b283e3fbe7928c569fcb314c7d08c4c9f8f31746268c5311fa1e1462a4fb9933a0c6c5a191e713293e16ba98881120d3dde7db87c523ce175480f4f69945e08927b0cc3f0f7231127a7c7390e762e2a785d2252a8d04ee01e813b260d245e4979138895b187485e405380a612b21b5c91706d515661c9855885bf250c16f4eefa9225aca748c9432d51289e30d8a26958f1a9c563434792260d1a4e7c725139d125e00584969cf35cd4af94e5f92263d82701c90f1e9d376e0058e029b430694bec4d899226446a1f9c30107e5361e49d91669a6f21ecc764623828e607a007c623001d346618a92269a0b21a48124ba392222e8a5e7c5ed1a312e3e00594aa962f0c748da432190f636220a0cb1701bb0c7c06e407d828201f209dc13b00f9051e0a3807c81a3034403e40d381a601f20a6c14d00f902c6058807c817b02f403e40b3816601f2057c0af00f90376190807c817302e403e401b803603720aac01b02a9054600d815081f7006c07d40198032054207cc01901f12dc66028c0925223052540c79f18c929666748c2c94ab33944aa4a5387422c7a50fcc7112aa0e941cd83a1182a311c61780d70a5d276e332974292b7021c04181130e15254e4148821257525464d28b4324b124960228d04905b320c4998c768f2706e450f8a808f0f05d40b591748e1b607466645ef98ca17746304473803a143a05bc0b701f50d6619283e886372d0c2378a5483f72ebc4a341238182393a06ac1230e62035418a831b1f12247c2f785ed00fa084411b81fb0fca395a18dcbab002a048c39880d519a60c54bf342dfab8a2a8ca368c6081ab005466980d48287368465740d581aa2eac091800b1242050cc2f92f082871cc409189011f8e0054159800b105a208403e855f028639e47f78fb9212903561ac801519a6048c480800b0e620354a2989290f620e449ef40d582460acc06a892918660e741cd8c010042312a06ac12310421cc449483910e1a048c159882d0e62514c3d892f101aa2c746d18bf70d3a11cc0a1c5ed1ddd03560918901001620a415981c124c21ffc4a4894707d6198c16f814306360354b3f817e8e1b3114a2987b1236e4bc427a847380fa0c6c9774359824620a400a8cad188e320c3138929073a0e6c60a802118e102d696980b48247048c00588291042005415981c124c2055c416882b0ffe1cc43148473185a30c46178c2518362e2460f8bc51f2219dc3138bcf06b2)) (q (ReplayFast.packedGroup 6 0x1e8c33390850c421a7ca2989290fbe0e4417d85bb0b961b948a98acd2f6a12da864c9ad219144965dd89ad0ffe432617d8efd8baa3bf285ec0bf21793e562e6912494e726848108403a3ce26420b1c4030c523abc7ca8b3702c629ca05fd0c9017e55444a1881f1f26421430e903ca27b3e4caa850c9a19242248db8943177644f404291b5017e207c494839d00b64092864cbbb236a1ffc4d682fb0baa233a363c6c7219146de3109084a27b02fc3ff8bbb236a2da484289432112207c310913d1252409c1ce8021204944f64a1881f072e44f28dac7c51775466662c880918a9461e40d880d196543b648890eca2df0b3c01d51678f8a08c43d450d98bc6199c86c860ea29738b4387513da282422205fd08517761ffc89c83b3017e409289cc231272a05043e18faf279e069c01d9061059e5ee4c79851b119144964d194daa237543c0bd869aa1f3231c3ab8892a17b32c44048cba8fbf1ec43ef4b69935a41845b490bca1931184a0350bda0c200ec17988c686d30c2c1b450a584124322851d0611191425617d88c8a113422465250918d4e51d4844c80919513b3e35d8ecea10b323c4048c8aa07b31fc4048c7aa077116422d803aa06f0c54b085027af62309a812cc1110123032807c9ad239a12e425b81cd200b0be40344f01a3ce265a75ac9a310e2115c8934e6b9cd6068400c4e6bab9206840a84e6791de44f2718c1c7251d218e7188863200936668e4838696fb1f045d54193872e0c040c9483f91ce23a44d1886b132626443fa85af22a50b1e31482c68f6710f473344a7894e1ec4aec476b8d6e10fc4bb45a78f6a3662253cc4f0f66315c2538c1b1202169a253cc4f0f66315c2538c5d11fa169e62a8f371899129e194894312061ecc62b8eb50ed6169c41f89430652317c6278c4d16fa312c4d68e6b163a129c37d869d2c325a7a735c7b318ae313c3b585a716fa312c626861d0652317c37d94532d3e18c473544a79b4618a44bb82cb094d2df61d0900e907f3c0462745a78ed6313c3d98c57107e2df42d38f01989a568c62d483f8f66315c3da95d88b4f26842d3476b989e314c3b58621107e24a275acc4f0f66315c715837311fe23f43b58c1b18aa12b46264e6b8f6e316c4d685d505f6233c3ff88431ffa073433192c69bc3073c4d68f2699c71004948483f8736338c62547b38f6620fc67192ce9a4f38842fe85e124e1338e1cb839d183600846004b7d98aa240462682cb183520fe6278c4d0c3a3e4c62547b3989e349c619879191da23a41188e45075e472237ac5af24751ab60d380f883631ab40d844a9922a429c5988e531d9a18545be8b1885af0b5c47f8c1b189a12a462782cb1a4d165e2ea8fb889530b5c47e8c5511fe23b4473899d0f22316c254925923ce165c41f8e6b132112a662692cd18ae313c3a0861d183642f461942d785ae1e4462d8b2118aa3c049668c570f662674627845f0106021c75a8ce318664a1448e93812242400c60086251bc21bd44b484a92eba2b7a6f0cde12d3e24aa801c1cf076212f2671c2d71e024b344ce8c4f0f22316c590845f19c630041778f849d6b0b5c5908f01259a2674627879118b6117c835899718660b4475a8f85839e5a8a780c2d7133a49648f38c330b2e20fc627879118b62c846718c010c6217249ac4e6b986616ac6278e6b26b23ad66008ce38c4a338a735c61919c618c46004ce398aa315c3d987dc8f2326743c8483f933a165c8f39153132e1e444464597a3ce246c7048feb26d50b5e4ce8c4b0c52313c7c28c5b05ae479c75a85c90b9e4dac67184270b2e315c3df872f1cd620fc81c974b2751338e62d899d18aa1ee4780936b111a338c9f0839b18653ad616b91e7189e3e1462d8c4b133a400c8128c570b2e338c1c883a5073630046198631062a1c3c854868f1d6a084c976502598aa316c3dc8c4b133a3c0678093611865400e8f38c4b133a109c2cb8c5712361efc780872f132a11c40ce87150d221a3c329cdd51cd5165e9c38c1a85af312c6278f8518b626742cb82d72556194c61945979896313c7c28c5b0b2e3154801846d306a30ca801cce307360e846198c1b123a4f8a2cbc99d084e306c1d0859720c64e1c62b4597931e2634c24859699c718a46714fb98f9e407a7c2ceb9183626743af8c3305963132780c91b307a479c704973f13290dce71583731cb7400c9744e2b98ba07040058bae86e7396c62f899d00163c047158f8520721a3c7dc8c550e6223f46ca837305460ab444087fb1a1a15827dcce5b18be267478084e518b6312c1a28c1b1f7242546194f859cb6317c4ce8f0109ca316c625834518363ee461983931c56378c8444e5b9e0238ac87886871cb63e144b69025183640dc62a87312c1e409a81bcc4f21223132812c329206640ea7c2ce5b11fe23f460d908518a9396e71590f10d0e3c0462583451bc6306c62a83a11cb62552780ce2b242a26ac47488eb1e02317c87886872b6e25ac6d984230aae0ddcacd936a9e03485447389ab0fa23e12715c83120723c044d58e2b183631348128c33072e4b227c2cfeb1f0940967809215106240e44d588eb1a5207347dc8c5f21e256dc1bb945126d53c066258f01105231544118c5b105e34a46269025183623fc92e8d19206d40961d092c89f7324747dc4f019052315461990251046) (q (ReplayFast.packedGroup 6 0x2df4a7595bd01aa331c2c6805707225e844ed8f7d1ac1276e0058b7b18622df4bd089db2f8d35866428ccd0c5232bc0c4869b05f605dc25a84510702317c6608725130a5d1a67bc00b16f630c467b977d042a35845be89db0ee133de39a87330e5e23dc47a88ef00162dec61883912b7a53ac1d18bab182e03c49838389071608d425287750ec2276a252c00b0722085411e82411ac23df4034812503121294b844b7b87222dec10b890128620d3c02b977c96f7085c0bd89010722002c5bd835111ee0c54bbe8c4901aa375442197bb07360e746398c1716fa48025bdc9010016015cbbe872f0e661cd45d580d30eea305c2c483a5239a31ca4edc39100160ca41d195bd29d6305c0f7c1ef113a235e9008f7c913b1624274800b199a062434d82fb02fa05dc25a845120ca317a3b0c589001623f43438caf190a227447b87610c4e276c46b8c3093b74974c7448d791fa1a1c005889d0e5e32bc642862719820ca47b38ccb12523a9cade489d83de23f4bd048198f7a2eaa3cbc00b190a189cad28c7306523db47d091130f6253ac60b845114da0bec1f08cc10f6a32e4c6691bd2402082c14146a1829633da321c7c5175517662de86a10dc9062666596931972333479594ff0e62332c2ec8caf190a050c0c4864316463db47d08f670f620e4466093df238a29b4a754643995e276c7f24189995e32e44808c31222606246668caf190a050c31386430f2e2b3c372889d28a5190e65c84e91fc9062634e8901186223b44758caf190a189c0a18731199a206440188170ffe11f45fc8b7b182e438c4ec8a0f151606248d88da91ba229dc8e28f9724d6190c380803b0aba2d6caac8beb11ad1c06229959b0aae594a321cc85199a328c6b4870125161a8432185fd098a152a935c69d08aa07d486e51b18c4e2b34376889d1ed9438e0ab8f6d1fca1ec40774189938e06248d84f2b997217646658caf1e5632147f2cf6d1f423d9c3d88cc11b5653ac7c3c1411fc93cae0a18ccd0bb2332c65789db164642bc4a38ca31c260dfc06a8731190a189ca2987b709f23304494965505fa53aa4edc4e90f2f3fd43cb45d9999632bc63989db21c646fc7c38cb924fa32140a18f2b16463fd42fe8fa11ece3e4c2ec8cc118923e24ade4f2b999a42bc7958ca306fe514c39880d524d549f68df8c7309d224a467483a1265d3e1e8df8f8718e5438e4ed8ccd199653fc8df8ccd102232e439887ff21c549ae63987b1249e569461850e3997231ccad28c3128a61ec49274ec9a5e21ccc06949dba1c623fc19489b5199632bc93589db19723214764925d24fa1a540bd8f6719821cbc99782fd0eda13d4a25527d91fe58da66fccdf12513b2665c883d09f228f476449dbad26332a352c6a513b51c8e391830f13d549ae8718ccb195e49ac65c87851909438e65795bd21c542de1a1817d02f242dc2af9306a38b471462f5271803a1cfc8c35259855a05e4034524d90de1fdc138945e9ed739747b55227993a19b463f43498e620d2490792610ee548962e784f90a7948665e9808720f1484e817861b09d21b94b8d91eca3f72cd45698b311ca63fd4817861b1bb24af46bf85e12eee44ca8fcc731232e20a4b8f877120f213e427a808717a6461a8eec32511f547167cb8c30a36f071c84151b5834600628cccd5522e9461e3fb87fb0b6215828a0c3e108ca118c01d513d810e020c36a512589fa422285ec0870106044cc1250919ec6500a844d1ed155636a47a3508581a64c1a772c1fd1dc93e6607084331f31414e632866718e140f643487f6a04f483c98350258f6a41d46604f878e86514c7928f930f72330462490b5199535de6bb966d0cb6197c2d7803a9aef052c6bb4f33926e21448294405880a47ec9264ec18f8e3b02785c69f0d4e3e1a738c0cf000e5cea6ebc8fd12d2484c4b341038c5a18a434f802f02063c6a6b9d1e72d8a00ea05ec0bd1e652eee2f187e09533204455149899326264423491e6928b26449c091e6903f241c981938100751f8648c8d728f4719b46eb4161a6723c0205fcf0b1f2d0026336800880832a6484491b7008255444a189450fc2002c3d18a992112199cad29027212240941dc8bbb0f9e18a485e80bf1eb239c444a87ff224a058481e908502261a7490685cb2ec223147c98f25233226044c4881f17522f9418b8389001203845558e0082c30104aa88943128a1f8454c90892b4a409c5dd8629017e3d641dc903d210a05847c99761103e466418a84672e6d44960209551128625143f095a5204e4244812913d103e2474b5e509180823b9caa84a998082554481e90910c622a62848c943128a1f845dd87cf1342175480f91e70ffe231443b803b207a0104aa88717038a2a663779024928b40f44a2861d210925160209551207a1bbc8128bbb1286514c4948f930f620e441d0881f204e1f7c844847f21091f7e02283830baa18c4ba4853d09aa034cae6812a87df02e4059812a82c31a9c34f83ee8083421489290890c42514c89289430fbe1f8484890890c4242f405f8e71230e2eec44a87b505f632cc5f2880f214e450459a839115a601048da83eb128a058495b8f1b137e06bc54c84b50b86164481d51b59286449485e87b50fbe1f848488cb3214e2cbc6e88eee8083036c020955a8fbf44948448bbb0ffe250c00589a32102) (ReplayFast.packedGroup 6 0x28cc83c87fb04c60f1c1e6844102661abc2a0863c958719b46404683934a1b1c7f5888100750156522830322aa24d46e88b9b0ad20fdc4a58f810af20fd402a8ac317ba1b5c0058b7b0d0630ec1658c8696f724d46e88b9b07ee252c7c085790ad22914181915507ea278451b89c713f20ce452f92911ce204045b2d5ad1251220e1fb89351ba2100c005922712951c2652283f7060624d46e88bdd02c2100c23d833922aa002c2b48a5f0e12330c64e8f8112962e6c948857907ea271c4f089f9146e39c47c68c8e8e13117c0438a4507ee0c0c49a8dd117ba0584201847b06722694005894311064acc30f88ef11ce252c384866d0bf2516457acce9193d1c260b0800b14be374449a83f706063e043ff8b7f20f233cc640881118f511ee4d28391074611ec8f3845f05de12f40e78c111686566223dc397134a002c1948aa918764a44aae440397ba26940b08dd107ee250c19483bf21ca100c1c8839707463114609845d039e400c80484b928a20bd49da842f23ce00ec780840582fa16ac38a4403801605841fb8dd121ca327c5da8b730c5229146c185691ba224d41fb8f81129619cc202870882c32f740058569148a374449a83f7060622547c0894b0ffe15e40b084030fa2203c020862916ca45546c1833907ea1c2402a8af508f62dec5d0929117312dee49a8303080a31dc2fa80c323a62ac223dc80f0af224d4002847b080a17d463b4b6593420e4417d87cb1f2a231c43c803b08c22eda202c5790ad2297c49a83f706062dec5e78ab082c336bc6b88dd1126a0fdc4a58f810af22f744d088950ad2297c52283030c520e8477d8ab122aa0ce41fa84052586078438d89dd258a1f445b2872b0fa601041e383cd086610d404e89c1175a2e3448d88710f7a05826d7c3f7126a37444a5800b12862a025bdc9350e5a203c5bd4d71801617bc6e8893507ee252c7c0857917ba1b5c2b48a5f148a0c0c1d08efb22aa0ce41fa829b0bea2b044ee8b99179d2dbe25b94571be52da647386c6928b1c7464548b38e3618a4558475991ce2652363c9931322117c8f3456d923a2512201cbdd001615a452f8a451ba224d41fb8303077e100c3ac8041193a2ec45b78cb30ada18a44a68d830ce219cc10089dd179e4c543e286c716d11d665ee89a114be21ac2718ea71e01138e219845f2a8e479c13192171321100e5ee89a1148a0fdc20184e303fa3b5c6b8856d934215b41d181cf1821160e398886b0fed15b61cb83a31886304422e8f2688071d0c5ee89a1112a002c2b48a77148a374449a83f708064b2c9138c9d16de310c63f894d072e17748bf8fdb1b06304414d81cf258a15b431e869d1d25138e5ee89a109c6118422f803b0b9a21dca2444e397ba26844a18f2b2da62c544cb887709c61d642c18773116323bc4ca45839342071c2c1800b116622c47188daf0e291d663bc877511de1d62795cbdd23ce3a9e2ea95529ae321ac6b0c7cb260133de3e582fb075e09825eec00b1ba224d41fb89430946252a5bdca5f1f521f4c5bd4bcf8c7217a40ef957296ff1fe43fa826311de3dc41e34b7b82660f3259ec29b281213424edd8191ae1235e03981388e971cdc81e440391ce3fac584861f08051c863e293008ad32f546e88f970ad2176c5ec456986060fdc3368dd11f021ffc3148bdd0cc629146d48935156215a4061833d03fa1d2c5f28b7d17b21dd430e91688ad318a449a8303156237447c08bdd00da01ac0238a5f0ad2284c51a813903d255ca2b4c629126a0c0c55887ff16fe2cf40248a4507ee288c2688ed71df60e5c5e88bc90ad22704396872909022fb45f48be50caa03743b7456989821c8439380dd17ca1dbc5f444d18e9648aa263c4c70c7a47b42b484d10b36227627891570a091d860058cc1192a002c06f84a599721ed4a408c8481bf037c1b84207864a0f9a06fc00b16f6037ca7541ef8f823e1a06fc0df040e2dec0f7817b0ec20e440058f4d1b221e5ca0b95bd24ea40ea06fc1ef02f6002c5bd88ef11ce2df4ade89db01be03bc3b8420783de05ec0058b7b07223d343cb95bd20762dec00598ab2b7a0e440f7817b1e9a1e5c3b084a5040d1e5e06f801b2b9a03741c447619e9a0d0a252cbab03de05ec35f85a9094a210c84a44a597561294005868b031112960f7817b001601a410a81890ec237543ba420783de0214228949f00162dec61898ab02f61984103857f00d20bd410a83a32f8907be0058b7b18620e4467b88e711d623b447e8b7d2b7a53ac1d18c171f36235c0f782fb1ac2129446485850d3605f40bb8171096a40ec2d285a90cc1129667b88fd16f6002cade8c3103de0bec1c88b7d11da53ac47383a3182e3e6c46b8d612e1632bc4758b09094a40d475d838b0f2e40eca0b85b1221112960058b7b186233dc5be88d707220e8c60b88fd2b7a53ac47688e71f3607bc6b0889d0eea082c47588e9224216dc2d885b50cc22f3c11a95c9094a0e226b0c2fb1efa26b4c5c93010eae44820f7c8d700162dec6188cf70746305ca7595bd16fa23f41c881891efa07bcbd148d780162dec6188cf70746305cade94eb16fa23f41c880d500ae163466388d71ac133de67b87ff00162dec61883912b7a53ac1d18c1713b623bc47a88f70e661cd4ae6930707124f6409882350866317c6ea930d1999276e0058b7b1862))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c8de8c1701923212054c161051a01cc6658a5f148a374449a83f706060ca44a583fb02ba0fd465783c9074656f4a7584330902305a039cdd1126a02a406c80728153374449a83f70006252c522807307ea0e8463040738c5237440018f81126a0fdc4a5857901420a6c013856914be0c0c4e38b3d142a2ac4038844908722e540f08005000e362a038cdd1126a0fdc4a580a114be551c71b81df0c720012001c0c508fa02840fe8a5f148a374449a83f70606252c0b380030cfa19cc0ae83f5079210cc17d84e308f6325c32191bc800737447c0893507ee252c2bc80a1053618a4013856914be0c0c4e389dd13c228545118a3705122cf4558800303c2001400381df078e0f342248138800b02846e88f81053624d41fb894b0af215a401389e1146e277451189c7142a297c1818205149a09b4054813900e606342684003926a0efc0018071000a2e941028d9f149a24fa144c0a1004e37447c0893507ee252c2bc829b0ad2271c50a89d902ce18a40628a5f06061b5c4d681cf167a2ac479384332a8e38dc0ef80a90c722b0409c807122c5059e6e88f81126a0fdc4a585790c520284013828d0ad20c0c0b380d9167a525c5584167851a3202062c28d02ce18a45da8c1303c248b406241679ba20fdc1df81670c520a2417c8d9f174a078217ccc092226325a144c6351ba224d41fb816712960a2433b922d18150a2660280c59ba23e0449a83f7129615e4050829b004e15a45228303074603148898ac082cf0a245228dd1126a0fdc4a183bf1296059c1fa829082cf26b4194839102ce5662148c629126a0c0c2b480a1004e37441fb894b1f0215e459e8ab105361b5c52283390bea2b045cc81e1814237447c0829b126a0fdc4a58579004e15a40f042898512028401385691ba224d41fb86291f02252c2bc829b05220be45c28c0903c319cc0f089dc85f31ec41d18e2885231ffc40c8bab14fa0102144c5cd135a02840fe8dd1126a0fdc7c0894b0ffe198c3ab88c505f221b42db804122be54643ba41e9839e033c970416785f640ec5b790c8819f17343ab88cd15b6015c95140a1948a0c0c1fb833d004a3b5c146856914be374449a8f81129615e40b381e90e86028406789c7258a28544fc862907462ac43e983c7079a063404e84410271033e522830307ee0cf46e889351296059c52f8f8105220f3404e9179031a033c3368139142217e4be186770866203c14480a103d2100c76b839102c215a44a18efb0f96138c2a08c0b18222dc46018f1d16965b0c1bb803a8a8310cc49a83bf0a821204639955f172a41ec8e38c631caa570a2a0c677126a250c6578ca9174a41ec8e395811caa559a271c3970a81033e522830307ee0cf449a8a5f1ba23e0414883cd013a45e40c684331296059c2018ed712860efc77d83970746033c4f98a0f027218d46cf84e30a8330f461a8de12b31138e6028c610946120617d847b935a400a21bc03d00750286522830307ee0cf46e889351296059c7c08ed70ad2297c2fa80a1086e0a448bc83cd031a18e409c8a1313ee11ea21bc0a10bea059c2bc8025138e27e423d41e9948a0c0c1fb833d1ba224d44a58167004a3b5c31481e90bea028421b847b8746033a21bcdd1126a0fdc4a58f810af205842b48a5f060627cc4fc8a0f138e17dc148917919720f342248639027107a652283f71dae0e8c49a8303156237447c080410fa229141fb833d1296059c2bc8403004a3b5c14681610ad2297c1948437175232e4962955b052245e483d83cd1962027439487271386271450a89f9146e07a4220d291019d10de6e8893507ee252c0b38f810af200942b48a5f060617dc24089c713c228544fc8a371ce209b4336843688070a341fb8a451dae0e8c6098efb18de0c0c19e8dd1126a250c4a580c1072257fc0e7876520e10a361468dd11f02204449a8b9b07ee43944a58a5f0c52110423d815d2ae6100c0ef911d146911ee0138dd11f02204449a83f7129615e45cd90e50ad2297c18189c713c22cf450a8a25146e2ac410284030152077cada44379ba224d406c83f712963e0452f83030bea030c5588139031a10da220c6291ba224d41fb8161128622544a586631f0215e43ff8b9b21ca15a452f8a4506060ca41df8ed7067a0e441d1802502ce271c4f089dd142a27e451b8e710bea030c5588437086607a45de9507194653ac32a80dd1f5e2d7c66041e9888e11240f48a48886f551c71b88d703d10a366e8893507ee252c7c08579173643942b48a5f148a0c0c948867316b22e644e389e113ba18a44fc8a3703c23b5c19e83a31ce107866e8893507ee252c3398f810af215a452f8303179e07820b0c56914be29146e8893507ee250c181800b02c201547c0894b0af218a414691551b060ce41fa829b138e278450a8a25146e2a0423d90e50806027421b8441027110de039843709a348bcaa3447b993e4a4464044418c7213445584403926a0fdc18183c92ae60b04917428d926a0fdc4a5894307422a020f0cb3d156101565ee89a502c2002c2b48a7714be29146e8893507ee0c0c314840308f645546c1870923ce220c55488b90d0623bc4738055176a327c6228cbd1922456c2f18ab103c21c7465a84411102265c21984e32a8e38dc3ff828d1f6604ca220cc9f0bc62ed40fe8935158625343ff829b0ef2) (ReplayFast.packedGroup 6 0x1ac02580470092514c3d88045319a3b0488b8f2517ca029c41988cf21f217446d98f3a814f5cb48a8400387922f141cb8bc9065a2f841e88bf907ea0cb45f083c9178a0e5c5e483d117f246b404680910dd624bc1968be1072e2f241d1847d0c5201bc036806b0096011c0248acf159a2b2c72980031b462f344bb897314da113c88b8bd914d2188450294530f06029a1fac6a717b10f4617d808d012225bc4d18aa91e760a7434e83eb0cce24cc7bc894a87930f2417ccbc9073a0be21e4c3c912de0a744d1800b065a2f848d6806f00da01ac025804700920c540cd891d08ba386c7cd92b128064f445fa9117175e199c1e843c980422f041ce8bc907922fa41eec231272a01fa1e4cbf907220cb40108bc1073a2f241e48bf5125e0c545f091ad07a219dc5ea43d1865a2f841c89659159a3744792894b17ca0fac6e143c985f6539421089a9092a12fc22d9418865b0cb45e48397073a0e6c5e28bc100422f42196c0a1065a2f041d183a5178a2f441e4806f00da01ac025804700920bec4d6801f28a61ec41e691170f6a2f9448082171c3e524a1e6c87300fd0cce3e58e1e865b02841c8832d178a0e845e8833307932fc41bb945286ff2134428885317da2fa439b935e86ef1ee43db8be503de2fa2199c39101420cb45e283a117a20bec4d68de1207653040f4432d86660cb431894c1008a0e0c06984d909be14e219ec7cd1b390ccea2987b10fbe2fc43db87b917d23e245f2432d97aa2f64037806d00d6012c02380490a5e5ef4a4087b10f721f7c5f842f980422f02148c31511fe1084a434289923a0c5497d426da35a514a106c737104240f2102d197040a23f48fc420591fa51f4b07415d854640e2050cbd90c3a2f52039c7370f5e50341c54007800e1cc4102400780e603144a1815d1862001c050820599720a6c6b740a184162df4bbe88eb11da32145ad8289245a305c8de920105f60ddc0c4400782ba30c40508c95040a001c62f815d186200145558073018a1954106826d0f620a6c65c80ef0ee909b6a298bfb237e573483e420d87760d0c32a8235041a09b432d869d052232e414d94530c3241c214dd0250f72332a148c3432efa23b46428fd1260d0816062807306862d6c003815d186219544a1971f0aae0a446658189040a5054a5182ef053601a411a820d04da196c64a9059182e0eec25e86f920e10a6e6188215055a32e467c94eb07462d1c60b429180e6001cb8f8557018a0d0c5ad815d1862195417d829100c60854156924d197200ec81295211d8a59cc4aa4291868630c403980c50caa01a411a826d0522305c5c7892929d60374ae69306852348b4642426d81a202860508c84841b07340e48caf2226305a0aec073018a19540038943041a09b410b82132e3e32e42ab91cd00d2483c11a817f171e07340ae818884db0314039820d06862d6c1da8655128609b40c48205282a566c2ab91cd069e5704907806884db01cc136420d80e603140038943041a09b683a911f198232e43da8406841b082432a921b031208341368288841b082432a921b076a083420e8377004241b2106c209076a0d44475837705ea0832144d57121425052136c65524361574adb86bf0cba23d447596e1293e5c7ca814205a8e61b0c32d4167862a539a062c0df1972059c0624161969e1b9a062c0df00e101ce03980d502ce32e2039c0d500e332e41ea8cca800f01c406a8cb9000e0c7418b94eb19f225548128cca800f01c400388f50e7a1cfc3f387e9029a5f2c32f400780e2035465c87ff000e031413e845307c241741f5840b10de21fc4a48c3119963304591871d1fe201cc69d40c580e2250c062834302c233fcb2984430aae209432f8189249205320b0c0c5068601c406a8cb912861154a0a855d02c21ff41e783dd04da059e5c7815c82c3157422a834300e2250c453941703121984be782890299031603880d5128609fc0628d4302c2505458498090b6e16ac665818919ae059c22887612b6e197447583d117f608247d3416780e2035465c8cff07c24e9c30c8d3082c3115490440c58fc6157438390c280e301c4191873f2c662fac38084550aba5052038cc85128601c46578167031101c6102834303c23df4192814d00e258c46bb40079286384c1bf8d6902c2001c14881e1064a03145f58071040a3df2148c9431ad20dfc06a8cb91c260584003910319960a363dc84068513157cb21951508a6505ca0a865910fa1d82136c0d51a4609dc1f340079ad21a240a2840f22ea2c340034205881a376a0f0c73d0abe1954aac8f7c82c332144a18d6906fe384c657818902c2059e0b38cb9204a3db2062c557018a4e9403487010d421dec6ed416781be3c74946865500e25054192855708aa594a0b0c62701aa32e40aed02528a5031639e873f029a23dc3f98557274a0f9a054c2f500d102869168c1680e7321464a898500e62c8c4a483330df501ce31489ed065a1bea038cbeb092d001e32f8d770abe0c92002c16100e60ca40548005018a56f414840058152058403986290142009c2b48a5f1ba224d41fb8303077e32bc6cf8f8112960a6c2bc89c7167a28545588071000a001c0ef95b2818b0584146807319960bec19489ad018a0e441d194eb182e120481d87cf03d103160b0828d00e6332c05081fd148a0fdc181833905f6)) (q (ReplayFast.packedGroup 6 0x1d9600a89c48ec300544de4727802a2702384c01513711c0600a80031a1d1be600a800313d11ab6001801513c91a8600a800313911a0e00a800313bd01d600a800300e919f600189c68c73000c4ee4617800626fa30ac00313b117de00a91328beb2c2484c457998ce3c2c63145718b6e1b5216fc2df128d0c4e00a83128ad32fac2bf92708a830e2c35683868a6724744358b4306363c0228bc7cf0a65138e3fe85af2395137e5018cb8816b1f1c39b80b489a30ed404643fb87f638aa264c5710b810d161a28516892f000c30e8e7f252610221bbc92f16a501564809780806f1ffc29f87f8806b2db41b2808880633d8c0a08386802b2e6402a8bbd00622e1431580151e222e5200ac015175a00dc5d487c1006900de01b8bb5173200c45c2862b1a6100de5cc8031170a18ac00a8bad245a24a45c4839d07ba2e3201ac015175a1cbc5cc8031170a18ac916892917120e441ce803680632e6400a8bad06ee2ed45ce97ff00621bec3dc8ab31752295c24b8b9503de00d45c64497802a2eb4397839107420e6c5c4833d171900de6ce8b8c806b01545de8037006a4d2c1cb8b911cca2e221bbc015175a1f145cc8045173a1bec24b8b9500420bec5c48ec306ed125e00a8bad0f8a0e841cd8b89171a08c49fd98cd272a5752018c629173a18740184055973a2e6402a8b8d092e1bea02acb990df62e64314861d00622aac00a8bad00aa2e541d08b8928a6500c3d88f6280ab00545d684c9063a0c545c88b8900aa0e8c5dc8b85133e4b343ca44c988ba00547228bac895f18b4c2d4497872e0e6c1ce8b89172a00845c24015802a2e72227c901076a0234224c7cb042e4734221c83521550dde1cb8b8c8073355413f96e6802b00545d085e3122a00e422192108073113c3da8ba90f6e2ed448a801517420ddc5de8497177200e4224882117621c9441a85e315563a0417f84af17120c045c6891d099112be10b890125da0e441dc8f8d170900e649980391342268c5d28b952876188434f866721b22aac6cd8b891ba20e44480894b07d60232224c4971772113c3da8ba90f6e2ed41bb8bbd002a2e842248915095e2e62264c0151742125c5dc893306ee2ef42f18915006e00e45558aaf15620014572830117221e3c5c6884d1f1d12be499861d006219b45558da91ba23d1c2748775042e2e2476a8eeb000a2e545c28b9126020bec22b806b10ee3bc48904497889e1ed45d487b7176a0ddc5de8449122a00dc01c899b10664d4c38d88ef173218740188aaf15ca1e3c426899122b2264c46393030b5245ba23dc217001a1dd21bbc44f002a2e842f18449122a00dc01a80390d62185c5558aaf1b5237445728b1917621edc3da8bb517521cc4410924f17122e6423d8bb906ee26a437d83a1172911ee30e89390cda366c9458099866a252a00ac015174a18840058bbd0072245401a86a70c2a3c945d48037155e2b9458c8bb101aa1cc47298b3101322ed478e8449249e2e2449491131d060e441cb8b85172a2e3402282fb00d640ec67b98cd03d600ec0e180f31d8a42cc0bc879724b2239c968401580162ef42248915006e00e423d8bb517321874a4080311b361ed45578ba915ca2c645d880150e6243249278b9507422e2223dc7b7089f5ffc5cc4099806e00e442980990f1d1126a6084438c3a2e62167c7c31d5a0b3c6e94441a88230da1b3c0031c9a38040738da312321d9c4bb8f3f06ce488220ec343046a4c1a203c3150462500c1d593fb23923d3c1a9440390b6545c2648fe887f72ebc4a08ca087eb443c61243d184fe09dc0a3813d0aaa01a21e4c083010a45048d1437f87660e221bbc73126a50cb621090fe85f31f3c98042e983864d242a94033895e097c130822b2709008e001802313ae00ca14ec91b011d09b647e92d881432e9c4944093933a23f47868a3c81231f3c2ea901f23ce007c86482fb10ee00ec0e38e3100ae1c52047c9a114e6408443b8d7280d70bec035408d8f9a085c1a888f700df3a1490d406da1922a9441c8db280d70eec3b4404b882223cc473809319fe259a024c07d00d1000e00180a11251011e0e783af0c621f3483e804520e24804079922500d205e40bd8d1b00761724865811680070cb45f091ad00062f441d08bc507362f240478bf1008e2fe40248be928061f147b1404980062f441d08bc507362f241d28bc107223c94a298be50f620cf4764852e808f023c5f8800317a20e845e2839b17920cb45f0862900de01b4035804b011a011c048804917b21a9c3758acb1b460a7488b94530f6209b214ec06f00da01ac02580470092500c83d84332f7e24dc4bb426d865a2f840018bd1011a02445ec86a70dd62b2c6d183a1178a0e6c5e483912e823c945f682e917c9023e5ec826d00062f441d08bc507362f241968be10722023404886a70dd62b44565808f1b461ee48058be517da1cc419e426d80062f441cd8bc907422f141968be10c5201bc036806b00960234023809100920a745ec869f0dd62b3c729802f01c24fec6749116814f085c148400380062fc41968be1014e2f141cb8bc906ee09b2047cfcd011d029e053831505f1029e0018bf1065a2f848d68d3117ca085c480839128a61ec43db918b17d1023e1bf808e80070cb45f083c9178a0e8c5e083971792000c5fa89a9235a0bec1c8806f00da) (ReplayFast.packedGroup 6 0x1efc39788fd11f602c45e0c125049608fc2898ea8977b11841cfd5ad073e24a25dcc91b0f7e1cbc43d80b51cae1e94235822b1ebd2edec0a8282976b3f644944bb186fa4722037c3b500dd2ebe10587c126752eb60448c20975321a44644ba5835245123bdd06323cd15ce6208ce901b6113c622408d92020232204c92f159e2c8c59890410dca251c4a5877b0ae610225d0cc47159230525cec3151f7907ee46f871b1ba229dc69581fa973324749568aa8972b210c9194037928223944f889ed14c6290459183c70c7a253413180368ff31d6cb58446988d611a401d887710462e746a88b950b5e23a45cc87f8973b208c47788e70fee2e661e78966972b208c435863713212e467db88711ba6459c2d982ba971b23fc9d88417062e27341dc89629713085c6ea925d24ed2e161c88d9d27812dfe4808ce696fb2b6c01d4b7b88c22c52037c901042e01bc9774b71942a50c25b7c3150a5e2854a6092ee8db30e6c21e86e31cb21b6449446e3966e274c49486e3091d2d7e473808e96a71a7c78d4091934202425a7c301248d279e9cf90f513ce465a5a5c3bb1aa52d1e1d485d30b9a40ec8074b3d85f6591245fc4b5117e12e233dc67b1d412ce613f8e77044249c2586cd9321d9156621e855896031c9c5474afb9ed6022240cc1c501e604b230dc61b23da376484e93248eb31d649a292ac8d6f17745918b1d164e3fd453a8ad30bfe19047b281b5013a03320c6c6a31b4629d44bb8f3f1faa19040c689b8826f02740ad8136827304e450887008787368c53a8b38811b02346d584f9239907663518fb117ed05ce0b981d8818f24ec3eb87d90a8a151c2a1826704d209941e189eb153e1adc30b866f018d1ade49d88190e021adc99b43c392760c441e1876112fa1adc3804ad18ec220644be493592222aac7298da916623d1c2ff84eb12691b8659886e116692b1e0a383e28cd713b43358f4695872cbc53b8b311fea19bc2ff815b0c812b063b58f3f0e0116662cc86ad2c492ace23390c2954b143454ac91b285d2a0e041846b2ee9135e39984d70ee12a061728caa819705bc73540c38186032c30a463b95464654591863b13d929f63b28f6894d326544c8887722a5299e2308ef094af31bc1cd8c44949b44a48788c5e94930ebc0a08231283528fe3e785d10a7928ee0b59306946f0eccae6838a90df08ecab7886f0fed28d67378ca6946733e46484a2d8a16172c29d4a25a75a3242153c25d054e097a511d0cb0436044c0cf812c93c31ed464547df8f9e1f7a4eecc77137b520464340398e7e00e237ad4af0b9a174c8db803a8dc33fd472989dc8dbb4d14906464989fa2b1a2acc9130ab118de4c986f50fe9170618b92a88b37021c04181128ad723fc0bd842906a5152696b864922e5150637c8a2d0445140e0e29349024d132653b8aaa83673f848f481b2890f36cc933446d907225aa21fc26704ca26f2201ca870df10d8e0d59330863f0c7c2a0431986321cec47d434188ce60ec70642e5a02e3242160c42115890aee2368f08851f18b4a2941e3acae30c20b4c73f0ff500063db80010e4a24dc429890f068225cc5988b2f1d9a2bb43c4859b1675000649b87b710a6243c16082e51e8600045788aed164a2c04a298947113e1b7426440018f6e0aec20181950df228b43508a950e0224dc4298b3b2fd600045918ecd1e4638a41b181e304450006867894702d20a3c2b586370c2e00042a442e58f6e2cbc5998dd115da3f34a2989471676227c2b586e10b810b0620187b7057624dc429890f152e2a7416086ad147e25cc7c1843f165e374457682e5219e0a3cbf544038f6e0aec392893710a6243c4ba97d12a2e33f47f48b2f166615ac2cd8dd115da3f34a2990cf2fd6228444f86e1051e121c91f42c18e4a243c54186ad032a1aeca8b84030a050aee392893710a6243c5118b331d960aec16089e12a99288e4298fcd15ca228415c8f22942b1ccc39a80d294272134525891f3155110e48082170756110c97a4a0f981e18946464a05a4723032501d2f32cd9036e79280da93f3613c65f49f798560e5c62149ef8082251a125c1290496049a4f4c14b07c649542ab8e87216e01a24e2c90f07160e2410e89c493cb0d0c0a6865e93c357ec58049df88c256ac8ff404b933e115c02549dd95a6484a4ecc5ab1a71275e8148c8c939330842f18c22938f433463e4945928a32324e2c433138915de47388ef0b1215da14bc393052e3d741b546158e121852249c1af09250d1e5ae8c93068e30824e2cedf1ea90d9e9d284b6802b00541b3400380062cf23d9c01500061eca4e1c01523f5002600a80030011270600a800313dd26fe00180151a4d17ae00a80030bd526f600180152651059600181648b47000c00a85a2937300540018a66858b000c00a82c48ab300540018558927f00546af40538006014a49ac0150006359207fc015000603fa1a3c01500060d1a19fc01500060cfa05dc015000602ea10fc003043d246600a9130922f000c00a967a86d70054001836a922b000c00a8afa826700540018132852f000c00a8296889b0054001844c8813000c20448d7802a000c89645e9802a17a2453c015000628ea0ffc003002a07fa441c0031a2121fe00a91a09033005400191c68fcf000c00a913e8fa7000c5604795802a44aa3bdc015122d))) (q (q (ReplayFast.packedGroup 6 0x44f42b8889117b20e5c1d18c3b16d230221e9c3310026327c1e891e7190e221c64d87b707a62ef41e8833123ce0b444c789a51f090f4e1e8833123ce0b444c789a5065a308c1c883a30d1e12f2198c32d18460f4c6518af506620e5c6508e3518752bd60098c9f17d20f4c57a4ac5ac3a461a1e9c6f7065a308c1e981cf17a90f4e1968c23158a0f4c5ea4ac5958a26acc4e8712958b26ac562896f00260f441968c23072e0e8c61d8c0928a20f4c24387150b8e00ec81d889116d308c48704ac5865a308c3788ca113562b141d18c09039e0f4c78c4ac58de232840098e29125202b430c8eb71ba922aead68e0680270f4486488ab00263282455c8ab115a26b441c8e1d1b661a440e684bb0e2a29c616e8753835616dc01d4013879a0f4486488ab115a26b44aa89290c3229c438c87530e2e015c0094a71a1920f440e681c710864184538433385f60cca163c301058d24b62ea94488dff26b44cb93431e010f461e8801f193d1a3e0e78c0887a30f443788ca113561a3c1968c23074630241e9928087a31bc46508895164202b44aa404984fa09dc1e8803b0aa24ccc024468f8d1e1bde65086f1879a04e2347c8950d1e26ac5e48b691642265c90a86f10dee1bfc5ba8ac5125a62b25e4cca3112a2f945e44be999fa326a5e4c32d184630ec1cb8b211791207e48e881e97cb1a3c1d785cf015326ac6d98e8b096e0734054468f865a308c09c8331072e0e8c6508c3b181226ac81d83d30b924a021e9c9ab0d2240e4347842307a52f862e78db28e0f114c3834bc9815a38a25e2c0051c492ef69c48c0895eb1b1c6514a1d9936113c5e2432d865a0f3450e892894e332643da8c9a937b0bec1da84b68fbb5c44a1046c7923626947fc8feb0d8e221401d408d876a0232196cca1164232641968291137a31dc4e887b9187600843ee8c08943b2ef463b49bd99423ae464f432d99422c84160c9ab1f9623fc19682c1055e3ac23d0c3cd125119f633e8a1c8edf173c94043cd98ee0cc43d08331062a26f44e883cd19321dbc64d844f15e90f364de8449066234c464f89ad05f62d1ca2987b10f6a23341e68c9a937b1124198839118ca0e946048c870c3a2dbc64c89bd0fbe327a224c33108921e865388c3a88930cc43d08c99042e325c63b862707220c542248c65074a30245b894c130dd112610b89012b760c5464b876f0892326c5dccf67193d1e86198839112861d0c3d087b10f6a02b464d8a7118760c545e4913928064fec48f823124be069c5d8939511d23d3c03f803b06a64dec952842c94e30e6c1ce8bb918c91e8664b8f6d18ed12067928c9a8663308c63b83a318120e5c61d83a118ca18a464387a10c3a120464b8331193629b462880052e8e2cbc38d94530f624eec707971319451206643861d074630241cb8c3b074231941c88481193e514c67480ad03de326a4dbcce91935120624082fb135a40eca3281e8907f0bec97043318f42321c63b839718760e846328943192e128c1988c9d21021c945048b2316623eac4a59741193e0fac65182fb13463cea198cc870c3a0e5c1d089430fa220fc6b48ce9066120fe64b8c870c3a0e84632862914e23fd47298a09243a3c94a298ce909d232643d88781193e234c30789b7107e4372538c7d10c3a0e5c1d0862916462cc44a583350656388454f89eb28a633a43bf83311ffe328a504c6291fea27b41978e20936f250c31487ff104232748408725128e4c74591832f1fea046a1fec7cd042e2dc46ce8a088673479c4db42e787721f346d2418f81960f820adc3a10273277c494409d87da0c0c5388a6f148e297c19c83c729f60b0c0c7809d02b604e20afc3ed06060e845988b2f166e291c52f89d306720f1ca7d848f07fa12340af82b7030602741734bd98df631da485c8950f6e02b464d890b17ab31dc9168c08979f11f44cd891d179a1d7c64b8c87179e264c9068bd51d06308a5eac99b0ebe325c48e8d4717a33b9c6044bcf93361d7c64b847d179a321c15d898f0b522f3c61188ff062a31dc9d88ee718120eb44b1946511892f3e4cd875f192e3a0c6434bcd923a017cb5882ba97931ed483d8c9a978b1ed464c4bc19202391a5dec62b1773008460449bd8f7226f24efcc7713a3187464349879982002c64d47759932002c65c46d1864a4e94900804907cd144e1dd80d102490e7e191968881631efc397800b12362ee4058887113a21184235839f12022dfc10b924f0da213e427a921b11f602cc1ab925d05625e2c216439f8e5e1efc05889d108c20e7c3df872f016227442308cdb0a25194ead28c608a27246c3df872f13a2002c4ed8987034e067402298f10f7e1cbcba58631244a049c0bd86530d3102c639787bf1236395c3d29849274608ac28481a7033a118405888eb0166144c5de80451781144e3978a09049756b4c2d40b192361efc39787a50a1202c44808217243628248c595ad30bd02c648d9849274611840ce81a70f7e1cbc3d285091cae08ac4ed800b177a336c058877509f21444289824b01a21a6438898f08eeb246c72b87bf0e5e1e94c2493a3034e06742308bb908d6396c5de80b119b618a402281a30a1208745e280c10eea08fcc4e812c8eeb11ac80c84611d521dd41e087ff13be0ce402e8a431a7a35e25e2c22b260e04944768f508163011448d85090456) (ReplayFast.packedGroup 6 0x135412e820b2b99277e118891f02821cbc6cc403187420e4466c80312a961ed4634800b0f62319c6748c6f01e231c482989de81e32474005883311fa266c77089cd26a605f447b87350d2a03c47349032806324743d882310061277e66c891d0016003c3d883a118ce0e4467487b518de31a402298cd18c6277c1f595ab08ce383418e978f2e6e06941c48113231a16a40a495cc93bf178c499894b1646394ca1d87811412194a4dbc929136e532c60e49b7874253a460149b58e624984562498f8612496c794490ba53e25aa3ecc00b001d10fe3ec843f0fad22b639e93768fdf07b4c3147af8d4612048a347a18e6e09f495a8fe32f4d1bde630866518cd0cc647b833083e73a1c73b816f03e51bc62db85ab0e211b8e19287ef23b91b7e1a38c628c93178cb7686108c8b03f4983461780c605bc5f1454382fa10c20f9d79b167107c60f880cb03e50e7e39f839e8903374485743d1961a02221a2cca72bca31f2198c73d0fd20a2603e83e684d7243c35a8ac08273151c2a18614815b42ec3fd87f7234616c48a04013874245da007c00f015900465188a8b04d63a343ed400f851200440098c9718ee1bc465088ff001e293418b841720020d4a008c013192e31dc31386f1194223fc007801118ca0a246518a4d26ca0d1418b8417136a208c3ae817b12521a541c8839b0b1230ec6fb813919310a260098c9718ee189c3788ca100223194494839b074a30ec60482890c92514c4858c9a82b7185c98f400f801e02b61988c2280b31cfc02c400f931e004c66983d1015a085c64c800f18a223fc20b81398026334c24040ad8026334c0078c510f42328447f84172b75003e0088c6502b6308c0078ca111fe04e41c8839b074a30ec60486450dbe0c5447f94ed0026334ca2987b1015a2dc4c3740ad8026334c64c80ad1e4a405489c8c9a8dbf0044632801302b6308c1e6806519a6085c64c94531e4a02b464d8e1d22711916009801119a631940ad8c23062a1ebc64c8481a8a63c943d8840719350f3618a88ff24ba3464b4c8350801f0044632800f0872004c64b8629079a0fc436f89770dc64caa007c6f70026325c0088c6518ee22b41988c23090232640078013192e00446328bd109ef2854297400f802231940078c09074a04e2007cca30662308c2408c99136e314400784f70026325c0088c6518ee22b448086451f76034c29744f7a4ba20f44808733095f13dc088c2170ef1003e651800f11ee0c5490d81110022004c64b84af181104464808013042e49dc6ea811112da1de427b9222801f003c3d78c08801f24040098c970022319410b83572b76030461d800f190d26de1988c23090232644808ca30026325c771899b18ee327c313898f051226da4c7c013002231dc6328c97115b55b461d47af920252d2366c317123a0eb42338d191c1a39ac1c44649802231944cd8b8d179d12060098c9718ee189c651801118ca04e41cd8c3b0512120203dc73b00f511a64c98d7b1acd106e435899b104619242348993273e106c47788e71af64262324c86b13362734234957687030c1c39343318022056c632405f88ae50d2008c0130662321c008805f1936263c6118013192e188436682891159004656a805f1936004c64b89df13ba328c6438b5f14da08c487894530f621ebc008838120764e540564011846239140088d2101c219223d7cb6f1662514c3d88e5300be326c118862908661ebc72280e1217234825b7c05f193629b48788013192e382c2198b69828239125afc9df131e22b46114ad580be326c009869d21ba27764cf92cd12363824972405f931e308c0098c9713ba31dc313805f08a222b677b8c3a80bf004c64b8c7717721bc465089a90de232840098c9718ee189c4ee8f25125232641c888fd272d012e4d4841108ae012c02f8993241a3d4c8bd88ad1c95277656a8c990f6a277256acad50026325c63b8f6d0de232844cf88fd0f621edc64f883305f627347118db295ab31dc3788ca111fa1df40098c970f9a47e47b687b7193e26a441982fb26320be487c8e2305ba36cc0348ad512d52bd647e899f1b2d2b7e18b8bc0943b102c18b83b506a5263e4ee801319a61bdc4c78c3b00422b24604498f931e23fc21087b1080d263e64d8a1d12171edc64f4891884223fc6e247af88660042286c6291b821ed41c88e61293911260b78018866332841e698f08513004c66983d10026334c494891b0512004c1c88231063231940ad83a50662308c60482bb131e0c542d9850d1e7228da18cc45d133e2b7c0d48b98851308c41448c9f1f6e1bda144c31918ca38d41448ca118460f3448589548633004c48d815b18460c5409c839108920e9419893b924ca3284604888511fe143451b8fbb0631143648d8739221614343d7467d84ee40e22b8c1fd042634ec81c87ff0eb9004e63b8c870c3a15c444a90d30cfa308c63b8c870c3a004c632813907220e6c1d28c3b16de302233ecc77190e004ca7a8c64832b19f4549419183220654700431b923a0c6c4ca45718272004c64f8891187615c463249d196be4b62448cc7713a2004c7c98c648d1f105c203457187220e841d28c230fbe30221e9c27d0e6241721e8c7a119410cc61cd83a11876500c611432d863a4504065c0cb07d1004e1e8833114e2004c1e983d1066216dc1968c23190e)) (q (ReplayFast.packedGroup 6 0x2c0038017125e17b42af80c50cbd001e00581c1064a078400383e307ce45d413b83431aee3df40908cd3007a07d2090c3430356069c33093cb260d00f600581c1064a001c1f3827722ea0d0c6bb8f7d07be24bc06f8c85007332e4313829b28a5001e01e8007125e0dc2003c00b007a24bc01c80072b7900e6005803d125e07840e0840b08264bcc20a8c730aae00e41d2839b13ca305c6248f7d0b0a345cae689e9031100f60f0800b03820c940908c7129f20e941d0839b182a30bc6238377007a0d0c842412183c2002c0e0840d274a155c6a189e50646048201ec00b038207841bb8b172b9a00f460a803b19265e5431281f486ef350c743855d28fd0926b5c8dba83c3002c0e0832503c2155c2ae87ed0fe21f8c1f483e729461c1c979803b08ca336c00594f9125e1b041bb41e1801607040f086610cba0d0c13f816900ae45d20f0c00b03820c940f085b713fa0d0c4f28f7d14e20f8c669821b260e2b944978007049231cc49480d305bb0e9460b41e184ee49541f382dd05621fec47a87530cc1005e00581c10abe17b46dc865f03c20c8c00b964286473df47ec40178b6e1cf413b955905620f9493182dd002d035600581c1028a193c06a814d0e7a1534191909916f10c8e00581c101aa05342a6873d0c9e052c6668b0930ae0c8c00b82dd2b36163402b96212c5a38a418e95268647002c0e080d5029a15340a58b0930ae213465b873d0c9e051466688d90c5221f42da8cbf17562d84274858900d2556415582af0ffe1d4456b8d810f16407471440d58c9e002c0e0814b028a333446c832304fe1cfc6a1816916121ffc2c6805701aa33240349621196e615c1578cf519d6087403c98090b5632fc5d58fdf15c237e43a8945309d2480a0fac1e1001607040fa814d0c9e350a0fac00b0382078419281f500ca05f4344817b2cda58848ba8cad083a0ef401d88a918e257347738c1483eb002c0e081f504fe1cfc8cc41f5801607040f083250686048463881f50aba198435f8cad1dce305457293072b9a3a3a0fac12118e2002c0e0803b162e3a3a0f0c00b03821cf42af81e1028a052c2fa800b038207842a6985483c3324c2f6855f0e7a0074331800b038218a40908db918e21a740f081ab0d86067c0d48c83195a2c3477383e3182a342427384fd1c9e1bec0608391216507866dc801d001607040f096431efa07d408941e1a41a3df492481e104ee0ac416e83e48a9b052c0a285ed0abe1cf415997d52b3601a42a6803a8243002c0e08121077a0d0cbca865f0e0e155c2af83252ca50ef6641800b03820ef4557845108aa311c07e8ad519252abe00581c11a4a30bc9168c152b9a2be464943bd8016070439e855f1b7207d40d487071672005a090caaf077a320c00581c102422c346494b3984fa566c2c68e6c961b0c5c18e8c2f15f30b2c6234121955e0d0c6498c830016070498381f50e0e349437d81211e8907d66dc873d001607d435f8b5701aa5da21dec00b038205ec572873d1b72006c692870714e21afc1de4ae5ad7207044948f450242034c60a8ba1074a31c42288d248243070461783a1072e31c46238a6d024232fc3db8cc8955f0d0c00581c10cbe155c2af83251aee4e949798c712b4a30ba0facccd292221b466694911ad20d0c2ae86610d7e3c7465b81f50e6e190e5958cbe83eb3334a488121188e35a432181c1010e0d0c2ae86610d7e334c2d9808519263c7465b97952d7e345c0be8c83155e58840fa8df101fa2b5637d8397004230ba557c8f30db6127e7928cbe83eb320c6b48ccd29225e54b5f817702f605f40908c470c86021c1a1855d0cc2070464996211be20bec56d86fb093e0e748598c14824335a40e088d902422c2456a803b0aba350c1a181f5155e1afc3304aaf91b207046b4812116122b5401d907b197e3c745958cb693d335a41a181c1063a190c477873d23764c1c4d9817b220623120fac1452ece0532090d07b197e0c743148465029607d464183e31d0e495434e86c303520d0c66989e9216e324c8eb910300d216242c281210df647b41c88aaf070a399c572821d0fea21343c741218686190c27e8b610a2e14dc98381210c652b5613e846315f1293643c803a946301143e7800b0baa18c48f387170e1e14f40bb85890d3115b6438856c92f31ec41d9804508ee1e5c114820b04b911de3d898cd008a10cc3188619170211dc625846718e6172c633857918c631843d88a3109fa1e0c29b897909d22cc47fa802d10662852518cc730c520f44513800f1e3a4db250ac8fd0f6213f43c1853712f213a427c8b31273e3fd44b68663205d11de1d983fd183a1ec4c66863118ce318430c83bf08ee00c47d0479798c631842ed863118ce15e43d883b313be31ac3db8c6f07fa307431480850f2e10cc15d846518e6312c49d8a270f061e04a5347978c6215e46318c610766277c63583fd183a399c1be84f509f203741c488e711e2355c068813a86fb399c2ed8c670c520df41c488ed063a234c3b88c4b18da20cc392974718e10df663388e7123a234c3b88c7318da4db441990a717de31c20dec04513be63341fe837d146208a450a91ef025a04ac7338085037a495c3cb85d111ce355a50ac0f3142928c6022825d070a43841058a15970241bcae6437db19a0114b6f8b8123de172c5e1837d0a76) (q (ReplayFast.packedGroup 6 0x1a201ec007001e24cc623803d018b001c0078933185e35a400b887b188e32fc435828c807b001c007893307f6005c6b4887b197e21ac46d87b7081600f205cc007001e24cc6b4801710f60fec9ab846b03ea022c65b8953028e3a1c0cc80b902760314623413b864a49541f1838f071209341d5823f075e1dcc21886d311d604ea062c007001e24cc1fd8d69002e4d5c2358147064a03141f140b98332001c1fd8d69002e4d5c23581471d0e003c499808b196e4d2405c8c1515be30bc916882c8333001c1fd800f12660c946b4801726ae11ac0a383e3123a311c062c3230189051e00383fb064a003c4998d69002e21ec9ab846b011632dc4a981a5034204f40cc8147136a09fc73b856917d615ec0f9891d12fe311c38a83231fb236ea0f9c0071ad2005c44083fb001e24cc43d935708d607d40458cb712a62fac83c8cbf10d6236c3db81f311d61de40f58211071e62c20f9c0071ad20fec00b935708d6003c499808b196e21ec65f886b11b61edc56f81f31fd6533a0fac8e911de23d439f873d028e1b8a0f0c325158d022e003800f126635a400b887b197e0fec9ab846b011607d40f082b303420d320fac0071ad20fec00b935708d6003c499887b197e21ac46d87b707c606840cc81f5188e07841c8839b18e212e44d294ce869b07d4623832387360e5c638840b185d0ace003800f126635a400b887b197e0fec9ab846b07220c8c623891d071203cc60a8c930c4a3c920fac91d23ea0e220f0c007001e24cc6b48017018b21ec65f886b11b61edcb5c892a8117001c00789331ad2005c43d8cbf10d6236c3db83fb062e0c74c584017800e003c4998d690116031465b80170e7a1fd426e81e10f621ed4c6b8cbe83c3001c6b483fb0566022c00b873d0fee09f48f39470802f005c1598007001e24cc0628cb701160fec6b483251f82479c66981e10642127a0f0c0071ad20fec1598017064a003c4998fc123ce031465b85af022611ac0fa82b3000e35a44c0800f1266479c66983fb018a32dc04594531e4a0784c2b8cbf07223cd489c93ee83eb003c4998cd31ad2449c24f4017800e003c49980c5196e0fec00b808b03ea0ce63fb80490fe90ace003800f1266031465b83fb1ad2381462382b311de1cdc4cc8cbf08ae1ed401e42b3800e003c4998d6907f63814623808b002e1fdc3fa804905660c8e1cd839718e2373461742b3800e0acc6b4800f1266031465b81e1132d0ace00383fb001e24cc6b48e05188e031465b845718e20acc48d89f88567001c1fd8d69001e24cc7028c4708ae31c41cd80c5196e26440f0c00f126635a467c892911b626847ec40c5800e003c4998c93018a31c46b483fb03c23814623839b0df620b20f0c0c5000e0fec04587310fee09f43fa8d6923ce16bc089907908d6078447688f305661dc20f0c0071ad20fec04587310fee09f48f387f50b5e044c23590790436003c49980c5002e01241f181e1185e105448092f32fa61de42aa834d260e23c4159c7c903810786007893319260feca4483de818b0784003800f126635a41fd808b0e621fd43fb8017009203146238dcd185e115c02f8b15197e0a367ce88da83c3001c007893307f635a404587310fee005c3fa80491b9a30bc13e80c5188e0e5c8f398f0818b381406f8951157e379a045c007001e24cc1fd8d69011649844a9891b018a103c363805f03c20c744ad8f53274507860038d69001e24cc045895307f6031402f86c724c2311c48d942f19a616cc089813d1b9a3862062c0071ad2003c499808b12a620841fd81e1123603143d887a1016207020f0c007001e24cc0458a1f24c1031618e846707a60702045c007001e24cc1fd8d69196e0314c2b808b063a247423381e1038209f482e81f58e6e32fcb5c8f2483c3001c6b4895128e1022e003800f12660314c2b8c47011625541cb839d185e008460a408b800e003c49980c5011507064c983391331048695983392869037e48e8f8e818b001c0078933196e0fec6b480c5123a29cc321873724fd0316003800f12660fec6b48c47018a0a7475a8c7107362ed2062c007001e24cc0628cb681ab1a8457e40c5800e003c4998cbf0f6a311c88183fb1ad200f44d18457081e0bec37f94b31ab500f69b08c70802f001c007893307f635a413f873f156601648618c4708ae31c400b91751aaa00f465b97c100f627e201ec007003a0fec13f873f2396350c6b4800f126601642d6803c802f001c007893307f635a45598c472186350c00e827f0e7e472c2d684e300b2005c01eca9512a5005e2d280071ad20fec22b91b502e21e1c007893318e232dcbe08017007a260c45d8fe313f100f6003800f126635a445c8642802f268438a400780160704003814b002e0c940a6827f0e7e00f43fe905d00b2358c2ae870728fe11e201ec00b0382001c0a58b0911b6031431a8017064a053449780d5051a00f206ac14b028a037c09040c5800e002c0e08017029a0c940a5814501aa0314090c2b317d6195c39f963d16b601a401d97992141031631a803d00160704003814b1612236c3dc80c5125e3d12062c635007a002c0e0800702962c241ea88da802f002c06286350382001c2a6803d0536005a062c92f00160704003854d028a035432a910330ae005e00b9452807b32dc4978774802f2e3c49796b8800f) (ReplayFast.packedGroup 6 0x17c407c80fd19a604f40a3cc271e4a30a209eccd3027a3bdc620413d99a63c94aad89288277012401b8ca518ce03e408eccd302333c9465340fd90d63cd44778457218641346e68a1d067205b488140b381fa02ca088d1350d3e430207ec03719a6268c07e8b7b2da600eca2987b105f63a6a07ec0fd131a00dc669886b1346514c3d8930105f620948ef40fd806e334c43589a327ae187c4c8803b28a61ec49b340f9934600dc435891b050a412c9eb8112816702cc0248037011631ac39b891b0016319c8298c4b18e2001c435800f0f621e9481684fd046230d4669857918c6178ca1d986503f62aaa059c03728e1022e5958c68807b1ed47b6403790d600f401b89a10b2e3c0201ec0911342274427240378116024401e8049006e0a746358c8d188235acc284037811602444d0803d10d653c405e8c6b011621ac4d08091007a53c405e8c41006e479c01d819d1f263a4c5074037811621ac4d08091007a53c405e8c5718820c240248cb1191a32fc5b580070c52002c00782b5006e1a7435786b313221c0447794a30ffe624431d813510fd00de045886b1342024401e94f1017a31041cd8c57197e0fc4005800f191a178c1848b6b000e10cc31486d701f21c6c45988e513d600dc4c787e114de298c58e86730ce202ca07cc2d50016003c045886b191a178c65f800729461ff43ff853f125225ec507866301f102f60058737117206ac8f3807905aa2f9cbd384dd2395022e4358049007a2684048808b232613942ea80bd0f621ed446288cd196e315461f8c690ffe0b841cd8d5c817b00f4048808b017903e62ea89a10c621c6438781cb23ce440c79840bd8efa02f2062c7cf317d02f62ea8955278202e63e780450c62495a059c3f1091e45e40ca408b812221ac4d0803d0d8a44142e696af132223cc045870f0e2a021431880fd03a258548638787260e156c28385b8811721ac048803d13421b14b57899111de23cc4e885cd220a0214045817b02ee05c40be9175016616e474985070c8902ce2e686c51342024401e96af13a221ac4c888ef011605dc38b861902e223cc0be83e722ea05ec4739105010a156c3f593071196231407e87b104a63f3cad8408b90d6002c34c857f2131012602489a110d6208449640498e6221ac41087f519a602e405e80b30092239c4768901011626642d7821b06fe612a045ccd330fd012605c80bd0116334c0248467079e0f6466f404980921f244694049817202f4045886b1042016439887f50092334c00590790afa16bc9f98d4130f902f6435882113463582059ccd331ce21ac39888210fea02e420d80bd01160164024827d00161a4c062899908d60f3c1ec803b03ae391c2ad8551016605fc56240c58016334c398886b10421fd42d790792982234a05ec00719a614fc005800f12de23b448089850946636434e85af02263d4c31e83eb157a29047fa8b2712965b5205cc73110d620843fa808b00161f2405c87732432234a05cc0b919a6022c131886b0016239c48088fd094e26644c884a308660f044d18653211a148a05cc73110d620843fa808b001616bc2cd907917a62d02045c8210b0500f64d08532802f005c01e808b120502568f3906a81170c740058467012a02e404581f107563dba05cc03d001602542338087065a247447480b90f8e605205cc017001602542338087065a0b4c7b78391318a0c740058467012a02f404581f11ede0e4448e80b8817b24740478879018902e604798f0812b02e418e8467123a025205cc017123a0c742338389072203e4c62403d802e119c18e891d001600f404180b9071e08cc169823907c20fa405e816f02a102e601e800b010e119c05c832c807b0c7400584670222022c48e803d03f223ec0058fba81175dd4045818e8223005c233831d123a002c1c7823104525dd407c8da1017a185c0a840f9923a023c18e846707120ecc1c782310722005c49489552d0e2eca065c5cf0a6d0256118838e802f0c74233891d002e02541c440c58b36381200bc467063a002c00b80cb07c1005e18e800b08ce005c04580b985a63dbc04ac39107662d92045d7750506018c735401788ce0c74005803d04f2005a01ed45d0079005e18e800b08ce07c47b78391002e0eb45b240178116479c8358e0504e60c74005846703e23dbc04a80f30232047400b803a812b2474045808f23ce41ac0218e0503da09cc04a831d0016119c0f8891d27d636343e0834104b6150c28d851f1749025684f80f881170c74005846703e20f6a01ec3e108920fa200bc6f10a8607dc00c8e0c800f001c840800b28dd001e003800f1ad20fec499801726ae21ec435846b197e236c0fa808b196e254c05c803d063a24740628c2f012a0e241d7938718e10256003800f126635a41fd801726ae11ac0458cb7017200f418e81a107c613d4003800f126635a400b887b011632dc4a990bf07d6001c00789331ad20fec00b935710f611ac0fa808b196e254c05c803d018a30bc48e831d197e21ac46d87b7109a237446c88d1022220b409d821d047e1e2c1c48ae101e636a45228c15012a324a09dc007001e24cc6b483fb007a3dbc1c882488223090c12a8f6e818b2404aa484d9022100f605c8007001e24cc6b4801710f60fec9ab846b03ea022c65b8953007a031418b89011bda0f8409e8277095e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3cc66835b077e0c4c0ed813b0ee24b443b984f5273e355c3f78288827720cc02288ef0e66399c51b843308ca01e42e58a14821b307430c8cdb0722043404d807d904601143e7873111fa465c03e92d1041613d49cf8d572b9a25b4068817702490436411896f1842307c2ed8c1d0c6230941fa86190f9e18a460d81e3127610e45988a271ca64604a29809b01c21e0c3c0873111fa465c99b92d123f2082c08682ff1aae034420e4133983a074407c80372b7a04cc31881f2826704cc07c80372b7a307409d8c1b032e10e45d6800e826703e401b95bd183a074466d87cf319a04cc0f9413b81f200dcade8c1d03a207cc07c80372b7a336c3e798cd008a0e4440c85d52e9204ec61091c130ea141c2d685b302d6350c21983ef01125f3c007419781f2002c66d87cf319a01143148391032e078c34e83f510321754ba491c10a7a141cb708f1d09f5065e0e88007165e04cc6e88c252bae19dc60f416d8462050476082a7115e3eba0aac155184104ce09d8cdb183a0e945fe80f918420e445988b2f166e3fd46e889d3008a18c440c91c1026600dc6728155a902307a099c5c9183a0e945fe8631008a336c07c8c2103a20e44ade813321962b6429d84e90a0e16b40aa8d432b9a04ac0608c1f0bb61874300416b99b603741c890c32b9a46440954155983a306cad58327087228e433187ff0e1e1c444d881af11920b84248413b99b630741d28bfd072204ec0228631026620644ec91c0827703e40e88c1d074a2ff466d83910016247401b9357185a11bc07981c5276a0e2418e80dd02aa05b48ec812882671f3c3e6934681f3065c0b5800f03a2552c66d80f918422e4c0fa40f982d630740e8954b19b603e40f995bc81f3003c09d8c2b000e005c07c8aab2bae2c7453a8c1b184a003c3928b490c5230844e483f528765ce446b864109fe0c3c406880f026507d661296e9002e03e455594530f0650ea0cbc16b183a0e945fe8cdb032e5ba40fc929c82d730ac0e8954b001605ac0fb95bc832f308460e81d1074a2ff4aa58cdb001e27240fa8c31002e56ac0cb8ae11ba24a4460f4197874a2ff40fa8c31002e306c1ad819703f31f3cc6689a11461065e6158725000e18a46728c2d313e40348338789293a41a46788b231652165415c8483091609a44f6854128a60f14359860b032d07d66158ba31662394c76680450c6207d427e8b8303ef30b4806800083eb1ac431490eb124622220b5cc1d03a20e945fe954b0722002cade81f318422eac02297490baa18c492b853d0d7e16b42da98751efa1974388816b00d2307c27c861d31c507ce6108c2508fe307a0f8c7c50462247c72b8e0f03af23dc8fe41d1985e0e8463841a18f6e1e2a0ccc93b12ed03f60038c4722fa251a06dd85b01b624a42b9839d181d02ce034920f2a1d01f647e88d280930c941f140378fa2012401b80fd016601f4088ccd312de261400584a3000e003c44a8195022261c20cacb6716d62d6479b8b5c8223334cc3992df0c520444ad28ee700122b3437386e5125212244a58b23163a1adc7fa8a7513e6511c31e8a8b0aea13148b2413b985e199c612409b92523c941d08c2680fb01f404d92b510d601641908737123602cc23e80fd006e002c82189bb0f86423c69b8509232641e49a781e113324314110918d033e091c1228a3f0c66034c859409b80fa0c8443587370fee246c005809b17b6019c9a7908e81f33744005800f2b56367c6298bdd1849026e39b89ba80fb02cc23e80370016209c03e809b123603e445d8fe3205a2f6c681409b80fa03f401b80b30092002c007809b174e61c409d8ba708fa199c5818ee701af3c94607409b8016003c024803701fa02cc3ff807d2206334c0ca80df16462c9c7298ad328a624a446a8cd30c5211f406b87b50136315206bc391194e552c333802f01ae2d4c07080a281371ed489a8ca5013631ea0caccd330e104ee6528ca72ce2302a06fcaa3215e314a03ec825220600dc059847d19a6037c47b873f0e7a1fa4198807d07d24bccc3f40df806e334c05980490276037c0c7cf93187e04f67928c4081bf04ec01b8cd30c521ffc07e804910d6002c00787d106b6247418e8e0508ce037c4ad869d117604f40cc818f1646394c4948391071203848798194833303f401b8cd3009261c20cacc8b1e4a398a0c7c0070946251a09ec467063a24748c698ce827700dc3ff80fd016621ac005800f12361f143d284fd0276464c4cc869d20f6334c31484a3027a43acc85413d800e2aac6e889471d1d04ee435891b208502ce05980fd806e21ac20d899b104604f477989cd0276108c07e8db28277266c09e8ef30276208c01b841b10d6002c0be842b05520a8c3fc93710e7a3acc9c6413d9046266c01b886b11d2239c31b8d128277208c4cd8037083621aca2690ff25ae23fc92e80fd88d215fc9b740f992364c9a059c13b01f200dc0248c6918c2189c7928c6b0af2246c39b813b01f23184313800b0bde02cc8298c71009231a45aa80070c5221ac0078c6301fa1ffc40e83210a7e18f455e8ff514f626fa059c00b027603e4829803718e2012463480b3077e001c435800f165631ac48d87370af2318c2f18c6101fa1ffc40d83210a7e18f455e8a411fea2c9c24b894a81fb318c6388481155650ec27e908e81f302cc024803710d6) (ReplayFast.packedGroup 6 0x1ed463445518396125c388454f89fa3f4a21fcf2518d50a2e34f843e80a70adc145404f8d62014a026c04f009910ae75c842a881b18a420643d380c60f4a1bcc99b17210dd61ba83788003200c000454d910a2a922a4c3ad0f350a364cf828c8a87018cbea45418c6a1b5229fc6350d3114ce31a8694803318d400c41518c6a0542296c6350ac1003e32f800e8a471964007451f8cb6003a0a6c14d001d08d611a800e8a3b191c00744e78d1a003a272c64f001d04fe09f800e828b0514007414b8296003a271c651001d136e326800e89a3192c00744af8d16003a255c6c3001d128e35f800e892f1a2400744918d0e003a245c685001d12262ae800e8907153c00744778abe003a234c557001d0d0e1a1800e88b3250c00390fa8893250c003894a8887250c0038ed4887f199430d428b851617aa029c5e3126901360268052886324f421f4297887a0a5a215c8ff21510b1e1cb82c6884f24e45604033895600ca20ec90f10c5106e4888ece883326847bb441592664582209d5ad1a9900fe3e3803e881b3354bfb43fd92863bba1fdce5b1fcd0fbe31486bc8167486c05943df92661eba135c93904d50f6e2ee8ac287b311745cc41e9935a07a21a5c3bf172d01ce48f807286930d2c1a443d79222289a1eac5e3139d0f4e15896fc87a318a428e43cf91fa61ea1e6c913122d00b6669802c879318a482743c591ce1d621dec7cb1aad002e00586cc872715bc71f437986f22ec21c7c9a314d1030e01280c2870b037451b43838f92110a1bfcae907910df649c876a86ef0eb43ef437192223f1a0b2c02502c90d3618e83d68337091c0cd4341877248f2030c7c300c103be3e680ee80b71f1c02d433d92722c3a014c02912310ce631490e6866311649a0432d875a0f32058c2530161012e4e8804a864f1f0c516432391fe1522190c90109a10c4e3e3909085fb1f1c52442d593462aa2169c3ab06790ae64898ed8856b0e4c76e4003804e000a159c3a9206d0a961d58382851b10849be428980ae4e3a142c7bf054901b64d5806c84f32674942425590e6410a129c7c71ec509361d58d9c849315f426d421991fe0862123c9a3259509163e6920084870ed4585423f91fe4ec20a9c7bf02a508e63e798cc84671cd49cc422180ce598a108c73725a5043671a810c83f723f47da41f787720ff20fac8fd1c7107ce4ce881e83e3266c3af41e3806e41d20edc8ff084d074639782fc837b23f420c419d833a453a0d5c4f52489065e637816d2a96249c674416d983a0e8c601803119b60e440a4c0450c62206403e408ba0c207c203ec231008a06aa018ccdb072201f41d083a3180600c4635808b027701143e3816c8117336c03e83a1006231ac11883a3180618a41c8907b03e221c48308c630af256f49b690e1027605240e840778cba003a018ccd32982336c03e83a10746300c045822d045200c407992f92b9a141c6698045032e172c29b84f50a5900c603e83a119a6065c03b807d0742336c1d18c0318c60114630808b045215e46698c670c52172c0de800703a219dc01884e90a6e13f48f68e4f15560cd44e5403180fa0e8463381d10cee001c631857919a60e8c6018629243a514c8448a9f00621e0c6d189732b7906f61d083a318060e44042804523de31842bc8c6319a63c94a298c6908ee0df447e84f509f2399c06e8d57071204cc06888f1147501de0458cdb045a01dc03e83a119a6065c66d808b045201f41d083a318060e446698f2528a631a43cb81bc829310cc23281e2811701f41d08cdb0746300c2bc8c630c520e440ed98cd02920e14219808b057600ecade813b08ca001c0e881e3978a312a045c39119b601f41d083a3180605241c281db008a334c04291ef011611dca29408b80fa0e84045414983b66334022825d19a603cc97c85cb0a5a011410595cd0a0e05220edccd3032f33a4637407d99b60e4460e8c25074a2ff4669819702ee01140d5807d2a9506ae0a087c7279e05b4bdc8ae2832f336c118954b183a0e945fe8cd300fb01f452c417782ee552c1d083a517fa01f46168f67183d05de66d83a1074a2ff4079839102824f3a0b5c661001d04ee6698cdb07220e841d18c0301e604ec635823120f61f1440a93cf28520e1427e88f92b7a10cc0d181ab07a2637c007413b99b60e841d18c0319a60e44630852d01e65204078879712f208a41c2413389ea0344859410d93360432078c7cf01e2334c0de852c81e31f3cc66804510321754ba489a7027600ea03eccdb0f9e6334022954b072204cc078807d10321754ba489a7238204ee2da85b3118a4564c3a870f10463ac203ecc1d0722336c099954b01e205acade8c251726443c610817701362d24314807d183e30ac2ed90a71c06416c59880e1014a394c8f6813b28a505de6108c25221e2e4c60e80450f9e18a460d81e3127610e45988b351ca62b4c60f8a27230213f4070853b124a16ec849416b8f9e6334022891d133641cc511810d906e2f32078cc1d0f9e336c1c886190c62043461880f1013504366108c1f0bb630743188c2507ea18645a48101112a18a466d835b072225bc0868c2b26b6429c701905b1caa2cc459a80e1014a3fd47298ad323da514c04d8f25036a13fc09d8c1b061e1d8438489ff13e603ac06686a90362180433a8e3e827723f441984ff05fe)) (q (ReplayFast.packedGroup 6 0x3d1c84487b1153e36a427e8e4d159a460478d86e501c206bc2dd8045216614dc2e289a905f64c6c57945c58986011466d839124e63d843db85a1175e31022d5c145001d13c6aae92730c423d9ca2987b92ab613c4c578c2889e31b5c96a85bb0986011401883910c422ebc2d585a109e116ae31086d70c520384a2d85c5072e2efc2d545c5a8b6038488785aba302394c56793250dca0d0c331800e8b43011427a851301dd13c63e680451b621cbc36b84f111d623c451e974d010a16ac59f44f1808a2ebc3e68db10e5e1b5c96a85bb048a176c677851300d216142e2803b09e2070c6d48125159a3644992800e8aeb01145d78db10bb60404122847d09d236ac39787430dae35fc8c091ed01c213f429b85bb25aa06145678ff509e202146d385ab167e01a44788cef0a2513c636b92d50076175c0e185851d7e049447580c11b2217fc332800e830b15d437286eb09e219e40c287928807178c49c86210c522e8c79f841b0b423794201464d974e1932328c0071ba2118c4a38c2e8c9f514c672864da9d2303c1d18ce91825192e1d18cfc8c8f1c1c1f146458e4e2a6a2f6c4910bd9190e0a6851e8c7f269c1788efc80ab0eb402a463b8916125c03446378a7616d492b4635838e4182199c9ad0665188e4d684ab038e50fa30fc5cd09461c5230dc14b09560f8c47c851e85db12443ae40039d96177449e8b2f06d22cc45238805100e0c0466c8ab11f520ffc061800306750a7e14f82ed2345185e685803a8c17175478145f58f9626b417d81c71c3e420a26ec4dd23c517c631e91e90dcd17be27a811f0a27072428945ed8686148a288c7c10e5e21d476d822f05e21ea446488e70a221dc22f5c2f705d516e639991148b671cd481145af8e5e1f04bcf45a589ce16922d6c2e719b5169625780688b374784b3687ee8b2f23fc20b8ddd2e220eac1a9459592ce25942578db28b0726a4390457d8a4655a4007400d99a6235402087ff123a003465b8ca511fe04344cd8d851dc2273463d8c6924ba3b9c2c28c0d0af752043d888c510ee48342b9c2bb1a8d003666980410c5215cca2987ff0fb21ec43da874d197e329c196804511fe266c770800d0d3e161463e8663224a14da2b9c19b28e21ed46358c0f074a230a2b4c8ff1d31159e4d08f008abb26742ae454f9336374a07cc73b0e720c541d695cd279d037606e80f90a1200bc07c891b01ba1ce42a787ab0462336c1088c2d19f2309c4948619035656b22a7c7c701f1084607c80dd123621c43e2982681bb03e448d854f184a0374616808f18362684438802f183a1f0c2ea84190ada23144668c2f19b630643ff82e11ab9037606e8c2701f200bc60f85671b8d048648d82110241159e3e0839113be336a2aec91b0ef62652049c7bf0e5e024a06eccf901f200bc1c88cdb01ba094c7d740bd90f6246c4ce8907017a4aca2a7c02f0dae141601898f081d716542f18505150a2a245468a0701d6179c320863f127a159c2a5454d806224a2266c6291d490e3e67c8c2c81f330a407c9363184d03e6614935d01f20e3c2668c1f005e30bcad58c1d006e30ac39287d9127a18a421490190dde07e45fe44cd871e268447e883303f648c41548efc871f00bc1c740f9a6ba03e401789d1071f00c4c6e40f9a6ba00dc01780f923850c6e18d8b4323cd0556a408c20826b19b42ee8dd114ee34b2091c7cd0ee100be0aa8b9302aa30941c78c2d0aba18a43ec892919d2514c1c884c318521ec4c528045175e1cbc61083f5183e19942648123185624f40174123923602d443d81c326921e9485984fd024500be0aa855d071e30946168ce91852514c3d898a51252130c02284c912de261460f83f518420e446d8872f123602c45d7824518320e7423e87d918562edc017813518351326397854d09ea054c96a85d71d7e23ac6774135808a1b4431184f901d3369c01d402f8cca18a4074872b0e5a133409a80e70c82132401744cd8cca2d24384876113e62a142668da914ee3c5c7f080cc899b2aac566943b0bb21332074c3090cca18a455889eb0c9227b45558acd153e03a455e8fe126e90e3e0aa98dd071e268c2ae839109860bec02287cf1d3646f47a088c1055a12da1c7c1550f9215a44778cd3071e153c49445698f9215740aa8569172624a4261857305f621e436745738f92268c1c882fb1ac23a6c86f8833118237ca2b4c7c91346055448d887104aa308460f88c10df6153c4cb455d82aa15746168cd328a624a43d8854f02aa157416a8c2c82ab02440aa45619bc2130a0aac1550d8e33922afd34900750bbe4d2845f05de155a2aeccd3112a514c49487b119ca62941c889de8aaf0e4494484c28a9f00c42cd83911346153c26182fb14ce2df22a7c9a308ba153c089819f1bbd153e48e845d134621dc4c9446386520e8cb4f8005182910a62ee926f252108de181972e82db1f0c18a891f07160e1c9ca8375034e23a47a7803b06a6118c89c816d1072531a0cbc91f0e7608dc6cc416d8756500c83d89df22720dd49bd88e900d22124214840681e3318c0188cdb02da31ac60e83a31806065c2a7862907221f3c0228fd30c62175429e92570b6a141c84380f130ea13a40fc8c730aba155c4938c610f3e42222abc631008a155c29e455d9806175431880450f9e14f43588557924e1544034945309f2) (ReplayFast.packedGroup 6 0x70e01f839701ba4d6c4fb8c31098618a40778cdb072207a49398ecb16623fd47ae8e53008a1f3415888df0e4a30a46d88baf184200ec447861d03860bbc070934906de142410e8e2e85df30843e6907d216630941fa80c10aea1802158c62913da176c92141e981ba30c431487ff05f620cc6178eaf2fa22cbc33b8dd1184a25241f592e0827b125c30d4133910e6122077c03f027a03ba08bc2f505625912077c0ef02ae07a4939803f073a0e5c08b94eb0b221ffc66d847d2aba189c0998829000e30bc33b8f91163a2c9c6d18ad3089640ac3ca910f0dcd04ce08b84c319b603bcaae86270f9a01140e481e924e600fc1cb94eb072227dc6748c290a162ebc610924b09e20384099853681df07a4939803f072e130ca758cdb1baa498461789f7000230a43e08045048a03bc6d38068822f0e4466d803f072e309426181cf022e27dc93082e9808a1f342e4863120e2432c8744117aaba00fc1cb8cdb184a2c8461784c329d607a493986290fa25e2c17482ef00d25eec2e3811685df130c1228cda85d31a74251866d21ad0b6e2128b4a83d31ffc01f87cb1066210c41a813d05b6336c17d803f0722130c1cb81e918490b6e0038cdb05f600fc2618397185e336c0e494eb007e0e4461082db165e37447c8955c85b7382c739843318364e9425a413d872e0372097c9a305f64c043ab8a4c825b18ec1a180fd8912128c291409988d2148a024c12d19f61c4a01fc0fd098604bc04c8c41177e490c66987c7007e0fac09e9273187a0124a758c19074618a466d847d0e860914397955d04be001c6238aad1d2e3dfc7bd89c32e8a216442b81870f29097e212811e813304f404c927281d3198c291403f99b6130c01f81c9038601141c880fd048a1f34077806901d2097a01fc13d24e6130c097803f3052310212fc13d09390266261812f305100fe04c813d0092130c0978c3d008a336c1c887c7248603f412280ef0e5e2ebc0348da7023e13c44d7803f097103f6261812f19a604f4939804901f9026609e9273098604bc61e80492aba189c04c80fda5ce556a04cc4c3025e30f466d955d0c4e04f4939804507221f3468d80fd0e06130c66d955d027a49cc0978c3d009253ac02283910e5e2ebc92184f102a60344289809901c24d24925803b13ee50340f5c4890fe903f6261812f187a5574313813d24e601141c887ff19d231045d784c3025e30f466d955d0c4e04f4022862924862efcb3384f102a60344289809901c2516c308817f1556139c6e880fc827b130c09780451832336c1c882fb0f9e01ac13081eb027a097c421876d03920b6c45f8b4b2df222f4532805a85b7130c097813d18320e4466d825f10661ffc07e8b231ca6210c0e4955d19a618a40bc90b301c252649218bbf0c21097e122823b0f9e01ac02282fb04c207ac6698c3d1ac223244d485bb0b9617446238aad00b601a4b7c81c9096a103c6198bbf23e104f666d84c304760e4409787cf008a0bec669955b027a3d0211dc06b0f9e0bec16d86cf10e6016a09ec0450f9e61d42e5805b027901e63e782fb010e172c85186ce8093130c0228cdb0722012417d87cf00d6268c5338e9b04c2448486f807903d64c046f988332fb50126261812f19a6130c66d80490392070c9398045072234c4aad82450f9a03bc03494530f6e3104074cdb101d10126939812f187a1f6466d8099009255747b68f670f623d84620824515ea1cbc0bd811e80931f640978099008a30f43ec8c470cce001c0609273183255746c885dd0c4e17fc6988ff52ab62c8c3e68f671f2e252c6208c3307d602c42648048813304bc61e8c19072241c4859861901c255749218bbf0cca13342af8aab000e311c6d48dd101323c5a097c04519b60e440e7863104be04bc2eb85cf015208ec62489a50aae12e417a8179274a10ba11dc96f0476158466d83910bae097c2e780a90c6201140e7812f1d2a490c17482ef2f921f340d5825d04162e2a177c0450c623a540e7930b0352516c070812f0f8e3d3c3d482a70f561104426806911e20cf40bd851e85d30114318839119b6073c98592430ac249cc12f851904ba5574a408f610f6e082c620850905d108ee66d839104be172431881cf05de14e429f8473047514e60228cdb0c62097c2e48391039e1584177803b0b8a1f1c115853905d213d422096ac8b8b158424ec49d24e50bbe022865484bf130c2b085d7008a336c31881cf07220bbca75825f0b8a1956041930a8b8b01143188e95039e33ec3188045039e04bc2e2811702f614fc7a6823a8a7f18c40e7804504561424174930a84bf18c402281cf025e3a5412f8c410f8e0a9c29e930b0ca62e940bd85890a7e18ea177c4c319b60bbc8f3935884bf18c402281cf025e097c17a86532a821f34912853b04ba14f4034820b09aa0342329c9ab20721c6212fc25f097a1f344d595408baf18c41c8804519b6073c74a81a7261517163188045022e14ec29a817b0f9a006c71645618986336c2b0961b1fa60d8c035455fa982130c66d83910abe13c417d806b0b9617448de805b1b6607acb7c84948abf171427484c30c52557466d83910bae49cc022853709fa47b47278e5301822b3c78d94531ece06bc7b08c412166142c6d88baf02a6157a2ebc9a905f62bcc41c8e1d1b662d2a2e2c4c30c52557466d83912902))) (q (q (ReplayFast.packedGroup 6 0x330a2bac91b1336374c7db8ef92475155e2ab8c628ac3319c72c8c3c8aab1cf42aa87f48abf11a400782c38586052c58445579cb230e22a9c0f1074a5a0209dc3b3027514fe3d883b3032d133e0a28dd48113133c04493ac8a730e84078451981c2071409344f1b0b6531450287b9226d11be008892883ab24741c4838b08de0754120812489df0c4c66b44cf9996022464844c99cb632d462d8cc31826311464883090e3e2eea259cba312e61a8c644449d8f6a32e21bfc00f22e2147a00cc27309660dfc00c43ef87de127463144c38dca054634f86a31929020e00e925102a2020c87e837e87df24e435883ee893b323c61c8c91087a3b2a23acdcb01123222239ccb908973c94660425d887e31a212bc25d04ae1f3c021431f84520c7a1e3c57907362efa1e0c765145d0e7e47c88f104523aea19dc30106750e5e008895486df1224291435f92025c9a12cc7cf04b10c36b8f857d069d0c2e23487fa85b719b47cf42c3828a0adc84d814c833300142228b2f03310ade23b873d0fe90ac6002934c852723dc39e814d07cd09a64d5829326462f84940423b84ee556438384e51cd9082e2f492290e4d07ae105822b073d0766acd8beb00760d0c0dcc4ab0a4504b6244854317d604b202cd2b50e6e01643fa848908ee11a4383803b274a07820d5c73710fa07aa068c69d0a4500fe0ec87f4802300fc1cb81b90022130c66d839100f230840688c2502b26294a40955c81a3557401f8397098606e46108621221e336c008807924e61f1c06e8c3101a230bc0038b490c52040423e83910bb619dc698893f0812556c7a38e530ae905660e78631035501e602d808500f1034666d84c3002206e401f839701a230b411d858281a3225401f839719b6130c008815907d60a4c612955d1eda09a40684293935659144b582f5207106e601f839703723394943955c837300fc1cb8c2902b20fac00884c319b60e4417d81b90f621ed4aad8045047609143678d1b119207242e8806884bf1fd4c0781d988d201a20dcd4530ac25b5a0bfc23b05f1056601f83970022130c66d955d02b249cc0dc8c2f04d24a1c068c4c3008a00fc1cb80dd1862004466d83910f62248c67298a503b223f43978245175e097c0e48c21147a13d42d080d101c2516c19e84e702fd09a606e8c31234a469c3e387371842520430e98a51132482c47e824504be048c61283f512da13a43318aa10dc9076601f83970986336c67298a50e5e091408f41b9807e0e5c0dc8c2502b2130c66d81cf007e0e5caae83910c623084a408ce5035662920dcc03f072e0374618892f02b249ccaae86290986336c1c886d70c4e19dc698894b2ab62c8c7fa8e5328a61ec46728c2107ea15d490e4159aaba00fc1cb80dd186218a400884c30202336c23e839105f609a49708c250c4e07640038c2f0cee252c58e8b271b462b4ca2991890f62056460d81b9096a06bc37685bb047623220dcccdb0022130c383845500f105664a58b1d1b4640ac5938ad314ba11141848ec717e60f1c42682c311921ab42dd8a190dda05640dc41d985f64b8461280dd186226a4b3a8495097e198c1e081af08ea16540ec8c1a84d3557401f839719b61584612862704d230bc6d994c119b626a417d8e2284d3557401f83970ac2309431380dd1862336c17d8629002224bc33b894b163a2c9c6d18ad328a61ec41fa80ef92e63d2437240118986336c1c880ef00220bec0e141e98cda187a0efc2fb1c3a26a416d41c3808a1f3c7a082af04c101260e789ab242a25740244053839e014c420413d96023a32019c71d10a64522008c0ef2ab600fc66d8391072e49cc06e8011268e00cc66992e6806701140e7863120fa4c2cb6f81a90066015c38296f480671f1c38987110066173c382884a802303bc01f8397314a03749398cdb027a27dc8d2935b2352004461281cf0c62014e4d58117108a161c3294011807e0e5c06e8c31169218a4077955b0ffe1b5c0e183bf00220fd47a1401196622cbc5998ff114ee2bb47e68f0f1a763db47998d331142227c40984c5052613bc15b81df0b7a29e4029801083872d243149019183611148b6927b2bfa2cc45978b330b7a16fc7f889ed14ee2bb47e68f0f1eda133c69988a11ab213bc1348052827b00fc1cb80ef314a336c1c8882f2aba04f47b68c24827b48541e080a881df00fc1cb80dd186204f40e18821234e336c261926101de0e440f487c1008a18c46d88baf2e9a00ec0a993490a2507a666d84c303920e440d5c04520e2154c5d78b8b0a1206aa0e1c13d007e0e5c06e8c31098603bc66d91a500b62ae209ed55d007e0e5c06e8c31098603bc3ff8cdb0722070c410882b24c220a493981c9185e01143e68c210c3a07a42198365088a0cf460d93a50972346c4d7813d007507a6610861d008a037461886292fa22bec3318677184a33a4318907d18524c2ca2d81a9175e0d0c28f41c3807e0e5c5a480dd1862130c31487ff19b60e444fb935b056207a40e1927311c2238c1b0830b061a0d7c7658fe91662394c76681a11f92308430e861285631f3415842ef9086072420788be856300fc1cb80dd1862111460d84c301de336c1c882ef0562490a177c04505f6210c02d86cf0392103c68d42b199b6130c1228045007e0e5c06e8c3106ca27dc939924b184a18c49128b21108d) (ReplayFast.packedGroup 6 0x22d40a7804d9902313461b8cfd061231f43df8205232e307c0fe83ed1df639d46fd8a431136368c0964043800600cc026804300c50136019882911fa0132031c82911fa320467e8c7d009b1efc51e84f913cd000eac780330dae000c10188b51cb618a4026814f19fa01c403183d080e31d0c5988b2f148e3d7452f89290df656b47eb843503ee3082031c8b50c5201340a788512a51013672d8c7f1902518c6268ecb19fa2cc40268f5d03ee5cc2001c20300063f0c021c01d19fa1bca00ec6fb1919000e01981bd0c521b5c3be87bf0de600741f7893916622ccc5238f5d1f9a24a430c95ad088201141a0843d244a01c49cf804d0df6323c610800305725a2c10e80e100c6010c86586fd0a82054c1928f5280c723f44b685af2071010e6ea89570396049c38880c10b760cec77288a2803b007449b952a803b00cc3df872f003a1bcc3be86290dae01c4026893109221cbc3df88fd087a34045988a471eba1bbc37d8929180e308430c804505725a2c912821d01c20f3c03181450396049c060833b03fa3aa412d84f5008622bc1ac404d96b231fc63a8c1f186e0c0421e8e5f1a022cc45978b371eba17944e98abb2d1624a4073860706d229f43938a1b009901c6a318851234a323c1658c42803b124418b84170432133c1768ddd0a2a59b441e8df1115200742b18076806700cc03840838e6e247c3e3823102823662026c2e308764a6c5494033815a18a404182af09e200cc63d8c8b29021bbc37d867119ad00ce1118cd704c600cc6278c8d1e2633f4598839107420e941cd8ff11d9a30846038c391c223f7ca2988ff008a0cb427e821d0b9e20bc3ce84e91a2a09244c594ed04ae05a406940338c36253c2588b3116663fc47668fcd19f25204a2983a1189a271c63e98512b5a307c0d087892b1a0cb402684fd0c1218142e780330f3a0c3c18884e90e124a0c3aa44b1a9025832111c223192231d43dc8cf90dde4d841c88c07029230e2157c083055e31ec64596f719621cdc6588c69109a4d7c6b58c3e855f12c41578c6e896312c466b93b3290246e2258c84d01061cdc1118c9119f20e6c9af8c388447088c7fb87b90cb9088ec81948104450ffe694803f00ce58aa111ccf9074a0e6c602813b186d07961ff8dad252902b627884b1015a171c05684b10ce6197a0ecc1e5044502b625880ad0cbe020c47f81d916623fc42b88c8b29021bec3d88cd707361a3c7b045718dde105c18b88ff0f72520467c93610722301c61c8351029225142b841d983b224e418b862912ea10cc21e91011e2a40e432144b18cbe31ec2588c7518f63fdc056865f010623fc18b841703b219845d1871d166225547f883910ae20d42056c65f015a17a433985c78b8e322a339c7b9290233e41d08c208bd331ec258c5e9183d02b632f8853010623fc18b8417096219843398c8b1962187439b80ad12ae514c3d8868f2d36616a339c65f10a6198404188ff09621ee433980ad0e6e520464646738f72105c18b895729021bbcb4d8c068cc3197c7fb8c7b18ea31f467c938b26c20e446028149186d076620b88ff09220bb40ec8db50fca05148f0465f99223204482865d19ad076620b831711fe12441768db5106205140ec966d1ea6194e251803a89e744dc494408389e601c431480830cbe335c27895ed19ae5ad466b8a4b04c63d644008955074a194c3308b3116663fc47668fcd1e1e5204a29889f09d232342dd8dfd0f3919865258e5b2f9a3c4cae195a3189d194e4008a4b19ae58346268c7d0ca649046028b31087201141968ff12a2e173c7a58ffa8cbf197c3308ff70f7231a464586fb0dde19c61cd8c0d02763d82330c95509e24d841d28661290230e409d8c068cc3194c09d8c048cbf3204648865d8df6196e637839114ae0e940a48c128cb314e473746578e3e34ea041c08309e5195609d95ac89e713cc6488c8b184217a63dc85d689e713cc2f48c7b0b8f171c61345e98f7252042f444f3a3d63202065c5391251020e04180cb0eba40e466b8417062e23fc4aa839104260d42131c9051901032e038808319ae52f466b8f59082e0c5c47f80cb04c6322c6469361187225541c883a506a2301c2b8832d1e4a2b5c2e7858b0f3a360458d42639496335c7ac865508664bfc1319481082e23fc63f8c7b0ca624dc69995bb09e62bba32accd729023d6420b88ff18f6194ca9f95bb166213ce7f885708197320465a8c911e6e32f2041c0cb0eba40e420b831711fe1f1c109868f06a233741dc8b648033105c18b88ff207212449c180190106034c2e244f198de31a4157c9271a61032e20b88ff0f8e1a3c27887c7062e0ee4667804506a2510c2cd82af01a61eb428484f30195194e7fb9762815b0c5c20b875d0cfa02b2321c31d11fe105c2cb8d191b690dce255803a825b3c4c4ba8939025a0dca310c73110520adc01f8343046a147a30dc93b06e513b62ee84ed240900fe694803e83b312440ec846908ee4e7c034854f0bdb05148ba41d99a8617b2096c731105223f409684910c260764234939e81ab03544334613892225b22f4cc1f0baf14e44aa45c78a721bea267c4cf05d91716b2f971124a1153e1a1864284a7153c12985748b7f293c6fa8dc113ad16f648d9193110a262221ac629189e30e41f68efb086a620482a4381860a0e022c1cc5b31f2)) (q (ReplayFast.packedGroup 6 0x616c1c88031074257443d88c39169a599c02289370e3e6214a2183d1116a30cc1e483d716622cd47fa8e5313da2b4c8888311061e06d47e4815b1fd2202c3a686391f5a18020adc02b10be218407f81b103160f2c0ad43d191fe4f4c20b83170a2a12bc3d683528613000c1b48309186d0f3e176892886d30e6cc78435980064ae41a0c003061318a40788ced05db0e441248030823b0474652416f82de1a8c00190ee807b31a401e8c6a857b0864136c6271e4a55b46204219aada30fa0b7c2190d4e000c6698c8b02de3c94a35416f8d4e31d4001816f0d4e31d4001857901e255b47d08bbf07220926118816c8433000c6528cd30232000c6448c79043200c437d42198006334c07888ff044624a410c8391078e256489c4223847e51342d2421999a618a4a2987b1080e0f1c6764099895e02620decf6d2ada3d820dcce7f16b905be0188fa0825b55b462240f1800603c40a7812d18c231bc7b38c6a825b000c078814f025a06e40de8ce10f6e55b47d0816f188106f600194708373000c0a78ee71902304c7d085ad02df02b4018414f995660a4653412d81e2000ca19412398c2189c63340f181e21cbc0018cd328a624a43d88031170a493c41e8b8881e3000c05bccd32d763e8c669945312521bbc1cd8f61027630343dc8c128113105c87f40038006022405b812301e204b430e8eb91046269c6108539044503c600180b701e23ae4096816f000602dc096814e82bb570c62b8c29122a340415e965c829f03c475c825a825b000c044907b016d048e0788eb9183e14e463d907b1cde31f2078c823134e057409140b781e2321400189a7025a20cc09185dd04da317c72d8cc718e618a405b80f518620fb40a78cc10e4a27ac52187cb04323b4a0a7c003037a04b60788c8528aa03c465c812d198231cc0448003029e37041d28377182d053eade8dc0825b03c404490b5000503c600180f104da269c41981bd1d723bf417b82f10baa24b481c889312d616dcb1f901a824712446f140f18c52000c0968f59024609240a78c6118da31a46358c4b0bba1ed475c8c1d01e244bc570892b111218ac0dc42e38f6a216c49c86290d620f5428084ff1b820e444e280e116da1924729830f06222cc4568414f8492048c09682ed029e0b8c7ac85dd127218a41848b3113da5204b2d42ed825a022400182ed0dde0ddcad680d718190c261fd86b1191e313cab08c8c85db31ec63e87b512aa0e941bb8c04849304b40018eb90492000c96c88e71d72022418e8123025a053c17683910aa614e4aa58fd31856308427e861d0d6212a2176c12d00063ae40a78e2905c7096c168c61d0597322c3da8c8c8573177433795a08247000c75c812d024609266348c6b01e2249c6e041238246000c75c812d112a092412d95ad0c3a3f4c6458c8f189e323427e8439055b1ed4a8b425b9252026caa542499cb618a46268c1f2dc610e40af960c8247000c091808882df31a463580f11b81048e24889a7063a09244b5939f0ba64b64475812302de128c31f803a829f31ec63e8659183d04b60018089029e0ab472d8629016e04b46308c6d18d2307462580f118c6249c2ee871f06061ac43a79013019206e627e825a825b053c156812d0dae0ae40dc843925910ae61c882a38292154a0dcc5dd1cb618a437d8c212306596c62783ed225e48b44f68a6f165e2984b2e848f1e2637bca7d82bd0175053e4d382ad1d7212441518491123e1f14118814f11d223ac93f87ab20c213740dc414f8f8a17540a742ada5b23ae418e82af11d20ab2157c3910aa64f3c079808a855b49fc118906108ca43845b2412d983e14e40964249a5b223ac09184911c3a257c0a2966d0ca6147a0aeceb91046269c47e826d0e6236546f1815d2066092481c415d934e3bcc0ae8f04854740cc236425b9fa6300a0f6cdbd184d022600189a703da208c75c808911fa09b43988d951bc640cc81c84910546092615691db0ff6343429642239252255430c95ad0f6217540228637118908662ea892d008a18c431b41ed800608640f6820284333ae400841ed83da000c044826d1cb622d441989a70baa1f2449688cf109a4c4c17082d107a200ec59b85b713a624a430c892709263f120f6c003011206f641988fd134e1ef43978f0d1f7d06861c892ef0021054e64a85a71981022605b801102a60224c28416f8e1e1c54b0b851e82d331fc38f8c7a82a7000c05b8011025b24a43e185d5134e1864ad6812d008a3f4c830853d0a12231441c84fa829f269c248896912ca38740ba861f0e2a12ac73e412d8f86175430c95ad008a3f4c0e2853d0a1238b438c41238922039e0a584ab0a3d02de75c80028113255437d89e1003901361cd8c488067275460b40038066000c026808900e202b63e6852f042e0d7c0bc97331baa11ea044c3910f7e277a038c53926b9018e2988b1e809b000c026814f12521954298404d963e010e32a8928800700cc001801103ee4f02001c203008622d400186290066186c0448929124e01340318cfd00e10226021861b071a22d401980030e6220a447e83d10792213434e87f50fee02b404487bf232e4de426b8bd3010e14b2056c73110521fdc3fa88fd0922184c2348489054601a4310812302ea05bcab881ed0a3e06b48cb88f1016e1494294855080c700cc31480030086) (q (ReplayFast.packedGroup 6 0x3c40018039237e390483d8472807323fc0c180f1007a208c001803918c2319c0918f6d12521ec409b8c690e6208143b88b850eba162402a4137a4a641ec63540398006334c0b98183007200f43e880f1112a069406a8e41041903562ee89390c521a8c33280d508723b445968177165e15bc53b863d098a164c2a58d2f0b85035633286a30bba24e406a8b31165e2cd47fa8a7715a606d42ff85fd0c7a48d435286e5098a2a4409b40d58cca1a8c2ee89390c520df46e58f3f12e6056c24280d50b3a17c2106c00301e200f40c1827119490696720907b30e5060e0c180030345060e078803d1c8200e4078803d1046000c0d1818320fe18a486a98f1034a081ea1b839b02450696c788e270bba06946338c69186a1a8c0bb94530e8a36220d2c5dd12820e6c61e8c3f24a61a8c3328ed118822cbc434873714ee474431e41a3802263c20c1c00303460c5c078803d104602243ae841711fe00e4001817307224f0466e83530ad6082429980d30afe1cf42aa8d0510de22dc3b44173800663c204dcca50f6a329a01cc0f1007a00e404d825d02e6000c282409b81e200f401c809b02e6000c0188183024624a20c1c0f1007a208c01c809b02e6000c0d287cb232e081c47e85b306860854398877109ea4b441de823504b61a7445a820d190a32bc8df8182841b00c444a893b0672057cc6e4207841a14445e941a58006068e6198c4b189a55b462941738f92081204dc0f1007a208c133803d01e2208c161939f22ea0d0c04d81731be209f414994a282e74e7c1f183e511da09dc124896c8137208c161939f04b605ac13b8477040d00e601e80f1000605cc01c8c69024641ec21f4039807a000c04d8c85007232ba04dc0f1007a05cc12e8003013610e4ab297350a9a097421c973505423fba04dc26b04ea189c136809b04da09ac13a862701e200f40b9825d10463e841d28f25181a0cb403384af08d2068ca2987b1047201149ed82a516120d0c0d2800e84db09ac13a86270006153413582750c4e03c401e817304ba18a441180030542315c49d892907220e94607832d00ce11a40d1869d28a625dc3d88b3104720114729834520620a940708e6726ed068e23484af104609b404c8077161223c40d18d46854323fc41188690e6e2e743fa84e309a209b213ac17300063294669800301e200f4138d07b023109b6b158065013223d41ff426b81e200f40b9800318f641ec0cb425d90460b0c12e8267895e11a42af8beb0685097658b831d273e45d41f183e70686119413b803b00d2122427385aa84b7026428f824989ce01a20b9c00319a6000c2a6817304ba000c0b9985125be09247928218849309b4658417391fe03c401e8823000621a439b81ab24f20adc3fb846924364974b1584e70a3a139401f825f04ea0a84138838d06ae00ec0698b8b02e606b20dac6751d3d06c663c8c6128a61ec44948ee700622c4c602415b8cca1a8c49c86291b9609ac1be8a1102b62b3437384851251056e2ee8da902b505de2ee8dcb0cca363a01ec00319a6000c01e854c82df319c631974118d500f601e80ad000605dcace816f007a060e7d085ad30b505de01e80030a9a03c441981d082df3184001803d0a9a31e477381f71809029690d80d306a900f60788003007a31cc6428caf1972189cab68f25189242d4660407d89fe220c393826710ba2a3c783403d8c5203c444a800302de00f449c807d16aa31846338c6d18d21bdc2ee92530c4e3db438f8c6b12520e4401888ff014a372c5988b2f166a0f6c7fa89ed14ee2bb456985fd09da5c3c91a863d0dca1b9c3a684170a8a170c0c18c4b152e113421840a5925218a42199403186a0d941ae864918c501f601e893902de18a40788895000601f46528c7b196619943138fa10bba05dc5988b2f166a3fd453b8ad30bfa18f437284c50a8a0e4a03ec0f1000601f40528ca924a63e8465d839100620924ae840a5800603c40b7803d127201f437785dd0c52225438f80a50cca189c7d083a102ee2cc45978b3507b63fd44f68a7715a617fc276863d0dca027c2a285c3019a27ec54e41778cca177449c897312ee0df481f885f090a109c3738a11159e2b347fa815b94ee17fc09b9234814b1c7c00180f102de00f449c807d0dde1774314811d1816029459889ed05fe0da461e891f19a608c41d9838b070e3e6464440a580060d042b0407d98f206c47738369180a30dc1d98cd3046201f4494816d02ed00f6001815b014a318401e8c66814b056c7ac816f0c5203c400181b1057a1bbc08e86271f423db412d839107421ec417687b516ce32cc6068937214e322c1968b31166a176c7018565107212bc7fa8e5313da2b4c3ae91ed014a06d462a84ff061e00a4384975f0c010bb647f80f1000632ec6078937065a01146468839095e1744152875d12da0d0cae183fb07ae2cc427e8e530a6e0d1468a837f01c215f433490b2857b06c415e811c836331ec0cbcb2b18f9056e078800302b631846338627079e056c6348c6d0e3e000c6338c610c4e05bc0788c3530b624a43e183910062011463198852886176c1e88d891895056e00183590612056c10c891f1dce3e847b68c0d072200c43d880f911fe0c5447d81970685056e184835902de03c4001815b05da3e820adc6270efa18a4078889500063b9c7d08f6d2ada) (ReplayFast.packedGroup 6 0x425c5988b351fea394c56981ef19a633a463e85dd007232320a7c1ef029d04de053801310521cc408a812391fa000c12287cd008a16cc3b885ef09ea5732053c0130006048c053800b026e048c0098003014e05f20acc8fd000629fc18e8159028a052c6ea94830b4a139426d826f04e600ec0a685070b7105f6009812300162e9c00181ef02fa390c67483b719c905f66058c250c96329a0bbc731047612242a14173927212ca091c01300060454054c4210641004e00180130042000c09180a900260ec40408cb5001605cc6699879192232ac1728cd319861c7c49b8c2d0c5229b41188c5b1902098ca4b93dd0f62529c27e8e5082e7000c05480130016334cc3c83b10105004e054800302e6108447f800b0246004c0bb987882e7002c0918137982632ac8898c2c824704dc0ad80a9000604dc21088ff0016048c5d9817302ef1f1c203417399d232c20adc021000505660018451255d04de054800b000604dc0918159305232c20acc3b1046251c43d88141008a14fc0db413f8746304209ccc050746307a09bc00b02462ecc60694e9184d048e0058e7a8153000c0548021022b004400598f08187177433283c2802b176c6d1902b002901cea2982d900e624a2054c00b174e02a46228ac9182502a60058ba705b101ce08a8f6080ab56fca7e4049800610440248db50bda0d0a024c003082225b46da85ab08ee12243f583250e0e4aba009cc130c5a32aa005c00b1642000a005c0490016004c00192150c3256b40e7826912ba000c1d789ab0e261c642e785a9207602a2024c00b0026000c30c95ad008a09a41dd80488027002c30c8003002656b2005c0031642002a029c929008e193a00cc3bb02b1004e0298268801761e400580550032332c64a8985018601cc00940c3999632e43dc8c31190a000c4d58629198e1c7c400892b07220e8c1a68231182e317c07a8e5b2cd6229456b8a9f0cae030c33181fe80330154494801900e70e440414019800624a400c800b00e6322c613918507460cf460680e120f901ce0058055125234c400189ab185a048c1d193232072074c609401980aa002c24889290722006409b8c27074608c40618c0c803312440019215003223ac4768072826f01544948491001634c4091c391185a0e8c1188c130187000c4d587c70ede011413482a7108901ce48f83af0462508c722833100e640ec8c6836e817b4cfc60f4093853624aa00cc003242a23ac00c40898bba441a02ac00b08dd006625580990a3e121c09f8d288017000c00582c10521002e0018fcb00420154248801905b2002a02ac0030b1e49a200cc69100063f2c4d580190111002e62281150015004e79e8cb88017332c6228c5b088a1322001c00319a6030a001c013000601540fd81f502fa20cc4cd88fd00164b6480d860a80ab030c669800b0006037429c8093018601544939207160a1874c4640938186334c049800b002202f406140938026000c4ce8dd70186186448d872f0aba024c6ea805702ea1c4c3df89da8207352c65540c38016000c06580dc807319942ec85fd0c521a7ca1d8d7f036a2272009c01319a6004c005854c8027000c00580dd0a72004c0f8805519ae24ac4938a530c3a32349c38c908027004c01c80c30016186400180dd0a7256b405e85d5018a000c36296b08187002c00180dd0a72274405ecb1f0c3a289201cc0130016000c06e8539007200dcc4c403980263d64005800301ba14e4314899d12de261401c89d12032396c55885bf12561ec402286310baa407c31b80c50ace021423840398a726262009c0130016000c0819019007218743ec85dd017a396c16b80dd0a7218a44938c8f23060fb44f5823715ae17ec20c94788027000c01c80bd02060b5c005855d0866106406e8539002631a479e8c6e8027037429c962901ba1f6480c867307da177472d862916e6330c62284c90b06324438f8a9f14860fcc3a791f313c60ae43358efb002637ac06186310f8e011445381390982134c27e91d48073000c00580dd0a72106401c4103933a16f42ae40f1923a1b148f382bb27c5002e081800b0c32000c66995ad01e2015475c81f3213e076c2b4899d123a011419680670b0e162c21581230c6d03c64ce80f08207002c0018cd30882249c75c81db073602b601c861d1466322a01ccc7b19f23202005c039015a002a075c6650bfa17fc314869f2876133499281031afe03aa096c3150756094201cc00b03ee616a005c0390006002c01b803c807300e4001800b006e04b2005c03900061f6409b891d062a002c01e8bcd133608fc0ad8c69194a31ec6458ee7181a0eb44b1856b0a6616142bd415b807204dc0058003007a056c0b98253087d05ce001899b047e2f3418a891d0fb21bbc49494531e4a0e443d8856b1c3a14cc2c288c506f221dc9068573181d056e0018f2506f231f2005c31511fe000c20b84670016165a09bc0390a42000c09b899b02b600e4001817328a615d43da8c6a82e7000c4948f25073615d4620415b847e23fc20b831701123874a9e81710b3504de01c812d825a31a465281bd18f504b601c8d31195631bc0968c80824714d43628ceb09c103c6191869125ad00e60018eb9007a00e202ac1f30aba221415d403d89de514a01cd5131d7224a46988a568007000c66980390006153201cc183007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b430e804b007e01e443486292d72322c64a8b5d20f6007c22089270dbe0c0420087b30bf217cc3a3833680f3008c025806d0006001c30e86190c521b5c3b196b9191632548c18809008a0c9c02d89271a3a2c8c58e8f5d1b4600cc220830103260b1c21e82db138101b6025804f925200fe29c803f002100ce1d98032809728a4011892907220044019c0330291008e02595ad2d2e1f642ee89a110e20a7401b80dd009e56942b680112032008c00f8c028047001c2ee915d18aa316438f8022809f000c0038cb73152305462e83a301920c0c3a7404b8096013c0f1804b002222aa027c0112b5a013c0408007002256b40718cb9198e261460b8c490e3e0c04011404f802256b47038c30809700ccad689b6807f26b417d83af012a022a01cc14b0c46495431d40338f8626b417d823105fa0ebc00f80950f324d52003c003000d008e31580c90e9d004e383803b038e12e2005cc8f18861a9c00a40038c52000c005801310661f2c47e89a905f6388c6d989668027002c001806d009e000c00589a90066029c0118c95191230e461087d9009600dc1808e5b18ea460c0098079180d008e005804f006600e401f80030126012c72d80dd19a600442f182fb13521f3c7118e9b1b6602640868023259a27748bd803a80473d64011410d994a31ec61f859f1819008e4958dc1004631f204cc003135201e2049ccd30066002c0278039007e178c00189a9197232bc6248cc718620544180893d0e3e27c450b8f5b00f3077c0bf403f800626a44488037104632146188caf0cca05440bf8412807300cc027800300160bec4d487d904461dd401f91bf1892004461888e911ce23b46428985012601e4a998039095a09546604079998e1c7c62483010016000c72d874f0192370460b8cc103be01e2049c7d9237e024a019c04f0006002c17d83af021a3254027800b00060bec1d7810d1972048c66087b5013232bc0a891bf135200cc7ac810f08423c844de92a1207638743e78756821f002c0878e5b0246000c17d89a901ea30c432480e112560dec1d187cf182e077c87c410d800626a4086845d21b60f62019c00305f626a44488037022a32146188cb916120a6c22d8ef10065026600581230fb2045c01f88eb00060ebc17d89a9022a2c2422d9345096e02646d9404f8016000c036804e8073000c20880390e0e443401d404f8016013c0d180a7800626a421083b51c7a26f49508e1d014d038e0088e06814f000c17d89a90f9e388c0bf8db31215013e001800b00da002c09180a700060ebc4b782fb1352334c08f80e31962329c63e8c8d28d6199402783450f9e388c0708db306f6125487c843303be372c31986e08247000c1d782fb0f8a1e44091411f92de000c01f88e911da507c08b40e399a6029c005811f2286029c005810f00060ebc17d80e311fe048a071c77d01c5048e00189a9024636cc41c970912c9048e00189a91ad9047e3be896f022f00fc476800311ce0cc447583af05f626a43e78e2321f236cc0ef8495097e40ec6f48adb1d3a05aa01fc003135200fa08ac823000626a417c410f80060ebc20884510929029e00580a719a6208c00183af05f626a48a1875715e640ec25b85d11b65038e6698ebd1eb225bc0718f252919038e35885e301c6309ca538c5481c71ed472140238f6a329c6208023181d02a609f8c2a814f000c90a88ed11ce208c17d89a9075e0cc404a8b0900761734a544095838e116c25e402381920c044f888e51dd22b745068db70cea19e430083950402229c01180e3021d02067038c8480933e84652403f8b2a20ec70e85a51d4500e600184110e0e12ea009c5dd0cca3ba2005c0030016004c1468d8511fe3a244cf87d9076a00e42998069022e0f4a01cc0030016004c744899f1b0a0ed4144845f08c200ec22b84212e0e15ac0bd88f7243e5b6c8228fa526ae2642009c00b0026000c59080390345004e001800b133e004c22e891d0072025413c8feb0e820dec801975a8073000c71a891d133e11744c98039007e427c906403f8006267c1d7845d078a38d448e89930b6e2d0c9ab91230436067c1448389264212e45eb87fb0afe36ca01cc003075e38d411883188027004c66b83968027004400580030d8e63c2005c039000602a40098ccb0006002c6578039022a07bc6608f67190900e6009800b2d29004e053815b014e004c0058003022a0ec401c8cab0102012466181ef197a0b94a4b905a807318a40058013014e00e408a8137007e2cc40248e5302b2396c59a8ad31fea2cbc00183b102021d0c23e82450f9a07bc02298ff0c4e3db47b3937319ca32ec18185df28d632341a285db23da038455884fd0e36047c0e48125018218042748b87030901264148731024500fe0058013022a00e40ac8137014e000c12281ef0b4a00fc5098e5b212e1a9c63a8f6728d500fe00188fd105216540f780490e6243d46d98423084a126c234803f26ee579cac5920d073e0dba09bc1150026002c0a7800280a3462437286e70b3201443ca4049905223f400180490b4a12bc0bb4039814e004c0058629000624e401c8cab185a32043518665026e05f41d8808116e61d0c50989730bee32420bec62708dd04de00580391956320431380a7002620a439889290246004201cc93900261d0c0058003026e0454509814f0d46) (ReplayFast.packedGroup 6 0x3ba1aac0070ac1000e001865083f3000c0fc4121800604821a6c007085104d600381348697000ca7c43478006118a1a0c003312904460018110867f000cb4740178006005a0e0c00303810cf60038a08813b001c04e4339800e0f6a19bc00317410cb600386d8831b001c0c6415f800e057a195c0071ef50c8e00183468637001c4f74319800e1c8a0c4c00303110c2600384c685bf001c16f42ff8006446a17ec0071fa90be6003841a8287000c0a142f5800e0dc2179c0070ecd0a66001829885db000cc4942e580061c3216cc003208d0b5e0038f3e858f000caa242c580062c42161c0031fb10b060018df2857b001c70b42b9800e5faa155c00330a90a9e00397cc8547000cbe442a180065e2a14dc00717bd0a4e00193ae8523000cb46428d800e215213cc0032d7109de00392fc84eb001c59d4273800e38ca06cc00701b109c600193c284df000c34b426d800651da135c003211509a600195c484cf000c8f2402d800600b2131c00320ad0976001958084b7001c824425380062432124c0031e5d08fe00195628477000ca634237800e4f7211ac00328ad089600386e88447001c355421b800e4c7202ec00700b9061e0038186842b001c5cd420d800e3472102c00324bd08060038e5483ff001c6f741fb800e46220fac0070bed07ce00389e283e3001c4f641ed800e27aa0f4c0071561078600383c883bf001c7f641dd800e34020edc0071cb1075e0018b7683a7001c4b941c9800626c20e1c0070c8106f60018cc4836f001c4be41a5800e25da0cfc0031365065e0018c468327000c6384185800630ba0c1c003182905fe0018c8282fb000c664417b800632fa0bbc0031959056e0018ccc82b3000c34d4155800610b20a9c0031091053e0018cb6827f001c4a34137800e1f5a097c00712910496003894c8247000c62e410b867e042ca12411f800e199c0c641198d3a05aa08bc467123a53447e0411589fe0e02087c0071ba20fe43da871d083a183431482c50fce467a00ec9ad1612231446385cd003901d60ee82250fb628bc2a2807481bb000c48d87c7016a11ac09040c990e2268c39040a78006324a02cc7ff00b20102045c7c50ffe01044348dce8093078401d403f8866434200ec2f30075006e00e803f19ae006ca38403f803a006c7d18003000e007400d803f196e1a046528c270c4e56946348049002229b473c834b19162c8c2ed808b141100fe00e801b007e029c01880110462035c0a08a6a814f007400d8cf91f4232aa04cc0c90011022e38d82fc807f30943c28c2c8037000c0038629003a006c60f8c7b19063204828881118c200fc4e393af0fb203dc62683031f022c8c04489ec807f006c63d8c1f003a32048288c6119f21b1c06b401b8036171c00e801b007e335c04585d701b9022e0018cd70bae4d1a01fc01d003600fc29c85d70f7231bc045813b160d022e3dc84f2807f006c04583910546004200dc00301321f642ee89a501ba18a400e80a7021e0e4400883a30636005c22e8f5923ca006c336803f039e400ca2884b905ea479c780842f080a223200dc003021e004404c80dd123a0e4422e8f57134a0e8c60a81cf20fa0114ae68631097248dc0bc801a821f0074c6280a78d8e0266001801d19a2026400e80d7014e58a206bc003072200441d1891f14da0bf40a0823101061cec39c8e45070a10cc60a8c1708c6304c89d950a814f24a400e8cf9240d026600e8c2d184e28a4698408b803a0e3a011c3af014d007600e808b072200c4008802318f6029c0cb40238006022c008801d00620e4404c8cb70d023294613810d07461f3c17d80a7181a32c401180d71972268c533812e81af001c6458ca50c4e2d9c3149475202217dc4b987830efe4f7204cc01d011600c4008839101320e8c3e782fb014e334c08789a308ba247479d8f57270a46f406b410f803a022c1c880310022029c071844b0116007404c803100220e8c1c880a7023204343148f25000e19dc17d87cf181e3234a3580230bb61d245668b2f01dd04360038677065e0cac6ff811a81c7000c24f40a783ae0bf204ccc250c4e051c1088c31002205040018c250c4e30bc33b8b49006211f4008862907ea30842048e5300560384a1140938c4e28d2045c01d31e1016643480588103001c6a2402385f60eec0e1401d803a31ec0118c7d0f6a2554036cc1f010204e200ec003000e18a4011801d0fb200dc7ac806d196e010416d800301ba5fec181801718a901b6011801d01ba01b43da809118d657bcad2406d803a01b4045403f800e304401f8c0080db037403695ac811703744ea95a501160204495408b8122300a02dc14522060b0a00ec02300b600746588c8b0c3a022c04089288117322c30e98da80f3000c7a2406d8102255200ec05b00da020401180790f6a0072040c5392c363f4c03583631bc101e6714815280db016c01195ad28a61ed460790591919016e01181ed02a9013e33181e88097001c2ed93dd17965bfa01fc3f72cd65bea011c023007e268443880370f8618c42ea82cf119a23148f382ab1d621c3a01fc04b0c3200fc60f8c8500461f0c2ea804f0e6e21a40228fd30a7a142468a84fb00ca4262027c00318ea18646418b590c5205a40208033008a30dc193805b124e100421e83cd0c065f7a025c03f009e307a01fc003000e)) (q (ReplayFast.packedGroup 6 0x8a417d8bdb0246023c18186651c8607d45d180ef0efe44bc566405190421f443e5874305f6334c314889500a22dac6538c8d18fa51ac0868677202207d43dd8fff01de0b5c5738acb15ee0bcc43340518f9611f4669835b112a01441df80f7009219b40428aab165e047c35a817308ea32244328191137102166d481b901090126228831d10421cc40a2804911a62c244738f9a80a32084398806b04521f2c17d91bd008a09146698bdb28a601441818005159a2cbc0478173017611d43bf8783191231e44b882368177054433380ee811f0c2cb8f806908ee5734289405190421cc43e5874319a62d446278c532b7e31342538269021a07d414d8acd01dd00ce0028b2f159a47dc0c38050803b63c4019801d003621c44d085d501620b3c780403396ca0074c78801b0066023c47788e725a218c42ea89a1018a0ef436281cb0e2d00cec7886310baa02ec00e89a10066031436296ae817763c4025c04b003502e66e89291015500e63338c78806763c4048801d8c5200cc05c86cb017200cc00e803931e20d2c5b2877d00361d0c01f866d1252186449384410c3a10f41918c2103be030407d80450a3100fe0448c1f18ea31845ac8c37007e0c043588559079a10f452381db03ce453451040b996ca63c400e8019003500ce5b2801d006663c2055c363183d027678a8ba31a3e313a04ccf6b03a5007600e803931e2006c8e1809918e63254a7a8c8481330d2cac7809930da323204cd58f0112026467195a5164656b430e8f5d00962d741b58c38813302245ac8297186e2d94025c7c90baa18c41b78fd3008a0ecc2da922530ea01a40e582e8807f31845ac87b3186d0076025803931e2006c01f8c310bea330464a85e302b626b43e4801d190a331c3368725024a5d4454f81ed06020ccc17d8c49274a114469f40859b520264945403fb1e2012c01c801b007e066400d80a70d6226b419990c9024a0bec9d28843039a12fc25d83af0866094a01fd8f10036012c01c80f70cda26b419990c905f6007c9d287ff1086213401f97d08097080c1a592cf009600e4c7895ab010a307421c801b0baa1f2460f866d2522576c594884d1572274c4108b9f09190216967804b0176060401c98f1000a2cbc70395ab0dae225404e80ab010a1ac481f8926815700145978a6f060656ac63e8c6b2b860574336834d1e261f5405f4085800a2cbc70383031b0e1ad43418ab70c5e19b494882bd16462c9c01280aa809702ec01c98f10096056c6188c5f01ea0fdc0ad80850baa321464a866d154e02e460b404ba38602ecc78803900364b3c09485d50f92042c331804b03332084864410ba532042a094ce070c320fdc18181c7135a1754aba87170cc656b434e81a9057a06640608441076204a2076c8430f960ef439890f8817702ec1a5404b82460c0c0ad80a70d6209e40bf817b021606f43188725009502ee8e1820331e2006c3e485d500721b5c0768929259e027405d40ed8216586c2a085b7003d02ae0028b2f1b0e02ac37c409d820218ac04e40ab956a28041fb830301da18bc055834d0e52082a05dc01b12520d9496795ab124e29bc05d84391e5a20845848b9e821756b4455815b18be305c8ae8c84813b0014537830318c22d646028439021500e600d837131e2027401c8b6482bf08bcbd740398072057c0e2814b095602143de85d50c620a142a88711064a210c245863b24aa11940d58ba90ac605ac475820f068506ae154829e82bf00e407dc6310baa41843de872f1c1e3f4c022850b0a7a00ec117851105e21db47f940398442057c0e384ab08aa052c01c81ad064a0c7407d415f935a1ef4830815f039a06aa0afc9ad0f7a41840af81ab9086231446385d32009057e4d68497081e187c30b4125935a0ccc9d28b3c813b027410140e58cfe2034092409da3860dc4c78889501ca06ac0c980a7024608fc1f6815f207e3c4c17a830303fe0274b2e848f0b4628640dd8f8d030506ee05386d7020206ec0bf827903c906aec78837101ca006cad58b6502021ef436b85d50c6202ec41081ab1752144417b803b0c7612ac7c540bba59e00145378b2f1252249c3b184392cba123c789886103fe0b8405d884d26124c32072c01b03e6029c0bf89ad0f7a1cbc2ea82b70306039448f8255059a00ec0e384ab0e2a125c31d8843236503960cb826301c90ade2ea89ad2c364a6425584970c7641845ca41f380360d9415b414589f213d49d2953703e60514afb814c86e363c400d89290c3256b42ea87c906de3f4c02284a30b6a48942a885eb00d10dbe2ea80b8844326b4b0d81cf2532128c255863b044200ea1b4c9ad0f960bec04a801c86cb001496742b7935a175459789292b5a586c94c869d092e18ec0e98843109a48ca0c6c9ad0c3e40ec25e401d9042007208fc2fd08fa0d6c15b85dd0d4606340d282d7159626e40c386e682330d6c1df847d023203bc08f8aca86c705fc0028c4c856f1cc4410811988a20c7402d804907d23a1c42687f1068604640e9404980b63a1c3fb87f504be0adc13e8489081e01221aec05b02d611dc24483250c8d0d660bd826d214e06f20b7c16f18d9021e043886d0de907ce2288f728017463c0f94007800e002a028c00700a10056003801480fb001c03e415d800e057216dc00705b50d5e00385568417001c10540ef800e) (q (ReplayFast.packedGroup 6 0x161948003803a000c002801b002204ec2a9401ba386001429c834b000a14e400d87430c5200743be8003006610040218023130a009c01887b104061f6448d8025149e24a430c95ad0882334c09980b1008a0c0409087631006439402e8b23164a030452381f115e23dd439681c1109a221401d8181038a049c070836d169e01d2012c7d90802007400180051ba202e4afc8ce301ba31fa011c0430066001429c8023006200945378b2f1252110421e8eaf11363cb2012c0310046010c01980050a72006c3a1801d0efa37445228443041a085440b8897008e0094336803e808f00140654025804a1004220843d056a0cb40b185f90fa5010e0028539003a000c0214023800a14e40114033800a14e4ac74031800a175a017c71d153207b458e4027a40e569200ec003000a01c400180630045006621997d0800b0064008800503de006a00ccb65000a006c00c8027003a0044050402ba15e04fc3368c78803b007422e8b690009009e0d1801d1212001200ec003003a63c4008839119a60014a2987b113be629200ed8f10006035c002c01d000a00bc0088003004e006a00ec02f00220074002801b008e56b467440278056014a012c025004e0cec5a6402f84f60072015c047141d00a607380fd007500760018c2d000a008c00883a31826011c001801d30f1008e494801d8006481a002c0050006007461496a114b1007600180050c9a00740028cfd083d007600280031956444c6094005804600440018103000a008c0144005803a00bc3ec896f0009007601180030022040c011801d00530044494862701ed00760018011005600a400e402b8022000c52a402980060624014916b18a60ac461e4029800606240088e070006062431394372e6a46e415840238776008c4b787d9005e247422e8f57000a005c18e92a527b23e6cae6935700761cf44cc855b0d3a1fd43ff801b01ee261441595370262254c336813f163a29d40e1400599a6000c1a08cd3000661e480386670e8618a4001898528a633849b980051f2e5d1c5558acd16463fd41458c910f6e3232011c0031dfe000c6699007005600a401198f1000606241ad8cd3077e1d0c001862908fa03dc33b810d28a600c45b58cbd191a51ac0fa8e9704b6088c16b8e2113720cd40c3832a806319dc66980030c5233a45b98a81192207d47ff87830efe08da015c00319a60d02014c00303120d6c0808cd3200e334c314945319c24dcc33b800524da2aac5668b2f164607ec87b825b1fea111c2f0821f068a00ac8e74023800650ca00ec17b19fa05f2001c01d004600440018141055d008e001801d002207bc0114003803a000c10885390052000c00e8247002100a600e80310036000c00e80110722268c22e83c5006e005c17d8f3b097a08d40ba82c1077a00a485688b080530bec4d182d514ce1d6c0894003805200740088391006630c4614804b0aa60bec4d6806b06d20ccc0548051003a0e44008855305f626b41998049030a2cbc864806d0ffe210c1608003039a013c81d406b809600cc6108bfd0c4a051a025c029003a012c0084033805200741d185390066303c60b801d0a7200cc4d682fb00220e4400d8369066602a40248347165e014677a843305824322024c45106cd00ce4d682fb003a00446f08b3d039e40ec06787cb003500a600e8629005230a40198c311656309c3e58c21184a443c0c28b49006211f466980bd0c6604e433b945308121b847298fff0f06183a019cc311656309400e803108fa334c610910f030a2d2400e8391112a02f460f82010cee514c2048ff51ca6487471086110c1e35fc1c980c101c21e0c05182248053334c00e80310c520e8c00d8029180e302c60b8c0f0d4e00741d18b45030600cc054974116622cbc7298dd108b23aac33d86390092176c09c4049a0b6045430740338d4e00741d18b4503061f2c3a182fb08fa004444a8731104204e42ed810d0cee07d416b811900665a7a014c01d002200c400d8cd30c520124014815b198232bc6428143130a331c086872503e207b45918a9f08920cd42ff4029803a0044018801b009201ac10e874319a618a4028826d014e05dc0bd817f06b209ac0de82c716622cd4392905b1fea3b34569878f060a0cbc18381b509fe00a43004051803a004411c803100d608a400d824500920a0c10e80450f960bec669862907222254028831d08a203dc177808f010a2b3459780bb233a05ca047c3e12eea4e940a58d070299014600d8743003a0e8c018847d19a618a444a805116d6329c6468c7d28d6315c12e810d03ea0b5c0194051803a0e8c018847d19a622540288ae1165e023c5b18c8918a632a45158c7904020fdc3928ef52cd62c7406c8eab01ca1f9a047ccd305fa023c6c390f70df22a1c05586a72e8242c401940ab991e31d43928b19214e132cba3408f989e5d0462c40518156001462995bf18b251a4086905a809301ac11487cb05f646f4022824519a618a444a8731104201440ad8cc1195e32140a18c95130a023c024808502a22aac566918123da130c07084fd0b76168429b408f992a056c1148bdb18be023c002974728a60544555878123d9014641087310f960bec8de804500d609143a18cd30c5201440eb826d014e05dc0bd817f058e02fc1df80490cca047c59881f511c20cf205fc17f03ae) (ReplayFast.packedGroup 6 0x510cc4281e105022cbc6e882df1d221ffc3a540078032002c021800700a61e9c06580030156022c03690c9003e0fac8e6858d109a418409786231cba0272003c003001602ac0218391004218cc00388690145001e0218019017e032c05e86772a3e1e9c66988950c52010418d8b23163a2c9c7fa8e531b462b4c0188055000e018c38f839d017209dc61c40a380060bec3e290c5239a034405185090db61ea41208afe8147000c17d87c5218a473439b80c70146423c816851b048223241a7920f2205028e00191cd11ce028c57f40d180060bec3e290c5239a1cdc055944f02be62141938bdb007601a40df8e3d01a214243fb84fb117a14f2068c53b117a1d2a067d0270005032e0cb839d0305031e001822b21490066005807100160f74001400b8006010c005801927820b9c02195eb017711041cd8926814f064c1cd8196809b013463940198006006418a800b00860e44053801d007e1ec43da85d5012a2404027835f1c82085c29788ef04762f1ca80817900d2399c11682f705d646bc44940a780060ddc00c4095981a0e94634407d85ba31ca00ecc0f074a31aa00cc0030016010c00c817b03260e940c18cd328a61ed40fb814e8033000c005819f062a010c1c88cd328a60064480804f06be085c29784f711de08eca808179045a055417b80ec803300645918b1d1ca6368c00886290492006c6538c7d191a11fc635401b8f6a1e0c206401980361ed400e400b800600640bd804300a6060c227814f0e3a1ed41ce8197062a0bec0ad812303ae0e4431480bb135a0254864801f0ffe213458481bd040a05fc31580a7058e002c1ea86b105c613fc47383d300d2159403e8aab15c22cbc0678b6c80fb2bb474082b9018e0c44187826506721852005c71d01a21ae435d80cb15c238447aa821d04b207f40058d7d06220c3c56b8aeb00f9032e6fc8d750195034638e8fdd0a0213fc0658aab15c22cbc30880cf9eaa417c0db40cb9bf22bb40f48751026e0c44187813c8177000c00c817b00a6113c0a787b5067e514a033c4a306e500fead694528033000c00c844f0086014cad680231e4a547a011cc0f073a310200cc003089e00fc00c80530046009e66084a51929008e001844f05f6008c31495ad28a61ec483b884d00ce3c9463d80271915019e63e8c8d004f1ac404c4019800600fc00c80430722113c64a80cb182e189423940198006010c1c8844f05f6008c31489ad003e432442680270cc6006414440278006007c42690c90196023c4d680270b02019c4de903b094602ea033c0cb011e0fac8678b1d1b4603440e940278006009cb288067094640ea065c00305f6073c41f818d0916473205ecc37073a301205dc02700ce120c29140678006090cb88851e807f000c01f8cd3089e0084062403f8006334c22784730006001401f844f00a6334c23e80430c5204740a88667032a102406780890176032c7fa8e531d9a06cc5b68107020a3c6c9458acd159631ec63e8da3021d00fe0018cd3089e4b7c001844f19a611cc001844f00a6010c1c8863319a61f3c01f80cf017a11a403340bd8d4e18a406d8b23163a2c9c7fa8e531b462b4c7ff96e30cee484a033c0670f9e0bec41280bd01a623bc185971f17b60962069c31f115a0362067cc8d19163bb4603403f80061f3c227805300860e44065863305f6334c31491cd007e036c58e8b271b462b4c06984dd1a2a145c2dd85cb2076033c25a40d38006023c17d831501be034c06b40df8cc609bc0ac817102a605ac34e80ee81b7010418d8f9109421a0206bc08f0006003c29180970d3a4c1201fc003239a113c0478633062a035c23b84891a2a143c81d8517137a22f406c88ef11ce0bfc01f40d980060c54198831f086e0aca06bc003239a023c18a80d3063e035c2be800f0a46059c04b88e91f4a0aca06bc003062a034c198826f02b205c417f828102d623a436e87fc81a7000c8e688e72d220bfc2be40cf835e1bac37686a72acd032e62b8c551dda3002062c0db000502fe61e839d181502f62e5886d119102ee6078c17181a494c60240b991c60c44187811b222217f408484eb0c8a0582059c0030f8201ba058c2c3125102b621981a5192a26147ad40ab80061ef4397806e808f2a6463d40398cda00e2021c0030086011c054c0ad1251020e00183ab010501963e38064807f000c1da91cd06a200fc10480a3842602ca047c0030686082483640859a6a3132023d8f1008e1f0c042808f16ca028600185d50c6207dc1dc8045310a14f42c58152811f000c04298f122065a745b24085b1e2011c5b28075800617543e18631077201147e99443064e142403a80d30a0501d683082bf007501c60018231075605b2036c003003e18d4b25406b81be42bc633406580061e442034063982e302c5ff8e73180d01764d085d50f9e18c47e980451f7214f426a91e72295014e010800280a3000c18a8901042e0934297835f07562f1c11d81791cce01a415d82f710ee172c175404fa87a000a025c92726c21102024c1f70005011e0018025008724a40fb95ac807f000c23b830c8067000c10b90be806306e45ac4027800626b41d48065039a125c807861f207500960128c8b0df631ea012ce6f12c1008e0018b47135a0ea404a87ff00822c24465401d8d0254b200dcca72d965902008c49d1981)))) (q (q (ReplayFast.packedGroup 6 0xa60bb801980a605fc00c80a71f4100660bb817f0c4e001401180e2802b000c18b963900b6005431d8343001e00a42348a028017000c0188005062e002c1dc8053008a1f3c02a86310baa5a747e998850a7a01a426a863b1a2a00f41b790870032153c291945b041223ac095835101820fac0238cb9009a39bc4c3404780821f3c02286310baa14f42748055008e007c02582cb0bb6180470a90ce80970154168801e808f514c029804a807b000c3e783b9008a6214b4e806900aa016c00c836e8063000c1bb800a8047000c1dc87c514a24fec07c8374802b000c02d803c8017014c01190d50006008c3e783b9008a6214029819f000a0c5c1df862928e2334c021800b2bd2057ca21828323460fac1fe892916462c741e38ff51ca6368c1ab835504e6069416b80310bb6005417982f908fe26e2005c003000a016c01e8003000a016c18b834300164784b368ded1be211e40b581a70fe21fcc23b87eb019e097a021c0530d9100f613f91750e7e4bcc412830a8047000c02987cf008a334c0388239054a0d0cc3994530596010c011849d130d008e0cf8023007a0c6a021c6810f6a097201ecb1d1b46047423f816e8047000c002862900b6002c6f6843308ca00ec58485cb091223140b5800f0ffe1a746df400b800600141f592f30ba20014314805b104a11a42af88c502d6198c426869d1efd001e00182fb0816373422b89a3296500160018043000e002c00293c1004604b400e95ad007a33a48cd403d8f960142011c003000e002c00295ad008602549e083131e4a0072002c00303ee010c00580050046015a017c0bb28a500b610394528047010c0058005014e001c3ec8629006e0174020806b040e00e45918b1d164e3fd47298a7515a6008c3be83c7011200c40e1802d03da05a48c185fd0bce0c22016c0070fb20224021800b014e00e41e381c3040e18a47eb90f306c2062c61e80eb186d008e00580070fb2010c0538041040e18a4c288f59031e0b6cb778c4a800b000c0028007062607e466b80790006001c00281f90626335ca298003000e00140fc831319ae002c3ec8927240e02140118b23164a2c747f88ecd15e239240168c8b0c3a31ea016c003010a002c49383f1000e0c4caf881f9240e1f64044835b00860e443148319005e204438e888b1ff60a3418881fd09d200b43b18d4904ea07642a383c0805b000c0228631103203c418a891d0e1600ec2e4879d09fa141c3c6821d070a095cb4240238f46011a002c003000e334c01e8003000e0c4c002800d829e05ec3da8078800b000c022804307221f3cc4282a5000e0c4c01b823919a6002c3ec8e9128a62c8c7fa801f25160304006800501350036001831502aa01a41a781d501e6341cae64005800600140038cd30fb2022401c803700163a445918ff506260034a29801f0bfa13a43148f5904364a2c04f8b2715a63b3472980450f9e0a9411c891d062a0d6c080804302ae1524066803b13ea16442e58a5b0a6e0e9c27e850702221a94a1d95cd0e02322c646885d0a19007e1278c7c8017001c02183910016014c06580bd003e000c10b87d906421f341f5806f252250c459180c11fea56b4945401f8086002c029951f003e4bdc143401f800e0244001804300a6002ca8f80070fb2032c05e866d174e34c4143803713460bec18d945316461ec43da8ff500464a2c06488710182081486f82428017000c003804307220c5470d805300162404bac400b8006014cad68007062a4fa40cd9878800f000c021800b003e4f04031835f0a5e05e40aa82a9025a0074b888391042e41b418a8901178e09c403e800703920b4c3e680330e62399cc5c826109d214ac5098433235e0674116852703ba353c81895ad16622cbc38b816b05da3fd46e8802d30721e8c0d840638086002c00f800700c656b404a80b71a62196a031c07d05b20e9414c401f800607dc021800b003e001c02bc0bb28a6008652b8f610f725e4a00fc00b000e04ec00181f7000e0a4c42782c48033122c251848300ed002e00380190016014cad680730e5e02ca005c0190016001c02995ad0006500c219812d062a247c198807f046218a404180650f8e142c2e48267206a12643d4884d25c61c5415586632fa2137a00cc00b000e010c00f80190006085c1c8862900421f3419087a7019646ac83680bd00de0fac8e687330e6250c427c85cf015e292c06080330ffe160402b800f0102026430c869d274d007e003801f02f609e4176401f8006006429780c106be47341f58217000e010c1c8802109f241b4ad680330ffe160402b94530afa02046704019800e335c0298299265a0a4a005c003001602340018cd30032001c01080728033002c00381890006500c219812d00fe08c404180650f8e142c669826707d61ea442681dd2fba0aaa005c0070312010c1c8862900a6002c06580bf0032000c10b87cd064201bc8e688f50e6250c427c8a4b00661ffc2c0858d07be15f200cc2a3073a0a62005c003062a014c003818900860e44314800b12020d7c3e68217049a0fac8e68ba7178e0a5427c8e67006610cc3ff82a7165e374409783408017014c0038cd705220a3c14c40078086001c00c800b003e4f0402ac0030f8a5a7403a91030141007e0218019000e0134005800300861f1405393c1072207dc02283c702be) (ReplayFast.packedGroup 5 0xe4401180650096007403a8053277e00bc0008055874a304a029c46900fe15dc0074049808e001201fd6012a1a00049bf403980560d0c02a827f044e00e4023804d234500e6398882b061500be6358c6d000231ba008c005005200243ee8078801726b4005802900360042010c009007d0066015966d00ce147a009c005001256b400d80290c52023c02d835d284200c434e80ac802300e417d8013039a440c043400b88a609f403d4009800a00ac00880190f620084005800880431cbc02b40098032014c00480208033014c0058019290260aa00cc02f00170064008800b00a60522017c053223100460498053002200bc4aa40118012014c002802b0022005c233891d022e01749ab81c08023012404980090021024e004804919ad004616294810525002e02980050056002c04980990e5e334c00889290f620682010c02101510266049805300125652049c00b00a6002409d400b8092334cc3c8009800a00ac0058008800704b4001408d8b8a000a045c59b00050226b938002810b26f40014083970a000a040cb7f000501fe56f800280fb0944001407b8b82000a03cc167000501d61c1800280df0d24001406b9b9a000a034c24d00050196836800280c7074400140618a5e000a02ecd470005015ec37800280ab5e240014051adb6000a027d52300050136979800280974bd400140479cca000a022cded0005010e6d58002807b38ec00140399c7a000a01acdc9000500c66928002805b0d4c001402b862e000a014c40b0005008e10b800280370ed40014019875a000a00ac90100050026004805d000a002401b801700a6005405380b0802b000c0298005001200dc00b87d912de0c5c0208015123621c466990bd00722614015801112522c743d88391078e29d403d804503866214098936915064bcc59f803b1a0e23a45058061047a029200ac009006e014c00280170731004601689548017000c1dc821716e2013a004c00303ee002c00481770032053a004c009001700440058d6e8023000c02a837700a6012caf4400ba8a6000c1bb8053017638a2004c00b00a6004486a8053112a040431494710086177400d87b5002a334c00486a3004601044948481082a57445558b2f0a8e100c1ab4023912a21a439b802280132d8c6338c89187a00243588b2f03b5008e3e88cd30d4624a409a80d515562cbc63180351869006e634821919490056af4820701250046005889502020014314835b19a6008cc39819528a600241658aab165e0044044862908ea05cc35882f91bca0b2400d80fe80170014005814f005200540de800302b6014c1bb80551fa60b940bd84fd0559)) (q (ReplayFast.packedGroup 4 0x4fc5918b1d1ca6368c009800d11d2239c12a8edb0e0e00ec0a58030801b00140148009005600f401697110115001e0048001000a29b407b95ad0cee02fc49440018002001c0048005008e0034008800f002e616a000c007001200140008183008e002e0c986ef02fd00060038015004218a4005800d19c20044000866d001e00645918b31252204fc1f594ff011200fc153401980123fd4945985b01820182007c0210f6200243988083125100060068011000e002c00a8009000a000400e800f09160134044985a801f0014011801500421ec4004802b001e013402780892e2259b4022801900ce22a447a80771a9e1dda007c005002a00843d884f9010208cc01988f50e6605342c0800e803b001c01087b1000a1cc40348039124201fa008c021001257c43db91368003001c006800903122e9c0008928801b001c006800b0012092a006c0750009002e0248007800e007401240078042335c002800b0122001a005c02119ae0bec00d80050052003400f87b1001601041658011005e26b483b8085109a10cc38385b70b62009c004862915f65f4404780e8805f00245d380c48017008466b8009000a002c5d380c500230014014800900221144a1088e7012e00d200ec021001202543da801c8003002402493c100c2001400a80892e22) (q (ReplayFast.packedGroup 3 0xac06e80b500523d4c02f400380020024002800f2b5a011c001985a8027005400280230002018c021858b009e00ac03e80210f6207ac037400f800e0024ad6800f002324a40108009012a1ee402a8c6e801f001c00480012b5a00145368072800f0014003804700020024001824a800f001400080071d6a002401b801727820a74c784007800e002400095ad00e2616a003c005000229b407b8029001256b4015862900da001c336800f063624a458e87a7018602fa007c66d0bba0004004800500560efc31481e3125202fc06186a3153e2c7456586e7036a4a2c94881651ff9001e0028029000201b400d8059000e) (ReplayFast.packedGroup 2 0x180010012002c0c14001800a0004001800914da56b419b400380020024002802b000e000c00680150046018c0218f1f0b161364026804f00260a84046400d8006001c00495ad001e0044000891b000a00843d880090052006c03584570d8e0034b888de900f623a40288705176d003e000891b000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437917 : (runProg 6 (evenMask 217) (s2437917,get4 s2437917 0) p2437917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1311 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  intro h58 h60 h64 h84 h100 h106 h107 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2437917 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z863,Z3425,Z863,Z863⟩,⟨Z1494,Z4018,Z1494,Z1494⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 Z310 71),Z2846,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3641,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1589,(R Z4119 u106 106),Z1589,Z1589⟩,Z2348⟩,⟨⟨Z527,(R u121 Z2981 121),Z527,Z527⟩,⟨(R u57 Z1220 57),Z3827,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1763,Z2471⟩,⟨⟨Z686,Z3243,Z686,Z686⟩,⟨Z1367,Z3940,Z1367,Z1367⟩,(R u70 Z1941 70),Z2597⟩⟩,⟨⟨⟨Z35,Z2780,Z35,Z35⟩,⟨Z916,Z3488,Z916,Z916⟩,⟨Z1520,(R Z4053 u107 107),Z1520,Z1520⟩,(R u60 Z2229 60)⟩,⟨⟨(R u1 Z377 1),(R Z2881 u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z3708,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1621,Z4138,Z1621,Z1621⟩,Z2384⟩,⟨⟨Z568,(R (R Z3050 u107 107) u124 124),Z568,Z568⟩,⟨(R u121 Z1258 121),Z3875,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1835 100),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z723 71),Z3298,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u60 Z1388 60),Z3961,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u7 Z1977 7),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2800,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z980 84),Z3559,(R u84 Z980 84),(R u84 Z980 84)⟩,⟨Z1545,Z4071,Z1545,Z1545⟩,Z2299⟩,⟨⟨Z421,Z2901,Z421,Z421⟩,⟨(R u7 Z1124 7),Z3746,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1640,Z4157,Z1640,Z1640⟩,Z2411⟩,⟨⟨Z612,(R u57 Z3124 57),Z612,Z612⟩,⟨Z1301,Z3901,Z1301,Z1301⟩,Z1854,Z2537⟩,⟨⟨Z769,Z3321,Z769,Z769⟩,⟨Z1433,Z3979,Z1433,Z1433⟩,(R Z2033 u36 36),(R u84 Z2677 84)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2821,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z1003 84),Z3593,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1570,(R Z4091 u106 106),Z1570,Z1570⟩,(R Z2328 u125 125)⟩,⟨⟨Z474,(R u57 Z2927 57),Z474,Z474⟩,⟨Z1163,Z3786,Z1163,Z1163⟩,(R u65 Z1682 65),Z2446⟩,⟨⟨(R u6 Z647 6),Z3203,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1325,Z3922,Z1325,Z1325⟩,(R Z1900 u69 69),Z2577⟩,⟨⟨(R u1 Z802 1),Z3378,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1476 u125 125),Z3999,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u57 Z2074 57),Z2726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z873 84),Z3432,(R u84 Z873 84),(R u84 Z873 84)⟩,⟨Z1502,Z4023,Z1502,Z1502⟩,Z2175⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2853,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z3651,Z1057,Z1057⟩,⟨Z1599,(R Z4124 u107 107),Z1599,Z1599⟩,Z2359⟩,⟨⟨Z539,(R u60 (R u57 Z3001 57) 60),Z539,Z539⟩,⟨(R u57 Z1229 57),Z3833,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1775 100),Z2477⟩,⟨⟨(R u7 Z695 7),Z3247,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1371,Z3947,Z1371,Z1371⟩,(R u70 Z1949 70),Z2615⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2784,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z926 84),Z3498,(R u84 Z926 84),(R u84 Z926 84)⟩,⟨Z1526,Z4057,Z1526,Z1526⟩,Z2236⟩,⟨⟨(R u1 Z386 1),Z2887,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z3716,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1625,Z4142,Z1625,Z1625⟩,Z2389⟩,⟨⟨Z576,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),Z576,Z576⟩,⟨Z1269,Z3879,Z1269,Z1269⟩,(R u100 Z1839 100),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z730 71),Z3305,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1402,Z3965,Z1402,Z1402⟩,(R u71 Z1993 71),Z2643⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2804,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z984 84),Z3569,(R u84 Z984 84),(R u84 Z984 84)⟩,⟨Z1550,Z4076,Z1550,Z1550⟩,Z2306⟩,⟨⟨Z437,Z2908,Z437,Z437⟩,⟨(R u7 Z1130 7),Z3757,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R u1 Z1653 1),Z4163,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2422⟩,⟨⟨Z619,(R (R Z3180 u58 58) u64 64),Z619,Z619⟩,⟨Z1309,Z3907,Z1309,Z1309⟩,(R Z1874 u5 5),Z2547⟩,⟨⟨Z777,Z3328,Z777,Z777⟩,⟨Z1451,Z3985,Z1451,Z1451⟩,(R u100 Z2042 100),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2833,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3611,Z1022,Z1022⟩,⟨Z1575,Z4095,Z1575,Z1575⟩,Z2333⟩,⟨⟨Z493,(R u121 Z2932 121),Z493,Z493⟩,⟨(R u84 Z1190 84),Z3795,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1693,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z3207 u125 125),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1344,Z3926,Z1344,Z1344⟩,(R u6 Z1912 6),Z2584⟩,⟨⟨(R u1 Z811 1),Z3385,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1480 u125 125),Z4003,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u57 Z2081 57),Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3443,Z880,Z880⟩,⟨Z1511,Z4027,Z1511,Z1511⟩,Z2193⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2857,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3666,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R Z1611 u64 64),(R Z4128 u107 107),(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2371⟩,⟨⟨Z554,(R u57 Z3011 57),Z554,Z554⟩,⟨(R u57 Z1235 57),Z3840,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1826 100),Z2483⟩,⟨⟨(R u7 Z703 7),(R Z3258 u125 125),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1375,Z3951,Z1375,Z1375⟩,Z1958,Z2621⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2788,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z933 84),Z3517,(R u84 Z933 84),(R u84 Z933 84)⟩,⟨Z1533,Z4062,Z1533,Z1533⟩,(R u100 Z2267 100)⟩,⟨⟨(R u65 Z402 65),Z2891,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z3722,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1629,Z4147,Z1629,Z1629⟩,Z2394⟩,⟨⟨Z580,(R u57 Z3110 57),Z580,Z580⟩,⟨Z1275,Z3883,Z1275,Z1275⟩,(R u100 Z1844 100),(R u121 Z2519 121)⟩,⟨⟨Z749,(R Z3312 u124 124),Z749,Z749⟩,⟨Z1407,Z3969,Z1407,Z1407⟩,(R u71 Z2000 71),Z2647⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2808,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z989 84),Z3575,(R u84 Z989 84),(R u84 Z989 84)⟩,⟨Z1561,Z4081,Z1561,Z1561⟩,Z2313⟩,⟨⟨Z448,(R u57 Z2919 57),Z448,Z448⟩,⟨(R u71 Z1146 71),Z3761,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1659 1),(R Z2431 u107 107)⟩,⟨⟨(R Z628 u69 69),Z3195,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1317,Z3911,Z1317,Z1317⟩,Z1881,(R Z2562 u58 58)⟩,⟨⟨Z786,Z3337,Z786,Z786⟩,⟨Z1457,Z3989,Z1457,Z1457⟩,(R u100 Z2049 100),Z2700⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2837,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1034,Z3616,Z1034,Z1034⟩,⟨Z1581,Z4100,Z1581,Z1581⟩,Z2337⟩,⟨⟨Z503,(R u121 Z2937 121),Z503,Z503⟩,⟨(R u84 Z1196 84),Z3806,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R Z1716 u36 36),Z2463⟩,⟨⟨(R u70 Z668 70),Z3231,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1349,Z3930,Z1349,Z1349⟩,(R u6 Z1920 6),Z2588⟩,⟨⟨(R u65 Z830 65),Z3408,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1485,Z4007,Z1485,Z1485⟩,(R (R Z2112 u106 106) u107 107),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2768,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3469,Z889,Z889⟩,⟨Z1516,Z4048,Z1516,Z1516⟩,Z2223⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2865,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3690,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1616,Z4133,Z1616,Z1616⟩,(R Z2380 u106 106)⟩,⟨⟨Z559,(R u57 Z3015 57),Z559,Z559⟩,⟨(R u121 Z1251 121),Z3866,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1831 100),Z2487⟩,⟨⟨(R u71 Z714 71),(R Z3263 u125 125),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1381,(R Z3957 u106 106),Z1381,Z1381⟩,(R u7 Z1968 7),Z2632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2793,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z3545,Z942,Z942⟩,⟨Z1538,(R Z4067 u107 107),Z1538,Z1538⟩,Z2283⟩,⟨⟨(R u65 Z409 65),Z2895,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),Z3733,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1636,Z4152,Z1636,Z1636⟩,Z2399⟩,⟨⟨(R Z602 u5 5),(R u57 Z3117 57),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z3897,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u100 Z1849 100),(R u121 Z2528 121)⟩,⟨⟨Z760,Z3317,Z760,Z760⟩,⟨(R u84 Z1415 84),Z3975,(R u84 Z1415 84),(R u84 Z1415 84)⟩,Z2005,(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2815,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z999 84),Z3581,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1565,Z4085,Z1565,Z1565⟩,(R Z2323 u125 125)⟩,⟨⟨Z468,(R u57 Z2923 57),Z468,Z468⟩,⟨(R u71 Z1153 71),Z3776,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1675 65),Z2436⟩,⟨⟨(R u6 Z635 6),Z3199,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1321,(R Z3917 u106 106),Z1321,Z1321⟩,Z1889,Z2568⟩,⟨⟨Z791,Z3372,Z791,Z791⟩,⟨Z1465,(R Z3995 u107 107),Z1465,Z1465⟩,Z2064,Z2722⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2841,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z3632,Z1041,Z1041⟩,⟨Z1585,(R Z4115 u106 106),Z1585,Z1585⟩,Z2342⟩,⟨⟨(R Z522 u107 107),(R u121 Z2944 121),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1204,Z3823,Z1204,Z1204⟩,(R u100 Z1731 100),Z2467⟩,⟨⟨(R u70 Z676 70),(R Z3235 u64 64),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1360,Z3936,Z1360,Z1360⟩,(R u6 Z1925 6),Z2592⟩,⟨⟨(R u65 Z837 65),Z3417,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1490,Z4013,Z1490,Z1490⟩,Z2130,(R Z2750 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2755,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z866 u20 20),Z3427,(R Z866 u20 20),(R Z866 u20 20)⟩,⟨Z1497,Z4019,Z1497,Z1497⟩,Z2171⟩,⟨⟨(R u71 Z311 71),Z2847,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3642,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1592,(R Z4121 u106 106),Z1592,Z1592⟩,Z2351⟩,⟨⟨Z528,(R (R Z2998 u106 106) u124 124),Z528,Z528⟩,⟨(R u57 Z1223 57),Z3828,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1768 u36 36),Z2473⟩,⟨⟨(R u7 Z688 7),Z3244,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1368,Z3942,Z1368,Z1368⟩,(R u70 Z1944 70),Z2600⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2781,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z919 u20 20),Z3491,(R Z919 u20 20),(R Z919 u20 20)⟩,⟨Z1522,Z4054,Z1522,Z1522⟩,Z2230⟩,⟨⟨(R u1 Z379 1),(R Z2883 u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3710,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1622,Z4139,Z1622,Z1622⟩,Z2385⟩,⟨⟨Z569,(R u60 Z3072 60),Z569,Z569⟩,⟨(R u121 Z1260 121),Z3876,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1836 100),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z726 71),Z3299,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u60 Z1391 60),Z3962,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u7 Z1978 7),Z2640⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z2801,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z981 84),Z3563,(R u84 Z981 84),(R u84 Z981 84)⟩,⟨Z1546,Z4072,Z1546,Z1546⟩,Z2301⟩,⟨⟨Z431,Z2902,Z431,Z431⟩,⟨(R u7 Z1126 7),Z3749,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨(R u1 Z1644 1),Z4158,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2412⟩,⟨⟨Z613,Z3158,Z613,Z613⟩,⟨Z1303,Z3902,Z1303,Z1303⟩,Z1860,Z2541⟩,⟨⟨Z771,Z3323,Z771,Z771⟩,⟨Z1439,Z3980,Z1439,Z1439⟩,(R Z2034 u36 36),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2823,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3596,Z1004,Z1004⟩,⟨Z1571,(R Z4092 u107 107),Z1571,Z1571⟩,Z2329⟩,⟨⟨Z477,(R u57 Z2928 57),Z477,Z477⟩,⟨Z1172,Z3787,Z1172,Z1172⟩,(R u65 Z1684 65),Z2448⟩,⟨⟨(R u6 Z648 6),Z3204,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1327,Z3923,Z1327,Z1327⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨(R u1 Z804 1),Z3380,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1477 u125 125),Z4000,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u57 Z2076 57),Z2729⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z875 84),Z3433,(R u84 Z875 84),(R u84 Z875 84)⟩,⟨Z1508,Z4024,Z1508,Z1508⟩,Z2179⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2854,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z3661,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1604,(R Z4125 u107 107),Z1604,Z1604⟩,Z2363⟩,⟨⟨Z540,(R u60 (R u57 Z3002 57) 60),Z540,Z540⟩,⟨(R u57 Z1231 57),Z3835,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1778 100),Z2480⟩,⟨⟨(R u7 Z697 7),Z3255,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1372,Z3948,Z1372,Z1372⟩,(R u70 Z1950 70),Z2616⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2785,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z928 84),Z3500,(R u84 Z928 84),(R u84 Z928 84)⟩,⟨Z1528,Z4058,Z1528,Z1528⟩,(R u60 Z2239 60)⟩,⟨⟨Z391,Z2888,Z391,Z391⟩,⟨(R u70 Z1099 70),Z3718,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1626,Z4143,Z1626,Z1626⟩,Z2390⟩,⟨⟨Z577,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z577,Z577⟩,⟨Z1270,Z3880,Z1270,Z1270⟩,(R u100 Z1840 100),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z732 71),Z3306,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u84 Z1403 84),Z3966,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u71 Z1994 71),Z2644⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2805,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z985 84),Z3570,(R u84 Z985 84),(R u84 Z985 84)⟩,⟨Z1552,Z4077,Z1552,Z1552⟩,Z2307⟩,⟨⟨Z440,Z2909,Z440,Z440⟩,⟨(R u71 Z1139 71),Z3758,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R u1 Z1655 1),Z4164,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2424⟩,⟨⟨Z622,(R (R Z3181 u58 58) u64 64),Z622,Z622⟩,⟨Z1311,Z3908,Z1311,Z1311⟩,(R Z1875 u5 5),Z2548⟩,⟨⟨Z778,Z3331,Z778,Z778⟩,⟨Z1452,Z3986,Z1452,Z1452⟩,(R u100 Z2043 100),(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2834,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3613,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1576,Z4096,Z1576,Z1576⟩,Z2334⟩,⟨⟨Z495,(R u121 Z2933 121),Z495,Z495⟩,⟨Z1191,Z3801,Z1191,Z1191⟩,Z1701,(R Z2460 u64 64)⟩,⟨⟨(R u70 Z661 70),(R Z3208 u125 125),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1345,Z3927,Z1345,Z1345⟩,(R u6 Z1914 6),Z2585⟩,⟨⟨(R u65 Z821 65),Z3386,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4004,Z1481,Z1481⟩,(R u57 Z2083 57),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z882 84),Z3445,(R u84 Z882 84),(R u84 Z882 84)⟩,⟨Z1512,Z4028,Z1512,Z1512⟩,Z2194⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2858,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3668,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R Z1612 u64 64),(R Z4130 u107 107),(R Z1612 u64 64),(R Z1612 u64 64)⟩,(R Z2376 u106 106)⟩,⟨⟨Z555,(R u57 Z3012 57),Z555,Z555⟩,⟨Z1237,Z3841,Z1237,Z1237⟩,(R u100 Z1827 100),Z2484⟩,⟨⟨(R u7 Z704 7),(R Z3259 u125 125),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1376,Z3952,Z1376,Z1376⟩,(R u7 Z1962 7),Z2623⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2790,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z3519,Z935,Z935⟩,⟨Z1534,Z4063,Z1534,Z1534⟩,(R (R (R Z2272 u106 106) u107 107) u124 124)⟩,⟨⟨(R u65 Z403 65),Z2892,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1105,Z3724,Z1105,Z1105⟩,⟨Z1633,Z4148,Z1633,Z1633⟩,Z2395⟩,⟨⟨Z590,(R u57 Z3111 57),Z590,Z590⟩,⟨Z1280,Z3884,Z1280,Z1280⟩,(R u100 Z1846 100),(R u121 Z2522 121)⟩,⟨⟨Z752,(R Z3313 u124 124),Z752,Z752⟩,⟨(R u84 Z1409 84),Z3970,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u71 Z2002 71),Z2648⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2811,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z990 84),Z3577,(R u84 Z990 84),(R u84 Z990 84)⟩,⟨Z1562,Z4082,Z1562,Z1562⟩,Z2315⟩,⟨⟨Z450,(R u57 Z2920 57),Z450,Z450⟩,⟨(R u71 Z1148 71),Z3762,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1661,(R Z2433 u107 107)⟩,⟨⟨(R Z630 u69 69),Z3196,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1318,Z3912,Z1318,Z1318⟩,Z1883,(R Z2563 u58 58)⟩,⟨⟨Z787,Z3339,Z787,Z787⟩,⟨Z1459,Z3990,Z1459,Z1459⟩,Z2051,Z2707⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2838,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3619,Z1035,Z1035⟩,⟨Z1582,Z4101,Z1582,Z1582⟩,Z2339⟩,⟨⟨Z506,(R u121 Z2938 121),Z506,Z506⟩,⟨Z1198,Z3809,Z1198,Z1198⟩,(R u100 Z1720 100),Z2464⟩,⟨⟨(R u70 Z670 70),(R Z3232 u64 64),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1353,Z3931,Z1353,Z1353⟩,(R u6 Z1921 6),Z2589⟩,⟨⟨(R u65 Z832 65),Z3412,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1486,Z4008,Z1486,Z1486⟩,Z2121,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3471,Z896,Z896⟩,⟨Z1517,Z4049,Z1517,Z1517⟩,Z2224⟩,⟨⟨(R u1 Z370 1),Z2866,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z3691,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1617,Z4134,Z1617,Z1617⟩,(R Z2381 u106 106)⟩,⟨⟨Z560,(R u121 Z3036 121),Z560,Z560⟩,⟨(R u121 Z1252 121),Z3868,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1832 100),Z2488⟩,⟨⟨(R u71 Z717 71),Z3292,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u60 Z1382 60),(R Z3958 u106 106),(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u7 Z1971 7),Z2636⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2794,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z3546,Z950,Z950⟩,⟨Z1539,Z4068,Z1539,Z1539⟩,Z2289⟩,⟨⟨(R u65 Z411 65),Z2896,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),Z3735,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1637,Z4153,Z1637,Z1637⟩,Z2401⟩,⟨⟨Z607,(R u57 Z3118 57),Z607,Z607⟩,⟨(R Z1293 u58 58),Z3898,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z1850 100),(R u121 Z2529 121)⟩,⟨⟨Z761,Z3318,Z761,Z761⟩,⟨(R u84 Z1418 84),Z3976,(R u84 Z1418 84),(R u84 Z1418 84)⟩,Z2011,(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2817,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z1000 84),Z3582,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1566,Z4086,Z1566,Z1566⟩,(R Z2325 u125 125)⟩,⟨⟨(R Z469 u106 106),(R u57 Z2924 57),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1155 71),Z3778,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1676 65),Z2437⟩,⟨⟨(R u6 Z638 6),Z3200,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,(R Z3918 u106 106),Z1322,Z1322⟩,Z1890,Z2570⟩,⟨⟨Z792,Z3373,Z792,Z792⟩,⟨Z1466,(R Z3996 u107 107),Z1466,Z1466⟩,(R u57 Z2067 57),Z2723⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2843,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3633,Z1043,Z1043⟩,⟨Z1586,(R Z4116 u106 106),Z1586,Z1586⟩,Z2343⟩,⟨⟨(R Z524 u107 107),(R (R u121 Z2945 121) u125 125),(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u84 Z1207 84),Z3824,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R Z1744 u106 106),Z2468⟩,⟨⟨(R u70 Z677 70),(R Z3236 u64 64),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1362,Z3937,Z1362,Z1362⟩,(R u70 Z1935 70),Z2593⟩,⟨⟨Z840,Z3420,Z840,Z840⟩,⟨Z1491,Z4014,Z1491,Z1491⟩,Z2132,(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2756,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z868 u20 20),Z3428,(R Z868 u20 20),(R Z868 u20 20)⟩,⟨Z1499,(R Z4021 u106 106),Z1499,Z1499⟩,Z2172⟩,⟨⟨(R u71 Z312 71),Z2849,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3644,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1593,(R Z4122 u106 106),Z1593,Z1593⟩,Z2357⟩,⟨⟨Z530,Z2999,Z530,Z530⟩,⟨(R u57 Z1225 57),Z3829,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1769 u36 36),Z2475⟩,⟨⟨(R u7 Z691 7),Z3245,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1369,Z3943,Z1369,Z1369⟩,(R u70 Z1946 70),Z2604⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2782,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z921 u20 20),Z3495,(R Z921 u20 20),(R Z921 u20 20)⟩,⟨Z1523,Z4055,Z1523,Z1523⟩,(R u60 Z2233 60)⟩,⟨⟨(R u1 Z382 1),(R Z2884 u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z3712,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1623,Z4140,Z1623,Z1623⟩,Z2386⟩,⟨⟨Z574,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z574,Z574⟩,⟨(R u121 Z1261 121),Z3877,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1837 100),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z727 71),Z3300,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u60 Z1394 60),Z3963,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u71 Z1988 71),Z2641⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z2802,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z982 84),Z3564,(R u84 Z982 84),(R u84 Z982 84)⟩,⟨Z1547,Z4073,Z1547,Z1547⟩,Z2303⟩,⟨⟨Z433,Z2906,Z433,Z433⟩,⟨(R u7 Z1127 7),Z3754,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u1 Z1647 1),Z4160,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2416⟩,⟨⟨Z616,Z3178,Z616,Z616⟩,⟨Z1307,Z3903,Z1307,Z1307⟩,Z1866,Z2544⟩,⟨⟨Z772,Z3325,Z772,Z772⟩,⟨Z1445,Z3983,Z1445,Z1445⟩,(R u100 Z2038 100),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2824,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z3602,Z1013,Z1013⟩,⟨Z1572,Z4093,Z1572,Z1572⟩,Z2330⟩,⟨⟨Z484,(R (R u57 Z2929 57) u58 58),Z484,Z484⟩,⟨(R Z1184 u20 20),Z3789,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u65 Z1685 65),(R Z2456 u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z3205 u125 125),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1328,Z3924,Z1328,Z1328⟩,Z1905,Z2581⟩,⟨⟨(R u1 Z806 1),Z3382,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1478 u125 125),Z4001,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2078 57),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3437,Z876,Z876⟩,⟨Z1509,Z4025,Z1509,Z1509⟩,Z2181⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2855,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3663,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R Z1609 u64 64),(R Z4126 u107 107),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2365⟩,⟨⟨Z550,(R u60 (R u57 Z3003 57) 60),Z550,Z550⟩,⟨(R u57 Z1232 57),Z3837,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1784,Z2481⟩,⟨⟨(R u7 Z700 7),Z3256,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1373,Z3949,Z1373,Z1373⟩,(R u70 Z1951 70),Z2618⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2786,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z929 84),Z3501,(R u84 Z929 84),(R u84 Z929 84)⟩,⟨Z1531,Z4059,Z1531,Z1531⟩,(R u60 Z2242 60)⟩,⟨⟨(R u65 Z396 65),Z2889,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z3719,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1627,Z4145,Z1627,Z1627⟩,Z2392⟩,⟨⟨Z578,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),Z578,Z578⟩,⟨Z1271,Z3881,Z1271,Z1271⟩,(R u100 Z1841 100),(R u57 Z2506 57)⟩,⟨⟨Z735,Z3310,Z735,Z735⟩,⟨Z1404,Z3967,Z1404,Z1404⟩,(R u71 Z1997 71),Z2645⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2806,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z986 84),Z3572,(R u84 Z986 84),(R u84 Z986 84)⟩,⟨Z1553,(R Z4079 u106 106),Z1553,Z1553⟩,Z2309⟩,⟨⟨Z442,Z2910,Z442,Z442⟩,⟨(R u71 Z1142 71),Z3759,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u1 Z1656 1),Z4167,(R u1 Z1656 1),(R u1 Z1656 1)⟩,(R Z2429 u107 107)⟩,⟨⟨Z625,(R Z3183 u58 58),Z625,Z625⟩,⟨Z1312,Z3909,Z1312,Z1312⟩,Z1879,Z2553⟩,⟨⟨Z781,Z3333,Z781,Z781⟩,⟨Z1453,Z3987,Z1453,Z1453⟩,Z2045,(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2835,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z3614,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1578,Z4097,Z1578,Z1578⟩,Z2335⟩,⟨⟨Z496,(R u121 Z2934 121),Z496,Z496⟩,⟨Z1193,Z3803,Z1193,Z1193⟩,Z1710,(R Z2461 u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z3209 u125 125),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1346,Z3928,Z1346,Z1346⟩,(R u6 Z1915 6),Z2586⟩,⟨⟨(R u65 Z824 65),Z3388,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1482,Z4005,Z1482,Z1482⟩,(R u121 Z2107 121),Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2766,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z884 84),Z3446,(R u84 Z884 84),(R u84 Z884 84)⟩,⟨Z1513,Z4030,Z1513,Z1513⟩,Z2195⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2859,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3670,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1614,(R Z4131 u107 107),Z1614,Z1614⟩,(R Z2377 u106 106)⟩,⟨⟨Z557,(R u57 Z3013 57),Z557,Z557⟩,⟨(R u121 Z1246 121),Z3854,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1828 100),Z2485⟩,⟨⟨(R u7 Z706 7),(R Z3260 u125 125),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1378,Z3953,Z1378,Z1378⟩,(R u7 Z1965 7),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2791,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z3521,Z937,Z937⟩,⟨Z1535,Z4064,Z1535,Z1535⟩,Z2276⟩,⟨⟨(R u65 Z405 65),Z2893,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z3727,Z1110,Z1110⟩,⟨Z1634,Z4149,Z1634,Z1634⟩,Z2396⟩,⟨⟨Z599,(R u57 Z3112 57),Z599,Z599⟩,⟨Z1281,Z3885,Z1281,Z1281⟩,(R u100 Z1847 100),(R u121 Z2523 121)⟩,⟨⟨Z755,(R Z3315 u124 124),Z755,Z755⟩,⟨(R u84 Z1412 84),Z3971,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u71 Z2003 71),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2813,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z992 84),Z3578,(R u84 Z992 84),(R u84 Z992 84)⟩,⟨Z1563,Z4083,Z1563,Z1563⟩,Z2317⟩,⟨⟨Z453,(R u57 Z2921 57),Z453,Z453⟩,⟨(R u71 Z1150 71),Z3763,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1670 65),(R Z2434 u107 107)⟩,⟨⟨(R Z631 u69 69),Z3197,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1319,Z3913,Z1319,Z1319⟩,Z1884,(R Z2565 u58 58)⟩,⟨⟨Z789,Z3341,Z789,Z789⟩,⟨Z1460,(R Z3993 u106 106),Z1460,Z1460⟩,(R u100 Z2054 100),Z2713⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2839,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3620,Z1037,Z1037⟩,⟨Z1583,(R (R Z4113 u106 106) u107 107),Z1583,Z1583⟩,Z2340⟩,⟨⟨Z512,(R u121 Z2942 121),Z512,Z512⟩,⟨(R u84 Z1200 84),Z3817,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R u100 Z1722 100),Z2465⟩,⟨⟨(R u70 Z673 70),(R Z3233 u64 64),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z3932,Z1354,Z1354⟩,(R u6 Z1923 6),Z2590⟩,⟨⟨(R u65 Z834 65),Z3413,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1487,Z4011,Z1487,Z1487⟩,Z2124,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3472,Z898,Z898⟩,⟨Z1518,Z4050,Z1518,Z1518⟩,(R u60 Z2226 60)⟩,⟨⟨(R u1 Z373 1),Z2871,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z3696,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1619,Z4135,Z1619,Z1619⟩,Z2382⟩,⟨⟨Z563,(R u121 Z3038 121),Z563,Z563⟩,⟨(R u121 Z1255 121),Z3873,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1833 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3293,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u60 Z1385 60),(R Z3959 u107 107),(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u7 Z1974 7),Z2637⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2796,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z978 84),Z3550,(R u84 Z978 84),(R u84 Z978 84)⟩,⟨Z1541,Z4069,Z1541,Z1541⟩,Z2297⟩,⟨⟨(R u65 Z412 65),Z2899,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1120 7),Z3737,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1638,Z4154,Z1638,Z1638⟩,Z2404⟩,⟨⟨Z609,(R u57 Z3122 57),Z609,Z609⟩,⟨(R Z1294 u58 58),Z3899,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u100 Z1851 100),(R u121 Z2531 121)⟩,⟨⟨Z766,Z3319,Z766,Z766⟩,⟨(R Z1424 u124 124),Z3977,(R Z1424 u124 124),(R Z1424 u124 124)⟩,Z2019,Z2674⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2819,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z1001 84),Z3589,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1567,Z4088,Z1567,Z1567⟩,(R Z2326 u125 125)⟩,⟨⟨(R Z472 u106 106),(R u57 Z2925 57),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1156 71),Z3780,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1679 65),Z2440⟩,⟨⟨(R u6 Z642 6),Z3201,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1323,(R Z3919 u107 107),Z1323,Z1323⟩,Z1892,Z2571⟩,⟨⟨(R u1 Z795 1),Z3375,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1468,Z3997,Z1468,Z1468⟩,(R u57 Z2070 57),Z2724⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2844,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3635,Z1045,Z1045⟩,⟨Z1587,(R Z4117 u106 106),Z1587,Z1587⟩,Z2345⟩,⟨⟨(R Z525 u107 107),(R u121 Z2977 121),(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1213,Z3825,Z1213,Z1213⟩,Z1746,Z2469⟩,⟨⟨(R u70 Z679 70),Z3237,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,Z3938,Z1365,Z1365⟩,(R u70 Z1938 70),Z2594⟩,⟨⟨Z845,Z3422,Z845,Z845⟩,⟨Z1492,Z4016,Z1492,Z1492⟩,(R Z2138 u58 58),(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z872 84),Z3430,(R u84 Z872 84),(R u84 Z872 84)⟩,⟨Z1500,(R Z4022 u107 107),Z1500,Z1500⟩,Z2174⟩,⟨⟨(R u71 Z313 71),Z2850,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z3645,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1598,(R Z4123 u107 107),Z1598,Z1598⟩,Z2358⟩,⟨⟨Z533,(R u60 (R u57 Z3000 57) 60),Z533,Z533⟩,⟨(R u57 Z1226 57),Z3830,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1773 100),Z2476⟩,⟨⟨(R u7 Z694 7),Z3246,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1370,Z3944,Z1370,Z1370⟩,(R u70 Z1947 70),Z2607⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2783,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z925 84),Z3496,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1525,Z4056,Z1525,Z1525⟩,(R u60 Z2235 60)⟩,⟨⟨(R u1 Z383 1),Z2886,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),Z3713,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1624,Z4141,Z1624,Z1624⟩,Z2388⟩,⟨⟨Z575,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188),Z575,Z575⟩,⟨Z1263,Z3878,Z1263,Z1263⟩,(R u100 Z1838 100),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z729 71),Z3304,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1396 u20 20),Z3964,(R Z1396 u20 20),(R Z1396 u20 20)⟩,(R u71 Z1991 71),Z2642⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2803,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z983 84),Z3566,(R u84 Z983 84),(R u84 Z983 84)⟩,⟨Z1549,Z4075,Z1549,Z1549⟩,Z2304⟩,⟨⟨Z434,Z2907,Z434,Z434⟩,⟨(R u7 Z1129 7),Z3756,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R u1 Z1650 1),Z4161,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2418⟩,⟨⟨Z618,(R (R Z3179 u58 58) u64 64),Z618,Z618⟩,⟨Z1308,Z3904,Z1308,Z1308⟩,Z1869,Z2545⟩,⟨⟨Z775,Z3327,Z775,Z775⟩,⟨Z1450,Z3984,Z1450,Z1450⟩,Z2039,(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2829,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3610,Z1019,Z1019⟩,⟨Z1573,Z4094,Z1573,Z1573⟩,Z2332⟩,⟨⟨Z490,(R u121 Z2930 121),Z490,Z490⟩,⟨(R Z1186 u20 20),Z3793,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1687,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z651 6),(R Z3206 u125 125),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1334,Z3925,Z1334,Z1334⟩,(R u6 Z1909 6),Z2583⟩,⟨⟨(R u1 Z808 1),Z3384,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1479 u125 125),Z4002,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u57 Z2080 57),Z2732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3441,Z878,Z878⟩,⟨Z1510,Z4026,Z1510,Z1510⟩,Z2191⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2856,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3665,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨(R Z1610 u64 64),(R Z4127 u107 107),(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2369⟩,⟨⟨Z551,(R u57 Z3010 57),Z551,Z551⟩,⟨(R u57 Z1234 57),Z3839,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1798 u107 107),Z2482⟩,⟨⟨(R u7 Z701 7),Z3257,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1374,Z3950,Z1374,Z1374⟩,Z1952,Z2620⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2787,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z931 84),Z3505,(R u84 Z931 84),(R u84 Z931 84)⟩,⟨Z1532,Z4061,Z1532,Z1532⟩,(R Z2245 u36 36)⟩,⟨⟨(R u65 Z399 65),Z2890,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z3721,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1628,Z4146,Z1628,Z1628⟩,Z2393⟩,⟨⟨Z579,(R u57 Z3106 57),Z579,Z579⟩,⟨Z1272,Z3882,Z1272,Z1272⟩,(R u100 Z1842 100),(R u121 Z2516 121)⟩,⟨⟨Z739,(R Z3311 u124 124),Z739,Z739⟩,⟨(R u84 Z1406 84),Z3968,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u71 Z1999 71),Z2646⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2807,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z988 84),Z3574,(R u84 Z988 84),(R u84 Z988 84)⟩,⟨Z1555,(R Z4080 u107 107),Z1555,Z1555⟩,Z2311⟩,⟨⟨Z443,Z2911,Z443,Z443⟩,⟨(R u71 Z1144 71),Z3760,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1658 1),(R Z2430 u107 107)⟩,⟨⟨(R Z627 u69 69),(R (R Z3184 u58 58) u64 64),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1316,Z3910,Z1316,Z1316⟩,Z1880,Z2557⟩,⟨⟨Z784,Z3335,Z784,Z784⟩,⟨Z1456,Z3988,Z1456,Z1456⟩,(R u100 Z2048 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2836,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z3615,Z1032,Z1032⟩,⟨Z1579,Z4098,Z1579,Z1579⟩,Z2336⟩,⟨⟨Z501,(R u121 Z2936 121),Z501,Z501⟩,⟨(R u84 Z1194 84),Z3805,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R Z1715 u36 36),Z2462⟩,⟨⟨(R u70 Z667 70),Z3211,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1348,Z3929,Z1348,Z1348⟩,(R u6 Z1918 6),Z2587⟩,⟨⟨(R u65 Z828 65),Z3390,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1483,Z4006,Z1483,Z1483⟩,(R u121 Z2109 121),Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z886 84),Z3467,(R u84 Z886 84),(R u84 Z886 84)⟩,⟨Z1514,Z4031,Z1514,Z1514⟩,Z2196⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2860,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3689,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1615,Z4132,Z1615,Z1615⟩,(R Z2378 u106 106)⟩,⟨⟨Z558,(R u57 Z3014 57),Z558,Z558⟩,⟨(R u121 Z1249 121),Z3861,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1830 100),Z2486⟩,⟨⟨Z709,(R Z3261 u125 125),Z709,Z709⟩,⟨(R u60 Z1379 60),Z3954,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u7 Z1967 7),Z2629⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z3524,Z939,Z939⟩,⟨Z1537,(R Z4066 u106 106),Z1537,Z1537⟩,Z2278⟩,⟨⟨(R u65 Z408 65),Z2894,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1113 7),Z3729,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1635,Z4151,Z1635,Z1635⟩,Z2398⟩,⟨⟨(R Z601 u5 5),(R u57 Z3116 57),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z3886,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z1848 100),(R u121 Z2525 121)⟩,⟨⟨Z758,(R Z3316 u124 124),Z758,Z758⟩,⟨Z1413,Z3972,Z1413,Z1413⟩,(R u71 Z2004 71),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2814,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z998 84),Z3579,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1564,Z4084,Z1564,Z1564⟩,Z2320⟩,⟨⟨Z459,(R u57 Z2922 57),Z459,Z459⟩,⟨(R u71 Z1152 71),Z3775,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1673 65),Z2435⟩,⟨⟨Z633,Z3198,Z633,Z633⟩,⟨Z1320,Z3914,Z1320,Z1320⟩,Z1886,(R Z2567 u58 58)⟩,⟨⟨Z790,Z3353,Z790,Z790⟩,⟨Z1462,(R Z3994 u106 106),Z1462,Z1462⟩,Z2061,Z2721⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2840,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z3627,Z1039,Z1039⟩,⟨Z1584,(R Z4114 u106 106),Z1584,Z1584⟩,Z2341⟩,⟨⟨Z521,(R u121 Z2943 121),Z521,Z521⟩,⟨(R u84 Z1202 84),Z3818,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1725,Z2466⟩,⟨⟨(R u70 Z674 70),(R Z3234 u64 64),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1355,Z3935,Z1355,Z1355⟩,(R u6 Z1924 6),Z2591⟩,⟨⟨(R u65 Z835 65),Z3415,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1488,Z4012,Z1488,Z1488⟩,Z2128,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z3475,Z913,Z913⟩,⟨Z1519,(R Z4052 u106 106),Z1519,Z1519⟩,Z2227⟩,⟨⟨(R u1 Z376 1),(R Z2880 u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z3707,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1620,Z4136,Z1620,Z1620⟩,Z2383⟩,⟨⟨Z566,(R u121 Z3040 121),Z566,Z566⟩,⟨(R u121 Z1257 121),Z3874,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1834 100),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z721 71),Z3294,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1387,(R Z3960 u107 107),Z1387,Z1387⟩,(R u7 Z1976 7),Z2638⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2797,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z979 84),Z3551,(R u84 Z979 84),(R u84 Z979 84)⟩,⟨Z1544,Z4070,Z1544,Z1544⟩,Z2298⟩,⟨⟨Z417,Z2900,Z417,Z417⟩,⟨(R u7 Z1122 7),Z3739,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1639,Z4156,Z1639,Z1639⟩,Z2410⟩,⟨⟨Z610,(R u57 Z3123 57),Z610,Z610⟩,⟨Z1300,Z3900,Z1300,Z1300⟩,Z1852,(R u121 Z2532 121)⟩,⟨⟨Z768,Z3320,Z768,Z768⟩,⟨Z1428,Z3978,Z1428,Z1428⟩,Z2025,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2820,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z1002 84),Z3591,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1569,Z4089,Z1569,Z1569⟩,(R Z2327 u125 125)⟩,⟨⟨(R Z473 u106 106),(R u57 Z2926 57),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1158,Z3784,Z1158,Z1158⟩,(R u65 Z1681 65),Z2442⟩,⟨⟨(R u6 Z644 6),Z3202,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1324,(R Z3920 u107 107),Z1324,Z1324⟩,Z1895,Z2573⟩,⟨⟨(R u1 Z798 1),Z3376,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1471,Z3998,Z1471,Z1471⟩,(R u57 Z2072 57),Z2725⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2845,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z3639,Z1048,Z1048⟩,⟨Z1588,(R Z4118 u106 106),Z1588,Z1588⟩,Z2346⟩,⟨⟨(R Z526 u107 107),(R u121 Z2979 121),(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1216,Z3826,Z1216,Z1216⟩,Z1760,Z2470⟩,⟨⟨Z682,Z3242,Z682,Z682⟩,⟨Z1366,Z3939,Z1366,Z1366⟩,(R u70 Z1940 70),Z2595⟩,⟨⟨Z854,Z3424,Z854,Z854⟩,⟨Z1493,Z4017,Z1493,Z1493⟩,(R Z2140 u58 58),Z2753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437917 ok2437917)
