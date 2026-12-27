import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1866664 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3440925) (lf 286739) (lf 286739)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 106390194929471083827036192)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (lf 91880723694654925561987088) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 32437673631771) (lf 139271) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023577) (lf 1531274456747122756) (lf 69826572574799)) (node (node (lf 8264866511433774596240) (lf 125355600674856) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 999920078253867162) (lf 2105473))) (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 125359358771296) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 9445746397716005126304)) (node (node (lf 46732801187861) (lf 3539313) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 14832738501) (lf 1071986469458690218)) (node (node (lf 1286173) (lf 15704342535) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 14564352151) (lf 141303419347177)) (node (node (lf 55528088969251) (lf 131953475846196) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956079) (lf 68725718556749) (lf 141304224751841))) (node (node (node (lf 368657) (lf 3227973) (lf 368657) (lf 368657)) (node (lf 15906218155) (lf 1032294) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 130307766132963)) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 103915996995733) (lf 14966972615) (lf 68727060930637)) (node (node (lf 14832607389) (lf 15033171985) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 66526963769369) (lf 991335)) (node (node (lf 125906229502117) (lf 109963645616186) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 139103322218653) (lf 3326211))) (node (node (node (lf 1695903) (lf 3473749) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 84628054252196339615170568) (lf 14228168788) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 855785096552530086) (lf 132506252353741) (lf 139104396091597)) (node (node (lf 14966841503) (lf 123155503644696) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 136904298930377) (lf 2072701)) (node (node (lf 819750800901554310) (lf 12885737536) (lf 819750800901554310) (lf 819750800901554310)) (lf 9445602264933595545760) (lf 15101321435) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 128657088397396) (lf 58827831894059) (lf 58827831894059)) (lf 46734412161093) (lf 123710025212065)) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 6241755211) (lf 1117024664621449416)) (node (node (lf 10404224882845128286226) (lf 12080021511) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 12544200349672429617172) (lf 132507192090799)) (node (node (lf 11208532131) (lf 138549740404776) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 1810525) (lf 70927023841345))) (node (node (node (lf 188423) (lf 3506485) (lf 188423) (lf 188423)) (node (lf 3288703019) (lf 136354475212896) (lf 3288703019) (lf 3288703019)) (lf 7822338331541218279556) (lf 15369789635)) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 5436465227) (lf 1941613)) (node (node (lf 4093911069) (lf 16644104312) (lf 4093911069) (lf 4093911069)) (lf 7084382990303170461848) (lf 14966907031) (lf 141303419314385)) (node (node (lf 55528894308389) (lf 105565330604086) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 123709890977997) (lf 141304224555201))) (node (node (node (lf 1679517) (lf 3457353) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 15704506474) (lf 12684992677) (lf 12684992677)) (lf 99135754527523827993837576) (lf 130307497681061)) (node (node (lf 100615985504407) (lf 3539327) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 1712209) (lf 110016382146554406048989228)) (node (node (lf 4228128799) (lf 15704342545) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 16711885013) (lf 2039929)) (node (node (lf 8412526040113556504708) (lf 125356808634426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96718788228421268288241696) (lf 8265136760400524181660) (lf 3547567))) (node (node (node (lf 270353) (lf 3391835) (lf 270353) (lf 270353)) (lf 16040452267) (lf 58829979623499) (lf 62129454243913)) (node (node (lf 101715094462613) (lf 15301640197) (lf 101715094462613) (lf 101715094462613)) (lf 855784546461073558) (lf 8855446076609906966672) (lf 9298240007368016167116)) (node (node (lf 53330676293663) (lf 131951596797976) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 1794139) (lf 1711438235534327868)) (node (node (lf 89464347826477860678582280) (lf 138551351017536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4765294659) (lf 15101321375) (lf 3277077)))) (node (node (node (node (lf 1597587) (lf 3506473) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 14228111444) (lf 102816082665643) (lf 102816082665643)) (lf 97926090784102505085681668) (lf 123709890961617)) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 7315628109) (lf 1925227)) (node (node (lf 120409073885339) (lf 13422362631) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 121510599237781) (lf 1974385)) (node (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 51133398294605) (lf 70927023611969))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 7315267629) (lf 128658162139236) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 1053967672365564066)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (lf 33538661720085) (lf 7449862223) (lf 62129722712109)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 122060287819926) (lf 9445818464107210014896)) (node (node (lf 99517145063587) (lf 123157516910646) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372719) (lf 139103053766869) (lf 1157563659344150720))) (node (node (node (lf 385041) (lf 3195211) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 110514274869385) (lf 128108474179749)) (node (node (lf 12282159251) (lf 11275378728) (lf 12282159251) (lf 12282159251)) (lf 846777897163456660) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 16711885001) (lf 141303956054201)) (node (node (lf 56628540153895) (lf 136351925076026) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744829) (lf 9298167940976408625308) (lf 3195149))) (node (node (node (lf 1319057) (lf 3318163) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 120410416455883) (lf 62129454227497)) (node (node (lf 101715631349909) (lf 15704342533) (lf 101715631349909) (lf 101715631349909)) (lf 31339772813337) (lf 14295916739) (lf 9298226494919463764140)) (node (node (lf 53330676293657) (lf 98967321215016) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 12765570287955624935450) (lf 141304224522429)) (node (node (lf 101716705222821) (lf 123158724870216) (lf 101716705222821) (lf 101716705222821)) (lf 14161584323) (lf 1843297) (lf 3408153)))) (node (node (node (node (lf 172037) (lf 3309867) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 128657491050586) (lf 129205167038635) (lf 129205167038635)) (lf 125907571876035) (lf 141302345474209)) (node (node (lf 46731190509587) (lf 3441009) (lf 46731190509587) (lf 46731190509587)) (lf 8855301943827363070096) (lf 15906480331) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 15033491552) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 990910679573217428) (lf 111225898279995991998988336)) (node (node (lf 15235113123) (lf 123157382692916) (lf 15235113123) (lf 15235113123)) (lf 35738356244511) (lf 68725987057749) (lf 70926889394241))) (node (node (node (lf 6198790635083801870468) (lf 3473729) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238059478307651620) (lf 15704342630) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13490512067) (lf 1603340847951945764)) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136010772) (lf 16040730831) (lf 68726792478765)) (node (node (lf 12684894365) (lf 12215001142) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 53332287332377) (lf 1859763)) (node (node (lf 125906229436579) (lf 136351656640566) (lf 125906229436579) (lf 125906229436579)) (lf 864796144299327662) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 1302663) (lf 3342673) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 128107132035269) (lf 1044961022799544484)) (node (node (lf 18143619768329) (lf 12885426181) (lf 18143619768329) (lf 18143619768329)) (lf 101717107859607) (lf 123709085573325) (lf 139104127639757)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 136904298930389) (lf 140754200232120)) (node (node (lf 100617059360931) (lf 116561118134336) (lf 100617059360931) (lf 100617059360931)) (lf 106115557171361) (lf 53332690034719) (lf 3326221))) (node (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 120410416439491) (lf 136905372803301)) (node (node (lf 7969822186296669536392) (lf 16644087928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 1728659) (lf 69826572574827)) (node (node (lf 123705863938201) (lf 109962437656616) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 122610379350171) (lf 140754468700348)) (node (node (lf 128104447385737) (lf 131954818023496) (lf 128104447385737) (lf 128104447385737)) (lf 14161633475) (lf 106390194929471084095537232) (lf 3522841))))) (node (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 8560118009301034107016) (lf 123159530176596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 106390194929469984315408416)) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 1679437) (lf 136905372803273)) (node (node (lf 50029859676187) (lf 10200743943) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719541) (lf 1531274456747122708) (lf 69826572574767)) (node (node (lf 8265006124671624773776) (lf 11275124776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 999920078253801626) (lf 70927023841401))) (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 15033221216) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 9445746397715736690848)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550856883) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 15704580202) (lf 2214830107) (lf 2214830107)) (lf 136902151184553) (lf 14967054487) (lf 132507057856721)) (node (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 105180088500219139439820828) (lf 141304224751809))) (node (node (node (lf 630801) (lf 3342661) (lf 630801) (lf 630801)) (node (lf 11879686309) (lf 131957099724906) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 128108474425541)) (node (node (lf 10256632915856606773254) (lf 3359103) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103916265447573) (lf 16040714439) (lf 68727060930605)) (node (node (lf 8117414157133615939732) (lf 15033573472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 66526426767385) (lf 1040487)) (node (node (lf 6641602578041397330052) (lf 116560715481146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1581121) (lf 139103053717709) (lf 3449251))) (node (node (node (lf 1695919) (lf 3490133) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 84628054252200188107210760) (lf 14630469637) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 855785096552530070) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 136904298930329) (lf 68726792364093)) (node (node (lf 1384489) (lf 128655746220096) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 123710025195727) (lf 3358995)))) (node (node (node (node (lf 1335431) (lf 3408169) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 131955623329876) (lf 58827831861283) (lf 58827831861283)) (lf 55530505183301) (lf 123710025179345)) (node (node (lf 12013723795) (lf 3359083) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 5436448837) (lf 1080992018976014504)) (node (node (lf 10404368998033204142098) (lf 12080701492) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719529) (lf 121510330785941) (lf 131957436268750)) (node (node (lf 11476967587) (lf 11275321384) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 53332555817045) (lf 70927023808577))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 3020251173) (lf 138553498501216) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 15369789603)) (node (node (lf 117108525670547) (lf 3473785) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 7449747535) (lf 62129722712165)) (node (node (lf 6241361941) (lf 16912539772) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 122060287918278) (lf 141303419314353)) (node (node (lf 55528894341157) (lf 109963377180726) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405495) (lf 139103322218715) (lf 141303956250849))) (node (node (node (lf 1679533) (lf 3490121) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 136355548954736) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485877768) (lf 125909316706469)) (node (node (lf 10671562903) (lf 10200743941) (lf 10671562903) (lf 10671562903)) (lf 846777897163571348) (lf 62127843434569) (lf 132507057873125)) (node (node (lf 6375612447) (lf 16107044881) (lf 6375612447) (lf 6375612447)) (lf 846779546229620890) (lf 14564368537) (lf 13872528070709319761976)) (node (node (lf 8412526040113757855876) (lf 12483084346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96718788228421268288176160) (lf 9298167940976811344028) (lf 3383707))) (node (node (node (lf 401425) (lf 3440987) (lf 401425) (lf 401425)) (lf 12819226791) (lf 58829979607107) (lf 62129454243881)) (node (node (lf 119307280507029) (lf 15301910628) (lf 119307280507029) (lf 119307280507029)) (lf 1515577) (lf 8855446076609906933904) (lf 9298240007368016167084)) (node (node (lf 35736342732825) (lf 136349643374616) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 52233044189211) (lf 1711436585126035516)) (node (node (lf 89464347826477860678565896) (lf 12885934144) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5033730115) (lf 14967070927) (lf 3211543)))) (node (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 123159932829786) (lf 129204361732267) (lf 129204361732267)) (lf 97926681079912863791333380) (lf 141302345474265)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 14027432139) (lf 1630363545496281162)) (node (node (lf 102815008776339) (lf 13422878792) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 119311307415701) (lf 62129856946257)) (node (node (lf 12013854883) (lf 109963242962996) (lf 12013854883) (lf 12013854883)) (lf 9298023808193998979228) (lf 68725718605909) (lf 70926889590849))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 4094009381) (lf 131956697071716) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 1876069)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476644) (lf 14027448523) (lf 68726792478821)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 1414163272302936090) (lf 122059885166742) (lf 9445818464107209818288)) (node (node (lf 125905424130211) (lf 125356540198966) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372703) (lf 121510733455517) (lf 1157563658807279808))) (node (node (node (lf 647185) (lf 3342667) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 16644030584) (lf 3288719403) (lf 3288719403)) (lf 128107668906183) (lf 130307497435301)) (node (node (lf 12282224791) (lf 12080021509) (lf 12282224791) (lf 12282224791)) (lf 1499191) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 14564270233) (lf 136904835801273)) (node (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744817) (lf 1826911) (lf 3244301))) (node (node (node (lf 1450129) (lf 3375457) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 120410282221763) (lf 66527500738633)) (node (node (lf 101715094446217) (lf 15704563818) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558569) (lf 14295916691) (lf 9298240007367613317292)) (node (node (lf 87046200935750735069642768) (lf 100066832859176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187741) (lf 1558296054712582170) (lf 139104127525053)) (node (node (lf 128104984289445) (lf 125357748158536) (lf 128104984289445) (lf 128104984289445)) (lf 15235326147) (lf 53332689952801) (lf 3424537)))) (node (node (node (node (lf 303109) (lf 3457325) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 131956025983066) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 9445746397716005191888)) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 14027432133) (lf 131407411962059)) (node (node (lf 981871590655615122) (lf 15301927012) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 972894631594852500) (lf 111225898279995991730552880)) (node (node (lf 8338730055520019054755) (lf 125356405981236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956091) (lf 53332555767837) (lf 70926620958785))) (node (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686315) (lf 16107044966) (lf 11879686315) (lf 11879686315)) (lf 13893181639) (lf 1603338648727093284)) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11363464596172608667668) (lf 13893198023) (lf 68727060930661)) (node (node (lf 14832378013) (lf 13422362641) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 66526426865737) (lf 1728691)) (node (node (lf 99517413531813) (lf 138550679928886) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299327646) (lf 139103322218709) (lf 3219847))) (node (node (node (lf 1433735) (lf 3375445) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 128107668906181) (lf 1062975421309026468)) (node (node (lf 31337759301641) (lf 12885991488) (lf 31337759301641) (lf 31337759301641)) (lf 105015642841239) (lf 132505178595529) (lf 139104127639725)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 136903762026697) (lf 136904768684216)) (node (node (lf 783718705347707014) (lf 119859653066816) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728433) (lf 69825498701855) (lf 3162383))) (node (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 7969822190145161576584) (lf 16912523388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 14698569923) (lf 69826572574823)) (node (node (lf 123708011454621) (lf 116559507521576) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 122610245001371) (lf 139104060407996)) (node (node (lf 101716705222793) (lf 136352864600136) (lf 101716705222793) (lf 101716705222793)) (lf 15235375299) (lf 106389051217826615441096736) (lf 3162395))))) (node (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 123710025212121)) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 5436448843) (lf 136905372803241)) (node (node (lf 50031738724379) (lf 10201653272) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974313) (lf 1531272257522401300) (lf 69826438324327)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 990912328639266970) (lf 70927023841393))) (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 128657893703776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 9445746396616225063072)) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (lf 12282388643) (lf 15906611405) (lf 1062978719843958954)) (node (node (lf 4093878299) (lf 16107044871) (lf 4093878299) (lf 4093878299)) (lf 136902151184537) (lf 14564253847) (lf 132507057856689)) (node (node (lf 29140078370853) (lf 12080627764) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 105181121517887267174711324) (lf 141304224686305))) (node (node (node (lf 9887797121271134814212) (lf 3408201) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12685025453) (lf 136355146301546) (lf 12685025453) (lf 12685025453)) (lf 57729796874249) (lf 128108474425509)) (node (node (lf 100615582834835) (lf 3383707) (lf 100615582834835) (lf 100615582834835)) (lf 101716973625493) (lf 16040845519) (lf 68726792429645)) (node (node (lf 1302559) (lf 835601) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 15101272277) (lf 1040439)) (node (node (lf 8412490009117514285188) (lf 119859250413626) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 70922862583841) (lf 139103053717661) (lf 3482023))) (node (node (node (lf 927837191354318982) (lf 3539285) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 84628054252200188107194376) (lf 15033171973) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 828762948696850582) (lf 8265082710607389065360) (lf 139104127590605)) (node (node (lf 35736342749213) (lf 10201382936) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311925) (lf 136903761928345) (lf 1711438235534458972)) (node (node (lf 89464347826477860678582308) (lf 131954281152576) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933327044768) (lf 123710025195679) (lf 3522835)))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 136353669906516) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 141302345490649)) (node (node (lf 12013756563) (lf 3391851) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 6241787981) (lf 1117024664621220008)) (node (node (lf 120407194837147) (lf 12214919222) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 117112149942421) (lf 131957436268718)) (node (node (lf 12013838499) (lf 100067638165556) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 68725987057755) (lf 70927023743073))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 7315234859) (lf 15033417824) (lf 7315234859) (lf 7315234859)) (lf 8412670170696942895236) (lf 15772442819)) (node (node (lf 117110136283283) (lf 3506553) (lf 117110136283283) (lf 117110136283283)) (lf 6863008549520194945170) (lf 5302214727) (lf 68727060930667)) (node (node (lf 85837127663781805736280084) (lf 1032199) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414164371881812010) (lf 122060287918230) (lf 132506789224625)) (node (node (lf 88255274378863047984037892) (lf 116560447045686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405487) (lf 123709890977949) (lf 141303956250817))) (node (node (node (lf 918828892453732484) (lf 3539273) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 138554572243056) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485861384) (lf 130307766132933)) (node (node (lf 12282175639) (lf 10201636888) (lf 12282175639) (lf 12282175639)) (lf 828761849185206420) (lf 62128917192783) (lf 139104396091627)) (node (node (lf 6375596055) (lf 1032209) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 16711950553) (lf 141303956185305)) (node (node (lf 1368103) (lf 128655343566906) (lf 1368103) (lf 1368103)) (lf 96718788228421268019740704) (lf 9298167940976811278492) (lf 3227913))) (node (node (node (lf 663569) (lf 3277149) (lf 663569) (lf 663569)) (lf 16040452263) (lf 12175256455500821782594) (lf 57731273269289)) (node (node (lf 101715631349911) (lf 835589) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558581) (lf 1745107) (lf 8855504637150434525356)) (node (node (lf 53328528777241) (lf 138548666662936) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 1558297154291458122) (lf 141304224653533)) (node (node (lf 128104447402149) (lf 116561655005256) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 14967070879) (lf 3277079)))) (node (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 125358956118106) (lf 102815948431523) (lf 102815948431523)) (lf 97926681115943859833552900) (lf 123709890961569)) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 13758980293) (lf 1630363545496281130)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 121510330671253) (lf 111225898279995991999184976)) (node (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 51133398294557) (lf 70926889525345))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234853) (lf 138553766936676) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674337476628) (lf 14027448519) (lf 59930565189709)) (node (node (lf 14832345243) (lf 12080021521) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 1777753) (lf 9445818463007429755056)) (node (node (lf 99517413499043) (lf 12214648886) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 139103053766861) (lf 3162371))) (node (node (node (lf 385055) (lf 3178833) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 16912466044) (lf 4228259887) (lf 4228259887)) (lf 128106595147913) (lf 1062977070778040516)) (node (node (lf 6715326495144419672198) (lf 12080685108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957911) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 16711884953) (lf 140754200363224)) (node (node (lf 100616656707747) (lf 12483280954) (lf 100616656707747) (lf 100616656707747)) (lf 141300197744801) (lf 53332690034767) (lf 3260685))) (node (node (node (lf 1712273) (lf 3408225) (lf 1712273) (lf 1712273)) (lf 62125695688745) (lf 129206375243971) (lf 57731139051561)) (node (node (lf 119307280490633) (lf 16107044869) (lf 119307280490633) (lf 119307280490633)) (lf 35737953558553) (lf 1794259) (lf 1957999)) (node (node (lf 123705863954585) (lf 102265856147496) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 122610379350227) (lf 140754468831452)) (node (node (lf 101716168319113) (lf 13422608456) (lf 101716168319113) (lf 101716168319113)) (lf 13624729795) (lf 70925010329633) (lf 3473689)))) (node (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 138553095848026) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 8302034753247350751392)) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 14832771277) (lf 129207851638955)) (node (node (lf 981886983952629915) (lf 835591) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973658265) (lf 990909030104334484) (lf 111225898279994892218925104)) (node (node (lf 1351717) (lf 12080431156) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 68725987057741) (lf 70926084087873))) (node (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 16643981414) (lf 11611234469) (lf 11611234469)) (lf 13893165251) (lf 1603340847750348836)) (node (node (lf 7822230220957683957892) (lf 3473789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973740197) (lf 14966972619) (lf 62129722662989)) (node (node (lf 12684861589) (lf 14227767313) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 48933972287513) (lf 15168323762)) (node (node (lf 125905692598437) (lf 12214845494) (lf 125905692598437) (lf 125905692598437)) (lf 864796144299262110) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 1695879) (lf 3391829) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 31338296188937) (lf 13422362629) (lf 31338296188937) (lf 31338296188937)) (lf 100617327796375) (lf 132506252353743) (lf 139104396091621)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 119311307448473) (lf 1153058409375531192)) (node (node (lf 819747502366670982) (lf 123158187999296) (lf 819747502366670982) (lf 819747502366670982)) (lf 7121298999747529801888) (lf 69825364451407) (lf 3211535))) (node (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 1032197) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 14698569875) (lf 62129856897103)) (node (node (lf 123708011454617) (lf 119858042454056) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 999920078253867210) (lf 1153060608667254972)) (node (node (lf 6789194545579406164104) (lf 138551887888456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8338874188302428700867) (lf 106390194929471084095537184) (lf 3244315))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 14227914836) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 141302345490653)) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 5167996997) (lf 136904835670185)) (node (node (lf 50031738707987) (lf 11275395112) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 1531274456545656852) (lf 132507192090831)) (node (node (lf 2885984291) (lf 131952670539816) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 999919527894007962) (lf 70927023841377))) (node (node (node (lf 73735) (lf 3473717) (lf 73735) (lf 73735)) (node (lf 1053944579064430763) (lf 131956428636256) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3424633) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 8707854109071898132676) (lf 1071985919098699946)) (node (node (lf 6241361947) (lf 16107233392) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 14967005335) (lf 141303419347153)) (node (node (lf 55528357437477) (lf 102266795671606) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 123709890978005) (lf 141304224686273))) (node (node (node (lf 1417373) (lf 3424585) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 138554169589866) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485877828) (lf 130307497681093)) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 2214846487) (lf 1187942) (lf 2214846487) (lf 2214846487)) (lf 855787295844221082) (lf 14564368585) (lf 843831)) (node (node (lf 8412526037914533249156) (lf 123157785346106) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96718788228421268288241712) (lf 9298167940976811344076) (lf 3514795))) (node (node (node (lf 139273) (lf 3359067) (lf 139273) (lf 139273)) (lf 12819226795) (lf 1663051) (lf 57731273498665)) (node (node (lf 84122774184073) (lf 15033475168) (lf 84122774184073) (lf 84122774184073)) (lf 855785096552431766) (lf 8855378520966094717072) (lf 139104127590573)) (node (node (lf 53328528793625) (lf 128653061865496) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 9150593986187708924056) (lf 1711438235534458940)) (node (node (lf 89464347826474012186542088) (lf 136352327729216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602263833815416992) (lf 15101321423) (lf 3227925)))) (node (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 138552693194836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 141302345490593)) (node (node (lf 14161240211) (lf 3457387) (lf 14161240211) (lf 14161240211)) (lf 132504104607913) (lf 6241755205) (lf 9150666052578913616040)) (node (node (lf 102814874558611) (lf 12886007872) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 121510599237829) (lf 131957436039342)) (node (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (lf 7084401006900703232156) (lf 53332555816989) (lf 70927023743041))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 15301656676) (lf 3288703013) (lf 3288703013)) (lf 8412670172895966150788) (lf 15772442787)) (node (node (lf 99516339658901) (lf 3539321) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 6375989319) (lf 62129722712141)) (node (node (lf 10805813403) (lf 1106046) (lf 10805813403) (lf 10805813403)) (lf 1414164371881811994) (lf 118761350283414) (lf 9445818464107210014928)) (node (node (lf 95119098552483) (lf 119858981978166) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 121510733455565) (lf 141303956119745))) (node (node (node (lf 253969) (lf 3162443) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 16107159664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 130307766132901)) (node (node (lf 10671546515) (lf 11274616837) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 53331750395977) (lf 132507057873101)) (node (node (lf 10805829787) (lf 1187966) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 15101272217) (lf 141303956185273)) (node (node (lf 56627600613411) (lf 131953878499386) (lf 56627600613411) (lf 56627600613411)) (lf 96718788228420168508112928) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 1187977) (lf 3342685) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 12175328513094859710530) (lf 62129454227529)) (node (node (lf 101715094462601) (lf 1089638) (lf 101715094462601) (lf 101715094462601)) (lf 31339772813353) (lf 14698586323) (lf 9298240007368015970476)) (node (node (lf 53330676293661) (lf 10201579544) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 1558297154291458074) (lf 141304224653501)) (node (node (lf 128104447402121) (lf 119860189937736) (lf 128104447402121) (lf 128104447402121)) (lf 13624713411) (lf 1008928926708908190) (lf 3375385)))) (node (node (node (node (lf 73733) (lf 3195179) (lf 73733) (lf 73733)) (node (lf 129204227498147) (lf 14630568026) (lf 129204227498147) (lf 129204227498147)) (lf 117111478853827) (lf 141302345474257)) (node (node (lf 46730922074131) (lf 3408241) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497287824) (lf 14832738507) (lf 130307900334251)) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 990910679573217476) (lf 111225898279995991999184944)) (node (node (lf 12013887651) (lf 119858847760436) (lf 12013887651) (lf 12013887651)) (lf 35738356244535) (lf 53332555767885) (lf 70926889525313))) (node (node (node (lf 79790579942186610048679940) (lf 3440961) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315365933) (lf 15301853284) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 1603340847951945796)) (node (node (lf 6641530511650192507012) (lf 3391869) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387139475112755220) (lf 14966989007) (lf 59930565189677)) (node (node (lf 10805813397) (lf 12080783412) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 53332287332425) (lf 1859795)) (node (node (lf 125905692565667) (lf 131953610063926) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 3211601) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 119311039013061) (lf 1062977070778040484)) (node (node (lf 1253401) (lf 12214902838) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 101553310987325458780586000) (lf 130307900350637)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 123709622493385) (lf 140754200363192)) (node (node (lf 100617059377319) (lf 109964048269376) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171377) (lf 69825498701915) (lf 3293453))) (node (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 129207314784459) (lf 62129453998121)) (node (node (lf 7969714099905612644488) (lf 16107217008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 1728707) (lf 62129856929895)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 122610379350219) (lf 140754468831420)) (node (node (lf 128105521160357) (lf 128656283091016) (lf 128105521160357) (lf 128105521160357)) (lf 15235342531) (lf 53332555735073) (lf 3490073)))) (node (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 14630764634) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 9445746397716005191840)) (node (node (lf 46732801155093) (lf 3506545) (lf 46732801155093) (lf 46732801155093)) (lf 12148170915) (lf 15906513101) (lf 1071986469458690250)) (node (node (lf 981886983818403986) (lf 1106022) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280873) (lf 990910679573102740) (lf 132507192074417)) (node (node (lf 29139809902627) (lf 128654940913716) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956087) (lf 68725987057693) (lf 141304224751857))) (node (node (node (lf 237585) (lf 3178821) (lf 237585) (lf 237585)) (node (lf 12684992683) (lf 16912449638) (lf 12684992683) (lf 12684992683)) (lf 927851487757353094) (lf 13134568226422339960868)) (node (node (lf 7822230220957885309060) (lf 3506557) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101716973740181) (lf 16040714443) (lf 62129722662957)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 53332287234073) (lf 1040505)) (node (node (lf 125906229469349) (lf 105565599039546) (lf 125906229469349) (lf 125906229469349)) (lf 864796144030826654) (lf 139103322218701) (lf 3260675))) (node (node (node (lf 1433759) (lf 3424597) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 84628054252200188107210772) (lf 13422862408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015642742935) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 136903762026649) (lf 1153058409375531192)) (node (node (lf 819750800968704134) (lf 125357211287616) (lf 819750800968704134) (lf 819750800968704134)) (lf 9445602264933595545776) (lf 69825364451359) (lf 3244303))) (node (node (node (lf 1234000593027235859) (lf 3375461) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62126769446953) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 1269787) (lf 1089662) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 1744981) (lf 62129856897071)) (node (node (lf 7084274890716363292816) (lf 123156577386536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 8191345281055680184474) (lf 14093889002892771967038)) (node (node (lf 8560118005452542083208) (lf 13422805064) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 106390194929471084095471648) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p1866664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ca604c74713590fe62c0858307f2120258ac1330b09079e58a81e68fb722c43ed4c0795760aca602c3ef0901300e010813d1605300601080250a39221628088850c752ffe331840d088e2b0c2804bfd8d661d925fdc27f0e392fe63318636858b0b1432c4bf78eca2bdc280485f9152217a5fac2a30e792fce3ca866f0eca297c31c48839152220a3f9c8a90fe52fc63d68b0697df1a742c34bed8cf21d6a423c8a9108d2fae008808910752fa634e834c97cf023408c4be585361cf25f1c6bb16f12f8644d88388e970e5417045438a861d2a5efc3650ed1226e44e889a97bb13542234bdb853a1cf2562c4ed0a55218e2818863158a0ad25ecc35105691f7e3ef8056914f05c43cd85fd114e1d2a43dc87d10f52f5e356876497ab1aac31c4a6f8e7611f453783430b0d2f4e35d863697a3067431c4bcf86b61da25e6c8c110560aca5e5c29d068d2f2605980fc978f17f43b48bc5916e21d25e1c31501f52f0607f856e9777024c5dd4bbf815a0b3a5dec0cd15b92eee1ff851a97732c3439e4bb7835218e25dac555165d2ece387869e97631aa431b4baf8aa21d6a5d6c539175705c42fe4ba9813e0ada5d3c53709aa17e25d2c1a905662aec5504b0d801e004431848a7961a229a0f4c27f03d12e8e19080fc9743023c08d4b9f84fe1c5a5cec7950ec92e6e2068500973313f408c4b9786260b923e1c7c310be140a5cac31f0ead2e4e2d58778907712042c347c98f9220ea4a7c4d50f2a1c724a3c9470e86253a52fca5f11052e46184829b05912e3e26a8714971b1e7426a871c9717166c2814b898b120ffc28e4b878d661d9a35ac6b5081e18da3dcc8b30f711f763ee8056846708cc11783ce970b027c2824b8386a20f225c0c58b0a011f3e3e7804496ff1da45bec8bb0f86209415a4b7b813e140a339c67316f3103431b4b7786ca0ad23dbcacb0c6d1ed63db87b496eb027c15a4b73881a2dc631b88850a012bbe27a8aee96df081c105856f0ada0414083846b08d229b25b6c1a916ce2dae55d863896d31e3c1cd877e96cf027c0d482fb056d213e458884e96cb0fbc24a842e96c713bc2c04ae98f4e2d8456986e115d12d863bc87770b8a2c0a5afc08b01a92b4e1c48ad296bb2a2c23f46f1894a01342e086f096b712842144b598a9a28825abc5510a9a27c25aac4a1085d2d0e5a18b5512f219c44f94b558cee19bc4c04b5396a6261c4bc866913052d4e5a986770cda28ea5a9c9f90cd627d25a8c9ff0cea28da5a1cb4314652d365a486e50dce2d325a7cb490dc61b845a6ca79009a2d2e1c4877896931dd43bb838714f12d1e17d803501c92d162a48a10968727e433a898696832d044fa867513052d06332866712f129e62db8a78967f0e141654b3d8e6e146a56ec54b15b92cee20c8658967307541724849913a212259bc6a90ca92cd630780fa966709240264b318aaa1d6a597c3210eb12cb613f81ea9657189c39e4287850e0f72575c01d00322baa594c29d06de0b22593c35b065d2c9626a8600960b13d45824b0f961e1422591c85d117221d2590c3090eb52c7e1f6843e90271f24409480d9152203258ec16104d60ef258dcb170ed12c665658aa096071b845814b1794be209257bca5f10bd23661d58af6919f007400d80170eb21d54189830f0cc21a0c33e88cf11b223d4474827f03d618ec58ac88110152c4e4618872962309ac0324b0f90be180c586c7c310ed2c2e18487589613208c41a4b0786361d62411c8b910452c162f0852c910322e44404b038dc601323fbc87d0fed2c0634187548ff722c43fd4aff8d0e2afa57ec6bb0cc618e257dc38506060f8257cc37b068d2bde15182e295eb109c0264af385360c241714af186aa1da2407c82703ce1f163e2880e95df17ac23d858695db1b9c0264aeb8b321422574c5c30ee922de45c88b695cf1534572c7af0ea92b8e2a4875a95c315243ac4adf86361d5a56ec4ed0a5d2b6e2a8875495b30a6c18182e295af13bc2d3858090571f244154ad586460a3c1004ad3870e0132568c29b060a0b923e3c7c710c52b3e3d18758959b1e843ac4acb8a0a2216442889d10c12b2615b8ac790c62b1643e882895872114560c8b910b92afe18f875a957b18ec55dca7d104d230e46288c295731ce41644ab78b1a1da255ac7a3105b0c3c3ab47cb8f9620b2559c30f0eb1212e3e3884a95631b4c3bb4aaf8ab61d52556c7ad0ead2aae27685470a5d2aa614d830905c92a9e3d58754954b0d6c1594aa389420132550c40d0c752a7e1c0804c9517125c5454a9d89da1524296420d84a6083254dc84f116220fa36fc6590cae128c36f804c9533196432b84a308512a462618a90952f08843534a958d561a52549c6b30d25222e462888a952309bc0324a8f86ca1e243b34a8d89321612545c4990ee92a2639d83390b012a1e1088348950b18ac39e4a83813e2662540c141068d29fe08b858094fb1f144424a7b8cb6195433f81c294f316d40264a7786fe29aa53ac6a10d4e093424c804c8fbb1f743e8c0450f771eec3e84a738dee288a538c7b701361ed63da800694df18b423e86a494db001c02287b511621f3a535c6db0db20132534c29d06de0d1a533c6bb14cb0d943b34a63881a27c2530c7dd00ad297e3e188ba94bb0fcc1f7869e94b703342974a5983620b3252bc0b30a35) (ReplayFast.packedGroup 6 0x29ac569877699330c943ac4b6f8fc6222c5b78694828f051c03e8123021108e635b8238992f0c543ab4c958eea1de41c48a6a99270d4446a421384261a8a648c51b07da14ba647c4b70982118a646cc7f07ee14ba375c2210dd5322e26984cd0fb9322605a83830595321e516858d143d32160aa81809907109c32d4c8184d209b40cd48b980c612f435388b9044531fe018802d0a5d31a64b4896516aa256a62ac1710bfd314e3a28c258e8626d2606c39b074a26a25f9c92f17d729243598a3694e71bdc3494a6782b60462497c637146d24ae3598636921f243c52186b3146524a652089278e8e26f2491c4c50bde247e02f870e923718bc48cc29f0e792456278862d0e79244e5398a2480df0b2c168829f0389007e037801e921f1ab435d8a30921b04642c2490b8a3604fc28b4907854213cc39e490581a20b8a47dc3ef083623aa46fc00f0542237a47ccbcf0eca1aec4cd48f786b61aec4708b170ecd23ce024811891d71a7c45c86f29163062c45848e792a60c544c648e183522a9246fc0ad11b70b3416582490389235e277847d08ee15dc215851691ab0bdc0d482b291a311f41fe48cd8ab6231633e875a91731a7c12086a6916705c417f83ce916308f40e148a3834e18e244ec6671819224e3cb8a66802b23dc00a487d91c222ca434c8db1161219e46b88a290a323ec44e483d91ce224a418c8f910f920be47f8868903723cc433481791be2142275c8d5107901ce466883080cf23bc417406591d6206a01dc8d1102d008e01184ea80570974039401f803e00aa01cc01f007100de00f803a804f019c0138036801b0034032400b80160192004c00900c9005649380149167245400a48b1921e0052451c90d0029227649580149127246400a487d92520052434c92f0029219e491801490a3244c00a483d92160052418c905002920be48f80149037246c00a4817920e005202dc05b0029016602c8014806300c400a402f805e005202ec05d002900b60168014808b20c402240079062001a02bc89300ad1f0644987c08f7f224c3df47bd91461ef2403c8a3100d1f9e45187e68f9b228c3e6481591662142401c8b3102d200645888148ff322e443447e5917220ba3eac8c50fa91f8e462886680ff20f403f47e1907a1fe2096c87d025908e644e881b047104b6401812c8fb32004096407f8fca01fa3eac7e300fd015e3f08056808b1f6402247d38fa601123e0c7d50089001e3e080068f7f1efc00347bd8f7a001a54bc62f152d2e9633a8ba497c71aec5f94b738cca2dca047c08d011d2d7e27e8bea96b719a45f14b4f8f4e2d3a5aac79518492ca63138c6895f30a7457c42818cce2eda0b9c06902e5028e00c80a2835b01ac14040c3803606b2014c0290185104e00e8412882300742084415803a105226bc06d09ad00de00b8036963f19f45d744eb847a314a274c7a318a908ee18d8b2880e701cc11d44e780622c7a012c02516b513960128b54887f00b45af407580ea13aa216c031087d00f6012842c805700ac01e429980ea139214bc07509d102de03a84e68043008405b40bb804202ea05cc021017102f601080bc852701cc149429180e60a42114c073052d05fe039829880e301c40bf4039805600e201dc02b00750836114820c830301c40c04a9180622a4206ac02d01a9077e01781de8853009421440bf804202fa14ac0730529072e01181ca830701c40c141dd805e07720f0c02f03c1076e01781da885f0094217442b804a10aa218c0250861072601181c8838b008c0e241c78046071a0e1c0230385310e0388c42980b12546024b65804a2d9263ec67f0eb531ee2a68758847708ec14a4c7982e20be41e44c778282174463ac04b072531ce23d857c98e311ec352417d82fa1892398c73109721cd2447c89d111d22a61918c408d331a642c2482591522092446c8b9111931be3a289ac98db04bc1f04c6b88461972634c6d50d3e125432a4c6782b60d1a368c6cf0da20132632c21906891f6e3ed805698c70904112487182c6180a1f4c44b089a0fa420a436d8b3e0db43b447d7808a21c43eb4c618d5a1d9a62fc58d14013176139820298b72cdc38a47b98f72001a40fc58d17ad1eee14080450f76207a420c8a31081316610f834498af024c15a4c5586ea1dda629c18b0391064e0c98191068931462c68764989f08f41a24c4d8d0e15443ae4c4b84420d12624c4390a5d311e21c852a988b13d439e4c43829e04bc0c04c418cfe1d5a61fc743140d30f661c8a0698771a1c3ae4c398e86284261bc7170ece30d645b88969773108c32a46eb869a0d140998a748dd31ba402586ea811f023c5dc4c338ce22e7a618c049008e1bb2617c4ef0b621de45b18c2d8afa09340998a8b00990eee0ae816115390ee61dd805f077104a645d88770b3e1da409485fc97430a8c39e834506960edc5d04c2b8b8a170c02641f78b7e170402641f583ee07d42324c298092012c1c74c2782c20ef2612c4d50dee19a4356871498470b34164813d01712a6654c80250cb130863cc8bde983f1a145ca4b718a6e2dc260ec99d0e8e263242ec8b910ba1402588c02f162130266048a06983727d43a389aa982b06a429b8c14983314dc5cd4c178aa22c0260ac40d1109304e33c865c982313b42a48518981f15243aa4c0d8352301c5db4c0b82ba)) (q (ReplayFast.packedGroup 6 0x1a826f7c26f077d37b6112834a99f7069467d4ccf86c6333a5c1c2ed072e2e0a431c365013e166429c88629bd71a141944cdd8a7a33722fbc09f0bed37a62b087549bcf1eb4341875c9bcb06a433a8aa096fb2df43b34d5d8df22a521b5c36b1ab9378e277851c9bc316843b24ddf87d611b26eec09f1b2d376e0eb83b105cd3766418874100cd375e0b0815b069137562a68dd38f5e2c1a065c0cb030517de0d485f7056d2dee29e8b7a9ba315546e7c3270eb11f0e3e188989b9b18843a6861c9b971d0c0334dc9881a1eda6e3c0fd01f205440c14dc582e22dec6e1cb230bf923fe3a3806691df23fc3a188ee9b831a1c3ad4dbf897a16126dec42d0a6536ee0aa81829ad715146b54db9835618e26dbc6d70daa01326dac3211b6702cc1654db187160e340264aa38eee1dd41c5838d15452cce3bb87750cae05045994daf86fa0dfc615804d09461dd26d6cb150b621de43ba837d06fe128c0264dab8b1633026d3c2491b4d36a608885849b4f04cc1c94da5868e08fc1a64c6397960d2c1338c629b4706fc32b4da1835235ba6cfc6710df218dc46bcc33091b220444b43598ece1d941b48367091a0d6225bc4ef1aea169c68b858111ae16121ecc5bb0eea1de412684b7009a127c30d862507b236760aa8070896f04e409e84b68823121c20849439286002c004883c9b370dac36387669b330c241704d9786b6164c4314d9582ae035204ac095056934063d68d0095eb146428d814115e92a7e6448a9e9b27002c006802c9b2314bc26084e69b1f130c2734d8d8ab22aca6c5c7230c49362604080209b0f0a343994d858f4a1de26c1c1870456083a6c0c7af193935fe3d78ab29afb22d43f1856c96eb0be45ba44b78f4216ec28f86250c3e12dc24d875508b202da6bdcc110a3616e46bcc44f1aef0fb42154d7589de169c28c4bd58ce206a45ea4d738ac2336a42ccc950b8221626b8c5e90bce3332035c06d00d61c6a576c6e515d935be44186389adb16ec6b5c4ed0a3129c644b871490b33254600838703ed0d6626b804510b10d5e1ab8359056e29c43e74d698d5618da6b3cc9314293596354877a9ac70bfc6864d198b3e0d7c3b44841854a346220ac41510821f4a6b0c27b0e39357e1ae8d5d8d861d9a6adc4250ca9356617f81710799355e1f78d55892a10aa1e4c39b07912cf62ad867d084a2cf432c47cd8f9a1f4a671c19d19c5354e27685470a2d201627785b10a3105ce40281729aa315944624d4f8cae196c33e84289a9b2c5c5e74d4b85f62dd26a4c9b712d233dc50d4d478a6a1d6a6a2c4250a35350e13d86c30e2d3506330875a978b2f3c5e285f8991701b46454cbf91da32fa69fc2f919d934f626a86fb0e292f0e0668555178534ee1cd8ca586a2329269cca670b0934de2ad8cfc9a6b304468b8b629a3b34742be4d338d961952698c65b1a5f22c43524d2d89fa348e153873c9a431354690458f8b1e348a695c39b0d5f0d4463c44d189a21abc38a4d29854a349e317873c9a4b07445114d23820a15ba690c677185d347e68b85849a3b056c2c2480580ae201268dc601091a17f268cc1d905c1345e0988083004134563f288349a271b4c3bd4d1187ea12ec2164d0f8da6196a116c35d0ece08b419648a38d8e228a686c39b1a170d541e4c171079124de49b8009001a002c2754c5f8b32317a684c4ed0a3524062378853008a2404003486d8cce18ea2d1c5a30f8221b2683c00b0075341600588309a0722fc43d85fc9973167465c4add8a962b72680c67910592b7606682e315ba0b9c15282a70a2e0fb40174cff8126304267ec4250a2d33ee0cf8a6c99f3107c28b4cf789ea155465d4cf58136140a679c09d01c91f7e3bc87770dce29e22fbc8290fee1f1c4138849013e14e401a840d17362d1c2fb844c8b2f189c32b44058fb629843ef87bd0f9e165c2024cf190160792677cb4b14d62d22676c35119a933ae2b28cda99d327ac1cb89bc99cf15546504ce5854a0a9c4174405880a1402671c3ff0cb518fe206863e99c3279437d89e099bf0c94187895499bb10342844cdb8cfa1d525a5c5b71695331e1928cc699b315442324cd78e2e1c5413a8c8a99ab027c63c8cd396120ad2668c62f042e1a821acc359199f028415a4ccd801a00240174ccb8c4e1b5c32d4c2f806a1132437c6bd09a61c522d2c04510de1692616c7790eea30b42c04c0194d61dda58ac5b10ef21dd412684ef180230bc58a86d30dca0134099813d0b0a1474664c4bd18092c562d887790eea09342778c01185e2c5409e804d151616140418a66962b093427785b11802146428e855b094610ac02683ef1629331e2aa87588b2f166c2cb87d09593027c5648cc0998b2e9c4b44cc389aa14fc2fc4cc18a722dea65fc945123a1f725ddc1a91102208c31d8bbb056d32f6276854b197703342964cb9899e17e265bc19d0cad32d632c86550496070a659c27f078d32c606682e286af0d5c0d282b2995f09fc4594b5d8da62d746158774995b275c18789aa96bb1b9c3138777049208fc32d86a10d4a107c25f8b5c995719e43af84d5147532a60a085c891931f244644ca78cf2195a652c27f05ee0f1a3afc67d13e90e9e192875e86a70ea41d387dc8473069c1a98279040e08e2651c55f19430c543ac4c9f820e29b264ec55f1931326e64a85c50b86) (ReplayFast.packedGroup 6 0x3cce13082009e6306a45644f2f84da3332702c0d30a5933364a38ccc973b317c5ce4d6392ca218c4f049058f2a38122fbc2fb0bed15063558d628603150418046b78d6e36e2386c2a712091c2e4a381310099172e38580630e19171e2e380490b953a263378e889dc31aec7304e058cde3b822fbc6750bed367e3cb8e049ac71e3c6cf4d0d8f22358a1e4c7910791342e3cc8d0c99231e6468548fb87e623ea453c4f119210c0618088a69d7b1e5c75e4e1d85ee387256ec4ed15b934ae3c88d2a9173131445c4c8d8e6e3232451c66711453a063c48bde9cdb18bc7364ddb8616376a6b6c5451ad910461f584108c8f191c7404e39831638e26cac0891b293cb64a3800b001200340334f2b928e002c004800d10d12c464a38b10999b002c6664f2984fe3c9e411883511653c963f088649e470c546a84f2186ea1de278fc82305653c760688e2c9e370d3c04982ca9e330c2458f4f17801e06e46114f1586ca3c4e17682b287e30fc427684289e230aa439e4f0f89da1cf2786c5d70b1a17e2785c03505fe07aa784c29b019a0c1c1724f07801e0082407c035101e2ea2782c29b18463a940078e2c96fb0d6c5be4f03813e0bc415a4f0186422cc277fc85f19813be633f8ef8863b0c741664bcd86ca2f3277ec0850e793bee1ad87669df3157c77bc3270eb53bd61518b2a9de71eb41d34ef183160712777c37b0ef53bb611086a09dd70d946d088bb0ecd3ba60ea82e09dc7003c7714ee785363b96290873c9dc706246114ee1881a3b7e2cc8e849dbb147c28c84f108553b6e00880209db32acc66380d49daf16643b246358cea00d417f817104fe1354300887710f22034423889b03d630bc31a8b8c90c70be44314ed585363662769c58b0bf93b4627a8bf49d9f1acc5c38639069e06741644ecd83120712765c6bf0f9d3b26101820103120722763c3f508593b1627c873c9d871b343ba48fb883e23ea760c70f0d4116862d084090a013afe18a875a954709dc5514ebd8d8609f438b4ebb95520efa75cc4fb0e793ade0ce880d03d53ad604f82ba94ff13f453f4eb38cee2cb601a82ff16592cde1ff8b369d632bdc6fd4eaf86aa1d9a756c367078d3aae23e857c9d5309fc1e74ea787e21cf2752c2cd0102308a751c1670bf93a861fb842c9d3f045c1a54e9d8d6618e2742c6bb1d0a18da74dc59917ef1ab45fb4e998b261d9274bc0810a5d3a562f7852c9d2716645eb4e9187e610ba72fc66f1cbd3a3e3348b8e9d1b045c2c24e8b96aa166444b88b717ad3a2626a840d0e2a123431b4e878b3214dc5b94e8594fa22f43b24e8387e610aa740c3f31c8d39fe1b28b7c9cfb02cc28c4e7b875639ec0988a689cf70c0c1654b6b8cea06a45b58c929cf31a1473bc3130ead39d61bd829d068939ce35586929aab29746aa4e718e862752737c7c9078d38b671682e49cdb08843524e65859a0b2409e8e649cd70a741648e6986ee0de40264e67853e18ac16682c90cae196409e84a31ccb0934026486785520aac4334e63863e0c8401c4e618f2e30da72fc6ab16f1396e2768e5a9cbb18ac32d4e5b8a92145a72cc4a50282013272bc29d1b65395672985c103ee2c0c1be87769ca71de43ba837f160536fe535838d0ef124e6441863a912324e40058009001a219a3c9c15f01a91e2e3c189e90f1629523c1c7830f2627aa364c04511221b22499c4ef1b7e2d8a039c9330016003400480728177021c05d4e51827a0082727c6f7133d393622d8024954709f43ee48ef91de2a8a6d6c8ef1b5936be4778dae953f23bc54f4db191de36c26b8c8ef1ae1364e4778d9295db23bc5764db791de36da600c8ef1801326e4778c9a966723bc5994af591de2bd21ecc8ef07b130b64778c2c8fbf23bc3ef4add91de2b72677c8ef19dd2d264778b48999b23bc6664c9591de32525aec8ef16b91bae47786ea80b723bc02d405991de0162016c8ef00590176477805c805f23bc0174c7f91de31fa018c8ef006132364778c8c985723bc61541f791de07da368c8ef0da1308e4778c2296c323bc5b046f191de1bc2581c8ef16052ba64778ae8969b23bc5a64ad391de2b4a5a7c8ef169d29e64778a788dbf23bc36f4a7b91de29ea026c8ef009929d64778a7494d723bc5354a7791de29da725c141026a0d22724c743105d391e251842a9c8b12642404e439bb238f6477873b1c79390624a847e9c7f091414a4e3d8a9231fa71dc133023138e611e82229c6f0e1409d87789c6b04d408d4e339bb223bc017802d155223fe47f886690b30b2c167831f03891ea647787a910b138c60d182b69c5f0c2c1734e2d9c120b8a6f2c09f1bc9386e1878e1a9c570bdc5d24e298d0a1d726c6c7af1b19389e3428aa69a9b35345524e2582ae046a6f2c40d15963792711c7a11bd138861b081ab0575387e13c81a703c9385e01a8e169c3b0d4444e4df183b609b46f84e1b8f5e31ea70cc17101bd385e21a84489c2b16642804e138afa131434f4e118df6019a707c30d019a2362706c0cd0a9e2c12705c54d1565382613581da9c0f2d1c3fb88109c0b09fc1b28c369c070f1c3b38e01916e20d2687c6271a1d29b62008a6c9bff0dec1674dfd8b261da26fdc5930a0537e613f8df789aa1c6a03fc09b00fd37d63cc8599179d1f3610f834c804f1f340134df3906a22dc5ef4df184ca))) (q (q (ReplayFast.packedGroup 6 0x17f40a680e2a00b17a42f38ffb80163fea801c49b09421892800c38b0dc61dda6ffc29d1bfd3ffe2778933180a16127fec5b109de1f7c3ba86d315da04cc09e89330b0a301428e47838f06279c3c48a529fc312847e74e7f8e7a0a7c15080309b0b1ce416647ef91161fba59bc4f9019e14ca223c1b3153105be44d88490e2a2cdc223402782de05c40134c9f820a0cba0b9c0b31f3d04160828c9e829305240b94d1b8d5a367a457cbd50d56235a456c02f05d122ae1528058914b13b42a3430d819a0c34173481594fa18ea2a3c54710291e2e28d890b00411b860eb82e68d1f183430385168ce73ddc28c8fe10041182e3568e7e8193032417345a5813e26fc6cb89e88acf3fe47fe45438c4a179c05b430187560d1a11ccdc30a0504ae4f58535131628dc33085d3129a23f44b7874913fe1a3c01a86e10a86229445588ad115e220411c87f710f61f243058a2d0bde159c0b88c91060215a427f80e51a3604ac2d2460b8a8a18343058a110e661aa433946e193d61e043c5879b145a18143ba86e11b093ff60b084c504de3fee004800d105d3fe6262816104de002a679c16b19e53fde06884f90a65089e14582269feb0ecc588829b06060ec46c982e49fe711f47b84e6f9cde23027f8c27f1cc13fbe09c80709fdb30d438b4feb840207fc12182949fd30a6c1828f409fcf3f9c09f8f7701713f9e7f080b91fcb013421385169fc3012409b8fe09fc70e44024813902823f8605b861c9fbf308c7eec0b9008e07127edc8b718a13f6612182929faf06e41664fd58382399432d47418e821cfc5204f618bca3d827e9c2a1053e20ba7e8c4a50f463f441f183df02760c94026824106920d14621814f055616ac08d4fd1894a091c02681351c960d1c12e82a905261b34112472b86460f7c1f0828b02760132390c72b0e42093a7e7c383070201327e6cc111cb604f4251804c9f933f242c04fcb89de2d8c7e4c57d022211dc0264fc789f613f40334fc5878e2c241594fc38f5a305a7e0c315062600e27dfc549158931961be8c649f7b1a1c2ad8fbb86261d6a6cec6251b3a186a7dccaed0c9a04f428f4fb796c21b843bb87750b8636c26acc79d1ab13ed60d9865899371e8c64d4d5984fe35627d9c1b105913ec63bc87750dc31b846d84fad843a002a641c1d50d19142e285838b071a320a285c73b059e3eb42858aed0ef51ca6394861e9f5f0d2c0ac811a9f5b1cec05a82ce9f570dcc1b8804c9f530dfc1be804c99071cdc0268aed19053956030891e8f4b1e9472a4fa787560b827d2c11b009a05641be8e59842a0d124a3c9471cb1398e4a38e629ccb251c7324e6b928e39aa72ac9471ca9394e4a38e529ccf251c73347a9928e1ea2477c94711dd36b64a38dac9b5f251c6d74a9f928e2a7a6d8c9471b6135c64a38d7095db251c5764db7928e36da600c9471801326e4a38c9a9667251c5994af5928e2bd21ecc94707b130b64a38c2c8fbf251c3ef4b15928e2c52677c94719dd2d264a38b48992b251c64a4b5d928e2d72375c9470dd5002e4a3800a8013251c004400d928e0032615c947185507de4a381f68da3251c3684c03928e300a5b0c94716c11bc64a386f09607251c5814ae9928e2ba25a6c94716992b4e4a38ad2969f251c5a74a79928e29e236fc9470dbd00e64a38038806f251c01b4a91928e2a42026c947009929d64a38a7494d7251c5354a77928e29da71ac34b068a056471a4fa38e8e29027d0c9470b6616bc0264f9f89da152c28d4f9d816604e409d8db30e7614627cdc1330235025617c80949f33251c6d887771f2f092c1674d05928e00346824f958d662dca7c9c947037e368c32c84a31cc9349669289b09f23187c311849d016d3e3e27c80d49f1b1eac60b4e69928e39a27c5c2491f1305041c84f87849a092c1684f858b322ff27c1c94714d61a827c0c7871dad341e4a3800d1a0d3dfe61a87149efb04d47a74f7b9ef214b427684f901713de604080d498cf058463341e783ce21b27bbc9470b7216f40264f75854e003c55483090102236a7b9c5af0b093dc6352869f04d2088a7b7c69f0d4618bc7b6c26704453dae4a385b50b6e36c46004dbf928e36fc3ba4f69827e0b2a7b3c78b14a13d964a3842519fa195432c890b094a092c0264e2986461eb47144f6389760fd423f4f61928e11dc02685ad021a16027afc0d105d13d3e0ab8f4e9ebb04dc0384f5b8d5a267a7acc1110695205621d852a851b0a341f3480382ba02420fdc94703f600e23dcc0b70c351ad63a189a48be71d144c6435f8aa23442129c107134904b62a6852a820f1d0c4ce40998f2a16645fe88bd111e2a5454988b50fc6226c45d8883117e1acc74286b50c721c5438b8407030e08ac26682531916298440188150f72083423681070132163c1af85f302593d5e24b84809eab0bb417b89729ea7011c2e84f51939e1aec4e44f4f811204621cbc2f5072e32425eec66f081a14dc5ee4f4d8cca198c4fc4d93928e00246c94f4b83523c4a7a4ca071ac726746b18a229c9f2684727899c9e8f317c501859314253d162598493052d3d0e5b285870afa04d425085d09b8b14e46e24f4183ae0b8270cc09f05f2386279fc13d07253cf6189834d0322076a79dc9470016003400488509e731184231849b085d3cde51887951d153cd6354869f121d) (ReplayFast.packedGroup 6 0xe542f087b320e6418c6738aa90a6a161407f89e68f07419c1138e49077a41e4130826f00c60ee409585e1203e1ec439989fb0f0629424fdc45b089e1064843852e8f0717843c18741141a29144fd8a29147a3a2c52550679c920ef40318c05044e41e42be504d939a1ab44e74e9b94921ab45274e4980c230148114d15934226744c98999133e3a2c4ca49e7a0ea40ac4f3874320ce26724f3ca11149228b474d8a4e93a31d0c4f0489189ea1cf42c0857d011a1832344c745112104ae72484ef0256089c7ff81170c1a15f419f90650d1241224b5c4ef0e791a261da84ef0d121cf41f9854918fd1a262f58d048c1b30141f7805c8257392483284ef072a1a243bd8fff0eea0d3c07f854702660f4440281191e9e116c3a68011011a355c215857d185218341de83b900c609bc13582610a962b4417282eb02561d044e889e7145225ac1978d15079104ae4ea8a490256294a344ce49044e413484586892091424614d82cc8d131a2483283b1212115162a290888d130ec483284ef2112116c2a48688a12713bc2c185470a31422e824904d1c92419411383b12116424684883b10bd6152482a509189de4232847c7ad156542362f5800d001231fa845c4ef20361a0c6ab857ca11314b45628d932103034421e8030a09b39248328227077a0ee482690810bc21ecc84486890d1615241898758a113113c20b8aab210f034402d50819c9241941de904d04c209bc03185e1203e1ccc3d88c110a8e3ffa826ce4909de018c602857ca02f405c4f28799144d407e22c849b05313926826901f044e41248408b6520463924842c5eb001939263188bf509fa39247e35083805a38b2840cb6514fe15f427d8dcb9b9620ba82ac0091a0b1d04682504da0b2407e1139055203d2cfe14d8b3ea03f2d94811904d11e641fc80f504d96ca413283fc4fb09fa0172479c00d001223cc217507b946e28444ff8a55149e2414516505596ca089c83c858520aa017c0478e3b0ef5416e0998f4ea0ab2d9411390790b0a41ec82a905a8a8f020c2a3505b96ca41e42c2857d00be416c22d84712036178483183b8a0fb29344f4879d145541ee02f905b0d06406a83cc4fb09fa016a83bc5e120eb40bc52a8a4d0f1a28aa6b4ca35148e35a4526490f921e1d9a831d0630a5d41ce2919062a0e3297c757506f8e86281c4c18a2f13ea267451185f712c941b651b8a1113fe29545208beb1d0e28b2835cbf314a9416e01e8431002223ca33dc04900960e42238c44f07da00f2113c67b044e11c4832905aa0d32954526878f13d1414e51b89a5137a262c52089eb17d60bbc1b2889c8cf7089c2389065001619ec3289052a0cf272c8208d15164d414e588800b04ce18ac82949b9937240d2832c16102b22d8a831c3b105ae1ecc3ac5061a09641561d89048a033243c82a8a3493731d043a289b88cf719ec31790508cf7017c23884ef0026003c7ff81190a8e01242bf842a88e3089c0098471203218ac328905f001604540b08583180a11dc11084290d4219ec387505f855209ac82ec21b03354066238822716ca40640b0905b801641661da9048a0af1e148165055948e1aac526504f9ece1d0c4c19045947628e42a089e088e3004c00784710e6e190c2178b65009234e42be4471844e4114227845b209e19442388c0520a2002c0b0905100160574298505184de099c350447188e241440b0800b1622099c829c19b054a4122828c583021a002c588826703361cec2be504f802610bc5b290230092003c08c904d89ea1612825c98b14aa28dc52089d5149227ac527827f0dee0d54770504998a624a2823c74513694116009803d085218ac3288049092a11c6238902382c205642c14471801e002c588811904ce161439d819a844f11c4113845b089e17ac5624c8393aa1d0c4e5468d854a40ec05a81b50099151e0988118844f01842a3806307820a941de847120461944213903b0bd613bc639806100c60f0431583bd197a00dc8228d35054a1a34641830b0336089c0fe50458cf2406e3a0901b1479408e030854708e213bc009800f0856012424a8119204515fe22d851888e3004c2bf8471097612f4214845b2079410e3568c36817b03e407d81370179410651189cb13c226743578964a07f273c4f289a1144e34fc4b44d259a4a25fa81ec4f50a5515fe2a385eb0afd40ee7e7903986060b222bfc0610026003c27a857f02320124214903788b6113c295501da03a2812811c5eb0afd151e154902309de2a142a34f678e8628ba31dc63b1256267c0d489848a8f17ac2a34319863236ca2a3d02309de15f423880130a8e10aa3c1c7831ecd409622d852aa04717ac8129022a06b1d045294fb3863e3eca819c31f059140c651f8747137531a6634896683bf077c0cd502fa05e293c3c38a26a05f1e143ca8a2ca05b293c3c489e4a05729543a18a3ea053293c813c74314754096328862b0552018c00984f517ea15f42c08471068210a40cd868103bd408e5b284f5203d40863a18a22a03f17ac2be501d8b32288280dc74314a5406627a857ca02f1e5c3ca89dc94a31d04528501594ca1d944ec859913b9404e22b849b08513d667348f58a02305740ab834ca01f09ac1df500d8b663042805ca3f0b26285a804c0fd18fa007a755c4fb1d55401e39b852f0a5a1304750416782ce)) (q (ReplayFast.packedGroup 6 0x5842384a4b8552071a4b5c3b7207a17ac005908c8e7f0a7439f48b98d421a9423d870e85b71bdc6cf412b8076128409586430ca20b6c82888b92036353c28a8fa1209213bc33c905112d61cf45258e4d854e38f245cc013044e22e40b0800c969b15dc34f84c50e1d206e2878e4c844f13ec11343418e7a246c1508058844f004423e822685b704ac32886430076128440d82db07da106420f834120350f063d18b4c868319e4009801102c215d42e985890bd6178439e800d204a29e41a083c10aaa2f941d8903b20ab41548308a270f1e2772830c78d0f22279282aca2d149e1e744f5504d931626946a5896ea07741143a18a0712ca288c81d899ca08b28b450889a513d637144b750258cfe007c33c85891d16174483a813f0276050481282ad20561d0c5e183b11a2a281c4b28a23207737144f0502597ca0b4418d83b88f6316b402642db903600ec2ba812b0c861ec421285150a1e406c0b085eb0e7a10b429782db087e0ee41928cc707aa402280fd01f209a1d923d8c03b0256194432184a10f610f061dc83c1169a2b4c1e98267049d291614f82a118fd206e01d8a45002213ec40d502393ce41a280fcbcf1f9726845eb899e9f8f0b3c164830701713db609f8141059d38261829090948b00ec522850f0b6604ac21284ef0c8611c4704903c9c9330d45aa4e0989de34447878be70b0d291601d80251c9a29126ecc29b207534160cd805a98e3282c501879d13b12aae183909092d7018402f896b0e1e3342525c217001618bc638496b82ba056402c82a701211c7e1ad835513210cf64e48af113bd04ae19e803b094235e438f81610aee17ac095800d1b2610bc555842a8e3f13d401d84a11af2409427a84a1149610c219ed01b0e3e058401d833d0b62143c2d384ef094235e42f5852f1b2625ac839904892d71c7c2f58161007612846bc833d09de143c80d852f1b2609bc2d3901f1f421a0c6828e8312d60b6c1dc4d878eb235a6189868a9aab3554515879113d135563c4878713b934163d68d869497143c2954831863e1a2a38fc33d09de00ec38f801110370fbc113471f867a00ec28784a1148a10aa2bfc2a5054e017219ad0190669089e113858688e301840ac8c050b0d0cf601d84a116ca11c42728e910862004427d845b044e0cf42c381610682406a2b3c7a315650d06297873d05b610fc1dc833f8f46331a19ec03b094210c427283ff067a0584842866120361a0c343906120921d0c1d88983208a28ba19ec03b09ca13ec250843108b611c42954335910222dc3b28d68844f04d40ac81188077089c01d833f0ace190c32890510682107c2779065066a421c02e90550cf21c3c19e86a0866b414453f8fcb16c6017410c83350d42093c38f870e8683159c1a0867d20350d062bf8161067e00ec2b3864320a228a41a084c5103641522bfc03b0ace190c328833f1d5615fc23b87b19a9e406a19ec33d16551cfe73482ce8acf1cfc832833f0f6220c4277803b044e159c22d8417210e31fa2b3d0651aae0d042628a4b0acd20c682c833e8f631cfc277833f0076089c7558a7f0afa00b40188d5708b614c239fc33f0076089c5b290231d1a15fc39f8341098a003401e805d1a0a1a0c38743418d3e1a8c39b83410b091cfe1378a5d00b515fe2be85830e6e0d04352433f8afe0cfc20f822720ca00ec32190510e7e22e40048a4b105d1cfe277905116c615f43d8811908f6011c7b686a1105e1cfc418881b8cf21c3a19fc03b0afe190c82882271036058445c800d067e19f40b0905498e713d4846481b807615fc3219051044e3aac19f867d0f0637643d8c4fd18e600223c1c15900b213f42c0433f94520cfc214457f9036089c01d878320ca13bc4798d550022002449984c50a8e15fc3d84d559036089c01d878320ca13bc6aa845b211935566ab8585023201240238e831ee11ec66aa87b1085523ce277857d0b02355c2a3857e9037089c01d878309de09bc0958a5d1aaa016c22d844f0a320204555478396ca408c095878320fe15f445c84c51d221ec60258f6e8f072d94479800d0b0a10bc39b833f80963dc2095c26f04263dba01dc2270256194472487830f6200ec3bd837520f100ee09587830c8600ec2778fff067e1cf201dc227025619443c187b11c92190c33090810cf219fc33e8a291d1a412470482a307561cf427d907f1f8e21a4428882f1036005401d802d0e0a1ab45548d9f126d4206113812b0ca21e0c3d89081075626e2845ca7f0c1a15f2840ce4920f342041df47b180c6099c1309079180a3a342c2805b066a044420e87b0a10f002425e8e8ca103190c7684e8d89fa3a3274bcc110a923a5a5dfc2a1177d2a7e14d8303153e0b223c1c7832091419e3b48599141231845054e8ba0ea292452a8a1113fe293c5208e8b1459418e4db8747147540b6299852b0aaa3652448c9d514aa269474d8efa8f071e0c724812b044e22441d88d238bd629467fd8a4b8e863cb2448c64311212916227903c945312541f78428941b14b4840903c93f73d3c2c147839c9204ac321822707720ef40319079180a1e0c3bd85850266348c08c47839c920ef41139079077204ac3218783083e348c02d47b1849e01323c1d0671c920ef40318c05044e41e409583ff0f0619e433e84e70f61279e81690570f2e27aa3d8c26b0772) (ReplayFast.packedGroup 6 0x77a7e4c7ad193a3dce0108c109cb3341427a838b00763dcc8458c37055239627b9ccc91a3a3dcc1548345043617ac0054f7399923dca682d01b09ea0e2c851901d14fe15f42c08fc915120454124849520f211ec6e5862f1a09407601d838b1d824074851833780760e2c7608f7300760e2c76084f5097a2fa419b873ca14713d41c5803b1896428c53f802d006214ca851c03b0716312c2bd8f7286871a941a1873c8af715ec1a390958556372a80ed01b0cf20e2c3418d571ee73a346e54ec19cda15ec3064be98e7215ec5f44c4b8552312a19bc2ab066e016c760460d85521832627ca37149224ac52a463b947e18ec5174c378afa160424a8111009928c651d8785148123ce1b28c608c1b08841a644e5871600ec14e84e50c1a128428a8fa11cd2313c39f460d89ca406c2a484e509de14640568e7d0716406c306829d007623cc6ab842b213a3dcc2f5842d186e365429748f3816a183414e84211cd201341a2873d042a0864318460d853a43d2272c38b0076183425084e5004a39a45e5811711e518361c5803b0c1a3a3477783ff0cc24254217803d0092406c341868721b6372c7368a31069e0dbc5c3d019202e0cd431b8a7d110222f444b890f131228fc5268a4713d21bdc6194a31853a0d140c590e0866b405c80c8a2f146a28cc4c089df1462407437b827f066a4392495c92b14be2e1a47fc00b03b223fa84cc1150bca160a84ac38b053a190c622505d9476281c51c90b717ed30de57983092186429a4fdca491d361bdc13f8c3691ff417400548f78d3e334438748f38ca20a742118e690e7e0d145e581110e163f1c10a88fe8c1b0a7424a8b651cd219441a28bcb0e7e045c3858219042a18321c5c03b2036393447b90990eea1dec3a6874f0f3e1e8c1c58c291af210bc277908d11e6428c824438ba03623dc72690990eea1d343bd8db1092a0e2c27790a910090e2e47b8e4d2132406c3bd838d1b6212541c587750e9e00ec01e868720922f9c87e48f7a036432c726803b11ee1a0c83c8d570092128484a854913f53a5e559904893f713bc28c89fb0bd610b42978e97004242960669048a12b1a0c6ab9079009212845f3868509de42543d6831b0eb2144c87482cca12b128402580491aae19ec84a85130ea601ba84acbe71b6a13bc28c80ad13f617b42f5842d0a5e035418490a291ef406c8658e4d11ee355c21584a10a92424e27790a90a3123de86584ef203600ec22d844f11ee412481b830f214523de80d868708b6424c83a8e4d0f664254880902b0e861d644e58a3b145e260c47b899ca12b424c80d845b21f5424e80d90cb0ab2393484a90a51aae10ac24d9092a20742e47165101946e275452a8a41149e439e4c589a521ce27aa852d01b2196156422790a4a197393480d83ff0cc200f434190cb20ea3b7c8158743147628bc50390b71d09432e72690cb00793b7e83a8a3714aa293c5088edf145943fe18d829b21fb366476690d8a1f71ecc87ccb0b2091424e2f09092a0fb13bc8548fff180a01842a34e4da036190c83e84ef20921cf41528e4ca1ef33447098bb2a1eb190c39e49fb93f614b2879c2c921e30c2482450ef945e260c4f08c93133943b652f863691ef0bac47b50eb85360c2484890e98e7a063c46d50e78d76387255ecabd1925439644b8716a0fb406c33e8643004a28a43288d4f00922f9c6225017a02e41f2871ca07216f42dc51f50e1859e0b2419080b897cf1cec2c28d1d17cd437e3b4871f13aa263c74089bea1bb1da438f89c7131e30844df50bd8e3e42f44c750db89ea17842be50d9853632c478250d785c203a417450d593820e6c4eb50d3999a364c17350d18a5a433e260842ca19b1ab438b50cb89ea178481b50c9811200b27adcf5b1341431e425889e99d333a44ea50c593960e6c4f050c382be055c2c150c18bca160c0a786209c2711ec70950bf850a093a682cfad1a0938be016802f1c5d0c1614d8305059134163508f2f1a0a1c3a85dc73b05d2333485d802e84631c6c11887149d5325744bd8caf13b10cbe4f08ea913050966199832f04b2083a85ec365137d31b60998c6ca1771cec0ec82e8a173020401650b78b32288a668c69f04d21a9248fc7451365088e3518063044523ce2be847b0a3223cc48f8cd091570a9c45550b58d763bea859c1bb059142962f08ac4a11b42347ff90a50a3142c64df839f134d42be297808118fd42b63178fad0d4142ae297873d01a218bc01650a98afa42942c24cd18b0223cc385808319a20162853c2e305c200b40ec8d92a14b056c2a350a38bd617b4297870d1b26210463f506b946e292452a906b14be2ff222cc45b08b2186a850c7451375424e2c1861d029e424a84fc9c90736277a84ecd57085612842be509b93a60e6c4f450998b62139284bc009023142562d384e4a11b15f4479806118091c1638286fb0df228e2382ca3b0e0a290a095cba713ad00ee095803b210b0fcc840c4fb2049206e1db83b514a100ee01d84a1203604ac40d86430ca2353c277902597ea41224b5c4ef1f7e4094297481b8076128440d812b1af210bc277896aa0ff22ec45e8883111e18dc5188a3314e628ba4b5d049076a25aa525c29d149541e633c8683085541ce1338261049d37b61da82a31bd941a62c381350ba1418610c86a4a04b17ac6c94471877e)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc7b850258c4e11f461b8eab203b161c09a8db69fe30d547f84fc78aba295a062c0c500593d4e14d865b059a18a431591029db3193c36a8e6494af13bc52b48b99be23b640ec88b888a714cc229852c9dbf13d45f24ba389de02d45d1414b829a052a76cc1911be10cb61ad832c8297052c0714ec197ca18a431586452206361274fc64d00750c0615183009c9b3e845b14e4b82220e4a71dc37d14f1384e1db83b5001534e6154834d04e204540054c8585563a7a62cceef038229e2627c4fb186f11f41fe869f098623da606c26d0e1d2e8e7d0851c970f10e41fe447389f616042be811108e601325a4c11714fe36941a385871f421ec40a08a87892e1742433c2a310cd292e384821f0d4125ae8288c588f6316a43d848a7801a364c6de473f88f61c1c34f46059fee181231dcda51f4118260258f528c0b10c429945e397960d2c1338224889f13d42c38117042a0844018843d06e110c6314862b005910be18d88da86e313ec00681150b0d05f613f9042807700ec1b8817d0942113c218842f09f640da227c17d0bc6113c726803b09f60fb42db83ef0b0e3d3c29945e382fa128401d8371089e393427d83ef07da406c09690688aeb36c47e34495981a33a222dca0309aa27b2227c6510c860dc40be84a1203642046a7438b9492267c74089e286e3406c01d817d09420d242778643083e40941c543499af23efa19cc73f053a08f424a4285806200b4298425d944a1e744f1403b82fa128480d83390692097401d8371089e3a44218842f0d0e0a12227d01b04ba05f4250833906920dc401d86430ca219fc1428d4e86e341d41f19054850b004c3c085770b5618142d685e30c12384c811804d11ee172c14243498cf21a0c218433984ba1e0480d817d0942143c28a85b10b4e17b4544907520f2004476c88a6866b08fc352425da03605f42bc85770aea174c250858900760ffc33083490bc217ac2f683390c76116c22e844f0cfa1a1c2978e91085e364c47b80110026097419a85b707c631146dd837112730a6c8244371855a2f0c8279044866b174476f8047027e0504627904920fe0c24037425d84ba2a1c53c425d8b1219842e8813b0282392c19a825d06e118ee19c85eb0bc2406c1a4817d0aee15d42e984a10b120ffc21886430cfe23dc00f905d0b6e0f8c6dd904917ca2f0c81d433982fa15e42ba803b0a1e3e8431d84170716369419c82ab18fd18ee0be85b11f4216cc287901b0bda17841a485770aea128401d83ff0c7635e42158e831d8214bc0088cd10cc21a2c141901d0e9e1ecc627834f07ba4294642463b82fa3e842f5901b0af215d401d90f5083e139c1c58ec106720aac02d445992f6282450289d9115e265219ac335203218dc53e88bd068e0a741518b8720623f2c1b28bfd13c50f8e3d18b4886e30f8c3a783dc850b0a1455983e303ba08fc1384349a03605f42bc85770aea12842c4803b07fe198433c86830d0a41e46bc8e830862007c00880130a1e16cc28a8fa10b62169c2f6896b114e1cf4668834906e243ac5f880d51b762e8a1b8c2ad205641ac16a87590f5a437c45d8743110618ea1a4cbf504220a74525903106921164829834f1ece1da44958371117626140d48938950f0df454348519b4222ea19cc2a9042a0d320bec17d002213ec1f783f3067221442be4a678abe39f219cc77b0b0a347439e83391c7521464288c3702fa0fbc1f981df20360fb427d8013002200ec1ff86611f92299c2f0907520ee34e422d86870a5e3b7c6279049019a41fc58587b305360c3c87f80470172236a83fd02b0e86272c1ad899c9a7310c40248be70d1634e4824507787fe106482ece8b20ea40ac3a1875f1446281c29b905c94cf0fbc27d801114cd40763ac8dcf062603527e4c5eb0bda0032760c5ed1cb315244b54a678b0a42a48068a669c27178c2f2800c9a730c4c7a04d05868a0a8c82444599f5611640264c3782fa0fbc428901b0d0619e427d8011186e10c40248d38986f406c2a4901b02fa13ec1f783f303be214433c908c9513355452a8a2d0f3227aa487ced120912146842817c8e530ce4525824e8af71ca430e44e5932a06a44bd44959cd20d1222cc211217d0dc64cd89a31256267a0efc4fb1a3a384c668800c82fb0e2c27a901b03be1e043ba817d14fe15f461b849520f241d41b88459211630146ab82a9042a018c32890b686e30e2c24a90790076408c6e5837118950cee4d883378e8e288a0bec1df0f021dd483b838b09ea406c27281df0f021dd40be8cc91d1a0cdc15485850222347401d86790d0641e401e804b06760d147e483928677086c0cc800b17ea178c81889290f0e408219bc851105e1e1c2f0883c82fb00ec1c58ec103be406c272817d066e15ec7468851105e1e1400a417d8f0219e434190791aae00f424d8e8d10a220bc3c4878710d220f42ac817d096d077e80d84f50716139401d83ff0cc2341472c834f203a29fc2be8581211630dc5448467092a301419d837d049241e403190b7213a2d9480c845b0d0e14640ef8e51032a435c818907f121d42de321867f03bd407672c8d05203613d41c5803b19923a342c28339203a1dd43a6874f0e7a31fc0ca82e12091428e7b38a36a03b0e2c27a8e591a0a33242c28339069e0ffc33090f5189f313c8158743147224ac51741df97ea) (ReplayFast.packedGroup 6 0x28dc4c589a519ee1aec5b6896e907718ac48c464580b2017402d883a887f406c160c687223107760ee9048857f1c1437b8a48844f0e4434584ef044e00ec21084170de609341258bbf1236372a113c39120361a2c2ad8fc709de146c05685171f422a7c48d8dcb0c5a2454113847d189e0afc1608587048e1d6462183dd0f6507760ee901b06120a6c21f8e9f0cfe19048218fa11cb5190632286411ea510fe80d81dd072213bc21f86e900762a7c506855b1f7a145c28d8b0b0b5e1ecc3468d9920d63efa6ccc29b00be0ecc0ed8d98941b10fc374803b153e28343454a9f89de169c2ac8516941b152472d8b0b0b5e3e843d981bb153d10fe14d830909de246c88f89150d0e42746e5903b015a3e840dd909083bb412480d843f03ba19fc33e839106120a6c67b869b1e2e070471680d1085e33dc14d830909ea37542a68a0d1fc63f9c1654e7f9e2e38b221fd01b03ba0e4445c90488683189c27a911b204a0d0439e85551cfe10fc2994e09853e3c5a623c3210ac602bc0bc90089173189c33f8e9f06120a6c5f28ed909fa13ec32d88b9037200b455441dd83ba40aa34dc309225107760ee9122877342e446d41dd8722406c73881dd0d0e0ee42178dd5204641c42a3c743149d10be3a18e8a87730774121904884e310344ff4243a03613d448d868705361cf43168dcb1fee0344688842d1552161c03081ed0a8e38220eed0490722033c27a901b0d16154429584530cc21d0c069906b2095033e34584f52036154429584390876311c2299037223e246c39e8f7d019e077485c869b0d3a10bc1dc827102fe090c12282cea25b1584585512b8e86412a893c7971d5d41c635d8743142227fc83889ea9eff3dfc3b250ed8ac2374a032c00900c941c68388b5a9737067404990908723406c34191191736406c33c8a410d0a1a0c1c88b05223615548374391a0361a0c58290ed20361a1433c868322560e425cdd01b0d06446480d8683160a406c33c8743146e1a0c4ff8a1114aa2754342898b145a2e6c4d2835b0bee2e944b782ef19ee26f25cdd01b0e86284452a8a2d0b3219e44ea868313fe449c4f58b9b151222ec5784b9b942228b42cc8537146e217c5cd5127a03643b434186790d0a44aa1c8d11b0ea60e42853c56319412c6620682cb0592024c0ce8b189feb06240174ab985363fd4853439189ea246c88f91271a22161c2be81350c121b441c881c515723dc288dc4f5223614b288fc309223d44ae27a831b1236447c8938d110b0e15f409a86090da207147f98f710062020c6c2512789ea246c7a18533205a23447be8581217211dc30485d1028201ba88fc91b053643ac39e8e2d0c5a42e2876d0ed20361a0c88cc4ef153a44647df50eda23e406c33c86830cc2449c5178a23148228e450389f5147e1e1c359840d21da3e12893d01b0cf2447c893512999ee3c12893c683224b1d0c83651238e8628da890c74313fd447e80d86831609447600880d4960b153427a8b05223714ac88ccd111ef9445e37285b50ee91e6e3cd89e09dbf3b7c4dc4f7d8afa3df42c34ee184ee1bfc77051158dce06dc32d511395da1dec32d8249071d44460df8e08970f0924099804c819f114c5c380cf1b252e1e5c3802d08a5443e53c8771221b06ec1824b5f81122d7c2c384970b014076755860908fa3aac80e8ff29ea3054c0ae80fa867b0cf43b287691ea21aec1aa89e4a21701242528b98a0bb13f482e472182660e4231dc3770e410196005800d00c915e62bc863a9077425c006883a8e3f1c7c3b341df8c5a11f40ef4bef8e6e045c5f78c849747011c5d15109857e2452468c4fb11a1441e1a782b4a20b16c427787790eea0dec6d884a30932440e8548de2a20329ac2db90ff94ee1de287ec219190943ee53c876d05160f7a7f0c249048a07f2141c6db00560a0c7c186a51f0f12fc387469982221a647ac4f6b89ea0a6c65d8f09196217ac2f68b10948b3dac6df455d9f0e3e8218cc55302e60c6420b8a44863305cc2ae8fe1063143d638683331b9543a6110819aa1cb04dc09c82ca988f311c52250d78bd617b486b455d8aba39f2390c215036a1c82543c587027e2a1a86bc73f1ff620bc10f8c84a1970aa41a550c384ce0d1a5ccc57d1732160a85fc2110689300e2d88b611d861dd45818c0302663ffc6f150b78dc60e1c3be4943801a250a856cb0d211b0aac39e508b89de145a774ca790aee15e41be821920c21ce41a54333854a3ba2102c205066541a615183ab1f5641a283bc1d719990d761ae90768d6f1adc52f8d9a8d8b1674362876486bb1b1c1ae87668e7f18bc39f908b00153fce009862d1fe5422e38490ac835f06bc10b824e9693272c57889e0907b21f42cc883c90070aac5a4880300113d6614e8f590099421627a811705562d24577834d210317b410f80088dd718bc15486eaa0bb0aac5a44ed78d8a417452f8ed6970f18b423e8b869a0f002468350799b621dea83bcd1906a541a61a38345022241a206fc0c101bd41ae181829b087610e47fa870d214d234631688d0a0d308640264ead88ee129a13cc2791d592ec633083ff176200ea778c23d1de1417620786c50c6d3b3e44088b71d9d04be0a7812f00e1413e06884390061410e0258fd49c1b38344bf503b815a378a818d031038229e4689503184921b4c31381b91b62)) (q (ReplayFast.packedGroup 6 0x88c24b85d11f9e3da2390cf530e4240dc80088b8a06f0bac8718919192140063908f53205641243a18cf706123f1a7fbcd3f064e25b27f3c5511b2a14b2390c7211fab288c45cc74314591c867a987211faa28fc50389e1133a218c45c4fd58e423d4c81590490e8633dc7e3ca1116c727ac72289a48e433d4c5b18720970f3c5c16582cd0cf62e1a390c0cf0eb615542a884f5204a0a6c2c0873d1e2e361416590eb03761c827a9cf531f030c3c8244f53819e2ab278bc083026202e25b1c0cf0b1218245b187810f5a3e24815904919ee09ac86e88bb10be3d243a18a11145a25bc66089a484d70c243ad855105360b2c09f80b900223fdc068870d085a2aa41358061077939765168e4590c625ba715c2fb12dd2d8e2c480cf16c61d5c17587550aaa32443a1902b209228444f58a2d12de0c2443186b499232a244e58a3f1482288c4f090c512ca2d247008c9096c7033c4169048962b129424e8734877319b44c040cfa036033c1dc84ef162a16c43a6851916c6145c098803b14d641f270ac1a91f89352e511879d13c135264c8879d133133be81f8a0a99970c247824645826604e41fc8583096618821dcc0cf20360ee433f867d1d3e13d488d87530e9a1f7c88b8c2d0b6e29e43b982491996397432d87390c52191478e904897331f7c88b8db0960b19fc74f83090536077427e84fb21060a6c0dc8f171fae3d4c0578aec8aff2e4c2d58b4b15a62a2c24f90c117310f8e1f187a319de3912229c9a513fe262c2fb896e8773412480d84530d0e2c1480d84530d0e15fc38883b9019e13d467b911b0a6a1d346168589091a41546a489c993be27244cd8a37140a28844b1839b1a7d3526388905516f233763a189cb174b281c4ce8a2312ca27848628d3e96f31c4482a89a513fe28444f58a2d12de28c620684d5013e05c4587448d94f216dc2da831307c62b4c14590fb07ce0ecc0c044538afe1c4480d80cf0d1613d4229855101a23df429583f5097600c41528c450c5e1232495c56519411a363d18cee8aff0ee480d868d0d0e1a145058a3313422c144e78a4f13f2103480d82d3019e19842b48a2709ea446c6a4874d013e30b42c48cdd10c2219453e87c90c6e34ac2bf468d8772406c067868d139628ec5038a2f130626743418b4f13ea278434dc3511c551a3680d868d0d06151a346d01b19ee13d41dc80cf0d161e7c5a78c2d0b6e2c0c3bb834f22461ad43a189ff131628444f5896f05fe2e922bfc6a907c627921dcc3b9209115d63d085ab17261dd46d88499093e430488543b987720a6c80d8687019e13d488d8c450e9a29146168b0d0b6a16dc53c81bb0ae90ee61dc9048891b120402485b51e9e16021dcc29b20360c2406782270d1613d4622869b08a63df40c783fb077110fe3d0912c872329243558c33091a18e2160c7a1144d089e3cf900114f23ec20eec67f061219045f240cfa036033c27782271d3e3f9c113901b03ba033c74f867f14821d144da8e5b06120a6c32085af1faa3e82113c39103ba28fc51880cf1396406c3308a2f044e2674160857e844f033c21f81dd147e28bc1c88a3b0d7628c4520901b019e13bc4e586610d16260c113855b0e0a1ba47f8803b13c23f1c28b851b007216242d780ad1efe13243a2845f136a10e43468c7e848709fc7e240cf83ba281c067899d04860e440ee8a3f1462406c4958a2f0cfa2c12495c1dd147e272c1c88a3b2036198435d8efb1176220c2bf868716f227d22bfca3b0d763bec45d88830afd090e0ee89cb147e033c4ce835b072228c45038a3b2036438c5e788bb1106217c4128243145e19fc4c18d4b1173412467b89648487288c33086bb048626742bfcbb71305033e1c881dd147e28c452089cb1476406c33080cf14721c14356857f117219fc4c18ff11c2922e680d81dd13960e4451d8a41147e28c40678a390e0a15fc5038661145e22e434389f5081a24ac1aa8e159baa278245cd01b03ba272c1c88a3b148228fc51880cf14721c142bf86ad0cc21a2c4c18ff121da27822bfca3f0d5a281c3308a2321c63e047bf88bb195613544418a2f13ea3a743a28687033a1a6c4da40cf819e4122121c68713ea103429b8e14819f406c1c888b90486033a0eed01b0afe3a7c0ee84f5206e3f9e2a48fe7153940de82484f5203615fc33e8391160a40b63a18e8b0c4e4074672873c8aff406c2bf8a9d0a9213bc0ee902d206e3f9a816d01b223215fa7f3c51b01021e2c48cccf7209115fe8248fe72036246434381dd072219842bf90190a9a35fc811902b1ce21c7c45d8883224641c431b8a0b081a27e22bfc57f12313f9e1c8901b12321a1c217857f8afe3f9a812c4f50b0215f4688902c9fcf3aac80d868711563f8e75584f50afa1cf4688862f0a663fdc0164d998e8640ac52789d521ce28da2bfc57f1b3241227b7c43b087212047be4d999b320e4480d8f6f0d0e2c127b7c6610d1615847b78ab322553dbe3d7912a9b330e4480d842f0d0e24622bfc57f2091313e52686fb14a92db6515896d13d2268c84d8d3e844718bc27a8f7d0a663a8426182228aff406c48c868707220c4c582857e91570a941538dca8aff182450684f51fe643d42bf862f1b963fdc6888ea109863dba2bfc73d20a222ac2bf88a6941b12943794919a09207741c8901b0cc240ac3a18a4f1422) (ReplayFast.packedGroup 6 0x4154077911b123214d42aa89c9035e1fbc0fd89cb1386271c4df8957131e270437d84d502e2027c2068e89161e1aa42c4857d0b021dec82d835e83f706bc0678067169e023c2ba80ef223615543469055174a1d0c0d741f5a1aa27c44eb89931a7e256a0d7c0cf00ce2d3c047857501de24643469055223615544e48535142227545168a4f16f239242c48ce91d5633947f140ef89ea15d434685510a5a14ac3ad87551efa10e47a28477055a2d9466c8fc101de0ca46ca81fb03ea160453c87710eda06bc12782850d3a022c62242ad8c4e1b4c6a78c4501160b540c682ac8aeb1a343d085ab0aea2e4c3ba8c2914d604cc09c87550b0618842b0847b016d246631386d30caa3fdc32b47ef985a273a2bfc6270da640c432b408f9232023a135c743145e281c08cca23147628e46de89f4811f09ac033857f0f421e8c3c08b4f019e023c27a85810afa0464233835f01823d3c044813308621dec6228be50d520b543ad853519ba2844520896f149227ac5168a4f134a29cc3f78e1886bf14b41af85328c8b1dbc6358db0811f09ac04784f50b0215f478b811906120a6c8759091188a06c41fd8630823313d47f39024811f09ac033857f0f462d3c27a85810afa023c32280471e9e0464296853300c2154476346458c8a1dec099838e8c8b1264376426b80ce15fc067864504d64124190877114f2443c14d875b05920b2c0da80eb1c5909ae322857f00ce1dc43d180cf04d64122322d04919ee1914824857f00ce1db453c85890f421e8c3c08b4f019e13d45a4819d036e06f45998cef1396270c4e389bf131e273c4ab89750a7205c404f827f0cd638044e08e071e1538062a8852d209e14aa599ca1112de26944f58a2d05f22b22322d04919ee019c2da85890afe1e843d18b4f0c8a397427a8b328c8b019c2bf87a10f021e8c4e490490b122d3c06783130eb614d42a886450e0a33bc4e189c71c02273a677c743174930b64f2839b19dd2d2627a86570cba18a401285510a5a14ac21d8b48966714b42958f6f223515fe5a78067019e15fc824882d1f12325c3ab875506262ccc27a8c2c966716242da85b714f239743ef8aed04922ccc32e86290aa2009272ec53520aa27242a8906f0c8b2de4527457f8b5615d45c98775049a15fc6148645071d39264b789a51a7e27aa229c453146d38064e689c11b7b1aac7444b4f80ce033c3cf8b4f1d8616ac60b87309a931e446e24b4f80ce2d3c113879f1a9216ac5c9877518522c0c09c81330c4213741fc4d4980ce1e7c06784f5182e1cc46164c5d8f3e1f7c36e8c5d0eea18a453c8249048a304c80987349a1715943aa47318b6a16dc53c8b030eee091414cc7350e620a62676c99913221e444d24c699a92268262ed1170dba2cca111c9ad131a26c4676895480cf088c06780670a9a1d6c27a852d20920b5406884310e790d063a18a0713c2267451d89651472027c305406780ce3e041a04c0595e238046854b4996923df21a0c34121e2019a5c3d07101192d265af8c05090210c4828434180ce40dc8248cf70e86023672e8a1080cf40ac11180cf0eae02343d68341163e3a2c38280670f021d6c2aa80371692438c5118a3b147227d435684d51efe19dc3a2898307b626d25a4c223163e033c3ab808d0f5a10bc1a0c223019e1d5c04687ad00ce2c7c27a8f53203a4094012834087b706fc18283db04051c86390866d0cd2261a390c9f90cd625e2046d02b1faa320c06782230eb6155458f80370eae1e040338c3d0b321c844f08a41218a25946488b4906aa05c417f88c113061f2404647218e86033c3ad85550eae1e040338c3d0b3213d44f5896f15e223043e48397137a0a6c5c38720811b0f2c0df8c5c80cf40ac11180cf0eae420c3d68b1f00ce3a2c3c0875b0aaa3924634902080cf088c067875721061eb458f84f50c4e407439e8a99031a0234156902d00cd023627a808d01162bbc6de4c698b32345480f88bb117a217c44d8cc118d13926067822321061d5c3d68781163e13d44e18a07140626544f6835b1c92189c80e873d1532063443e82a7181139265058a091c92419a841c0cf0eae1e043ad855516db30f472e908316da274a841ce5d20e31d0c7a44e5d93d6269472e8a54a0a3126432a4e678372399a825c9f509aa2f121e9c3d3040140fe2b1903e9d7f158c75f503f864e1d7217ac8f905ea254a800c1b915313fde5148ff399a238e43524fc7864e1d5a390c7210b013da61908d509ea7189c5f24c8b9916180a757c6290ca9088e8158223019e15345728c832146088c2a68f53019e3da451d8a0713c21aec3cb83551d5e22ec412904919ee25945ba8b2113393da6111854d1ea6033c8248f690eb50e9e3d78563074d3e2618487569ed30c4c1848d989ea7088c3d580cf1ce315343aa4af782a201c247cc2ed05e22562390c5870c12125c7c48f690ba1088e39082231f0240dc7c08fd520ea23e44e98a0f14aa27a484d8af71b323fdc4d14af78612428247ccf811faa43c46cc83270e863f1a111c7211faa088c3d980cf0ead088e39080cf044628fc5038a2f14761d6c2a8890513e9088e3909075205641243a182231ce233dc5088a4f134a25bc2cc8cc115ee23e2111c721019e1d6c2a8842f0446409414d8fe2844713d448d80cf0eb615443908609141a3fcc6e582a10e7a))) (q (q (ReplayFast.packedGroup 6 0x3ab2642ca3b13061aac6194a8d857e22ba3efc32716621a1c7be90488b6b290451b8a2d149e27fc6de8a4884232a34487862b0c521ce4108803d0aaa15446e58f830b6a16dc53c80251f522bb43ef8c850e9a08f432e4f83822e13d453f8e8d0bd6148c2408091009202fa546c90f0c5618a439c8211007a13d463f8117151a17ac2f680091bde41247acc11709ea1a2406883b501220d1c09e80be9bdf31f45afc31320912a3627a852b0a5a2d7c25d858694df13d4295852d07ea0dde6ca8586807b13d401e829d12362cac39e8eb90d32372c8428117169a2bbc2f6881b001237bc10f8c851cd20ddc23b8a8d0d4500f661e803d0ec229bc316862f1b96421408b8aef10364122774c24903953ab634490489b5313d42958d110af934162a88c0d8d0e1d525f7c39d13d529be01e8f5909ea29bc78884f5211a372a59cc2ab01a20ed41db8ccd05c929be3b084f508fa13ec3048eab0b0a3f24088821f0d4e09bc6828393849a0e4a433d0490edf033459c42838aaa33dc65883b500d100f67ac803d050640aa344c2a319ee033418a8cb10bd6384c716428389ea0a0c344873d10ce15446d44689850613d439c8689022e1dbc577834b21022fba344c62f0c5a1ce463f802f105e0174016805b00b21d44172868890cf303414184f50e7a2fd419d845314de1d144334c0d8506155427a8da9188a3ae43178c7f018e045c3b7852d15de4204642403d9dd240ac01e8283a20238ea01ecfa51eb213d414187390c5a18bc01e855118fe045c3b78c8517de0d1c10f85ed077d1dbe3b88fa908ee3a3201ecf59050618bc31684f5006e00f4606875118fe045c57780751d421dbc297852b190a057c10f8d92981b18bc31687391f4a13d4606811715de01d43b78c8517de0d1c011802b0bda403c0fe476f8ee23ea43b78eac981b31fc017805b0e9a3faa141cfa509ea1cf41548da90e9a1d442a8803703c2008c0e480470db641841418f8308f630341004fa585463b441898eb90c5e3e64386811701a20edc5778fa396220b927ccc02d005e0b92774d02b064e155427a8dcf0eb61a1c6d48c451d7218bc63f80c7022e14bc577842c9b5313d415482ab18fe29be23e8a6f14d61db46d44a6f83be3ba45374f7d8aaa13d467b80cd1da217ac750852e9eb3189c4874f3787ca0f7c09c81809e63199458c4ebb93163cc44b74d51864a354262cc1bf206530de5198a2f144228d479b89f297330b1c1a54b4d822e1cdc5f78b4d0b0d1a6614e837b0d3243f4632802f00b601640168eba8d3329e477786d90d312d3623b8e68951b1bcc5068a8c89f713ec23e90f7186e33445a68f4289fb012402386ee88e319fc18f8f9287f313d47a94211853a2e641bd8f7d1f320fe43b685b50b6e29e462c90e11cd613f408b8c850e9e2be410884710cb90fe61bd8eef15da1b9437381111eb22be4631821b077e058403083f89f333df41bd829d06122c1473382c918b22bb40888c629efb189c3698c591edf196c01d86569bef19a46fb4e459b4a08921e6ca8918ba41521cece4514a909de1ce827707991cc63988e529ed70a8c1704f5f8caa1aa47bf4d338cf234ca7a7c71717c20f3a79ec2a3172d235e46b82809c771dd471d87769e3b159477bc6871ded0dc623e83709e1b11f435346098c12283254bc47b0e0e3ae454b805c9dc30a8c1718f3d05d13ae63168eb89daf1594341875a9d8f411c5204da38cfe368a462c56111893b0e0df8e6703c3080c0ff825f03c134ce3138d329d131d1c4d44c4d863e313273dcf53223d340e0b88d028dc30c443704c3b864630ea73bca370da6292272ec9eb16ea25ba6f3c9df16ea258a43ec3250aca379a006c009001a21f26dec6f71b79205e004800d0016205a724c2f912a939061938c4090fb002c43e4e3793b20d444bd8ea91612324a70cc6871ced381e4b0879112dd36e61a88b751926254262ec79f0cf231743aa4d3b8f3e1a147e34cd7893e0a5a5c5c9d90f32280a050c0a11715335635f8db8891b16ac246411f801e047a31ac53f0c690f663d083d898e7003c70346418c861902479c79711e501a62f68c72802f01a400b47738ee613a25aec78f1a750afe38882be961f06bc5874a45854e3d7a1bcc37914890d767fe8b5c86b31e1c1ae406b80d6335a036c06d06b11a6634c804c9007045c40143db85f23352181c30307b512363d1848c9c2f1e1c76b411f9f4a047a407c2fb101d079e33381e68c6b1e7431a43d98ab20f62398c5ab0e61381e1538f1c9bcb198c7704ab986062ae22f1c29d0bc515162769088804f13b42a24017802e009a305c7970c15377e6a890088ee71dcc7e84cef80963e62635c66d1c2d318e14e8c628673012c19c4c2d8a2a41f23c1c1610f0523fe15288fe974b14f46f24b798ee63ee25b2c5391c312d3e3c38f0c96930c1c7b5431989da0c62302c7370c092cfe8438a7e96670a7c7d94b0f849a3f32539c7451f45291614d8e7a928f0f5471b44958656125217ac3c305e91e9e3d390b68d3b18ac88a45838b62422a2bfc303167d15d614f8fd6855b121c6ef41fb87de39020d7c24d128d03be3698596811f01ec12c406780ce023c0678b4f0aea03bc2bf81af2092291427a829b223e443c7f141af89ea1544296875b1efa398c7a28b6508c903be0678067169e023c2ba84f50d1a) (ReplayFast.packedGroup 6 0x323463b85290afa3d0c240849319b113ae151855109ea18a431584ea8c7b0a8c2a884f507223ae4275ce0118fe3d6400542918e6a1cbc1318290868700b41a1835fa09213d414e873d0d120c246398f05031e3e6431490eb1de23c5c5cc4343805e16dc0168343142227ac51689a520921a241ce4343a09218f41a1802f0b6e3b4461f802d09ea13ac4f089dd13d2275c4f189c10b323e544ef86290c5621a44c4835e89d700b427a902b14be26744cc8993133e27042cc8f95133618a431584eb114e0d7e08b80d106be161a52fd02110c629363a189648b6f1e7c71d8e530b6e2c0a1a1c02d005e0d0c31e906e931317b42f582a31e563d6443448a78bda17ac15189371eb213aa31ecead005b00b4231c55104224122141cc7f01aa3122016c463005e1a1427a8283005a29045088a2d14aa41b451b89ff1d0e1aa4453829d157e0c7c48d81f51f4a18f475c8523006e20bc86b81e1022e0b1c04848a7805e1a14141802d14aa28b450881f516c500b601690488e631994550463d853a3ae427a891b0e7a2d3454b805b00b2229a239c38b1f0a29344ef43918552349a141c79f0e6101761898f410722002a016c463005e292c544828306260a8c34284f51da23e943ad8b0d00ba0e4429989891d4a06740dd81b1005a11cc2c48743140e28bc4fa8a3f147210343598bfd14be18f24c4c02f14960a0c4c4439186263d041c84a4d8eca3a041c586b31335292e3cf8e7885070c4c151876f0505118e0178c5d08c641222dac4f50a5614b4537843b0b6927064e089ed0a72256a4e0c5370a7e25721bbc4f50a5614b46888376868713d43138d330d9628a452583430b0e16147e4802488c713d415183131da23d04314862b1f32045c068870d01220edc59c8b3f0bd62a1a1e4c46308c2126c14b402f805e4122135c3c912a507d61938b3080d319fc18f8ec2807b07d44e0402f807a00bc3d9806904d61544585902b149a3d2466d8d98949b154427a80cd062a05fc29784550eb909ae034802f007a019c82a8a7b0aaa148c526811904d60a6c1848e7e949b29ec2aa8069005e13d473d8a4c94f701a400f802f0f662c2c0bf8a4d811a2626838902a80d300bc3d9803d00ce17b42f5905506261f7c70c8a510232075c4c485230eb100be01e84f500d200bc2a88ad114f60a6c1848f05149a311463990eb031e3f7253dd05514f6275450889eb145a293c4c5896f134a09fc1a88f2720992b462a884f5019a0c54598817f08aa14ba017c069005e00f403385ed0bd62b442aa852304d61b863708aa895a301a400f802f007a05fc1358309149a2a36345875a949b0c24582875a84d72d4c82a8a7b148228444f58a2d149e262c4b789ff134a0afc01a81710a72027c6fc88a10fc20bdc072417f9692033418a8c73017901a60348551042101a6189802f007a019c2f685eb02fe1554291803704d619fc03447ef95a21b865888af284d709ac0eb8f3305cd09ae6668fea82ff0c4c017905518fa09aa017c03d00ce17b42f5905509ea05fc2a8800b0422293488f802f13921b844ea8a1113d628b4527898b12de26941a88f2916cd1b868109055007a05fc2a8821109ea019c2f58a4d223e27442f6800b005e1fbc4e486e1132a38dc4e146e182fe154401e905500ce17b40058211005e13d42f58a4d223e1b8253dd05519b900be2a884f5019a0c54297898918e610e40ec802e949b13d431386d3188a34b447b82a508fa31fa108c3131b8105fe01e84f502fe084488f868b148e0c545984a47a0de114e50884531459084601e80670bda17ac18982110a4641dc4c4c2e505ce1ce415282a7077a099c1378f0d00b50846189803d00ce17ac2e984f50016075c108898912360a6c5688eb901a23e624c4d05519ba275450889eb145a293c4b789ff134a0d440b8853909aa2dd4300887b10511b863a190c512ca267469f89ca84230334370852f04ce09bc6888ea10d4d05fe03385eb09ea3d4c31386d31232311447b8e9f054a15dc32d8a7b0492344a01ed055007a05fc10885510232412415182110aaa05fc3d9803d09ea3b44314862b1b96045c06880910fbe38b41848f83027e02fa3efc313188116d66ca842f8b0e3d5c2c04211a09200f40bf87b320aa2c2c1088c3d02323864344842f148227ac51b8a4f1316292454689a4885f1c147b3842f0e86358a217ca47134627a452688af1311046661e907b186e10bc3828118842313d43aa8ed10cfa18a4315900701a231fa0bfd055007a084427a90ad02fe1544135c5250e0a09aa292c5b514210e462f585ed0a46333479e405d8aa2149475083f71e7a075402e417fa0921f7c108803d0b96415427a82a317ea36f40bf800b076a32342948e910721332e22c8a0a872329044f58a37149e262c52482bf0cc622bc1c889a5033a332a748c00b0bd600e427a8bf51f663ee479c874f1c76335c22f84a31d213236646819505d13ce623083f31e713ee61da8f6b04ca39d47b389d10e0a3ee43a1899d147622bc4c14fb98e8628e27d9c68b0eb60c24837417f89ea2fd4151903d07ee31fc0ca81991f6610ec7098d39068a09140bf4fb389ea14b4151868b1b521d543ad877105ae0d126dec211007a0c4c3ad868700d330f482a8dbd0b69002e2f585ed001601a27a0c2a3076a3d026dec7051ece1d0c08c47df8fbe)) (q (ReplayFast.packedGroup 6 0x28844f98cc312c5250e1518578926f0bdc4a84921854a2a120bfc36502fd243e51d8b5317f6260a486c88315f923de0c1813702761462478c6271ec923463388e848abb157c2778e7d01660c842ae855f0642295c01d875a915b156c57f48a78abe373a434ca230f32278241ed0ef1395191e323803a902f36b42c1480389de16c488287791b5a394428e47ef8ab630323b9c88109aa29c2398c67d155d1cbe3d087548e5b26fc4e78975139a274c68d898e8e533f7c46d4723a1ca060a344ca031d52282a31ec7ad105918265458e8c80b3017c02c82ab0b69172e5278a370cde27fa2dace45069916b65198969130e2e944fc45a9949e262c6198a3688f7379c502444f809231d210ac215069510c64f58cb313150f4e3d18f2086bf28444ff89a5131625bc5d28a36868322bc51b42858db61dea0dac2f51c9103b63a189f4818f019c6c9847a80e71eac342903e80cf0c4c7a04015801a17842a68067002a01cc3d78cc71afe0ddc14285b480e700342f0806709ea153409680c700e60a7439e83f701da2bfc1af40ed801a1784033829d09ea04b42a68da91a2216a42d687b10b0e39a408b90e1036a00c2063c5e109ea1534296812d0f563e343aa87591b52344433c86850f62161c22780c706ee03b431184dd0e461cb475087290e79031e2f084f5025a3e3468885870f5615347688f7d1d4204bc26e862280e700342f08067002a13d42a6852d025a01cc1a0843b0872031c2e590ad00620aa439e8199032a40446c99059055234e41a2834d048a392a063c4f5018d0d0600685e100ce00540398253187a408c2a68da90b120f4c80c90491efa40ac3b288bb11060d0452089ff149e2d6c51b4341949a274417c834087a700342f0806709ea0054063c3d3209101ce27a85e1025a15342408431018e10e470085b500e600c2218c4f50bc204b42a6852d1a22161c08b8431121d17463358b9e8afb18c45fa439389fa0e4a1dccb4113e60ee451745239d12278227dc24b039113ae09b83e6898f158c6e7868b0ea912364fc878f13ad11ee15183131e7a2c4417143e3806e080a1b8c3710caa126402643d385463ae41c88dcb022e41742c3847b10350f0624082a317ea18a421888ac86e319641258654851330944de417f85da2dfa039c2ab1655019602f806106e101761938c7c802b1e842d58b931c763c841bf8fa9093e2a2c310861b2132158c038400d80ba019c2f685eb005a13d400680650aa23f0c00a807314a21ba47c082270eb600ec8248ad118e60ec401c88411b9610e422f8f45052e1274024890c80e700b403285510f463a5a00ac02d002a0196824802d00e61eb4663805d00ce17b42f5830f00ca294208ccd01209101ce006805d00ce00b4039811920921e8c6638b4b0bda17ac27a8ab3105a148c3458ddb091a3f2484b83e30b0901ce824802d0782003402e80670bda17ac2e984f5061e01cc00f8c7302fe0a2455c862917c90a267459075204240ac3a189c11a2a28ec4e590e3209501ce1878c7d115219fc2aa8523006e376c8698ccd07a5003602e80670bda17ac016868d001a3f0c00a8f81098e412200acf81163d0036824802d0d1a017403385ed0bd613d41878015098e1eb41f28cc7223e0034032c28907623cda006c817128600346838073126e17dc03244c794a20ec438688411b963ae4316847d09f618245f3805b8092011c3794015805a0c3c02e80670bda17ac27a86270e7a34b415280151d3e294402d83b108fa234429484ea802b131c27a86270e7a0a94696802d0d1a3d4c6809075061e017403385eb0eb632d42918a2911ee1b5400a83b109d70b9c132826d0d4d131e27a86270e7a0a94696802d0d1a340483a830f00ba019c2f58c7d0cfe148c6ed870f1652005223cc8f1124225243ee42858aa213d4295852d087610e41c884f5050a42e484283ad1005017602e904887cb0c8c3d686850ead00562f685eb1f923fec79d88171e5a250c00a883d085219a426a8e111ebd046683a8118844f15446e0405d805a0eac02e822705460c3c65880391ed61c3446c84f517ea10c40ca8f9903b63ae41f983f704be09941a2834d069e310c1f287810f5a04647ea8c3d0aa2380422f85d3099240ac8338599117e21ec2fc8539079b29344b742278f461dcc790405d805a0c3c46c80d307561c347b582a3196213d402e8f41066633347178479087a161c2be8111091a174424e84a1094a131c46885cb0f5a0a3c3428734805b00b4824402f947e1cc451a402d805e0f34113802d00ce17b42f5830909d618f4344872f0dc2148c3ad8683224a27844c1896521c60bfc648472f8aaa2d22344c29b061219e4733875b0a4638b231ec02f005a019c2f585ed09d60fe627a83f9223d13ae3428abf0a461fba1e6c3cd2091124e34281f4879b00b401783cd092640ac31e84ea89272a243428492879b0f34017879f1496305c6738a468c7b2b445c343cd805a00bc1e6867918ba124c81584eb1e462e1a275d02b003e2e1c0bfc55502fd124e0fa8b6c805b00b4824400989ea0a7439e83910062045c5a685ed0a52002404882c3068511ce2cc8472890318ac7884343a1860d2a063c52d0a56031c21c84311e2231fa016c3430aa200bc341875b0b6e00b427a82a31da20c247e0863d09d63ce4856843b087200c47098199068a) (q (ReplayFast.packedGroup 6 0x364429f865e9bc316ec6b68e510ef936f61898c7c98771ebc2b08c3a866b06bc0a0862d0cb612841f78335009936d6278841f0a3a06bc32d4ad189da241c41d873d17b631fc20f8ab915a136be2a484f51cb614644538b0d1ef217b456249bb8b1a162c4dd80311359197e13f866909aa00d40b8860310ee21e44068847113607a4225865f1bed36b674f8a9e9b5313b42af8b410aba05cc73e84a10b990e9e34583a69aeb15646ba4d99808e173250eca550bae28726c9c39517952e6e5cd80e49b23321c52a48db91b602043944ce9908e30ba24acce9092a42c25f5cbeb14a935be6fd8505146b27f42068a349acb02e409f877c873f26bc1cf89da9a731eac7384d1f9e4a0392669c685157d2c3645384e700c23de256ec315197a2b740668b0d054a13041dd8fa2984f369479f8346939b16ec4e64bf98e8a29764d885d7135d0c162a484ed060a024c28c858921ba29744604bd98e8a26a25bbc9eb134a2ddc52a4305860a20dc3a28825131a26a45ec89a694bb1f24182c745060923266b18f788fdf0d446698b82806300c42a4833396be1d6a182c9b1131a25544d48d2b134d00c63f787a10f46152427686870e9e00c482480cd197a2c3445384c11216160c6dd85ef17860eec0f782e685bb162472d421585520852018c7ef0d0e15240188e5b1a4e30ac3b881bb060a4122018c7ef0e9e1a1c33f88a71a720b7414d803118561dc485940318a9213b43f787a30cfe1a1c3a788a701a2034c018852b05361e8460880b5066636c4357d0b300990cce14d84a3083600ec7778f990bde0ccc0318c26806335e41f684e70062170c251806306663bbc1de42dd8d0e229c33f8d3901a20b747df8d790092170c7b942dd89da152433f86871aae347c4538d3901a60ffc3f7874f0f421e8c3c08d330ba6248c2f7806305ba14642c485c30eda10ac7418a5d17ea1abc5278a2d146e27fc520896f1492330c355887711062fe216ec0d1006e0084024804708563a0c14a8013039207f416e873c8d5f1c144e8874312ca4314511899d13961dfc46486ae9a3f20142d88d1e914f15242768d648fdf152427687ef181e1d64453867f063e0c4c6938d391acb364454e4d398a9213b469c8d6380c2057c2738fbe9a733de406a85190022170c2154d338d0a34b63cf8c0e9a4f13b428d878b0102004454e90cf0a5d2d6e5fc8a4085630ac481a45b78d7a3b2a158c44104e2284442f82b10b6e2d6c5164bd3802a287a5c0c5050a02027c2cc896f1a7629522dbcd27056211041388a371106293c2e58b81145a16dc5e98a549703284442f8b5b802a2e0450f45b79106284451b82b1088209c442f87a10a0216243ba8a410d522fe2158c8831a5a0ac45ad8a548563284429e896f0a6e28b429a8a37104a1e842db8cc7056227aa696ca110a6e28b4693c44104e228dc6968a4096b7284451b8a4f16b629022dbc7a1214e331c6e789bd13d63d2c4c542b1946e28443a08a53088209c4441834f06ca0d4452a89d50b6e293c2e58e5f14920ac429b8a2d0f423114550c7790db607da158c34f10be220c2828501056216246b2863e8b6f0d444ea836514aa11041388a1110be2a842db8a2d143e14dc5c04aa19a4e11045088a370786220c6998073131606a45a88aa09a67209472e4d2d9422217c4418665154206a44c5807312de027c29e85049a4f0d941a88a550f4a275268dc0cd01790f565e183d5196134560db804c9a0f15643974cdd838201324dfc2ab137d336e212855b1a6e147c39b80930cb2067415d4cd1835219c435d8d6e999f19f45208a3703522bf2666c82516ea2842659cb5514812c063d68b0099231cec27b8ff5059132367a38a1d1456162c5074c77938227c429e896098eb266c50a8a2118bb162c6e24c4988aa007a622c7a118871ddc3ba837d03ed30de3da83630f9d0b062c4858b05821dd2612cdb501661dc46d884210a3d2ee60268aed1771305e0528e3297331d0c50b4b93894a17225c3cf2320912d363ba849f0c49131625c84c50c452d265a48b4b169a24a25b6c4f109e620ba5a6c0b506122c8484882cb0ca2050428f4b4b89fe2d125a4c4ff0e763f4c20f8b4512152d0605a83210abe3e7407e401790c22b044248875089a005c3014b3f870a1e8c3bb487190ea21c45e14acd8f421ddc3ba85bf1b6114ee4ff8a110a6a14ec29e853714a625bc5168321159908ce3c089a513d625bc508892d11fa17c40b888630b1636ac29c8a55208a2b244328ac10f3e176441587c910ea293c66782770466322a59cca11168a396c74f875a96530a741658e6b016a092c02644c38c4e1b4c59484c30e1e34446684b298c4e344434f4b0d8a96296a582c4ff00292b4639d8cf895770d9413f87971be60f1a55cc6271b6e196c0e081b91ee2125c0264aafa0363a7c72d801484e328441388a36952f1b046f0406d80da2fea543cf6d21c110be08a842e94f727844fa8df9130529c653889e28fbb10243ee4a639406298c5104a7193ae397c4ef445b88b6282a1fac3f50b0d29be132834494bf0be45be44bb8d023ed2042c0851c850fd625d83f5085d0ab62088a9b0559295e83c8db11f2d123e247848b0bf1274e09e89d29467135437b8714836f18ac0db865693a72bb4026877b0492195a4e6cdaf0ef126fe1548e429313324c55d8bd49293) (ReplayFast.packedGroup 6 0x34144cb89db142627bc3c8853717f239e467387df1436257c518887289d300542e3837509d21e8c252872b07564122644c559166e146467c80ab8156372a53fceab14fe372a633c36513a1318e00a89eb143e25bc1b28dfd18a3333445d4c1b8092113c7128346981b28445018a0108b62d3a605c01520352f2e1848e67037e0a6c7168ee716411d4e7588e988a430a6c1848e2d00be05740ed8ed483bb15543a985491c120a6c7828e2d0ca214840ee4a6da1ca06022d0c53d1bf614042d0809d012e29b2161c0930586351c2814bbf8442432a5c2c58d1afa314225dc4f309e2372c39b842509752cde7bb8fe495f3195c32a81c1084e013256fc0b50b7a1462125c24b03892a1e3b28a5494af175c50148df93e2175c4ff4873946e28842eb8a14875f0ebc1a248599ea22c423cac16118151abe3d18ade862f0c5c6448fcf0d5d043608685848f171aa435d84e914a91cce1838cb08aaf155c67e46ed820a15ca34cc2c30ef9192e7d091028c931cec20f878a8bc716ec3bc44a389aa1e542c68f7e88eb310c57685c106fe1de2162c67d119a10943988e6308ca185c69b851f0e6e0b12120c24108e9127e3a389e088eb1ea43d081ed069e0dec41487c708e911ee2a6872e88eb0ce460d437b96ea3c0c4d443398a7a10345c242418f4215843d48c0d01ae0abc194875883db1de42e08c0081730abc1a882b308f636e427240af93b6359c4be40a58d4629d439983fb09ba11fa044c31b159d021e25185168057022419c8089017202bc01587a3014a0a741bd84751e2e021c04083430e7a07b41df806118ce2cdc11cc52d0aa23a820f6c37b014a02bc3d0879f005607e411c808908ea021c040800f1e2e09040548a6b1dde162414e83091552447c16481ed157e089c0ce85350e8628dc5a285cb04e22212112c40d12b50226052837b053a316401c822503f200ac00780af0f4213e439e8b2b0482043c044808315da0b2c6ff8eef0e9e1d4432585c9093a11948034241853a0dec1a585e3008e090211cc1f9005602bc3cf87a30f421e04052829d06f613e411c8225165627844b28a41140e288c50b870502e214e42c585d70bfa21d443987f9118615bc3bf80ff1b2508e614e802b03f2003c05787a10f0202941bd8ed1067211d40498f1701520d2c12085e314d63bbc4b28a41140e288c50b858902e214e42eb82388483012c12085c91ddd11d60fc802b001e02bc3d0829d06f6216402580470b92295a19cc0b9005613e40fc80af0f461e8414e837b015a2efc2a48031077643ac77883bf0696018c0448e94847b0c241654225805602bc14e837b09e602b45df82cb03821d44615851883f300ac008800f015e1e8c00a84ef176629fc746903b0d32332205cc02b001e0a741bd8af901060ce442c402b815e1e7c052829d06f607e4777802b044a43c416580b91e2e30c41a586970442372c82484f717e9089611281f91dde1b9c369837b0056029478b85e321e23822112c29d03f23bbc6ff81b90c92372c27b873c805707e477780af06f600ac57686e5016a2ca46ff87510ca6147a015c23d03f23bbc057879f053a0dec23a802b044a127c02686ed016a088442c449f815e0294251849f0b063c2c01c88df0e9e1192112c0af1dde1e7c1128a870dd9089653586d9016a3b72015c0af0f3e1e8c01580a5053a0dec3a8874d0ab60b24594803703163bc436c822504ca080223ac0af047a07e4777837b08ea2ca4543c4a31cb511d614e834b0ea213b428b851909461c2a11ec1f91dde0dec02590f1165107e605780a5053a0dec3b68bb31c6a07e4615823d21e507e6543818b047a372c23a813f03f20b2c314874f1d4e195223acdcb01720134165885909421d3c75740af86f61de423a80af176716c400a447586f61ddc3bc84a51d4a0a7400781f918020134631808319dd07e6023813f10b102be1bd87770ef21294752829d1c6a0904615804d150e04fc0c58858814b0a741bd83211cae0b241658015015e029473a823d009a07e43bb84a50ef107e614e837b06420b2c0578e57002a029473a82c9031608f43d181f91796017c1128a6b1b9618b402680610f3e11d45d94bcb853a046c1a183bf179539d614e837b1ce907e63d187a1053a0dec19082cb014a07e41644c919d522e9a0fccf010aaa0c843918f09019a07e46248c910a5d237e14e837b05920b2c46f8ef1016a39d67d78e749e170a741bd831f166642cc1658b29015a02d436c8c630236017c0ac82251ce93b463d18ecb93a227aa647cc8f07913ab62c58cc31d532c8c60c4ea5853a0dec3bb877915622bb437381351eda06e42f14e978f2a1aec6284ce39e16338c6174e9182e214fc3014e899e0215543918f09019a07bc62485309a631bdc2e842958da6189c6984247848e0a52550caa118853a1e535877a9cff162c5644aa194ee2a8273dc87710be36aa56ac68515a939ae2ad8b009ca316ec28c4e499c921d62725c3271b9e39263ad86850f650dde260843b06ed391628d84a11821390e2af8ef68047008c01581fc9c7728442cc8a549c6f0a6c7c94e338f0235864ff899313ae13fc4ad801513de162c358c5d71b8903f63588d60819715241908b41016636a407c80fd0f46032a391c32105362f0c65881530e4538be50b8e198e86287a708c61b0c4604ec0384df3945a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc5278eb313d5008631386570caa0abc0e1813100420aaa218c55b11e10aae31386550cae3fcc45881fb83f612fc35041b7855e1a4451b82ab036e13bc5b6839705fa39dc52a42fd855e06dc2778b6d072e0bac7c082fc872f0884313865502b207ec73642fd93d60d9435486cb1b6e293c4f38a6511821f242188395189604cc30642ab855e28dc27f8ef909da0e4459582ab1b962d1432441b78c4e0e445958cb50556107c6e541758eb61d6434187b2829f1c1c3848a5080431aa4009800f0a1a144c2c485690076053c17e804b008e06dc2158021146e1aec527873f09c605d42f2861c85fb144c28685690d5200ec0a7858905fa28dc35d8a4f0e7e3d8468e42fd8a2614342b486a90076053c2f88491001e162427f894d11fa109c417870b02422b5c2d185e50d861cfc527414f8be21244354876109fe253447e8a4917d61ae40db85a302422cda098c763092216243b08a2d1b22167c354803b145a143428980930ec217ac317814f093204c409e80b10b0a11144b782b5104620d43a08a530e7a34a40c689bd0cae0e5c51b8d5713d61aec5808a4e829f1d842f586a90076143428982af05d6053c2c08451016225bc17e875b14a51146354803b001e1434289882f146e1aec52785ed0e7d053e3b085eb0d5200ec007850d0a2604c468b882f146e1aec527873f1a3a055c0a7815b1aae03ec22885308bd71aa401d8beb1ffe109c0db870a89331aa401d8185001e14342898093129a23f4348882f146e1aec3638a4f0f9e1cfc40090650932275408a860c89330ad441087cb04b203fc2f68580888b27545df8ffe877f07340e889bd062a0334172873b19ca10e452d43af85360c546588f09163a3a221a1c7a1214d0b3e3d08774849735f43b242398ac21eca10fc6330e2216a44c584ab0ce22fea109c29d0695071615889fe82b31cdc35084bf0d4900260ac829d00c6087c1a18345076a09bc6ca8239059e0b2c1d683910e7a00240e2824b0c5a15240258213002a11fa1d6c73709ee13d41bbc6a10d4e126423f400980c60a741c8873d0a5e0714125862d0012012c23f821284730a741a180831e2e13b42a48915072231fa0acc29d04720b241658ef1068a0d2c0ac83ad14a108e61bb829d061211147788221059e341439e862d1b9642e40418347075e29440b082390f290ebe03083be875b020c0988f17023613b42a485eb223e3dea1bbc29d04760dbc18d8ef105960d141d7834b07560eb4528808302623c5c6ca811b09da15241bb852e9a0b13e427b8dca99230d9475a47cd876a1f32645c27f0ce20792643cfa90f3e170c7294bd994222ce62af8a63864a1d6a417c51719f2109c6db8d15105d29762c48b39190d24be1928ace90e71c442f889eb20aa37e2274c06100c60ef21edc27f0cee2fec3548ce2873f162c50f4361a24227d219bc87710ea217c45b8d6f1e3637f213bc2ab1d8906ae00a85c7005606ac12941bd844e00da0d5cfd5187a00542e383370f3e1e04274802b0b1206ac11982771c4a06f44f28dc512d106f600a85890b8e00ac27483370f3e1db461e81ab046609dc3b8878106c633044ac839f12b627045d38c750a0221d433f83ff0ff2195432e856f06c21ce4313862b037a03fc6f68346873f1544108836086c71e045608875174e38cc2a8821117b20d863a28a62846727ac50f8a4f12de0be46d58233158226f443a831319de089c71942778f02175c50d895f013e175c4ed82f902e214e448b88e30bb621cc4f78551042229741cf83db06c60d84281886515821f2443a8277191521ce6778eff10ed06ae61e80150b8e0cdc3cf878109d216240f183271e3a15545988c7d0cc224bc43981ab1497175c5cc41ab93d6293c4ff8a4104e2306429b84d5110a2dcc0d580178d7a005a497c781125e293c4ff82b110ee2e9a497c7810e571d0c2fdca3b13ea3244517444586960d140ac83be866f13a400a85c70056162439583370887292c60486850eaa14d43ab82eb1ba23414525833b0a46298c6a48ced1c0e1e4404f8171143e27fc6d5886110ca2b0453e87e1105621d40728f030bf6110c222834f0eee1aa436e892e9a931d148224a63931a25546a489bc866f1cac27480150b8e00ac2c48c3d066e37445318dc3062626dc4d4898d12aa1e746e24dc394c600542e38dd1187a28c4682872b09d200ac2c48c4118eb415463a8dc31ac131d64b18c7513bd370e71a8dc313423ab44cb4dc3881a38d46e189db1d5a279271acc9112d1370e04f81711b861422531c0150b8e374461e8a311a0a0cdc274802b0b1227744cc89b113e225843ef8a63144221945118b7310561aa43bb834f16e90cde6e88c3d0e5613a400a85c700561624682833705a637fc6b382d320c604ac3ce85228257330456088751b8a04aa618cc310eed38964cb89db142637144af472b802a1cac5018a010bae28426ffcd4712a933be3ce8cee9b2726844a9899918d2264467789929acf1d1c4ce4d478e8e2592395c4e9002a171c0158a310e56287c51689a51ba225bc6d58cc9958221d4432882b1a0a27fc2c4896f19fa292c4de8f03069e33243bb4cfd945a27ac82a8a4f19df13547484cc98d5234144ff86dd146e2dcc520472b802a171c274802b0b121cac2eb902094c7140c280809f14c639044b04a319a0a14d46e78c768e57) (ReplayFast.packedGroup 6 0x6ce324867f08f606f40d9833a837b07d40168313044e00dc1008feb04c221045228dca836700c401680150c9219fc0fa81bd04d6118c0d989b7135226bc4aa898d135626ec6d58277964633ba0d9c67f03ea19240de8277036609ac018802d002a11ec24f8d671a8e05c404f828d143627143ce87ee851b05c46d588650e8e1f248318d4b1706272a13bc2f511f226420dec67f03ea01a418f81bc84d700c461e41b3836618ac6e5904901a23cf2111c031002a162c0c78743044509763c0802d0b16088c2eb8dc506c62792111c031005a08ca0f8c02d1486278c51289671432267c12e858b1b8a175c52441b3806219fc13b8dcb0366118c54c418f92ca285c5118dab133903ae3a189ea80df27744f585d7002a276a01ec02d0ab20f643ac402d84462ba4824879f19ce063c037802d0d0a281c34190490f3e088c5598743007901be8248223061e1e7c559826b005a1a140f8857f08ae0e14037877d17220a341c48ecd15523dd407582c6844741240c7879f04462c2c2a48c3f1689088e3cf904919ce063c01686830d0a07c411185c9140e25944f089cb21de267452085491046349c41a88a71a560344069829114451726111879f2092339c0c7802d0d061a1433081f11872152469383ff22461724308c743131517262e481a90d6917263a189eb134a2af44ea44958fe6038a111c79f2092339c0c7802d0d061a140f887a5044641bc50844578f3e3eda19cc33912a1110e517844313e90a3630a828c87af267451789e113061a6c4e5418f805a1a0c1b084ff07ae00b434281f10f3e115c824830916160a6c7828c730e52063c0c48ee51551115e1eb879f1769114e2b18b2e87af13fc01686830d0a07c43cf904919ce0d7c7b3879f2092339c016868507ae110e4ce8983174a25921ebc1f1005a1a0c34284ff0f3e4124673874306bd0e3e52b8a008713012c02385c90f4d0b1e2bf829b00de0b1c61142918b7635b46f08f5d1b1509ae3cf8c030029088e3cf8c8716c100b63cf87550aa234b43cf875504460e3c7d8802d0aaa00f60f8854d08a500b6696879f0eae0bac3aa822305222c0c1c7877907120d3c7d88e530d5207c4016854d07ae155419482d3007a184422b826b12b226442fb89d884d7115c33a826b08862652135c791081a18dc444882b0f9209ac63c8db912ad00f64f68cad0f2200f2221cb6b138500b6696879f0eaa088c1488b03071e1de41c48fb11ca61aa40f88495192e153484f90d507ae115c366802d08851b36366895913222e944ec46cd8bae0e6c3c8898f138631744ab444393b60e6c4e2426b9332263c1358990812302446e542238f3e1d542a6846305222c0c3cf838f0ef20e247298e79092a1d5429a875705d634ec7d8834f03e234cc2218745135226c44d387910445110e4d28a2d142209c472e8ac717010e3e14886e3185629e40f886cd0de216243cf87570eaa14d41c789751a760c4c1f2855108862fe44d28a2d142209c46648b8092eb412414886cd03e20e3c3cf87550dc630ac3788c970aa2291a39acdc512c91b7675d89a48c23277c3c889c888af25dc4b8897512a225ec1cd87911a7d0f5e2a8899912fe27c45ac89dd16d6271a1c7c79f21e21d5a148c79f0eea1ddc0a087550522013456982450e6a184414c855b005a1c22148c79f0eae05040258b150b7e170c24e83d7052206ac60f838e83e31e7c33c86dd08ae1d5c3ba8777028209141eb804d0942127460981f10521115e36e86790f3e1cd43aa87750eee184458a81410532013422b8249182523be4cc899119da2eaa417c54d0f422c2a3dcc8af020d0e1e7c8804902761ee20a8c29b05c62bec0a88a6c851b07dc1c3828c8f2b38c47108c3705750896112895c8a271de45c98776871b0e34618413f8f460e1464a8b3f18021b6c09f41af9b7e07b40d78acc866b144c19a43db901a211c44d83da8ec71d6c3ab854d0f65183e2aa8bb5064219fc14d8bc3019a3c241ea87331db238b40c887231ea22c4430781590a590f2664783c90a5614c40308f8e8e83004c31590008e7f179c216464f8c9e0e3457688ef0cb50b1e1638d648e4b19fc5ca44eb8c822f92037c38516061b8c39284eb00dd1c263ba8ca90eed070e31581c28e0f0a7c1508dca8c9f1ddc3bc8aed0c9e3db236ccea50da636fc55888ef02822ae2363c7770ef21b9c0fb40a98152372a35cc6771bf119263d188a88bd7189c3658ca685270f841f38261052504fe09f831b189a01ba19ac6270da62ac43ba8141009a092419a8d4e8bcb168c31380151f5211fc68984bf035622c435045a38c4e1a947f988b11f5206ac68945138db21dd454584a10529138e33e8bb880eb171c253807500c612e424cce390d450c46674887681930c4406444518ab22a9a222c68506262b8a010c4ed086227fc4ea86330d2213fc3aa87811bde262c01086a91cee1b2c6db86d714aa293c485835b1df619dc1ff88bb104a211c22285191eee28b43d984d517b225bc29f8c2e888b024c0588e2b056900866f78627055e1954213802114aa0aac2d8880513a6344a010c6270cae06746f7898b0eaa1e0427689d509fe00844b78bd913d60bdc6a685890a3202c4053882e804327541ad86270cae06746f7898b0eaa1e0427682fb056635344128589117614643b38021008e3bf441741318f56)) (q (ReplayFast.packedGroup 6 0x341439d8737046509765a984f51a0a13b427c84f70e761cdc129825d141627645088a0712f61bec6cf86a90d5a08cc504425d9d9613d4682825316a613e427b873b0e6e08ac2c9900b1436287c4be86fb1b3e1aa43568a190467088473686a102b2344423f870f04de306c298422b813e2f7c45d885f0a0614f41b0413b80e240ac61e812b079a04ec86f88bb104a094c097c36516e901c60388959126e254a038c07105f60be44bb407193220bfc4b840258a9a13dc3ac8313046608ac29880d3004a04bc01684ed0a9a1d64189875509ee08cc29880d304560094097867906be13d4682873700e2011c0e588ff04471d0c111407180e215ec31184e10b9d04be7c8838700e100962a6875905d61d5433084ed09ea13dc39d8737004a186c30f84c909ba12cc26c84b9025e3fbc038868b08521de41a3902b0256097461e813b8b26386480540258a9a1d64175875509da13d427b873b0e6e009409d80710c46137424e868b00de173a09dc5890cc2170409d81350282188c262834709921374259868b04ba04ae4ec895913ae14f4095425da04640ac86f88bd1136097434f86a9121e151c7bf8bfb0df6262a12ed0232056437c45d880d09fa196c0ce825d12ca28ec4fa8b2d130509768118547057e1cb47bf8d4d1eb508ce21684b500c23842115c53105ae1d620dac52305ea06d44c64223940e0f5c4fa41b38eaa37ac3ac414d93b2277466089588273198433487211e9a06f44f9412b93b225644c885a513b503ae6828fad075901be01680eb0dca1b9c576813909ea021435487370e763414276812b0cc201a40a687a304d601bc06a874302df0e7c508414d81d61b9c57686e502721aa439b873b1a0a13b40958661010a01a40168759029a16247c0806f89da13d4135905502de065c045806f143627945058a4f0d622682037c4ed057e135438a889f10f6330c748806e82df289c4b089dd1406244c4cc897f18ee027c3e185d0829b03ac3738aed0dca04e435487370e763414276812b09ea19840428069005a1de41a78ad304d6415435a8547057e22e40cb84d50e2a226445088250f921a243a18e5c827300b43d081f70ef204e42a1861e81d71cdc39d8d0509da04ac27b80eb0f420b3c3bb85bf03ee09246a7412b9c1206e43a7864e81d713b427a84f70e6e1984042806901d61dd43ac8589004a0bac32d819d02560c3c0a68c0902de351c66f416f959230720a6c961140627c44cc897f1a4a203a095c661005a09ac82a812b144e25844ee8a0313e226644bf8c77013e2cb428187c7102104ae01689c1032e022c0a689e513b226444ed89eb0bae04aa075c4ed09ea1cdc330808500d200b43c087a304d603544e08197011603ac0a6c14d02dd065e6b089ec82df00b450d8a0b149e268416086b0829b0afc30884d504fe1ae444c880d108e338a06ac4ed09ea05ba045c74312dd0216034802d0c4e1b4c042808b002a035419a87a30e9a1e840cb814d1a0a13dc27c81b31452343c45881590d4211fc3878049092e017c137811b0c1a444a0d9c4f71a0a1b4c14a8e6d07e200946148d12832f1b4c3138d11052a363c34f414d8a5614bc0af89230bde12f434f40d581160214313802d0db21d3c3a684c31c1234145958be50a5614bc150879281171b4c016854909da2cac0458e5b1a4e242c0158ab88117189c20f88a7011638f4152819701aa1a94350805f1f0d0216369806908f603bc0a681b30a9213b43ad8b2b057a063404289bf100a0aaa0d9c6270da619540778919145200ac697414d8c4e1b4c32a80ef083e10741f789190056168a034c0310cfe11ec0fa81b30c5207c401b814d00d21b4c0778655083a0fbc2d141f189ee004c00882270aa210e4189852b0a5e057c141414d806230f433f81f5006211ec63b8649005a00540d98629006e01a40f8826b029a08ac12e823312be088c3ef8dfe846736ac11989da84bb31a44d08e4f132e264c2c584d50cd2364c280887907fe226c62d42339b56027c17c8a1b13de14143ce86f709aa19a41ff86590caa06743548715113220945d4422b805a00c433f847b03ea192400a81b30c5200dc034816f917209aa0a6c02d006219fc23d81f50c9200540d98629006e01a40f881e30c66216c432888b10560534513896113ba23944a08a131226266417c816f033a195c3548aed0d2a1a4c11581870186201c09084690fa505be5d48998829b2b0443a88650fc2218444d867f03ea00c423d8c770c9200b400a81b30c5200dc03481f104d608cc50d88e3122e24fc4ed895f13de265c3ce86f716ca05c426a866919de37dc30084d102de166c257814d154508ce5608875036618a433f81f5006e01a4018802d002a192423d858b1b2609744ac896912b637fc3ce8ba70fbe175c119425d8c9200b40d986290cfe07d401b8069158221d423d858b1b2600c400a825d0fbe148c8318cef0f3a3582135c9e112ca285c51d8a07144627d40c7858b04ed01a633f8069063e38da0dec62b088d06ce82481bd036600c401680150c9219fc0fa847b0fbe0c4c6de81d50f02089c29a8d051b960a9c3868b2b072a09ac3a18b45143e25bc4ff858b19fa21dc42f8dab0a062694049911084d727844fa8965142e28ec5038a39148213540b885d70b161be43018b130efd08062eb81711da506f633f847b1fa9) (ReplayFast.packedGroup 6 0x22dc3598ecf17fa1a4c14e858908ce2f9a0a3c54919a5046600a80bb0dd204e40a386610d0e00ec05d8a9f1faa406408c8e5b0b121d9445e889b029a29245278a41146627fa0a6d0190e0a03b45c79026828f2d7c05d8015024600542ac875a82731e0483a90230ab22a7c191803b0eb9048e2a48c0f0eb60c8c3d94119817640aa07ec96105e226c2073c4fb0392012c14c40d993d626945f58a64817702ec00a40d5863e296205dc0bb0b62396a05dc0bb0b6230b460840bb8a9202843d085b107a607e42778517100a3ffc08881151a2e060c05d9049062a2fd43ad80fb08ba191a05dc80503f216c427785171ffe345c07380a10f4204541e9811103062f0c82440a19766005440b87790abe3ea43048802813b1e8423a407d800e341439d831500fa1dbc00f407f800e01fc04e801f00fa412204ecd050e760c9c3b7828880ff1d1c0038d050e7601fc193886680ff001c00f8ec700fb155427684f9062a346a012c89319a222ea003c025000e288c01288b9000f035405d802509da34140c284f509ee1cdc4e0809d000e284450f896f13fe23f4496894d149e05bc6d5885b10c21f2c53e884900fa1e0483a8a41027201fc07f8a371cbe2dcc5ee8cd50d7a2924354878b086a1ddc38489d5069e2a2c08282050d4901fe68284f709da02ec0038a4f09ea009406a809d00fa1e0452090751422287c4b78dab10ca20ac3f0885b013e05bc4a6892d11fa27fc4e0898b06be0bec01a8b47010a441c07085f514920afc824877701820c3c46c86a916de275203ec4ed000e284468284f709ea02ec04e8a1f12de36ac560887513fe293c26a816f138203542fc86030baa176403e8a4102da28446d588611092226c43289ff149e13544a6892d11fa061409c8df70e2a08c4050898b01fe28dc138878b10de2f742db844d13aa10d43da80d9020a01fa050c2750fba30ba03ec00712de13d4276816f1382284468284f70176027450f8dab158221d44ff8a4f09aa180c0b685f90bb2175442f88bb129a24b447e8a41057e1bfc53087db00fa28dc0428c4f152e0dac3e8407d8b6e2dca003c4ed187e001c27a8b98800f341427b84f509da02ec04e89c1004a061439b858b0bae04640a6800720ea1e3404289f911ea24944a58969130e290c04f8dab05f600d442d88650fc61f84415856d0ade2d1c070846b08d2048c03e87bf19f60d5c3ff8146800f175c2c589c1030a05a40c589031262232c4b48951174e135443b887510f2217c3fc889b0142140467a856d0802102400387b510a603f43e7418b8bae162c6d58ac110ea2e9c81341698b16175c0a689c112b625e46d582fb158221d42fc8743159232ac0ce8a98829b074c4328ac1105621d42d6878d174e25244ad8b6712f1046627684f71a0a03fc08c878d204d04662eb858b0e5502764e08185126a242446989a112a6265c4ca8993134a13542c585d70f1a330c756887710ea21e44cd885f0ff2226c28085030ada1004204809d012e001c3da88530f9e03f44b880ff8cfe06f207ec67701fa08c4380846e81ab02ec01284ed1a0a061427a873720aa03544c889a112a6265c4cc89951326269410d84d50a72162c07f8cef00d221dc43c83db12e1035605d802520aa13b427a80d5032e04640a1c74304d504665088a1f12de05bc73d8cfc81ff162c2eb8c7481ab009406a80bb804a13b405d8d05030a13d427b873b0e6e00b464681191512086c07f89dd12c2280c5098a2b17be027c63b8eb081ff0614016821b151232344e080ff13b22574508838f141e340c5ef40ff830a00b410d8a89191a2fbc07f89e912da28746e240ff830a00b410d80ff0bae276c431895e81ff00b454481971382061410d8c8d1c4a03fc0a681d31b5633d428080a115d62f7c33c81bd1532240c20088b5117e01c40ce87bd0fc621ec6a687fd0ade17f40b4810881ff00b454485c7191a216c560885f0fc621d445d856d0ade17f486e90150ed2119c07f81630d520d3c7368143069611cc0c586790dbd086e5448c8d126a2424469899112a6265c4cc8995132626944d185390bae23bc43b887510be22dc2d083670ed1046608c821a844728b45088a1f1cfe25ba10dc3e5004a13b452341d393823304280822512c500962a680251afe4122037c1d312de27fc4d2806f13a9074e3c28a1b13f225a44d089cf00df14f46ee40258a9a13b427a84f909ee341401285270bd2179c0378d3908f61d6c8118b5f04ba04ea037c0250bce17a452885271a0a1cec03781d3172e4122037c0250bce17a4293854d09da13e427b8d0500de19e43d5835f036642ec709822280df00942f385e90a9a1a2c037902314a2149c27684f509f213dc682873b0e6e1a2c09d8233043609761948e13217508ce27a84f91a0a03ac7fc860d1f36312a10dd0230276086c12e819b0466417c0c9425d9fea0b948244233889e0e4c6a74025804a4122017c83516b900962a6803709da13d4682873b0e6e00943c087ab0f4208cc18981d51b7a008c0cd8c3d04a606741e6809f04ba27f451a853d159600ba12ec253187a0f3404f8c6313a203b463382f90a7a0aec41487c70a0a37ec2068a14846713d43c084ed16a604ec12e895912d2254c4b2896f12da25441b286fb04fe398435486ad0466259a12ec4f50f0213b409d825d205508ce27a84f909ee))) (q (q (ReplayFast.packedGroup 6 0x69c31f44979a0a3c2422b81d71ae111d628581b902350ade2ed8ea28137026c15b44738d5a1be425140b7816e12d42f38ac488af153c65d444782361cf221ccd1f0a0502e61e180b886af2d4c1ab433b8f3a0cea218cc710d1110a63c38c0487e322ac85543ef89de192a1f0c2f715750b6e33582da870f046c1c341bd837a406a07fc01301fd0f6e152876e80b3044c02c43d99a0a42ba1b1c29f06c5035614f80d487af3414700439f85461f321c9c29b0e650e262788cf886c31a3405d411b89e2046a056c0ad1b95043e0878dca8227044c6e540d181a2372a053c0a71b95045e08b8dca823713cc6e540838106372a03bc0771b950046008811a801f003c08d4357930625944fa8a3b165a278219dc2ff0cbd0bf64ae895f1bfa25b217ac97d0b2625ea16cceb11bf906de21d85530a61066e58f807c81d713a41de826f01d505ee50f89bd142227ac2c982ed046105e609b806f0cfe0b5c00586d30d961aa40fa8179191a066c81590491b7a14d42a88765117622f445f885f113621ec606814902f637ec5418dab04a505ee0bd8a1e829305244b7419b8f0222a480b417b9436285c50989ef0df63a3a0bcc06f0cfe1b4c3658ae716be1d8a09bc06f0cfe0b5c6db86cb026e07d42a48d271b7a229c09185bd1ad62c347bc85e91f7d05de0db82c0826f19fc25d843080df36dc03781790b7a04dc2768556826f1b2c6db904900de05e416b86d709da0e1c0bd800f0ab216f42768d6b02ee2b747df8673026e12d41b0417ba0920a943138db700de05e42de81771cb617a42f38653114e3eb416c819a82f305e436586d31b6e01bc3d9833a82f336dc824806f061e05de2768549121619343ad406fa0921b4c365806f0f0241d4705902280df1b4c815802105ae041c010904905ae002c36986a90c4e01bc791867d187a1d0c50b89830542259474c809f05f622ec3a9885f104a14d4283818f07fe35fc32c89e1033a3242037cc3d0d962d4c00f802120921b4c0058db70d5201bc0bb874312ca05e45e141778d521b2c3698db700164124010801f16a601bc16b8627013e05ec3a9817682f72d4c29a853d1afe27e44fa89790726275a0bbc97d05f601f45fa838880df32343b288bb117a217c44d806f01ae027c1c78dfb02ee286a037cc8d0eca22fc43d806f029105de50b839f142505264ad896105ea3312037c55519421ecc0bb8bc280434124369800b05ae36dc09086d70daa1b2c3548a551482269450f802105fa28442c981490a6a01bc3b288bb10be37ec04f855512dd01be4c58a1f134a29543c089e720ea429c187817b12de0a4c17d8fab00dd052652a81490f022acc4f34149943e29542c989ff134a293c3b288bb117e217c43d8149145a2e9c6d5807d0ba632ec4b7414994aa1d9446087c9117a226c5278a41131619ac4a6892d0be235fc4f5835706ca367c17b827f157612ac37f822b02920f3a17ec9a5004236dc17e864d169601f448542fd89fe0bf45a2875a85fb269401089ff13161b4c52a86cb149e002c1758315061e0bf44b7902313d60b042ac8df28043002c50f86d314aa1b2c354867d07a623342ad82fd00410f4e791896f14aa28442c983c1204627ac3b2836518a10f061878b1e875b027c29e8dfa873f34f44f743938df6367a1c7c9c118ee280a1c4c99716fa27121c3c5bd19110d9e682873c86c706e40cd43618c3a1d4431043578cd62fec7bf8ce113d50cee2a484ed181e193448542d792720b5a17ac9610bae257a16bc6d50c4e43c476c8e6517964122163c13112dd0a868058a0682230f9c15083e080171b5c08882c700160bd416b800c85eb002c3138ede85c738ec51642d78c4e13bc16b890705c502c66278a3e801736dc0058c0b09de152c058400b98161b5c7d082f5203615240058d3485eb1b5c08882d71f4213bc6db8063203634dc21684ef0a9240346d78d29215d0b1e163901a85c720ec6e542d789de11f420f864a858f0b1c36b86d50e1635d400a42c7858e13bc00a42c78dae1ec42f08580858300844d24111a03600546db81110dae13bc7d0858508fa0afe59582bd85524252153c73905ca065471642a184c23f6205ec0cd062a007c6398723017902c605885b30a310a565a0804c8197007c27680cb17690a460598aaa851b03344534283807623ec723427785de199c5dd418389da033418a82a314b6060c6248b3084eb09d41be8a7718561dd213ac7790b8a30020c1c2e301f603e47a880b1030509ae2af875881970c842aa8e7d019618645e4425d96360aca119c58919fd08c65e68bde844b0ffc436421b8b1a08161b28c21162e23520fcc58b081a19d45b841238062048a0e9c83f108620043ed8045041a17642c741698d0e293c1298ccf1315020600a87590f021d6c33084ef017636b446686791d3e145c2c480811492295452089ff145a293c35684d5057e3dfa040c01509de1d6c74f85170b12146c05d87591b5a19e43d988cd18fa007c0b487812092408404080cf0ba6349c5e1816303a6407c81541d3917e21ec2ff87431955020627783ab11b202041e04169802a13bc3ad8e9f0a2e3e8405d875902d219e43d9838103822e4482441bd82321a2a0b4c0151b5a05a43d5868a832f13bc7d085170a323ffc210870a831702cc6e341858ab605d20b4c0150ab2389c08c414d911a) (ReplayFast.packedGroup 6 0x196c32a874d022104964c58677006a152450884d50aaa14d442f880d108e36ac6fd844b134a024c219829b061238241098605059a34140ce85331d6603444f583fd03ba0e0c1b8401d998621dc43a885f108e22dc3fc87690eca2f5c11b801c821313542eb8b4f10ee21d442f8847116e1fe43b4876517ae3a5c11b86c1003b0d3c00e856f0ada04941f58109127a1052084c4d51b5637ec0498213126a25c402280350cee214c22584ad08dd000e3b085c713f2237c4ff897913da256c001810910ee21d442f88b71b5637ec3b489930253024c16a410985a617f408481711959000e4f689f917ee000a084c5fd02e2275c2fc84c91276237448883ff0212217c6d58dfb1326024c14d8213059a0d3c1b78fcf033a37f464188b50fc615b423384a70d5204a437c8b6e8253042444183d90ce218e2084c86b11762f5c74b83d88007052448889f911be237449d89ff13da256c280885b1582217c46187e310ea22ec094856f0ada17e415b87690eca2a5c2548713046e1f3c3bf87fb109e0d4c2378003021105260a4895d08b6282c4bd8c0d0cee0c420a4c50110c22b0442488750292104c4c58d21149d104e2eb8cc320510f6e67e89fe87b3175c2b68b4f1986123c1f584a908262a6c23743c78a9a3f521a4c5490a9a00347a342d5869e084a165c38502220b2212bcd17184d07f60fe81c115ea146c165841f0e0d07f616681fd05a1023e38a871d045e095c3dd40018146000404741c3884a19f42ad846508c212d40e142738b322b22131c30916421a2c7a98080847b06744364213853608f20fec7391b6a1c1a0eac62b0975072661581c10b8a2bb428a865b0d3a12ea024c0490f2e1c441b283c3130a19ac3a182e6825b3c8c05e404985b61842011c4ed02fa153401381d50046181c2dc85bd153a3efc6c48d770a35008e013817d1cb635ac01183ed0856012478390b9114d008e0be80271ad6396c6ab81d50f421ebc276854d025a14bc1a485e70bd201240238a511ef21bcc2158e8300260724011875b05aa1cf2012c743004a260a0ebca5513d628dc52780251315008e0498781006e1d3c3458f4103ae07f412983cd1906008c13982630d4640641098a5514be27aa109c9d106a20e6c17c82b516120f1a0eac4ed02fa1534109812d0a5e17a41ec81d51ef2152a1ecc54d1b0e303a1a4cedb1e0e0f62130c17d0a9a396c6b58f5d0c4a400c05b42138a9a1d6460782611ad2084a130c4ed0a9a35ea109c17d161a1534013817d1a4d009e2a68027181e20c43ac41d589da1534096852f0bd206c67bc911d0856146a013c54d09da2b7c0be8037004e04b429785e70bd2181c3478a511ad63de41848b210d16075c7f4826103fa06ec0d8804d08360342013c54d004e2c8482440278a9a13b40be80370e9e084c34785171eee41242d1868b053642cc7f081d703aa009a109c17d1af20fb42dc849b0e7e07162a684ed15be374c54e8af71b9905f62a680c7165e0c84780817d09da39f40b980b30c32181c2dc8ddf069105f6063854d0b7e071402e8c47003e05f48248321019a2bcc78484e910b105f600a854d00ba3c043308b2f0f421e041909029053a41240668af3076e3c243078e2d001e0644109834f20560b9c3828743130627840be8a3885cf27ac4c589fb1481099e52a8a3704e2287c2c98e84838b031c78083210d1641241ed8496818f16b406387a1098d031e2db807f038a41242a685a308ae179c06341c5a056320c2d685b30b7e16dc12983270a9a373c811807f205229cc14485a3019a149c22b852d1a22174c2f381ef09ce3a8452882e70d1e0e5454882671e6a1a9c38f85431176231c0e285c98e0a1dfa2dfc7af198d16de2d9868b0b5b16b42d9cebf209116b62a6805d003e01fc2a3874f214a14b659a852c8a8f429c82442db8d5a0b6a078c0f11699150e45b8881224e29c44ec43358b261e5c57842dd8db20cd2135d0490a92423a06bc881116e18dc3b283ff05b9032e2a785431366032c06b89b51c86199c4b940d790fa26a44de87891dae035c193832112e63bac47340cb8a8626cc06b854f1356032c1928327064226a44b988e70cea3bac3c490528197150c4d589b30a9e26d43328547135209ac3c08493019625cc775898c8a87157c18a908f0eb63b5c342801f0a86094c765854f2146328c3c0855f062a1d6c3308eeb0c22260a2d2c5e71149168e2f48e048b4312847414307860e36ca270c04909c212846ce459b8a920c541848d268b1f15243ad8b21062a349a2c0c03b153d15fe2a48bf08af70674782455797e2349a2a9c5ed1a45153e3b08beb0e8628bc3598a38836b15247dd81b48a9716e460845478f5a331a1d8c3b1076629422a1c0b30abe328c5a087ab1b8d055e2a18157001d150e86481570021149e2a78a5a8a47034c835450b86ca37f2283c55915c90976049825d033a2cf21c3c65715f207040dc838689fb246c05644fb8ac22b9227cc30918f502f62aa80bc89e7067475944f18cfa356a26ec679154d13660b18bc2852f034445341c3884a335c14b8d5b0cba012c0e144d18abe3bca262c5491b79130e71b91111cce12ee31480ac860b0c4c72441b58a92124c66983e50d0a06d469c83048973159449744b38cf22ab2255c55f0eb509f629b866f081a1afc13e885d112e2e3224fc66f0d7e)) (q (ReplayFast.packedGroup 6 0xc24275414d94821d1c2c789bc808b025c508818b01b2001408889ff0c6625bc5248a4f14aa1ab483a8a2d129a23f416a89a506d60db43b2859d008a210c0a6898b041b19fc091414d8a7e135433b8035171e431c1f441118e6223343d9831b064600e40e1400581b225bc5248a4f012e062c52a86ad20ea28b4508894d11fa0b5451b86e91d2e2ff450f85890b3e16742778119131619c408889ff0ab6145c1ff803b0c6e21fc440888b112e2a4c54a8d43219a1c5461987d7008a13344f5881910a611b4002820d0656224418d875a822319c427786ad02222e3c44c889711062f5431b89a507fe0c6c5d1814c81b329245278097031629543569075145a284416a8293131603644ff8677171e22644418311146e3a5c5fe8bd5143e16244d284ef14cd0c4616a8a4f012e062c52a8a490d5a0a4c4c580d913fe19dc1888325064227ac6cf89a48623025c508855f1492293c0c58a5520ea28b4040881f143d036604b818b14220364398867d16721eca06cc0971422157c5248a4f0316295483a8a2d146e1ba474b8bfd143e16242778a670a2e036401d8a628527025c0c5907514aa28b45088a4f064e0a4c4668a3702323a5c50f42939492290452786ad13fe2d54334889701ae3be451b418b94220a4c0c580311315062e52482d50abe2904527833f13d64154188818b01e628dc35588d70e8e26944de8bb505363092079c67d084a2b8c0798f9e831741544f581e3149e062c4d281c306810c462768a4103c6157c00f8747137a0a3465e8bc3121636ea149ca2d1422293c16a896f0062262c276829313fe0774088429394220b545278a4912de00c44c58293168a00e418889a503ba070c4f5905506810c465208a4f131619ac5168a4905aa02244f5905520920bfc0b88b210cfa28dc35587171e9e22641a7888317a22e42149ca4f04fe27ac0eeca41168a159c49341538f460c6c1c283df07ce054c4a38180822327ac33b887307b2227a04bca49012e044414981dd01161e0482a882d1251022e27f8a410116118c1c18a370622292452786ab1482262c33582d513d6412446b89a50056067c6414383811613fc516816f08c6262c5208a2d09fe293c2a8831113d609fc8248b211e4626944b790451982174c43283d70fc21f241528b6511663564060834f06a20e54641819305d1022e52084ff0a4a01a4188808b124d0c4655a892683bb28b452781dd14a90a4e04b8a2d1492293c05d83eb03bb41d4749411189fe00545248097013628dc52786ab145a13fc16a8b9d14aa0774088892883bb13fc516816f1492293c04d8a370d561a1c520852513fe2dcc3c08a30822313fc516816f143e28dc52786ab0cc2262c0fc89ff148204444d2802b0612320c0cf87a3097205420cfc309131628b40b78a1f149e1aac4a688fd125a27ac82a8c33113222544418b6f0c72174c0ce8e891e0904464c58a37145a0a0444388810f8e225c660896f097227ac82a85a88137198451684ff149e19fc33e8a411d1600544c589ff02de135429b809b134a249c04587a3198e0c3c4b7803505f6330404f886110ca10e442487e11056058c22680e1220e044414983ff01821b9c153865a811728b40b789ff1316293c4f580bd0115026e33e8015145a05bc4ff867f13163a2c5208a4f00561d1c4de809b13d60ebc045c3110115026e33f81dd0111025e52782d507fa0fac52a8a1f0f42104c4f5847b0cc2025c04e867f0cfa067c82489ff068613e44c5896f006a0bfc29e827f190626941a8809f209a209c414854d11361f1c3fb871b0a060394264858902c6189204bc6611492293c16a8a370d56025c4d2809b13fe081c105c17d12dd081e29e838281370b545278413012e269452486ab13d6253447e892d0d0e29044c5892705020bdc0d4834310fe22244b7888b1056027c739809b08d611a43ca40978cc2292404b89ff034b10fc82440978056320c35587a109fe253447e892d0882397c206853b10fe221c3db888b0f8e2a547398501040e082c244846b0b2a1f3c3da809708a625ba0cfc9eb0f42027433f867d190641244ff834309f2262c4b7803505fe14f44a688fd125a26941a8809f209a209c41088290f8a1f2c3e387f71d66140c28280e5033e06942c88401078a327a1fec3fd13ce104e52087471c3626f21feca49149e1ab427f87650b262f4a1f5c0bb14a90f6617f80350cee05c429f84d50fee212c43d80e5185e33bc0498b88878f0c5425543b389da152460885a10a350e0e04f8dc886e30d3c62c427b8cee09ec361894e81e315643d087590b7627342f1803d0a3e03c47d440f78abe23dc05380f685971e8401e41518536054416583b314d90dbe206853d0a010d4e2ac8dd283170c842af8b4103150c4629f833a83ab0754321851a85ab40a43828a490e0a1bdc52042b785463ae42778bf51a5229fc08b839f0b0a24cc528878317d106de15180cd196238b415382211c2606dc7fc84bd0d4d08de3d08aa0824b278451d8211130609fc3c783430e5e1e8421f867d133a01c451781a9024a07b4550834f218a3f12092ca3b0f1e1c144578a38821315242a887611d15000e7178555079a40a429a85490aa215542a68349078e000c0a483ff09aa042450882710812103400e85d3024a21dc45d860319fa1da43b28163061e0d3c3548e9b0c4e) (q (ReplayFast.packedGroup 6 0x1c4403689e70c6600441d3406d802227fc4c586770ec218cc0368a11002a099a036c711002218cc011401181361eac527817f146e1e8452a86bb0f5e27ac3c08a411316199c22085f111fa004453e8881117a225c10f806c802329040bf809b0f561e843d781d7134a24b447e894d131617c42208a370f0229544f58a4f000a1a4405f829d0d76199c57e88a30c6e06740088767069e0b24190800880230a744c58a4f13d609fc52a86bb000a2904333894d11fa24b445e88c111361f24084871d043e1bd437f848b09ae215442b87db0fa20514090816506d20f3c1e582eb05fe0bcc1ca82cd12de26f476a86eb0166305c0ed801500220e7a05fc27f0d76199c6418355224e3fc46f288bb117a22d437e888311361f2c57e88a30c6e1c740d0848b09ae215442b88010fb61f44107839902020cc204dc561013643e44d2409ba09229040bf8de90d06062c0eb8005146e262c4f582371906387435482cf0b82158404d82af068600f43ac81250e6e1ce4317862d017e168c068811d0121062e2b08d7f125105fe6b985610f021e843d787ab14aa27ac0028627004213c400a8a11143e164c494867d16423c8c4d2896f06ca31445ef414d8d421a9425f847e824b37a433e8f8d024a05342dd82ce82d3113c04b4125824a3e346f4867d029b094c0eb89d1205604b681380251ecd04966f482eb0cfa19847c685611886320c824892b119e40a4088892d129a00144f5898b1482269450f8a37142225bc0f6827f16ce0d44666889d03521dd4413886b0d7a1afc2c481f714fa1f1411f886d03ca1a9420381cf08ce1bb2088cf8d209215843a18124818f3204387409b902e005204bc81b0689011602285891b2213bc69b404586ca0bb412e817e804f009c3d181e309fe04b46298004804f001401387430ebd009e2aa8754800b293c52480051176220c42f8045134a025c05d8a1f013627fc231898b17aa28dc33e8e23145a062c0138dab0f02342c4b7409b9492001445d8883008a2694527811113162f5451b86770882025c45e889b104a0b545208747137a01f404d89eb10e628b43d0809d0a9a031c64185a312de0d445ba8a110b76098204dc1111316293c00288bb149229043a389bd110601144d28bd5146e025c55a8e1b01360772088c111012e01144d280051176220c5248a4f146e0ac472f818b0f420b2c2ac8dce822301a404b40998f5e22a204bc0450132025c52480051176220c4128111134a27fc011841313d629541b290230a9a293c52086691bde0b9a088ca55022205a45734111949e269452a814d12de13b42a686ad13d60d9417c8111042226f45bb8f130126067428d8b3d07fe2d6c51b411193d629540888a4e829b360478e89eb0223262c16d8a408133025c5248a4f14aa1ab402289a5000a22ec4418015143e02644ff8111029a28dc1e98928829b15345278bd51dee262a088ca4f14aa1ab44d2888312de044451b8bd5131630ec4f58365199904464d28d73118a0f4c23187af0651026600a8a1f1422269442f8441056216b41d6896e812f29245278a55000a22f444d8a2d012e32cc4ff4097812e118c4c54097808a26945248a4f000a22ec4418bd5146e022c5088a2d14aa025c4f587b310c633ac4b74097878224a2045c731022235443d94045800a22d43f188bd111e226c45d8883129a23f44968a49149e0b54022898b011628dc3558a951ce619c404b8a5502123a745f9819d0342069c243823b190608240cf8a2d20ea05348668715099a026427f82ad03a6104204cca2d14aa1aac4a688fd125a28441718099002a287c2ec8b6e833f0d4c6e9856104e1025e524808b146e293c00288bb1106025c0cf89ff1cbe008c508419f834a025e0158c8305aa2924527808b146e02ec50f8045131619c43558a2d031607e427f89ff0aa202240cf9048811701144c58005117a226c5248a4f05aa022c4ff8677012e08341498a2d01361abc4394293812e13fc16a8a49000a22ec45e889b008a262c04589ff041a203452787a10826114c4f5904912de0c242798f04841b293c33b8a550d5a0424209814d829a293a04bca4f008a262c04589ff0cee001445e889b14920b54508809714aa1ab40848353029b28b483a8b8e8213293c4f59023173d025e5088b49031611d457685590f4216ec72886990eb1022e33e8a410e8e26f42a88b20808b011406c8097017615340454097808a03642a687250f0219fc013804501b2022e0848a54808b0c7c00288bb1106292452782d5146e04643558a1f044e27fc2e58e5f142200c40118a55094628b2013c08b031500160a68045012e284400285591ba608344568026841b083452a89eb149e011452489e7146e1aac04b8a1105aa262c2d4867101ae225a0a6c20d14aa2924527809714220534002420d9492293c0228a37012e284400285590f4208344d280f10596320c6c08dcf13d626244c5420d812e284400285590f4243e2022c0971422001402287a120920d0c01e4045812e28440028a49149e2954022814d934a23cc4f58d8d2091011604b8a11000a156402280d9863e31f2022c005012e28442ac892905262c82002c097142228b40c5907501b225bc0028111008a08344ff8a4f131619dc26a80350a7e0b545248a550d5a2e3c44c8847089a0ffc508814d14821d1c4de829389da) (ReplayFast.packedGroup 6 0x189c00389a5053600547048a1f0006341400e875b17ea174c76c8f050a4238b42958a6d01a2344421e807514a20ec47e78ed504be0f72003ca5512de0abc17d809f000e2fd404dcc8306b62dfa02bc029061e025400882e314aa284451689ff12de14fc4c58057205e340451b8b510bee28444d2807981363c1202bc09500220b8c52a80291422262c4ff896f006a28b429f885d0fe201e402b89a480f30c3c17d809f01c21424060885f11b222ec5e78c8280af00a4187809500220b8c52a8a11145a27fc4b7853f1316005450f81490a0234044308a3714823c1453e823c805302545088011145a27fc4b7853f1316253447e892d13d6015c0168a5515120b8c82482d300f228dc5a88271017e00a203cc01113160bfc5168171142227fc01a853f0cf202fc3f880e301ca030404f89a506120a6c3a08e2c80af25bc4f582ff145a05c450889ff006a14fc4a688fd125a293c002867709aa015c0428a3704e218d46178845109a211c4408ac10fc2204c3e48899093e33cc07180e5029607a47598d5910e601e412d81a10962101202bca2d0a7e0b8c19d8a4080530bfc0b880350a7e1fc44058835108a21d467980e301ca059c2248c2f0bfa01e401484af099e1fac3f687d100ae387c12d8278817f00b452a8a11158222dc43189a5002a287c6fe81291bf502564c589ff12de00d40088a2d0a7e253447e892d0a9213b449480bf0a5e3efc06085d3023a27ac0b882ff01c61fc43fa87f31102208c4248877024a00b452a8a89197217f452085891b22167c3368e5b18220ffc0498c6b026219e459089a506ca0aec04a8cfa82630ffc52a8d5717e60adc8494125945a293c82a8b24823b3efc27685490a5e034c27f8ab3061e423c3d1878115c629540088a2d13fe293c26a8661000a174c29f898b0d1600843138a5d17ea17e46418877178a211c4d28c2f04c60ffc2f789230cb6018c25e8498817f24a4276854909fe262c4ff896f006a0044516853f086602fc1ff83ed1482229c33680c10892211442688b70fc2038c4f58ab3061e423c3d1878115c6001452a868b057e2974213865119063764080cbcf1349038e0b882ff01c502fe27685490a36024c494898b13fe25bc01a8011145a14fc520858f0b36349c336875905361e0405f8a370d1600b405b8a5513d605c417f80e50fe23b3c88f8a48817f15242cd87590f020a6c4ff898b148219b42c78e5b0b1213b4485851b086600d40088a2d0a7e253447e892d0cf207540e49043149e00141318a55009a13540108a1f0906112c32d8849108e06e443c88990a4238b4661860304f614a42ec85d502da1f442a2825114c102de2a4855680db13b42a48fbf0a5e057c0d8401180da293c3d580bf0ab202dc4c589a500da293c05f84510cf228dc0d4802d14aa29042ac87ab002227fc276875905d604044b78d27006a0ffc0f3886d03a222244de882b1b1a23842708c831d062fd2080c06d149e1eac8538928817f02fc0368a4f0a9a1eac00884dd0a8e0d7a05fc06d149e1eac2a680b7961624a204dc19d110901b62a68711000a01b451b8021023a02dc05f801302021ebc388800500da28dc04d8627024a005415482211cda1a840a684bf089e25ac3874125816e1c44002806d146e026c08e81010f5e1e04008801502fa04ea08ec711000a01b451b809b14aa04043d789eb016e26941b2898b05ee02fc13f87810c4e008408e819d116206240c6812512520b047e2874f0e9504960c68e6d0d4212fc387826f12d6369c306411d817e004c388800500da28dc3138f6f0cb6109c08e8221029904760368a370e220014313865b084e040432b874f1ede02fc00987af12520a940a6821d03220b84172815d077902de05f81010f5e1c44002806d146e026c3138011024a06e414f86570cb61d3c2ba82c9027a047428684270166145459b8929042e0d8c0ec80b7200a071208ec6270cb6004c6a78a291cda19ea05fc1010e2200140368a370c4e04740928131002a02fa098c11b16920e1c59b874f038207f432d841f015902fe50f8711000a01b451b809b023a262c08087af13d609fc52a8627002227fc33b8a110b2604c43a780bf12de00d417f8d0517b6320c49483351e0a3adc45d4131942204940808711000a01b451b8627002227fc4c586550cae0ffc0ce817d12de0b1c29e885d10150496388800500da008451b411d8e2200140368a3700421c44008817d0e2200140368a370136295408087af13d626941b2898b05ee189c00889ff12de047432d819d02623c7c405411d92de1c44002806d146e026c52a81010f5e27ac4d283650f0200444ff811d0242046c20f82be8243284400a809f0a7a0b6450f411d8e2200140368a370136295408087af13d626941b2898b05ee1e0400889ff190604745088a29013e14f46cb8b7f143e162486d411d802201b451b841f052e4122084cbf50546245408d8221029a05640b4410180da28dc0808711000a004482485590eb213b42cd841f1a520a5a080c711000a01b451b809b14aa004450880bf12de153400a8a1f0b2641246bf8b0b13d6408c11589a4817f1c44008817c81371e841ae82dc80db1c44002801113fe262c0368a550f4208dc3d481af190627ac4d281a91926209c3e28eb3041501b631980110e2201b44f38dd50136008c319835e8137))))) (q (q (q (ReplayFast.packedGroup 6 0x9c61e80070066274400a85f12046110481580eb2016260c50b8945123a28bc33885df0bba1aec02488bd11362e7c5fd87030fb6215426b840f11a103ae3a1800681d33b8c0758ed4806743b401940498f0a1d0c35d900b0ec900ce01380070066198400a804920ea30f47ea8c8d012a40ac8148f67002a1d0c35d8983142e23b44a2891d0eca22ec45a88830fc615bc70b8e850c72101c0ce81a1034e08ec0828c8281cb101c237409594963f52024c3850f4604fc1c6851280670c6c5d740278042001c1e08c52804319f4019802100de00540134021804200cc5c39023000e0054072902b00e240a4074809513b2012450340e993c6012451c409593a2012404a896481cb268c4c88971134226544cb8f5b133e267474c8c351a61025604f860a804f189c32b80270ca9011650c8593141100ce33e802120923e2411c8b20804f22c421184190299008633e8007012a00540088021002600cc0228027018f1d0c4c140279e4611040138c08808b30fc0089021008a02fe42f80a98e86063a022c8770e86259450b89e10a720802019c62701de1b4c458865503f61a92010c7a30cfa2b6a008c67d1c45001e0088007006619f402280050c4e008432a86570846106406380bf1ed200ac0e081b9206236c401c8ff309c602a47b182130aa20f2205fc045000e00cc33e8005018e189c01086570caa10642118011017e179400a82aa818f00cc003867d008a001431380210cae195420c8423002202fc06388b1002a0532063c0070066031c7918928818f00440038033008a001405f8a11145a25bc29c86270cfa008432a84190846195c0e0804d037202a452a82e320ea0ffc280885f11761da41a782132091008601980450042001205fc6270cfa022c3698d5a808b001c0198045134a025678c9048808b001c0228fc313d501160168a550066001c0088a2d13160bdc1b2804505c6308445d8ccd170e25ba022c02d14aa28b43cc8095008a26f204ac8cd084a1cc42ad802d14aa0d943cc867d1e463f044b78d0908ca024c264872709e2304c39b862b033a34dc1eb82bb0b12174c414887b18a900ce0038011131628dc05f89a50352290433380e501d227ac00982f7006600b43418a5512520f1c01c80c7012a320c5528d4d104e162453e82251cb5031e52a8a3717d63baa04ac683078e26944f5802d14aa0d942ad82f70352020c1ff8c0710d9020e1518d0908ca345c26d8c27073e0edc528403381d227ac00380e50ab628dc520898b017e26940d48a4f000a075c13f809500662224140886d0d520ffc07b8c83124e0a8c041877b0a2e3ba41bf87370236088453a8159018d020e2e28c2b06fa020a07bc0bf134a262c07489eb05ee0044009800701ca156c5208a37035228b41a88c93104e208c3e28835191632bc08e40838546086448a809717420d2c0ac862f0106146a019c98b146e02fc4d28a4101ca001c2ad80e913d600140eb8a4f04fe025417b866703520044516881310561f2464581eb192607340e88033190626f413a82a3122a03e42e28c2b0ee21db410c8c65012e2e841a58395076e056431790c91ab203dc4b740f98ab603e41a78fa905761084049851e81f30a8c48a877b1d0e1b6c0e580f90e6e43a408d40f99a5202ac28c40958cce06a42d884ef0b0602541ff89bd10da0adc4448c831056324a074c00701ca156c580800501d2326c52a40e9800e02fc4d280e50ab62c040028a4f1482262c51b81a9002228b481786bb15fa038453e8a1f117a3bec641892920d216bc15b40e5946e262c05f89a50352001c0088a2d1422039400980f914aa03a483a40f9a092262c00380bf134a049400880e50f020054516816f142228dc49586dc81cb004451b898b017e269400380e514aa03e4092c2f705f627ac25c896e823b0efc4b740f9931628dc05f89a514220054008800701ca29540168a4f20920014516816f1482199c0d486dd0aca0c5425c89eb04fe0efc0db81e51906202c4118c9281cb28b400a8a1f148206a407080e5149d03860708e9681cb2844516801502de03944f581a901d321f44b782fb04e503960d482f7046102fe05f800700224124184829b0aa205d4016802b000a0ebc88f84ed1a0a3b8c5548ed501a603aa05fca371482001c0088a2d13160c6c2a88fc301122c1c5278a5520ea412414d80bf143e364474b88d111760ffc4418afd033a0b246ec83d115e60e4c86c80d3007213b428b906b093a117a070c90d117502fe003801509de39ac88f8004803b16242d78f7f0dea23aa009c0bf1511001e00f8011000e155400e8a1109da24a465183c7051a0c545de8bc3019a32ec4858d1102aa0a9c2608dbb085a0ec42f787ad11b2004c18683ef000a1a2c36b8df080eb1e0403a8cc7017f00b482a409583a20bbc0d4827719e100a607488a6803b001c00884ff003a001c19284ff198e1eb40088a2d13fe293c26a802900ea0b8c52a8537003e13fc2aa8015143e02546fd8093214a03e204acac110e2412203ac781198e2a2202bc01502dd00a6003833f002213fc00ec0bd2091001e4ff8011145a262c4b7853f012a28440148007005a0d843d18a4f000a05bc16e867709aa28dc1388c19158630ba003d049012a00441718a550052284451689ff12de14fc4c5830f00ae0ffc138840d08123404527800520ea) (ReplayFast.packedGroup 6 0xb8c578876913aa0d3c14e801518b20cdc50f40af800e01a413880570a02284203bc55513d627fc5088a2d000e01dc43b82b100d20e7203dc9ff0a6a41242aa896f134a004c5088a2d000e0a6c520801502de33f4016868500f60d3c07788bb10be30641619111146d01ee00389a5063e3cc462c8a3680ef25bc4ff8a11145a00540b78bef005a33f202ac53500ee26f43b082e3142228b402a82af0cfe07d44b78b63013e0bc41f280050202189c50f82231bf6067442f865711761aa454340778ec20b8c50880550a6a28b4157867f06262cc40cd896f013e140c5f7885f1a0222ec0028ef501c9015602a87810cfe39c202ac76100a90006000901a808b189c7b7400180f601dc0208001116e0d6c3b08a37000e01140578efb01de1aec527868508a102be00387810eaa1a14343802320e901ee03b8041000222dc1ad807b146e001c50f8a110b2637f43b587810d76293c342808d96be1d7203dc077008200045608535143e28442a68593145a3304280896f0aca09c203bc041000228dc006882311020d6c00a84ef008a145c5d8808c808b00045a54041808a0d240008077000e00340228823116e0d6c3b0832b0ed62f3c35480150f0219fc2ac855b09de010409c8a890a3a0a3c213829880ef0d6c0008045116e1d84003854d01de015681783e5151101160008823116e0d6c3b080550eaa1d6c3c082eb1df61da455282b50d5216240ce80930cae1cdc3138519002a011464686ad0f56293a02ac001023900661918c7c800300644e8800100f6013e6c68c528087156426e400180f60064411835b008600044ee87ad00aa288402782b300ee25fc3428e7909a203f203bc2fb05de258465189b0809f06740d4804f12fd01560218019000227743d6807b0cf2303a000c0430e220064000801b8c66028a000c8b706b61e1c3b485891df61244354836d156e010c388807b003200fc3f288230a9e1a4400089df142a23a43d686c9046a08b415c83a5012626cc6f1803b1059000645b87871df6153c348835b0ed212441b68ab7008601ec00c803f1b36006c47189db0fae1f043d688190fd200040ce81a9009e25f2000c4ff0fca208c1ad82b30572000417882fb135e39e44be401b916e1e1c77d854f06b61da42c4804300f6208c00d8cff0571006e45b87871df61aa41ad87690b12077c03d84ef1b361a44248836d156e006401f87e5033a006c0d481a30fae1f0440c87ff04b21d140578d2900ee042c02a83a9041e0cb2057c9a9009e25ca021c8b70086029c8144043a0423d9c629902706b61d8483a88b7156e1da42c48efb0d5201ec6308743142e28e4277804280f7005403d40a78f0a42d2051c743205241245178d0113c101ee00c88b706b61d0c5038a1713c237f43c380539446014670d904880331e2400c80510c66014c03d8c3e811b1d6c28c82eb18ad01ee02883c300f618cc41182af06561d0c41e407b80321e2419586850369014e1e18823116e0d6c27f8df516ea37f400a8823116e0d6c3b080af142601cc17e4051916e3a043b0805109fe00543a182a080a322dc740882300a20d6c15a80930b121d0c6088a0680a3006445b8e8107860abc17582f700a2014c4bd80711302157c5f64053916e3a0400c805105f20bb41758685166225544ae84c512c5014617c82ed0786208c45b835b0ec213fc6fa805100a625546f389610f561f7a029c073002a3232028c2f707860abc038898112fe158c26e4019916e3a043f2839b164e049c5478491065a1e2411683c3007e208c1ad82af00a2006403d87d70fa61f3c40488190fce1fec02990291126023415982eb05ee0be405183351bea029c17a8f551c1a01c2053c34918fa005450a408d830e030c740812707361e2481388f3194a360c41980550e06230c085856b16d1014e45b8a8f1d0212443f2839b164e049c3c4822d007e0d6c411832d0466014615a82b905ee006c0c390290fae224c07c404f9c521a14191828f0abe156c1f140438c4e077c058404181260ae40ce8f6f0cba189c616403f80a601440278043007e01044a68743197d00360069048803b105c76d851a801b001c006844500290036003800d146e293c08c808d0cc21a1c00a89ff0b62169c52a8a2d20ea1aec26a80a70e7222ac23e801c814f0034003808d002a1a1c08c84ef122a1cf41d980070626003408c808d002a3e842778d29024a2694527868713fe169c51684d50b6241d452a85af0b1214440538e4912de41a429f89d5019e174c5e2412583760a6c16689150159023600a800d000e293c1898a370b1216c47d085a7078e3ef452a8a2d0eae27fc01b87b30516080c0ce8be2801b41240068125206a001c3ef8dbd0c2602340028627001619542878014811b001c6808129134a07d404641298626130c00a408d800e0abc222808c824b406c08ec0070cfe406a086c5150a1e07f2006c5ab0b62003481a4101802a40d207cc809018503de87f877481df36443b48a54812313d40a0813d021a11f404840eb814e146a072c10113a902c6455873c806700cc05887b30aa243e2058c5f10066408c0138441000e00544e88c3d01d640a405887432056260c517827f0ce21aec7f68048816330f437c80b10e021bec8058983142e28bc33886bb0092092c45e889b17f6121426b88551d0a213c07240eba052)) (q (ReplayFast.packedGroup 6 0x1d620a8d02b0f42044404e8057005a014408c85f102b605440aec31316b21d620adc7a1188a1aa411b8005005a1034103896712d215044a88155862631ea02bc02d0cc22d0c1898056814302841ba800682a726dc4c689b312aa26ac4d6866f040d0146028812282a31a2c23d412393a2001208cc02d02f904462b0902b2092159c0888004822b1be44cd89910f1e1ee2031c55b1b81016e0ca8a6f03b500ee2a484ef0232048c1828d2902a20a5c01d8115083635e4587805b0302018c72c41518a92396c69385af05360c5a058cdad0a0d006633e84fb1602006405840e3806a038a0a6c3ff102904ce0998156823f170c61585b11f52047c10a414b8e6e1462053c6bb10a2029a003c30f11b20eac003830082931aec13f8e02828b1e1c36241318ab60a8c48a84ed07e234a421d83d701a217bc02f83b7026104a60948e5a81ff13b42a48e5b12161732057c31b163e19fc0fa8037015d03d633f80ff063e06fc06c813f006e03d418e8d8505a21c1c6d18659049a107416b86ee82833c8c2aa8dbd003e005c05e40218f56008433e855b084a119430b8e5a80df189c0378108827f06fc33f831f03fe080c12f8e3f1722078209ec171178d04ee034802d0022008209cc743000904c60ad8ee081bb2e6400240db81ba036a02ac02d061201543d1815303e60542094cc111192229a093c5590f562c2a092c34d04ca16d2090c11b0a92040c6de811d0c52107c5f28d26823b22ac0688e2c822b358c45340df894235e403640939822396c04980df114d042e14e8221088d041619084ab0842117414a40f38b7615643d08d070d8e2de41674011806200b400881c301e600e2081c103083e166a081c4ed0b36248414b410189da2f92062c629018a0a9a022c04b1b31002e313800b1fe6011207ed073217d03ce07981c281f325c44c986771341019666e8dd880c7018c18583b1050d016602f811500ca024402c40ef98a60012048c4ef0aa60fd47df405980b2045402f84ef0aa6161c1fd8bf51371019602c84ef00ca11f43168d1d1f420864830824d1bad01862a7876480b3045402c8e4d057a36941db89b9022a016472682bd0776369202cc059057a13bc0b0815f0af2024468e4059857a045403084ef085e05841a6805903321cf2048c115068e369423b860d01220132073c4ef083e0afc7ff40b18116009a01fc0b1007e074a072c03f01620d62035c0b100d5038628b84e1085503760168d4b1475036e511879b1479030e35384bd06ed02c648e87431259023e01885491c910236355820680f7125443b40778d0206fc164873916761c1a03ac2a31f4d015614d83852071005e276855f197a2f0c0aa88f6801b105c28b400798da055a002c00508c6001a002c00d000e015403a87ab000a189c00b89a505ae368a00bc055001a01d43d580050c4e1ebc00b80070cfe1e0403b8a5500f625bc75f801502f605e465b407b801a01d43d789eb00aa01dc52a8365002e1e0409089fe80eb0154003800d0cfe153403a407780d2001a02bc7a10ead015651b89ff001a2904332854d00ae293c00280550eb2005c50889ff001a001c18f8327062626944b7820704821aec52a4075811a001a02bc00d1c4e001a02aca3713fe29043328017002a284400687810f42099a00bc00d00ae1ebc4f587a114aa01ec0028a4f0ab2001c02a8abf0eb6269400b889302ee28da00bc007001a156402a875b062626f455f89a500ae1ebc4f587a114aa01ec00280171176209478a819d0b2e003403d802280ab003403d8055000d015e006807b0ab2001c3aa80558cfe008a00bc0170c66008c0064017946e005c0bc8004802f010c006ca41002e02c40028a4f00aa28b4003812309da00c4330867f0d0e295483a8a3713fe1aec02b800d0a2e0a0c5d886f50ee5015e0588a4f145a001c00b81230d0e27fc26a867f146e00c452a86bb20ea1984002869100aa078c47e892d129a287c6c88e9701c2128c74280d7116a1bfc37e840b080621d444b87e3129e015c1e18cef00ed015e117808f035a207442787db08de040c2ec8570802f02c45278055145a001c0f18a11002a05bc02b83271482017451b86630186118c567807513fe09c44f5853709aa30645b9827d002d030e0588a4f14820154003805700ba28dc3318327002a284483a822704cd015e4b78a2d01b6015c06140db80aa0ccc00340c3818602c45278055145a001c33f8687146e27fc00a82b1143e21dc45d83db1d2e0c8c5678a54818728b450885390162293c02a8007134a0c7c55f8aff01b200543ac866104e205bc3c082670a022b3c560887507b502c602a8a2d000e00b4714807b142202c45f78cd3134902c6249800680f7001c222904880ef392c4b74055969615442aa807713fe284429a8a2d000e23f4496894d12de01543248361005a1e8c51b8271143e05bc52780050b96306426a8691192a290442d886110ca217c0d58b7317fe10d421b87e3109220ac4ea88850d521af435f844d167e1ddc4d2834f013e068c15a810501ba036c3ea85730fb2240202ac037000e01dc1918a1114aa01ec33f805518822694057c3031d8501ee52a89ff145a001c51b807b120a293a03dc3230f5a0a3c3428ad5183e080c0c480e680ef284429a8a2d000e27ac0098077134a01ec18f887710ea217c45b80af14aa) (ReplayFast.packedGroup 6 0x1c643308b531a8213242128fc108c900ce0028009008628ec4c1802f19064124157876100660adc037402f808200ba019c98305ee28ec1b2870514721ab44798d9f117619845a9882519b5006e2ac85a7153e13bc07383890902045a004c005000f30fc001c005000e1e243c2801b0012000c6ea8007000a1e244e840098006001400387890f0200244e8856319310026002803300121d0c221400996be000c003878100121a142a6875c8013001403d80078066000c038817d00f201c40038033000600243308b430a9a2afa004c00500f200cc0768a4d0a7a13fc00a80dd2092164c00488bb10be01fc7b3400989fe005406e80070612001401980ed00121ce46fe834f16323d9a03cc76109fe000c019800700e201e400486290c564124184811c80f3026407a4009800e000c6ea84ff011a00cc038800302fa01e400280091176217c7b38033000a164c03fca4d06de03b2004c593000e00cc038800302fa01e46fe8061067a0d3c5ed80091666341203cd049006601c4001817d00e240a400289d109fe005406e80070612382403c88b7066a320c6828bf480f3001c27f83090ec200cc03880f51e0a0674002880b0e860d5a038c00700061eac2a690f880933d9c0024007806601c482480490006001427f8761002a037452680ed04a6164c04f853d1ade217c45d8bcf1d0237f464189d1069e1ebc0034071a09200cc00190a70f5605f202bc7ab0365012682480490cfe19e458280dd0066000c27f876100fe386c0be807100ae026c09589590546027c5958078813719e42c980330a1622ec42f809b12d22dec4fc409b8a1623043e488bd113622ec41283650cfe19e433085930066001404d82a316560b5475e80c707c209fc6cf83a10746433438d83cf0d8227dc4b384cb02d611e204dc005190604bc5ae895080932c1406e85930066000c00287610092153403f8d390ec636f4175809b12e226444d080f904fe02a43138bf51906437c85e839b1cdd02a64d080050e0a267c7e58c35219901e64eb89e500f2278a04dc0031a7201243b0876305d63afc2c98033000a1d0c8148965013e026c5bf82a316560d944f189d700f31ab429e875280931ebc416403389fe02343b080030ac201e400c84dd09fe00cc0139029000a415c78e867d0ad2164c0f880a921be1d945eb86a90716012415f40a9800600143b084ff00f2158426e8027003208440198f1d0be622ec4128745135225541b2837a80f71e14814403395fe00ca03cc0791f1a000a03cc76109fe000c03c801501ba164c2b0800500f630ec12989d11d020d9445d882504223c741448f03079901ee3b084ff000601e400282532092386c09689d080f3158457f8f8d006501261cb8d04800701442cc84ff000a1e1c82480030e86012403c807b002a278450b899d1306175c6e2820512ca0504517407b80f201442cc80052092000c02487870d0a1d0c27f801513c2285c4ce81f50bae1cd203cc0510b320014824800300921d0c3c3876109fe0a6c184801513c2285c2eb80790d0a334c11381f50a6a25945d68171066e0dc45e3407980a200143a184ff2092000c00a8a170bae166402489e106120a6c3c3898300f219e40a08b1f1cce27044b289f51c5a2eb40b882ff006a030403d407980a200143a184ff2092000c00a8a170bae166402489e106120a6c3c38761145e01e45908b31175e14d44b28337175901e618484ff0cc21a0c4fa80bd0a6e103403c40498e8613fc847863d061e34043d683e50a6a19843418a2f130627d4206804919ce22142bd899c809319d460a4003a092014400287870ec213fc2cc80490612005406e85d70006089c39587df015e03d2001c01506120a6c3b080330006007c5908b0b0d161ecc1ea8e090c820d9a04ecd051ea5012604e88bf10f622ec42f88830092412402880050f0e13fc2cc801501ba40a42eb8ba70152001418a8b310cc21d0c4c1899d0ebe28bc35d8bb6813b412402880050f0e1d842cc8769013a339c3d98e0f20fd027602880050f0e16643b084ff0ed20d3c824801501ba175c12983cd20fe30846d589d110b60c043f18bc08093412402880050f0e16641898227013a01240768051000a13fc00a80dd0bae1e1c2cc902900bb2e9c05f887680931d8427f80052052155400a804900ba3d9a04ec00509fe22fc43d9029002a03b404a8ba6811b005406e4051a042001201ed02b007a014402bc107000901464179048807b0274028902b022200b401e9029023203cc002878f19060d441cd8069187a1d0c4b2898316ea2c24652403d80a20274815811102321e84078803d000a320c1a883c302321e842f88057140a379c411883516ba26040ae891e80af046400280b90e8641244fa8965140e28e402b808c8173320c002878f06a20abc1cd87a10a9a1d6417580b918de0c4c272824312f502e63d0854d0eb20bac08c811516be02e208ac7a10a9a1d6408c80051052208c3e388350e8a2d7408a83130482255208ac33912f103c6815802d20510276815811102320014016802b188a027407886a9022a1d140a94115a0561e8404e8237005601441e18111000a17c4016815b02be05444d0899f022a05544b8415f8f4200b411b82d501e2027401583c3000a282c3c7815508b1056e01682d5078627e44fb89f3091a1ee44bc831316ae))) (q (q (ReplayFast.packedGroup 6 0x27845178205133900ae0088309062a01042ad800d09de065c023801d0af90046007800d01760a8c02084ef0e7a0044466855b0eb6065c341804b0dd216040c283ab00ea3eac02d4011801e0a8c006804109de1cf42a48ae315c2191c72d851b12163e84008802b07ee3a84260811d037a33dc31d8f068057010400680591cb23efc1da8942802318ac0628120801f01047de8313001a2b8c33f868503790036020854900820034007803120550036007902b007a00cc008800d008200b434583c700fa01041518447005618c41f98d26801b010415184470236026c015802d1f7a156c0e3800d008e00fc3188183003900fe1be86db0432093c07e82288023003c815804100560044007902b008200cc04d803d02820482019c041054600cc2768a8480670104007902b006200cc02082a3001e40ac0218099013600ac002803f027227845178049130500fe01f8ee9050a072a024d02b005a28ec16a87b9147100fe317806e8067010415181951e1d003e019830f007e12cc03a8049061e236403a83ab00820a8c00784470c524324092400f8322064c1a6901106e6003a024c041054604dc31384470442015a01fc033008209ac0198073061e23640248e2f000a010427f902f012a3f54129858d15c61984033854f05aa01848148f671fb63dfc3a188bb117a22d42518e85112e231c26684d3170a23b451c8883111e1f8c20887170b92357435b8e9d04aa061c01f406789da0a8c48a839101a100ce02082a30092019c3b0800500f202547ea87b3194601ec48a84ed0a92303c1f88391060a2c2c345843b07ae00cc1db85ee80f7152403d407980ce01240028e2f00820b4c03c80cb0a9240842eb807b800a1d0c5178a391c5e16343b08305000a35545fe88bf10f6031c3a189e112ca05c42fe853f13ea0614184821b133901e63b080410546245403c807b021218bc03f808308420a5a041c04100f21d8403d81090c5e1cdc15189150092020c04f80eb1a4d027e2a4804080ff010403c876100f60424317807e810701040c2855b0d060c547e0808280ff0104151891500921d84098829701fd01ee0338041054624543b080490d9e04c472380fe80f3019c024876100820c240c2807b00f21b3c7348b2880f7010415189150e6e13f41d9407980820a8c223873d02160564709807915e5019e3b08041054601ec09b86270212111c03381b90bd501ee3b08049000a38bc020807b01161ecc3ef8b53204204e451d8a3908e627d203dc7610092010403f807b00a101fe33c8425119a3f0466c84df01fd01ee0028e2f0bae16340208679078e1c443198761009235542a48b210e86028c4b289f5133a0d9429f813c80e314fc07140498082363400280250092041c02085591b7a0c24590864102020102033c041054604dc085844700ae0d8a024c04900ce18cc02084ed17ea01c46c68559024e1eac7c690a71a4e138474140718082156427685a31b1a008c2d28a51076a006c1298ed50dc2099403c4067808236340914041800e026c3b0803d00820504015802d002a001409d814280bf27644bd8a0b140627b419d895c8083026c015802d00ce0054717805f05aa001404c80411995017e04f85510ec200f4015802d00ce0054052807117ea0e4431683d701a20fc421d807b00be0edc0898ee080f71d8401e85ee80e300b403d8d0500fe384c038870e814b1b6c53b81cb014a1cdc68284f7044201bc6258e1305be10ec29889230185029653b8a6b05462fd41c8862d0d2e043c1a5409f80ce1d8401e809b017a00ac837800480cf00541898067000e1d84016802b013600f40d5809f01ee02943a68069044e07d401b80a91d0e1dec02382471d9102a61be8e3f1d9102960038015013e084403ec02b00fa2fd41c8862d01a243441f840a18272281a003c749012e001c815409f800a30fc0028e2f0132026c01580418e86000c815802d05aa00f451189e1133a28e42eb858b1b8a25940208003007a288c2c58dc512ca40ac0168a3b145e17ec4578f1d1305026e3d180a081331d8401e87810142004a04bc00514a50036615800c811b0a6c1728ee31c5901fe3178eec80f7341411081588087171408f400d8236003402140798546025c099834c80e70eac56c837902ae29a2038c2a304d209b41cf834502660ba2037c2a921d1015e35286a11caa12fc79740438236145c28c842101560132020c14118a5006e00d803c8067095c28c851b0942173409a8a80804b001400d89d0804315646de88cd0e623f04010401b800a314c00d8139145e00242ac8005006608440128f8d147500ce09c801b145e00242ac82af0066008c69c87ab1cf219843ac883d1306166c41381a9029900ce004801b0ab200cc71380228067002400d8033008204e451780050f120abc3b08983004a0ee47758a3b0d52010c39b810880870a8c48a80410f56429c2ac8bf501c216e42de8f771d061b4410c851b1a2e0d341a583b7048a053c05240418b4e2a7c6ba84ef056e355c8544033800a1d0c002801b0a9e2a3c45d8a2f006600944c18a3b1b423e341dc4033803600242ac82af00661eac0398e7900ad00ce002874505123ef4011401b801215646f780050e8641240048043000a1e242ac82af0ec228ec4c1827f005e320c019801b0b1201bc7408705147222f4356889b1b3e) (ReplayFast.packedGroup 6 0x3c1b080110882006c629803b019a376a00fc001002a0044220800f016236042ac84b68033000400a80110882003c2a48017037a020474f83251a4d005e0008005001e0054571830f18a5000600b8c3d003217c471780110882003c0068c830a9200142eb9049061e159c559908f15c640ac3c0858d0272267451d800109aa21d466185ff12ca058c0668bbd197a03ec260801f03de0ec406485ee80331d240218017001e001409c804f140d005e001803d00a238bc2c5800f000640ac3d1803d002200142eb80170f1a331c02e4017800603c2008c011002e00146298551001e159c0034017802200143a1801701de0084007855b011239ac1a9808b1faa41d400288ed147628bc4c18023001a320c1d4800f0ab6022481586bb06362b8c33080d70032225c53e88bd028a357c68c80e50e0201aa011c00f1cd628ec2ad8017011240ac1a9808b145e1aec077831b15c619847ea90750042001400680d7118e006453e88bd1d2e38bc06783f90ba6172200cc00f06362b8c3308021063200e42ad8b070c7218dc0ce83ff1bb22e446a9849d07a2117c2918af2802f00840078e6b0ab6005c007801900350086007832300c5006e129902b000a003c0068c83204e314c3a180c7061e28bc6a080a6802f003c002855b0ace314a009c54909da003c18d81fd016a2b8c0ea8ad1010100460768004801f03bc0108011001a320c00780032056006c00985510422001409d90270e8626744f08a2f130643141a882f704fe3852009c749002601040124013801e000c815806906260084019400f8272281c09c8021001e00340028013218a008c1e38141062a005c01f868a804700444ce8021001e00346419041106e20d44128001205600c401c8025038620f200bc00f078e005c22a8bbc8043009c0109049062600fa010c00f00260014013802d205600440068c8300421d0c82490c5133a0f1c01140218d060082013c02d000d00460248011004e0c7c017802b006700fc02d402f804e00b40a380068057009c18f8011006e19fc733813e804f00cc008c0110056412418488cd002a015c01680268057004433e831f115a313403b81bf002a191402b4011a09204e44b28309044e0c24517800f002240ac0018185140d00464c180111472278401a800f005a036c16a8a3b190a2f840174011a09200346418011002a38bc0248035001e01644e0802b005a40ac6468003171627644ae835502e22f1c2eb800480570164008802b00b700547178035000a017c02d402b80b20a6c00880150092003c3138471010a00aa02fc58b187d016e01a80151c5e00142eb800f00261cac61f405980920044184829b001a089c58f808d223e034c07488da80af003c0068c83205632340018b8b13b20d5457888c10f92089c5d786830861004627690490022015c456911e80af156c33e88f08023012402b802d006213b4042891b0d16447c0088ae3221202b202bc0570a9243e202bc00f0f6643c401f802080930034002800f075e314a021ca2300831d0c04b403f801e023a01ac00f00a100ce09c8024805f003464187491ab20e6c04b40258042007c007800d19062784511898314764124012802f133a1c8c4b28d5907362902017c00f1a96260c51189e1001a320c1a882f7195e0cbc26c8964804b412400780211476352c5118b53001a320c41b88351072209444d8a7b05aa00944ce883d00020504042902a804b20343f9904913ea260c0078a2313c2008400f8723061225941ab82ff02e214fc01a8b9a80430034016902b004219e409c8005218a41240018a070a92003c434800d19060504590899d004741040008834804300b48158003003e003c0068c83004227645018b8b12f600544f68a0518be2bc445d87f3104a324c4ca90490e460c24046895d018201c2010c02d2056007c0078749004236a409c89e11446260c4b289f50a7e025c0b882ff001a320c6868429106e16243f980928043094c00d802d2056007c007800d19063b2c0008835000a0e6c3a18c53002e410200dc013001f00f4001800f0f0200cc4ec8559004a1d648788990801f002400d800f024e412200dc01b001e156445680d90045006e01f8ecb2052008400d897080430034641803d1d960014010802f020d00fe010904909da156414d8b2106123b02010c00513a240a4010800d190600f401f8004804300842ac82eb151900862ac803d0ec20014006800f0042274406382ff20920f3414d8291060e02cc7c58249020a147a010c021001a320c01e800513a240a401fc3550736031c0a48f66801f003c01e40218ab200f4162802500423072014c54909da146472d8029025100ce01e878900090026004803c80570e3c8158c8d0006017c50340118a9213b4008851b08560fb4036401d894a021a008c5491c89003e0128252801b41241518041001a13bc02c800f122a34a408b839f15de2942007c00d01760a8c02084ef0e7a003c00e8011061e0c54184802b04ae0eca015c0110612003400e800f062a0a8c02084ef0e7a0ed40488d1707650076020800f02060042007c011062a0c3c184800d01760a8c02084ef0e7a156c0cb8047003a003c3158d45022e095c1da8090801f003405d902b00220c3c0208309062a156c0cb804700563c1c6ba82a309de1cf40a58589001e001481080c70e86)) (q (ReplayFast.packedGroup 3 0x40ac0038a3b06a6288c008800506362b8c3308473147213b4220800d0016043428a868b1aae0ecc06a8a0d1ee1002e007800100061524044902b06a604e4511858d000e28ec18d8ae10f0213b400480111cfa30444b280b51986013443a8427116e3a5c51740098006003c000831b001a174c0048ae3000a175c0678e2e801304e4029800e800f003c000857f0007000c007833f000d000e0008009001e0284001902b0d5e015407740018002002c00a800f0f5a327400884410a9202dc5708c0f211e3a7c06f8028801700040068019002e033c00d800b0aee2aba00dc019003e00040068005002a005c06785530a92) (q (ReplayFast.packedGroup 2 0xc1a98a230a920224815800506362b8c3308ae10f0213b400480111c5e16342398a39001a002c0b980ff12ca00746618875116e3a5c8238a2f03aa196c0dc809c801b003c00080030a92022418d8ae309da001c1a980110882012c0238381008a39f40948065221a1a2a005c139001e000400185490112) (ReplayFast.packedGroup 1 0x406c003800f0002000c1a9831b002211042a48ae3011200142ae80130d1600ec82440058272001c51d800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866664 : (runProg 6 (evenMask 217) (s1866664,get4 s1866664 0) p1866664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  intro h58 h59 h107 h115 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866664 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3454,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,Z1695,Z2460⟩,⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1184,(R Z1901 u69 69),Z2689⟩,⟨⟨Z583,Z3939,Z583,Z583⟩,Z1394,(R (R Z2138 u41 41) u58 58),Z2814⟩,⟨⟨Z787,Z4041,Z787,Z787⟩,Z1518,(R Z2325 u125 125),Z3264⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3563,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,Z4140,Z1048,Z1048⟩,Z1730,Z2485⟩,⟨⟨Z440,Z3832,Z440,Z440⟩,(R u121 Z1252 121),(R u70 Z1949 70),(R Z2748 u125 125)⟩,⟨⟨Z633,Z3969,Z633,Z633⟩,Z1417,(R u107 Z2200 107),Z2896⟩,⟨⟨Z849,Z4059,Z849,Z849⟩,Z1543,Z2346,Z3302⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3635,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1093 70),(R (R Z4157 u115 115) u127 127),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,Z2568⟩,⟨⟨Z474,Z3879,Z474,Z474⟩,Z1301,(R u71 Z2002 71),Z2767⟩,⟨⟨(R u70 Z679 70),Z3999,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2242,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z889,Z4078,Z889,Z889⟩,(R Z1586 u127 127),Z2371,Z3327⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3712,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),Z1849,Z2647⟩,⟨⟨Z551,Z3918,Z551,Z551⟩,(R Z1370 u123 123),Z2051,Z2793⟩,⟨⟨(R u71 Z732 71),Z4024,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,Z2266,Z3158⟩,⟨⟨(R Z950 u115 115),(R Z4096 u115 115),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1636,(R u107 Z2409 107),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z4118,Z1019,Z1019⟩,Z1704,Z2465⟩,⟨⟨(R u65 Z405 65),Z3783,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1198,(R u6 Z1914 6),(R Z2694 u115 115)⟩,⟨⟨(R Z601 u5 5),Z3947,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,(R Z2143 u58 58),Z2836⟩,⟨⟨(R u65 Z821 65),Z4046,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,Z2329,Z3268⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3569,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1060 6),Z4144,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1741,(R u121 Z2522 121)⟩,⟨⟨Z453,Z3861,Z453,Z453⟩,(R u121 Z1260 121),(R u7 Z1962 7),Z2753⟩,⟨⟨(R u6 Z647 6),Z3974,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1422,(R u107 Z2214 107),Z2902⟩,⟨⟨Z860,Z4064,Z860,Z860⟩,Z1550,Z2357,Z3306⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3656,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),(R Z4161 u127 127),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1823,Z2574⟩,⟨⟨Z506,Z3886,Z506,Z506⟩,(R Z1317 u122 122),Z2011,Z2776⟩,⟨⟨(R u7 Z694 7),Z4005,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),(R u107 Z2252 107),Z3052⟩,⟨⟨Z896,Z4083,Z896,Z896⟩,Z1610,Z2377,Z3339⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3735,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),Z1860,Z2653⟩,⟨⟨Z556,Z3925,Z556,Z556⟩,(R Z1374 u123 123),Z2061,Z2800⟩,⟨⟨Z749,Z4028,Z749,Z749⟩,Z1497,Z2276,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z976,Z4100,Z976,Z976⟩,(R u1 Z1644 1),(R u107 Z2415 107),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3514,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z4122 u127 127),Z1032,Z1032⟩,Z1715,Z2472⟩,⟨⟨Z417,Z3817,Z417,Z417⟩,Z1210,(R u6 Z1925 6),Z2700⟩,⟨⟨Z616,Z3955,Z616,Z616⟩,Z1409,Z2156,Z2859⟩,⟨⟨(R u65 Z830 65),Z4050,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2334,Z3274⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1073 6),Z4148,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,(R Z2537 u115 115)⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,Z1286,(R u7 Z1978 7),Z2757⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),(R (R u107 Z2221 107) u123 123),Z2907⟩,⟨⟨Z873,Z4069,Z873,Z873⟩,Z1565,Z2361,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3663,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1110,Z4165,Z1110,Z1110⟩,Z1829,Z2583⟩,⟨⟨(R u107 Z516 107),Z3906,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1321 u122 122),Z2023,Z2783⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,(R u107 Z2257 107),Z3097⟩,⟨⟨Z907,Z4087,Z907,Z907⟩,Z1617,Z2381,Z3373⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3756,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,Z1880,Z2660⟩,⟨⟨Z565,Z3929,Z565,Z565⟩,Z1378,(R u121 Z2098 121),Z2804⟩,⟨⟨Z758,Z4032,Z758,Z758⟩,Z1509,(R Z2300 u61 61),Z3200⟩,⟨⟨Z988,Z4105,Z988,Z988⟩,(R u65 Z1675 65),Z2435,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3524,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,Z4135,Z1039,Z1039⟩,Z1722,Z2477⟩,⟨⟨Z428,Z3828,Z428,Z428⟩,Z1215,(R u70 Z1941 70),Z2736⟩,⟨⟨(R Z627 u69 69),Z3964,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R Z2166 u122 122),Z2883⟩,⟨⟨(R u65 Z837 65),Z4055,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1537,Z2341,Z3280⟩⟩,⟨⟨⟨Z188,Z3617,Z188,Z188⟩,⟨Z1079,(R Z4153 u115 115),Z1079,Z1079⟩,(R u107 Z1774 107),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1994 71),Z2762⟩,⟨⟨(R u70 Z673 70),Z3986,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,Z2236,(R u121 Z2943 121)⟩,⟨⟨Z880,Z4074,Z880,Z880⟩,(R Z1582 u127 127),Z2366,Z3319⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3696,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),Z1837,(R Z2591 u122 122)⟩,⟨⟨Z532,Z3913,Z532,Z532⟩,Z1356,Z2039,Z2787⟩,⟨⟨(R u71 Z726 71),Z4019,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2261,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z935,Z4091,Z935,Z935⟩,Z1625,Z2386,Z3380⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3761,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1174,Z1889,Z2684⟩,⟨⟨Z577,Z3934,Z577,Z577⟩,Z1387,(R u121 (R u107 Z2106 107) 121),Z2808⟩,⟨⟨Z778,Z4036,Z778,Z778⟩,Z1513,Z2306,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z993,Z4109,Z993,Z993⟩,(R u65 Z1684 65),Z2456,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z4115,Z1003,Z1003⟩,Z1696,Z2461⟩,⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,Z1905,Z2690⟩,⟨⟨Z584,Z3943,Z584,Z584⟩,Z1402,(R (R Z2140 u41 41) u58 58),Z2815⟩,⟨⟨Z789,(R Z4042 u115 115),Z789,Z789⟩,Z1519,(R Z2326 u125 125),Z3265⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3564,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4141 u115 115),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,Z2486⟩,⟨⟨Z443,Z3854,Z443,Z443⟩,(R u121 Z1255 121),(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3970,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1419,(R u107 Z2203 107),Z2897⟩,⟨⟨Z854,Z4061,Z854,Z854⟩,Z1544,Z2351,Z3303⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3641,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1095 70),Z4158,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2570⟩,⟨⟨(R Z500 u43 43),Z3880,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1307,(R u71 Z2003 71),Z2768⟩,⟨⟨Z682,Z4000,Z682,Z682⟩,Z1471,Z2243,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z892,Z4079,Z892,Z892⟩,Z1587,Z2372,Z3333⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3713,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),Z1850,Z2648⟩,⟨⟨Z552,Z3921,Z552,Z552⟩,(R Z1371 u123 123),Z2054,Z2794⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,Z1493,Z2268,Z3178⟩,⟨⟨Z951,Z4097,Z951,Z951⟩,Z1637,Z2410,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3509,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z4119,Z1022,Z1022⟩,Z1705,Z2466⟩,⟨⟨(R u65 Z408 65),Z3801,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1200,(R u6 Z1918 6),(R Z2696 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3948,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1406,Z2150,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u65 Z824 65),(R Z4047 u127 127),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2330,Z3271⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1063 6),Z4145,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,(R u121 Z2523 121)⟩,⟨⟨Z454,Z3862,Z454,Z454⟩,(R u121 Z1261 121),(R u7 Z1968 7),Z2754⟩,⟨⟨(R u6 Z651 6),Z3976,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R (R u107 Z2217 107) u123 123),Z2903⟩,⟨⟨Z863,Z4065,Z863,Z863⟩,Z1561,Z2358,Z3307⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3658,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z4162,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1824,Z2577⟩,⟨⟨(R u107 Z507 107),Z3903,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1318 u122 122),Z2017,Z2780⟩,⟨⟨(R u7 Z695 7),Z4007,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1479 u125 125),(R u107 Z2253 107),(R Z3078 u58 58)⟩,⟨⟨Z897,(R Z4084 u115 115),Z897,Z897⟩,Z1611,Z2378,Z3341⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3737,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),Z1869,Z2654⟩,⟨⟨Z557,Z3926,Z557,Z557⟩,Z1375,Z2062,Z2801⟩,⟨⟨Z751,Z4029,Z751,Z751⟩,Z1499,Z2280,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z977,(R Z4101 u127 127),Z977,Z977⟩,(R u1 Z1647 1),(R u107 Z2419 107),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,Z4132,Z1034,Z1034⟩,Z1716,Z2473⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,Z1212,(R u70 Z1935 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z618,Z3956,Z618,Z618⟩,Z1410,Z2158,Z2862⟩,⟨⟨(R u65 Z832 65),Z4051,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1533,Z2335,Z3277⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨(R u6 Z1074 6),Z4149,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2541⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1988 71),Z2758⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1453 u25 25) u61 61),(R (R u107 Z2222 107) u123 123),Z2909⟩,⟨⟨Z875,Z4070,Z875,Z875⟩,Z1566,Z2362,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3670,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1113 7),(R Z4166 u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1833,Z2586⟩,⟨⟨(R u107 Z519 107),Z3907,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1322,Z2025,Z2784⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1483,(R u107 Z2258 107),Z3098⟩,⟨⟨Z925,Z4088,Z925,Z925⟩,Z1622,Z2382,Z3375⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3758,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,Z1883,Z2661⟩,⟨⟨Z567,Z3930,Z567,Z567⟩,Z1380,(R u121 Z2100 121),Z2805⟩,⟨⟨Z761,Z4033,Z761,Z761⟩,Z1510,(R (R Z2301 u41 41) u61 61),Z3204⟩,⟨⟨Z990,Z4106,Z990,Z990⟩,(R u65 Z1676 65),Z2444,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3531,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,Z4136,Z1041,Z1041⟩,Z1724,Z2482⟩,⟨⟨Z431,Z3829,Z431,Z431⟩,(R u121 Z1246 121),(R u70 Z1944 70),Z2738⟩,⟨⟨(R Z628 u69 69),Z3966,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1414,(R Z2167 u122 122),Z2884⟩,⟨⟨Z840,Z4056,Z840,Z840⟩,Z1538,Z2342,Z3283⟩⟩,⟨⟨⟨Z189,Z3619,Z189,Z189⟩,⟨(R u70 Z1086 70),(R Z4154 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 Z1777 107),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,(R Z1295 u58 58),(R u71 Z1997 71),Z2764⟩,⟨⟨(R u70 Z674 70),Z3991,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2237,(R u121 Z2944 121)⟩,⟨⟨Z882,Z4075,Z882,Z882⟩,(R Z1583 u127 127),Z2367,Z3320⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3707,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1127 7),Z1839,(R Z2592 u122 122)⟩,⟨⟨Z535,Z3914,Z535,Z535⟩,Z1360,Z2043,Z2788⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2263,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z947 u115 115),Z4093,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1628,Z2392,Z3382⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1176,Z1892,Z2685⟩,⟨⟨Z578,Z3936,Z578,Z578⟩,Z1389,(R u121 Z2107 121),Z2811⟩,⟨⟨Z781,Z4037,Z781,Z781⟩,Z1514,Z2317,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z994,Z4110,Z994,Z994⟩,(R u65 Z1685 65),Z2457,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1004,Z4116,Z1004,Z1004⟩,Z1698,Z2462⟩,⟨⟨(R u65 Z402 65),Z3780,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1191,(R u6 Z1909 6),Z2691⟩,⟨⟨Z590,Z3944,Z590,Z590⟩,Z1403,(R (R Z2141 u41 41) u58 58),Z2817⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,Z1520,(R Z2327 u125 125),Z3266⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),Z4142,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,Z2487⟩,⟨⟨Z450,Z3859,Z450,Z450⟩,(R u121 Z1257 121),(R u70 Z1951 70),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3971,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1420,(R u107 Z2205 107),Z2898⟩,⟨⟨Z856,(R Z4062 u127 127),Z856,Z856⟩,Z1547,Z2354,Z3304⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3653,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1097 70),Z4159,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1818,Z2571⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,Z1309,(R u71 Z2004 71),Z2770⟩,⟨⟨Z686,(R Z4003 u115 115),Z686,Z686⟩,(R Z1476 u125 125),(R u107 Z2250 107),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z894,Z4081,Z894,Z894⟩,Z1597,Z2374,Z3335⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3715,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),Z1851,Z2650⟩,⟨⟨Z553,Z3923,Z553,Z553⟩,(R Z1372 u123 123),Z2059,Z2796⟩,⟨⟨Z742,(R Z4026 u115 115),Z742,Z742⟩,Z1494,Z2269,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z973,Z4098,Z973,Z973⟩,Z1638,Z2412,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1025 u5 5),Z4120,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,Z2467⟩,⟨⟨(R u65 Z411 65),Z3803,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1204,(R u6 Z1920 6),(R Z2698 u115 115)⟩,⟨⟨Z610,Z3950,Z610,Z610⟩,Z1407,Z2152,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u65 Z826 65),Z4048,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,Z2332,Z3272⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1067 6),(R Z4146 u127 127),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1743,(R u121 Z2531 121)⟩,⟨⟨Z457,Z3863,Z457,Z457⟩,Z1263,(R u7 Z1971 7),Z2755⟩,⟨⟨Z656,(R Z3977 u127 127),Z656,Z656⟩,(R (R Z1450 u25 25) u61 61),(R (R u107 Z2219 107) u123 123),Z2904⟩,⟨⟨Z868,Z4066,Z868,Z868⟩,Z1562,Z2359,Z3308⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3660,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),Z4163,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1825,Z2579⟩,⟨⟨(R u107 Z510 107),Z3904,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1319 u122 122),Z2019,Z2781⟩,⟨⟨(R u7 Z704 7),(R Z4013 u127 127),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),(R u107 Z2255 107),Z3095⟩,⟨⟨Z898,Z4085,Z898,Z898⟩,Z1612,Z2379,Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3746,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),(R Z1874 u5 5),Z2657⟩,⟨⟨Z559,(R Z3927 u115 115),Z559,Z559⟩,Z1376,(R u121 (R u107 Z2093 107) 121),Z2802⟩,⟨⟨Z752,Z4030,Z752,Z752⟩,Z1500,(R (R Z2297 u41 41) u61 61),Z3198⟩,⟨⟨Z981,Z4102,Z981,Z981⟩,(R u65 Z1670 65),(R u107 Z2421 107),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,Z4133,Z1035,Z1035⟩,Z1718,Z2474⟩,⟨⟨Z424,Z3826,Z424,Z424⟩,Z1213,(R u70 Z1938 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z622,Z3958,Z622,Z622⟩,Z1411,Z2161,Z2880⟩,⟨⟨(R u65 Z834 65),Z4052,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2336,Z3278⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨(R u6 Z1076 6),Z4151,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2560⟩,⟨⟨Z466,Z3873,Z466,Z466⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1991 71),Z2759⟩,⟨⟨(R u70 Z668 70),Z3983,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2223,Z2911⟩,⟨⟨Z876,(R Z4071 u115 115),Z876,Z876⟩,Z1571,Z2363,Z3317⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3689,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),(R Z4167 u127 127),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1835,(R Z2588 u122 122)⟩,⟨⟨Z521,Z3908,Z521,Z521⟩,Z1351,Z2028,Z2785⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,(R u107 Z2259 107),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z926,(R Z4089 u127 127),Z926,Z926⟩,Z1623,Z2384,Z3376⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3759,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1170,Z1884,Z2663⟩,⟨⟨Z568,Z3931,Z568,Z568⟩,Z1381,(R u121 (R u107 Z2102 107) 121),Z2806⟩,⟨⟨Z772,Z4034,Z772,Z772⟩,Z1511,Z2303,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z991,(R Z4107 u115 115),Z991,Z991⟩,(R u65 Z1679 65),Z2445,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,Z4138,Z1043,Z1043⟩,Z1725,Z2483⟩,⟨⟨Z434,Z3830,Z434,Z434⟩,(R u121 Z1249 121),(R u70 Z1946 70),Z2745⟩,⟨⟨(R Z630 u69 69),(R Z3967 u115 115),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1415,(R Z2168 u122 122),Z2885⟩,⟨⟨Z845,(R Z4057 u115 115),Z845,Z845⟩,Z1539,Z2343,Z3284⟩⟩,⟨⟨⟨Z190,Z3620,Z190,Z190⟩,⟨(R u70 Z1089 70),(R Z4155 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1783 107),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,Z1297,(R u71 Z1999 71),Z2765⟩,⟨⟨(R u70 Z676 70),Z3993,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,Z2238,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z884,(R Z4076 u127 127),Z884,Z884⟩,(R Z1584 u127 127),Z2368,Z3321⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3708,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),Z1841,(R Z2593 u122 122)⟩,⟨⟨Z544,Z3915,Z544,Z544⟩,Z1362,Z2045,Z2790⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,Z2264,(R Z3103 u123 123)⟩,⟨⟨(R Z948 u115 115),Z4094,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1634,Z2396,Z3384⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3763,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1178,Z1895,Z2687⟩,⟨⟨Z579,(R Z3937 u127 127),Z579,Z579⟩,Z1391,(R u121 Z2109 121),Z2812⟩,⟨⟨Z784,Z4039,Z784,Z784⟩,Z1516,(R Z2323 u125 125),(R Z3210 u122 122)⟩,⟨⟨Z998,Z4111,Z998,Z998⟩,Z1687,Z2458,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3491,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,(R Z4117 u115 115),Z1013,Z1013⟩,Z1701,Z2464⟩,⟨⟨(R u65 Z403 65),Z3782,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1194,(R u6 Z1912 6),Z2693⟩,⟨⟨Z599,Z3946,Z599,Z599⟩,Z1404,(R (R Z2142 u41 41) u58 58),Z2835⟩,⟨⟨(R u1 Z798 1),Z4044,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,(R Z2328 u125 125),Z3267⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3568,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1054 u69 69),Z4143,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨Z451,Z3860,Z451,Z451⟩,(R u121 Z1258 121),Z1952,(R Z2752 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3972,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,(R u107 Z2209 107),Z2899⟩,⟨⟨Z858,Z4063,Z858,Z858⟩,Z1549,Z2356,Z3305⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3654,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4160,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1820,Z2573⟩,⟨⟨(R u107 Z504 107),Z3882,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1312,Z2005,Z2771⟩,⟨⟨(R u7 Z691 7),(R Z4004 u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1477 u125 125),(R u107 Z2251 107),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z895,Z4082,Z895,Z895⟩,Z1609,Z2376,Z3337⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3733,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),Z1852,Z2651⟩,⟨⟨Z555,Z3924,Z555,Z555⟩,(R Z1373 u123 123),Z2060,Z2797⟩,⟨⟨Z746,Z4027,Z746,Z746⟩,Z1496,Z2275,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z975,Z4099,Z975,Z975⟩,Z1639,(R u107 Z2413 107),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),Z4121,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,Z2471⟩,⟨⟨(R u65 Z412 65),Z3806,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1207,(R u6 Z1923 6),Z2699⟩,⟨⟨Z612,Z3954,Z612,Z612⟩,Z1408,Z2154,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u65 Z828 65),Z4049,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1528,Z2333,Z3273⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),(R Z4147 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1744,(R u121 Z2532 121)⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,Z1269,(R u7 Z1976 7),Z2756⟩,⟨⟨(R u70 Z661 70),(R Z3978 u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u25 25) u61 61),(R (R u107 Z2220 107) u123 123),Z2906⟩,⟨⟨Z872,Z4068,Z872,Z872⟩,Z1563,Z2360,Z3309⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3661,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1105,(R Z4164 u127 127),Z1105,Z1105⟩,Z1828,Z2580⟩,⟨⟨(R u107 Z513 107),Z3905,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1320 u122 122),Z2022,Z2782⟩,⟨⟨(R u71 Z714 71),(R Z4014 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u107 Z2256 107),Z3096⟩,⟨⟨Z902,Z4086,Z902,Z902⟩,Z1613,Z2380,Z3372⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3749,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),(R Z1875 u5 5),Z2659⟩,⟨⟨Z561,(R Z3928 u115 115),Z561,Z561⟩,Z1377,(R u121 Z2096 121),Z2803⟩,⟨⟨Z755,(R Z4031 u127 127),Z755,Z755⟩,Z1508,(R (R Z2299 u41 41) u61 61),Z3199⟩,⟨⟨Z987,Z4104,Z987,Z987⟩,(R u65 Z1673 65),(R Z2432 u127 127),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3519,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1037,(R Z4134 u115 115),Z1037,Z1037⟩,Z1721,Z2475⟩,⟨⟨Z425,Z3827,Z425,Z425⟩,Z1214,(R u70 Z1940 70),Z2733⟩,⟨⟨Z625,Z3961,Z625,Z625⟩,Z1412,(R Z2164 u122 122),Z2881⟩,⟨⟨(R u65 Z835 65),Z4054,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1535,Z2340,Z3279⟩⟩,⟨⟨⟨Z162,Z3616,Z162,Z162⟩,⟨(R u6 Z1077 6),(R Z4152 u127 127),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z468,Z3874,Z468,Z468⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1993 71),Z2760⟩,⟨⟨(R u70 Z670 70),Z3984,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2234,(R u121 Z2942 121)⟩,⟨⟨Z878,Z4073,Z878,Z878⟩,Z1572,Z2365,Z3318⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3690,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),Z1836,(R Z2589 u122 122)⟩,⟨⟨Z527,Z3910,Z527,Z527⟩,Z1354,Z2033,Z2786⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2260,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z929,Z4090,Z929,Z929⟩,Z1624,Z2385,Z3378⟩⟩,⟨⟨⟨Z368,Z3760,Z368,Z368⟩,Z1172,Z1886,Z2666⟩,⟨⟨Z575,Z3932,Z575,Z575⟩,Z1386,(R u121 (R u107 Z2104 107) 121),Z2807⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1512,Z2304,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z992,Z4108,Z992,Z992⟩,(R u65 Z1682 65),Z2450,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,(R Z4139 u127 127),Z1045,Z1045⟩,Z1727,Z2484⟩,⟨⟨Z437,Z3831,Z437,Z437⟩,(R u121 Z1251 121),(R u70 Z1947 70),(R Z2747 u125 125)⟩,⟨⟨(R Z631 u69 69),(R Z3968 u115 115),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1416,(R Z2169 u122 122),Z2892⟩,⟨⟨Z847,Z4058,Z847,Z847⟩,Z1541,Z2345,Z3301⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3632,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1091 70),(R Z4156 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1795 u115 115),(R Z2567 u58 58)⟩,⟨⟨Z473,Z3878,Z473,Z473⟩,Z1298,(R u71 Z2000 71),Z2766⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2241,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z886,Z4077,Z886,Z886⟩,(R Z1585 u127 127),Z2369,Z3323⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3710,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),Z1847,Z2613⟩,⟨⟨Z550,Z3916,Z550,Z550⟩,Z1365,Z2049,Z2792⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2265,(R Z3104 u122 122)⟩,⟨⟨(R Z949 u115 115),Z4095,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1635,Z2398,Z3385⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3775,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1181,(R Z1900 u69 69),Z2688⟩,⟨⟨Z580,(R Z3938 u127 127),Z580,Z580⟩,Z1392,Z2117,Z2813⟩,⟨⟨Z786,Z4040,Z786,Z786⟩,Z1517,Z2324,(R Z3235 u61 61)⟩,⟨⟨Z1001,(R Z4112 u127 127),Z1001,Z1001⟩,Z1693,Z2459,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866664 ok1866664)
