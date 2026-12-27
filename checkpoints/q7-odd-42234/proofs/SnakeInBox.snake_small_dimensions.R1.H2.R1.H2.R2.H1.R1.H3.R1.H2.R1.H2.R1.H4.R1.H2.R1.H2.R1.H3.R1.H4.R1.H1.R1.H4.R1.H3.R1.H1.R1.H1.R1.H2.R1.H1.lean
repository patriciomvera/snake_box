import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 17114816731) (lf 548899) (lf 548899)) (node (lf 57727112224777) (lf 10201735192) (lf 57727112224777) (lf 57727112224777)) (lf 954873085387358340) (lf 140202699612367)) (node (node (lf 663569) (lf 3211529) (lf 663569) (lf 663569)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 7449927751)) (node (node (lf 119309428007063) (lf 3342667) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524816023607) (lf 128657222615126) (lf 66524816023607) (lf 66524816023607)) (lf 9003002018649834406036) (lf 68726792478765)) (node (node (lf 106113677910169) (lf 12080685108) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211743) (lf 1558296054712582170) (lf 141303419347153))) (node (node (node (lf 1122437) (lf 16980484317) (lf 1122437) (lf 1122437)) (node (lf 128104984289417) (lf 14630920282) (lf 128104984289417) (lf 128104984289417)) (lf 963883583378350214) (lf 12986944728738332016672)) (node (node (lf 7748434236364146507923) (lf 3473689) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7084346957107568115856) (lf 116560447045686) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14966972615) (lf 62129454227497)) (node (node (lf 10537361555) (lf 3490145) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297269) (lf 131956428636256) (lf 136901614297269) (lf 136901614297269)) (lf 1777753) (lf 139104396091565)) (node (node (lf 11476967587) (lf 1089638) (lf 11476967587) (lf 11476967587)) (lf 17114325175) (lf 68725987057755) (lf 1859763))) (node (node (node (lf 110512261243017) (lf 141304359002337) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053937981860438178) (lf 17046839422) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906183) (lf 15369789635)) (node (node (lf 117110136316053) (lf 3457321) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328549208084) (lf 125357211287616) (lf 169328549208084) (lf 169328549208084)) (lf 1008921229322158224) (lf 132506789159081)) (node (node (lf 1319069) (lf 3408241) (lf 1319069) (lf 1319069)) (node (lf 9150449853405299277976) (lf 136355146301546) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 66526963769417) (lf 69826438324327)) (node (node (lf 55528894341157) (lf 11275395112) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744801) (lf 121510733455517) (lf 991319))) (node (node (node (lf 647185) (lf 9482770506746634698944) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 128108474425509)) (node (node (lf 6715326495144419672198) (lf 3350935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 138551887888456) (lf 105015777091735) (lf 105015777091735)) (lf 48933972254741) (lf 131407411962059)) (node (node (lf 10671579287) (lf 3375485) (lf 10671579287) (lf 10671579287)) (lf 2072769) (lf 123709622493337) (lf 62129856946257)) (node (node (lf 1368103) (lf 15033491552) (lf 1368103) (lf 1368103)) (lf 8338874188302428700867) (lf 69825498701911) (lf 136905641107641)))) (node (node (node (node (lf 1597573) (lf 2056411) (lf 1597573) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 12080783412) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1026937276696404100) (lf 8265145767599913156766)) (node (node (lf 1712273) (lf 3244301) (lf 1712273) (lf 1712273)) (node (lf 62126769446959) (lf 117659824472116) (lf 62126769446959) (lf 62126769446959)) (lf 7449747535) (lf 62129454243941)) (node (node (lf 6789122479188201341064) (lf 3424597) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542169) (lf 139652339056726) (lf 35737953542169) (lf 35737953542169)) (lf 1761367) (lf 68727060930637)) (node (node (lf 123705863938201) (lf 12885991488) (lf 123705863938201) (lf 123705863938201)) (lf 11732696719070564040734) (lf 122610379350171) (lf 8892402629997261095088))) (node (node (node (lf 73735) (lf 141304358985919) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 15302008932) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 57729796874309) (lf 141302345490649)) (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 125356540198966) (lf 12282405043) (lf 12282405043)) (lf 1712209) (lf 66528037642313)) (node (node (lf 14698143899) (lf 3424613) (lf 14698143899) (lf 14698143899)) (node (lf 101717107875993) (lf 15301656676) (lf 101717107875993) (lf 101717107875993)) (lf 48934106603545) (lf 1135039063399415980)) (node (node (lf 12013854883) (lf 16107217008) (lf 12013854883) (lf 12013854883)) (lf 140200551833759) (lf 68725718605853) (lf 16712114405))) (node (node (node (lf 237585) (lf 141304358969537) (lf 237585) (lf 237585)) (node (lf 7315267629) (lf 105563317338136) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 1053967672365564066)) (node (node (lf 7822230220957683957892) (lf 3309867) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 136352327729216) (lf 101716973740181) (lf 101716973740181)) (lf 14698586323) (lf 1080992018976014504)) (node (node (lf 1810589) (lf 3506545) (lf 1810589) (lf 1810589)) (node (lf 2056383) (lf 138554572243056) (lf 2056383) (lf 2056383)) (lf 123709622509781) (lf 132507192090831)) (node (node (lf 95119098552483) (lf 12214919222) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 139103322218653) (lf 1040439))) (node (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 109962437656616) (lf 4228243499) (lf 4228243499)) (lf 120410416439491) (lf 130307766132901)) (node (node (lf 7896026205551422750854) (lf 3506497) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855785096552530086) (lf 123159530176596) (lf 855785096552530086) (lf 855785096552530086)) (lf 1531272257522401300) (lf 9224444023324234498250)) (node (node (lf 14966579351) (lf 3473789) (lf 14966579351) (lf 14966579351)) (lf 2072749) (lf 136904298930377) (lf 13577312605488510992464)) (node (node (lf 88859811120685952352403462) (lf 1106022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 46734412128323) (lf 52232909938719) (lf 136904835801273)))) (node (node (node (node (lf 1335443) (lf 25502392412) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 12886089792) (lf 101716168335525) (lf 101716168335525)) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 12080431156) (lf 62126769446953) (lf 62126769446953)) (lf 7449862223) (lf 66528037642343)) (node (node (lf 7969822190145161576584) (lf 3359067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279119897) (lf 128657491050586) (lf 66524279119897) (lf 66524279119897)) (lf 122609976631447) (lf 132507057873125)) (node (node (lf 8264866511433774596240) (lf 14362386518) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 17114341567) (lf 9224371956933029675210) (lf 2056437))) (node (node (node (lf 1122439) (lf 140203773386943) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 15704662122) (lf 11745468587) (lf 11745468587)) (lf 99135754527523827993837576) (lf 141302345474209)) (node (node (lf 46732801187861) (lf 3178789) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 136351656640566) (lf 1499315) (lf 1499315)) (lf 53331750395977) (lf 136905372803301)) (node (node (lf 2214830107) (lf 3359079) (lf 2214830107) (lf 2214830107)) (node (lf 136901614280873) (lf 138553766936676) (lf 136901614280873) (lf 136901614280873)) (lf 48934106505241) (lf 62129856929895)) (node (node (lf 8338730055520019054755) (lf 16912523388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441187619047669792) (lf 68725987057741) (lf 16980549845))) (node (node (node (lf 1286289) (lf 141304224751857) (lf 1286289) (lf 1286289)) (node (lf 1417387) (lf 119856968712216) (lf 1417387) (lf 1417387)) (lf 8560262142083443769540) (lf 59930162274341)) (node (node (lf 100615582834835) (lf 3375413) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622741) (lf 117661166649416) (lf 12416622741) (lf 12416622741)) (lf 14430134467) (lf 61030211084363)) (node (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (node (lf 12819259563) (lf 139654889193596) (lf 12819259563) (lf 12819259563)) (lf 123709622509769) (lf 140203773485263)) (node (node (lf 125906229436579) (lf 13422878792) (lf 125906229436579) (lf 125906229436579)) (lf 13624713411) (lf 1135028616763703452) (lf 13798732086665336766518))) (node (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 123156577386536) (lf 12819243183) (lf 12819243183)) (lf 119860593516738) (lf 130307497435301)) (node (node (lf 84628054252200188107210772) (lf 3227975) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855784546461073558) (lf 131955623329876) (lf 855784546461073558) (lf 855784546461073558)) (lf 119311307530389) (lf 9224435015574619766954)) (node (node (lf 53328528793625) (lf 3539327) (lf 53328528793625) (lf 53328528793625)) (lf 16980123829) (lf 8265118743802991411352) (lf 13577312604388730732592)) (node (node (lf 100617059360931) (lf 16107233392) (lf 100617059360931) (lf 100617059360931)) (lf 55531042054213) (lf 123710025162959) (lf 1121530463204868280)))) (node (node (node (node (lf 73733) (lf 17249050875) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 14228267092) (lf 128105521160359) (lf 128105521160359)) (lf 118211393167559) (lf 53332287299617)) (node (node (lf 12013723795) (lf 3227925) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 138550545711156) (lf 132503030849705) (lf 132503030849705)) (lf 16040730831) (lf 66527500754985)) (node (node (lf 50029859659795) (lf 3318163) (lf 50029859659795) (lf 50029859659795)) (node (lf 66524279021593) (lf 139652607492186) (lf 66524279021593) (lf 66524279021593)) (lf 999917878962176150) (lf 130307900350637)) (node (node (lf 1335331) (lf 15033475168) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 9224362949183415074970) (lf 2056419))) (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 16644186232) (lf 11745452195) (lf 11745452195)) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 117108525670547) (lf 3227943) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 116561118134336) (lf 1466515) (lf 1466515)) (lf 123709085573321) (lf 136904835899561)) (node (node (lf 10537361557) (lf 3391851) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184537) (lf 16643981414) (lf 136902151184537) (lf 136902151184537)) (lf 53332287332377) (lf 69826572574823)) (node (node (lf 55528894275619) (lf 1187975) (lf 55528894275619) (lf 55528894275619)) (lf 12953575609) (lf 123709890978005) (lf 16443416757))) (node (node (node (lf 1417373) (lf 141303956250849) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 128653061865496) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769480) (lf 1603340847750348836)) (node (node (lf 118209782161559) (lf 3506485) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 13422608456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8043744303020015894674) (lf 131407546245347)) (node (node (lf 10805829787) (lf 3506553) (lf 10805829787) (lf 10805829787)) (lf 1126004372394033306) (lf 119311441666201) (lf 1080995317913600174)) (node (node (lf 6641602578041397330052) (lf 14362402902) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14161600707) (lf 53332690034767) (lf 141303956283609))) (node (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 9003056068993060733092)) (node (node (lf 101715094462613) (lf 3457353) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 119861129461846) (lf 31339772813337) (lf 31339772813337)) (lf 134705007206597) (lf 68727060930667)) (node (node (lf 53330676293661) (lf 10200743941) (lf 53330676293661) (lf 53330676293661)) (lf 16980025501) (lf 52233044189259) (lf 141303419363561)) (node (node (lf 819750800901554310) (lf 16912539772) (lf 819750800901554310) (lf 819750800901554310)) (lf 117111478853827) (lf 140202833862815) (lf 16980599019))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2089211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 11274616849) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1026930679425286276) (lf 140202699612319)) (node (node (lf 1187977) (lf 3227913) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 61029808136231)) (node (node (lf 101715094446217) (lf 3244369) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 131955757547606) (lf 31339772715033) (lf 31339772715033)) (lf 9002984002601856041108) (lf 68727060930661)) (node (node (lf 123705863954585) (lf 12214255621) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956087) (lf 122610379350227) (lf 141303419314385))) (node (node (node (lf 1220741) (lf 9445872513900345131228) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 15033171985) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 963883583311200390) (lf 12986944727638820388896)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 117659958689846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16040714439) (lf 66527500738633)) (node (node (lf 14698127515) (lf 3514795) (lf 14698127515) (lf 14698127515)) (node (lf 106115288719529) (lf 136354475212896) (lf 106115288719529) (lf 106115288719529)) (lf 53332287348821) (lf 139104127590573)) (node (node (lf 12013838499) (lf 15704342533) (lf 12013838499) (lf 12013838499)) (lf 17114325167) (lf 53332555816989) (lf 1728691))) (node (node (node (lf 6198790635083801870468) (lf 141304359002305) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703019) (lf 92369177608216) (lf 3288703019) (lf 3288703019)) (lf 119310502125705) (lf 15369789603)) (node (node (lf 117110136348821) (lf 3506473) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112755220) (lf 12885737536) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1080978823360086160) (lf 136904835670185)) (node (node (lf 14832378013) (lf 3441009) (lf 14832378013) (lf 14832378013)) (node (lf 1564851) (lf 138554169589866) (lf 1564851) (lf 1564851)) (lf 53332287234073) (lf 61030076833871)) (node (node (lf 88253503491431971867082756) (lf 12080021511) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953526433) (lf 139103053766813) (lf 991287))) (node (node (node (lf 9961593105864873607174) (lf 9482770504547611443392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719403) (lf 98967321215016) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 7895918115861830975622) (lf 3408193) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 139651399532616) (lf 101717107859607) (lf 101717107859607)) (lf 51132995510293) (lf 131407411962027)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (lf 1482925) (lf 136903762026697) (lf 62129856946225)) (node (node (lf 56627600613411) (lf 15301640199) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 53332690001951) (lf 141303956185305)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 12214255633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 119858847760436) (lf 35737416605737) (lf 35737416605737)) (lf 5302214727) (lf 66527500755045)) (node (node (lf 7969714099905612644488) (lf 3473749) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023605) (lf 123159932829786) (lf 66524816023605) (lf 66524816023605)) (lf 122610110882003) (lf 68727060930605)) (node (node (lf 123708011454621) (lf 13422862408) (lf 123708011454621) (lf 123708011454621)) (lf 12953575607) (lf 121510733439131) (lf 9445818464107209818288))) (node (node (node (lf 188423) (lf 141304358887647) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 835601) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 57729259970569) (lf 141302345490641)) (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482931) (lf 12214648886) (lf 1482931) (lf 1482931)) (lf 53331750412365) (lf 66528037642281)) (node (node (lf 14698111123) (lf 3457381) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297257) (lf 128658162139236) (lf 136901614297257) (lf 136901614297257)) (lf 53332287348809) (lf 1135037413930598572)) (node (node (lf 15235080355) (lf 16643981317) (lf 15235080355) (lf 15235080355)) (lf 9371810785588483047582) (lf 53332555767885) (lf 16712114389))) (node (node (node (lf 368657) (lf 141304358904033) (lf 368657) (lf 368657)) (node (lf 7315234853) (lf 109961363914776) (lf 7315234853) (lf 7315234853)) (lf 128107668906181) (lf 1876069)) (node (node (lf 7822230220957885309060) (lf 3178801) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170901) (lf 138551351017536) (lf 12148170901) (lf 12148170901)) (lf 14295916739) (lf 1117020815994978472)) (node (node (lf 1302559) (lf 3539313) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 139654083887216) (lf 1466539) (lf 1466539)) (lf 119311441764553) (lf 132507192090799)) (node (node (lf 99517145063587) (lf 12885426183) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 139103053717661) (lf 843863))) (node (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 134705812644037)) (node (node (lf 1253401) (lf 3522881) (lf 1253401) (lf 1253401)) (node (lf 855785096552530070) (lf 125358553464916) (lf 855785096552530070) (lf 855785096552530070)) (lf 1531274456545656852) (lf 9224444023324234498218)) (node (node (lf 14966841503) (lf 3506557) (lf 14966841503) (lf 14966841503)) (lf 2072733) (lf 123709622395033) (lf 13577312605488510992432)) (node (node (lf 96218610196643) (lf 15704342535) (lf 96218610196643) (lf 96218610196643)) (lf 55531042021443) (lf 123710025195735) (lf 1153058410180968664)))) (node (node (node (node (lf 1597587) (lf 208915598770268) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 13422362641) (lf 128104447402149) (lf 128104447402149)) (lf 98530627489893313900199942) (lf 53332689952801)) (node (node (lf 12013707411) (lf 3260687) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 128654940913716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14027448523) (lf 62129454243913)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953443865) (lf 131956025983066) (lf 35737953443865) (lf 35737953443865)) (lf 118211661586583) (lf 139104396091627)) (node (node (lf 8265006124671624773776) (lf 14630469637) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 8191345281055680184474) (lf 2007267))) (node (node (node (lf 1237127) (lf 1153061709118554334) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 16107044881) (lf 11611234467) (lf 11611234467)) (lf 99135754527527676485877768) (lf 9445746397716005191888)) (node (node (lf 83417800140907063963435012) (lf 3195173) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 138550679928886) (lf 12282388643) (lf 12282388643)) (lf 62128917192781) (lf 132506789388489)) (node (node (lf 1946378261) (lf 3408231) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280857) (lf 139653278580836) (lf 136901614280857) (lf 136901614280857)) (lf 66526426882073) (lf 69826572574827)) (node (node (lf 1351717) (lf 17046683653) (lf 1351717) (lf 1351717)) (lf 1441187619047604256) (lf 68725987057693) (lf 16980549813))) (node (node (node (lf 1417361) (lf 141304224751841) (lf 1417361) (lf 1417361)) (node (lf 15906218155) (lf 123155503644696) (lf 15906218155) (lf 15906218155)) (lf 7969930299079227113608) (lf 1603340847951945796)) (node (node (lf 118207768879251) (lf 3391797) (lf 118207768879251) (lf 118207768879251)) (node (lf 16443187381) (lf 119860189937736) (lf 16443187381) (lf 16443187381)) (lf 14430134419) (lf 1630363545496281162)) (node (node (lf 4228112407) (lf 3424633) (lf 4228112407) (lf 4228112407)) (lf 12819259547) (lf 136904298930391) (lf 140203773485231)) (node (node (lf 125905692598437) (lf 14227767303) (lf 125905692598437) (lf 125905692598437)) (lf 14161584323) (lf 1135030266232471708) (lf 2039929))) (node (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 128656686538946) (lf 9003074085041039229124)) (node (node (lf 84628054252196339615170568) (lf 3375433) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 121510599237829) (lf 9224444022773874507946)) (node (node (lf 53330676293663) (lf 1106053) (lf 53330676293663) (lf 53330676293663)) (lf 16980123821) (lf 9150593986187843141784) (lf 132507192107241)) (node (node (lf 783718705347707014) (lf 16643981319) (lf 783718705347707014) (lf 783718705347707014)) (lf 55531042086981) (lf 140202833862871) (lf 1153058409375531192)))) (node (node (node (node (lf 172037) (lf 16980599005) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 14362001425) (lf 128104447402121) (lf 128104447402121)) (lf 118211393151171) (lf 12986944728738600517712)) (node (node (lf 14161207443) (lf 3162391) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (lf 13893198023) (lf 57731273269289)) (node (node (lf 1270031589472165906) (lf 3408225) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 106115288719541) (lf 125359358771296) (lf 106115288719541) (lf 106115288719541)) (lf 972895731106496662) (lf 139104127639725)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 140200686117023) (lf 9224371956382669815962) (lf 2056403))) (node (node (node (lf 40134926082057) (lf 1148555359906676926) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 16912449553) (lf 129204361715875) (lf 129204361715875)) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 117110136283283) (lf 3375401) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 117660629778496) (lf 1482805) (lf 1482805)) (lf 132505178595529) (lf 128108474212521)) (node (node (lf 1286299) (lf 3457387) (lf 1286299) (lf 1286299)) (node (lf 136901614182553) (lf 16912449638) (lf 136901614182553) (lf 136901614182553)) (lf 66526426865737) (lf 62129856897103)) (node (node (lf 29140078370853) (lf 10200743943) (lf 29140078370853) (lf 29140078370853)) (lf 17248559295) (lf 139103322218715) (lf 9298276040562678857908))) (node (node (node (lf 94568470151300) (lf 141303956250817) (lf 94568470151300) (lf 94568470151300)) (node (lf 1417381) (lf 131951596797976) (lf 1417381) (lf 1417381)) (lf 8560262142083443753096) (lf 13134568226422339960868)) (node (node (lf 100615985488019) (lf 3522869) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 128656283091016) (lf 1499191) (lf 1499191)) (lf 1744981) (lf 131407546245323)) (node (node (lf 10805829783) (lf 3539321) (lf 10805829783) (lf 10805829783)) (lf 1581237) (lf 136903762043033) (lf 1144046262788145326)) (node (node (lf 8412490009117514285188) (lf 14630469639) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15235342531) (lf 69825498701915) (lf 141303956283577))) (node (node (node (lf 139273) (lf 3514795) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 9003074083391570215076)) (node (node (lf 119307280507029) (lf 3490121) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524279136309) (lf 123159664394326) (lf 66524279136309) (lf 66524279136309)) (lf 121510330671253) (lf 62129722712109)) (node (node (lf 53330676293657) (lf 10201636888) (lf 53330676293657) (lf 53330676293657)) (lf 1135012671294636188) (lf 1558297154291458122) (lf 132507192074449)) (node (node (lf 1384489) (lf 17046683655) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 122610245099727) (lf 16980599003))))) (node (node (node (node (node (lf 1204357) (lf 16846250203) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 11275477032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8412670170696942895236) (lf 140202699579599)) (node (node (lf 1319057) (lf 3178765) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 109963242962996) (lf 35737416622121) (lf 35737416622121)) (lf 5436465227) (lf 13208364209916567142438)) (node (node (lf 101715631349897) (lf 3375445) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136281) (lf 136353804124246) (lf 66524279136281) (lf 66524279136281)) (lf 9003002017000365523092) (lf 62129722662989)) (node (node (lf 123708011454623) (lf 12214902838) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 122610379350219) (lf 9445818464107210014928))) (node (node (node (lf 1351813) (lf 2089087) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 15033573472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646665) (lf 141302345490653)) (node (node (lf 29138736029715) (lf 3522841) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 119858981978166) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16040845519) (lf 66527500738601)) (node (node (lf 10671579283) (lf 3539297) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 138553498501216) (lf 106115288719513) (lf 106115288719513)) (lf 48934106603593) (lf 1135039063399416036)) (node (node (lf 15235063971) (lf 15704563818) (lf 15235063971) (lf 15235063971)) (lf 17114325151) (lf 68725718605909) (lf 1126034062429536434))) (node (node (node (lf 7379382255801213173892) (lf 141304358969585) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 98966247473176) (lf 3020251173) (lf 3020251173)) (lf 128106595147913) (lf 15772442819)) (node (node (lf 6641530511650192507012) (lf 3522857) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347742228) (lf 128655746220096) (lf 169328347742228) (lf 169328347742228)) (lf 1080987069898670224) (lf 1117024664621449416)) (node (node (lf 1286293) (lf 3457393) (lf 1286293) (lf 1286293)) (node (lf 1564843) (lf 139653681234026) (lf 1564843) (lf 1564843)) (lf 66526963769369) (lf 110621361574202983892762670)) (node (node (lf 88255274378863047984037892) (lf 12080701492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17248559289) (lf 139103322218709) (lf 1040487))) (node (node (node (lf 1302673) (lf 9482761497348356702400) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 100066832859176) (lf 4228259887) (lf 4228259887)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 7896026202252887867526) (lf 3440961) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (lf 1531274456747122756) (lf 131407411765419)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 1482909) (lf 119311307448473) (lf 62129856716849)) (node (node (lf 56628540153895) (lf 15301927012) (lf 56628540153895) (lf 56628540153895)) (lf 46734143692867) (lf 52232909938767) (lf 141303956185273)))) (node (node (node (node (lf 1335431) (lf 208915598770268) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 12215001142) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56629748359235) (lf 9371954918370892693662)) (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 123157382692916) (lf 62125695672361) (lf 62125695672361)) (lf 7449731147) (lf 57731273498697)) (node (node (lf 7969822190145161576596) (lf 3490133) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638497305) (lf 125358956118106) (lf 31339638497305) (lf 31339638497305)) (lf 119311441748119) (lf 68726792429645)) (node (node (lf 123708011454617) (lf 14228168788) (lf 123708011454617) (lf 123708011454617)) (lf 12953575599) (lf 122610245066955) (lf 9445818464106941382832))) (node (node (node (lf 319495) (lf 141304358887615) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1187942) (lf 1400875) (lf 1400875)) (lf 99135754527527676485877828) (lf 141302345490593)) (node (node (lf 46731190542357) (lf 3211553) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 128655075131446) (lf 12148170915) (lf 12148170915)) (lf 62127843434569) (lf 62129453998121)) (node (node (lf 981871590655615122) (lf 3506533) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614297241) (lf 131956697071716) (lf 136901614297241) (lf 136901614297241)) (lf 66526963769431) (lf 1135039063399366828)) (node (node (lf 12013887651) (lf 16644087928) (lf 12013887651) (lf 12013887651)) (lf 1581121) (lf 68725987057749) (lf 16712114357))) (node (node (node (lf 630801) (lf 141304358904001) (lf 630801) (lf 630801)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 119310502109321) (lf 59930430971973)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 139650862661696) (lf 99517816152213) (lf 99517816152213)) (lf 14295916691) (lf 1117024664621220008)) (node (node (lf 2214846491) (lf 3162487) (lf 2214846491) (lf 2214846491)) (node (lf 1466523) (lf 138555109113976) (lf 1466523) (lf 1466523)) (lf 136903762043093) (lf 140203907735759)) (node (node (lf 125905424130211) (lf 12886007872) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 1008927827197329564) (lf 843831))) (node (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 48930482233353) (lf 3547567) (lf 48930482233353) (lf 48930482233353)) (node (lf 828762948696850582) (lf 14227914836) (lf 828762948696850582) (lf 828762948696850582)) (lf 12544200349672429617172) (lf 8781713157805590528170)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953493677) (lf 136904298930329) (lf 13577312605488510795824)) (node (node (lf 100616656707747) (lf 15704580202) (lf 100616656707747) (lf 100616656707747)) (lf 46734412161093) (lf 123710025195727) (lf 1153058410180968632)))) (node (node (node (node (lf 1597603) (lf 208915598770268) (lf 1597603) (lf 1597603)) (node (lf 101716705222823) (lf 13422960712) (lf 101716705222823) (lf 101716705222823)) (lf 113812943986883) (lf 53332555800609)) (node (node (lf 14161191059) (lf 3293455) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 131953475846196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027448519) (lf 62129454243881)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 136354072559706) (lf 66524816023593) (lf 66524816023593)) (lf 122609976533143) (lf 132507057873069)) (node (node (lf 8265006124671624741008) (lf 14630821978) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372703) (lf 9224371956933029675162) (lf 2007251))) (node (node (node (lf 1368199) (lf 1153061709118554302) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 16107315312) (lf 129204227498147) (lf 129204227498147)) (lf 99135754527527676485861384) (lf 8302034753247350751392)) (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 139650191573046) (lf 12282388627) (lf 12282388627)) (lf 62128917192777) (lf 132506789388457)) (node (node (lf 6241394717) (lf 3424615) (lf 6241394717) (lf 6241394717)) (node (lf 106115288604825) (lf 15704342630) (lf 106115288604825) (lf 106115288604825)) (lf 53332287332425) (lf 62129856929871)) (node (node (lf 29139809902627) (lf 17046741118) (lf 29139809902627) (lf 29139809902627)) (lf 11806208975238511067168) (lf 68725718556749) (lf 16443547861))) (node (node (node (lf 1286277) (lf 141304224751809) (lf 1286277) (lf 1286277)) (node (lf 11879686309) (lf 125354526933016) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 1603340847951945764)) (node (node (lf 100615985504407) (lf 3424565) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (lf 14698569923) (lf 1630363545496281130)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (lf 12819194011) (lf 123709622509721) (lf 1144046262788374734)) (node (node (lf 125906229469349) (lf 14228185172) (lf 125906229469349) (lf 125906229469349)) (lf 15235326147) (lf 1826911) (lf 1693419987324829752))) (node (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 11275124776) (lf 11745452199) (lf 11745452199)) (lf 128657491869899) (lf 9003074085041039229092)) (node (node (lf 84628054252200188107210760) (lf 3408201) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558581) (lf 138552693194836) (lf 35737953558581) (lf 35737953558581)) (lf 134705007239381) (lf 1941613)) (node (node (lf 35736342732825) (lf 1187845) (lf 35736342732825) (lf 35736342732825)) (lf 16980123805) (lf 9150593986187708924056) (lf 141303419363565)) (node (node (lf 819747502366670982) (lf 16644104312) (lf 819747502366670982) (lf 819747502366670982)) (lf 97926090784102505085681668) (lf 123710025162911) (lf 9445854496202495295672)))) (node (node (node (node (lf 303109) (lf 17249050869) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 14362484822) (lf 128105521160357) (lf 128105521160357)) (lf 927851487757353094) (lf 12986944728738600517664)) (node (node (lf 12013756563) (lf 3408153) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833321) (lf 105565330604086) (lf 132503030833321) (lf 132503030833321)) (lf 14966972619) (lf 66528037642341)) (node (node (lf 10671595675) (lf 3440993) (lf 10671595675) (lf 10671595675)) (node (lf 101717107974313) (lf 15033221216) (lf 101717107974313) (lf 101717107974313)) (lf 999917878962077846) (lf 139104396091621)) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (lf 12819292335) (lf 1810525) (lf 2056371))) (node (node (node (lf 79790579942186610048679940) (lf 141304359002361) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 16912621692) (lf 15772016811) (lf 15772016811)) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 99516339658901) (lf 3408169) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 119859653066816) (lf 31339638464533) (lf 31339638464533)) (lf 132506252353743) (lf 136905372803273)) (node (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (node (lf 7084382990303170461848) (lf 17046683750) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 48933972287513) (lf 62129856897071)) (node (node (lf 55528357437477) (lf 10201653272) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389089) (lf 123709890977949) (lf 1040505))) (node (node (node (lf 253969) (lf 141303956119745) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 136349643374616) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 130307766132963)) (node (node (lf 118209782145171) (lf 3424567) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579666835849238) (lf 131954818023496) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 51133264076869) (lf 131407546245291)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (lf 1581229) (lf 123709622493385) (lf 1144045712696787118)) (node (node (lf 8412526040113556504708) (lf 14630838362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161633475) (lf 53332690034719) (lf 136905641238745))) (node (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 9003074085041038983332)) (node (node (lf 101715631349911) (lf 3539273) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953558569) (lf 125358687682646) (lf 35737953558569) (lf 35737953558569)) (lf 9003002018649834406084) (lf 68726792478821)) (node (node (lf 87046200935750735069642768) (lf 11275378728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 1558297154291458074) (lf 132507192074417)) (node (node (lf 26940786663461) (lf 17046757502) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 140202699612375) (lf 2072827))))) (node (node (node (node (node (lf 1335429) (lf 2056427) (lf 1335429) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 12080021521) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1026937276495052932) (lf 140202699579551)) (node (node (lf 1450129) (lf 3195149) (lf 1450129) (lf 1450129)) (node (lf 62125695688745) (lf 116560312827956) (lf 62125695688745) (lf 62125695688745)) (lf 6376005711) (lf 1908841)) (node (node (lf 119309428072601) (lf 3391829) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953542185) (lf 138552827412566) (lf 35737953542185) (lf 35737953542185)) (lf 9003002018649834291348) (lf 62129722662957)) (node (node (lf 106113677893785) (lf 12885426181) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 138003676373211) (lf 9445818464107210014896))) (node (node (node (lf 1613957) (lf 1720444884026638398) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 15301640209) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 40136939708425) (lf 123710025179345)) (node (node (lf 46730922074131) (lf 3162395) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827363070096) (lf 123157516910646) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8781650092566125297862) (lf 57731139051561)) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184567) (lf 139653010145376) (lf 136902151184567) (lf 136902151184567)) (lf 66526426882133) (lf 1080994218402152620)) (node (node (lf 11476983971) (lf 16107044869) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 68725718605901) (lf 16980582645))) (node (node (node (lf 7379454313395251101828) (lf 141304358969569) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 100065759117336) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 15772442787)) (node (node (lf 7822122132367603810436) (lf 3162411) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387139475112755220) (lf 131954281152576) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14430150867) (lf 1117024664621449384)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (node (lf 1564827) (lf 136355548954736) (lf 1564827) (lf 1564827)) (lf 66526426767385) (lf 140203907735787)) (node (node (lf 88255274414894044026257412) (lf 12214255623) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9445602264933327044768) (lf 123709890928797) (lf 1040471))) (node (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 7896026205551489900678) (lf 3473729) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (lf 1531274456747122708) (lf 129207851638955)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (lf 2072757) (lf 136903762026649) (lf 62129454063665)) (node (node (lf 88858040197222780681601030) (lf 835591) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530236715075) (lf 69825364451415) (lf 141303956054201)))) (node (node (node (node (lf 1597575) (lf 25502392428) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 12885426193) (lf 97318121824421) (lf 97318121824421)) (lf 56630151028807) (lf 1843297)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 125356405981236) (lf 62126769446957) (lf 62126769446957)) (lf 6375989319) (lf 57731273498665)) (node (node (lf 7969822186296669536392) (lf 3539285) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279119913) (lf 14630568026) (lf 66524279119913) (lf 66524279119913)) (lf 122610110881943) (lf 68726792429613)) (node (node (lf 7084274890716363292816) (lf 14362001413) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953575583) (lf 122610245001371) (lf 9445818463007429755056))) (node (node (node (lf 581639) (lf 141304358756543) (lf 581639) (lf 581639)) (node (lf 1342097980676988962) (lf 15704342545) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 99135754491495030974873608) (lf 141302345474265)) (node (node (lf 46732801155093) (lf 3277089) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (lf 62128917192783) (lf 66527500509225)) (node (node (lf 1286173) (lf 3539301) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 136354743648356) (lf 136902151184565) (lf 136902151184565)) (lf 53332287348761) (lf 1957999)) (node (node (lf 15235113123) (lf 16912449541) (lf 15235113123) (lf 15235113123)) (lf 1441187619047669808) (lf 53332555767837) (lf 16980549861))) (node (node (node (lf 9887797121271134814212) (lf 141304358772929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 57731139018789)) (node (node (lf 84023517546408279781031942) (lf 3309873) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622757) (lf 116561655005256) (lf 12416622757) (lf 12416622757)) (lf 14698602707) (lf 1925227)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (node (lf 1400987) (lf 139654620758136) (lf 1400987) (lf 1400987)) (lf 119311441764505) (lf 140203907735727)) (node (node (lf 125905692565667) (lf 13422362631) (lf 125905692565667) (lf 125905692565667)) (lf 13356277955) (lf 1135030266232520860) (lf 712759))) (node (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 134706081079493)) (node (node (lf 84626873552489231146975240) (lf 3178821) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 855785096552431766) (lf 128657088397396) (lf 855785096552431766) (lf 855785096552431766)) (lf 119311307530437) (lf 9224444023324234301610)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (lf 12953493661) (lf 136903761928345) (lf 13577312605488242360368)) (node (node (lf 100617059377319) (lf 16107044871) (lf 100617059377319) (lf 100617059377319)) (lf 55530505183301) (lf 140202833862875) (lf 1153058410180837560)))) (node (node (node (node (lf 873787397950718084) (lf 208915598770268) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289447) (lf 14227767313) (lf 128104984289447) (lf 128104984289447)) (lf 118210990497987) (lf 53332555735073)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 14966989007) (lf 66527500755017)) (node (node (lf 50029859676187) (lf 3490139) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524816023577) (lf 138553095848026) (lf 66524816023577) (lf 66524816023577)) (lf 999917878962176198) (lf 139104127639781)) (node (node (lf 8265006124671490523280) (lf 15033171973) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117047) (lf 9224371956933029609626) (lf 2007219))) (node (node (node (lf 1630343) (lf 1153061709118423230) (lf 1630343) (lf 1630343)) (node (lf 15772000427) (lf 16643981329) (lf 15772000427) (lf 15772000427)) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 117108257235091) (lf 3211559) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466531) (lf 109964048269376) (lf 1466531) (lf 1466531)) (lf 101553310987325458780586000) (lf 136904835899593)) (node (node (lf 10805813403) (lf 3359083) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184553) (lf 16107044966) (lf 136902151184553) (lf 136902151184553)) (lf 66526963769429) (lf 62129856929839)) (node (node (lf 55528088969251) (lf 1187847) (lf 55528088969251) (lf 55528088969251)) (lf 1441187618644951072) (lf 68725718556701) (lf 16443547829))) (node (node (node (lf 1417349) (lf 141304224686305) (lf 1417349) (lf 1417349)) (node (lf 1450157) (lf 10201382936) (lf 1450157) (lf 1450157)) (lf 8560262138234951729288) (lf 1603338648727093284)) (node (node (lf 118208171548823) (lf 3473717) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148056213) (lf 125357748158536) (lf 12148056213) (lf 12148056213)) (lf 14698569875) (lf 1630362445917274154)) (node (node (lf 6375858207) (lf 3473785) (lf 6375858207) (lf 6375858207)) (lf 12013887643) (lf 136903762043081) (lf 1144046262788374702)) (node (node (lf 125906229502117) (lf 14362001415) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 53332690034775) (lf 141303956283625))) (node (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 128657491845314) (lf 8707908163813707907236)) (node (node (lf 84628054252200188107194376) (lf 3424585) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772813353) (lf 139652204838996) (lf 31339772813353) (lf 31339772813353)) (lf 121510599237781) (lf 62129722712165)) (node (node (lf 53328528777241) (lf 1187973) (lf 53328528777241) (lf 53328528777241)) (lf 16980025517) (lf 1794139) (lf 132507192107185)) (node (node (lf 819750800968704134) (lf 16912449543) (lf 819750800968704134) (lf 819750800968704134)) (lf 97926681079912863791333380) (lf 140202833862863) (lf 17114833147)))) (node (node (node (node (lf 565253) (lf 17249050845) (lf 565253) (lf 565253)) (node (lf 101716705222793) (lf 14630469649) (lf 101716705222793) (lf 101716705222793)) (lf 963880284776317062) (lf 12986944728738600452128)) (node (node (lf 14161240211) (lf 3424537) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 109963377180726) (lf 132504104607913) (lf 132504104607913)) (lf 16040714443) (lf 62129454227529)) (node (node (lf 120407194837147) (lf 3473761) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107974297) (lf 128657893703776) (lf 101717107974297) (lf 101717107974297)) (lf 999917328870719638) (lf 132507057823917)) (node (node (lf 11208532131) (lf 835589) (lf 11208532131) (lf 11208532131)) (lf 12819292319) (lf 53332555817045) (lf 1859795))) (node (node (node (lf 79791760605864921497911300) (lf 141304359002353) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15771984035) (lf 17046683665) (lf 15771984035) (lf 15771984035)) (lf 119311039013063) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3424553) (lf 117108525703317) (lf 117108525703317)) (node (lf 169328549208100) (lf 123158187999296) (lf 169328549208100) (lf 169328549208100)) (lf 132506252353737) (lf 136905372803241)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (node (lf 9150449853405433594024) (lf 131957099724906) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 66526426865689) (lf 69826572574799)) (node (node (lf 55528894308389) (lf 11274616839) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744825) (lf 139103053766869) (lf 991335))) (node (node (node (lf 385041) (lf 9482770506747171700928) (lf 385041) (lf 385041)) (node (lf 1941677) (lf 138548666662936) (lf 1941677) (lf 1941677)) (lf 58829979623499) (lf 128108474425541)) (node (node (lf 118209782210711) (lf 3277119) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 136352864600136) (lf 101717107957911) (lf 101717107957911)) (lf 51133264076821) (lf 130307900137643)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (lf 1581213) (lf 136904298930389) (lf 1974385)) (node (node (lf 8412526040113757855876) (lf 15033171975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235375299) (lf 53332690001999) (lf 136905641238713))) (node (node (node (lf 401425) (lf 3178761) (lf 401425) (lf 401425)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 7449944167)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (node (lf 35737953558553) (lf 14362132566) (lf 35737953558553) (lf 35737953558553)) (lf 8117540287063797563540) (lf 68726792478797)) (node (node (lf 123705863954589) (lf 12080021509) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211759) (lf 12765570287955624935450) (lf 141303419363537)) (node (node (lf 57727649128485) (lf 10200743953) (lf 57727649128485) (lf 57727649128485)) (lf 125908377215173) (lf 122610245099679) (lf 17114816747))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24244948ce1142a1a7c66c4ce18a4215bc5008cdf815e139a66ec6a319b30fc43294cc1947a14845188cc10fb228e466c8a1d0aa215542a48a151402286466e8a290dfa1a8c1f88653124e21d44a887d50f7a0c5c520884f142133763db8a09062202bc66e87d50f7a1aa4520884b146933763db8a0919b7254443a88d30581336666087d919af1f0451c4cc78dfa203a660ca3d0a4228c40438cc114721eac3d687dd0f5215a42b68a19141232845148a15140228d437e83f10d3e02bc434cbf10ca5219e43488669983330404480850c721f0450e85f3199d330651e80510b3a13d450c85d30c5e330451c8cc7142a154466ac7c11439334e43a896310292da65b4890899a31e3c51a4cc7998e1a5c5164ccf8f7a2902663ca31199e331c6688a28998301446604cd18a421ea43db8a39141220544b3887712121f042738a1d015e15545004ccf9462022404386f50df228d43c787dd199b28e4665c7bf1459332605782c0998f1bf41f88cc58ca6330e5b48928998313d450c85211462021c2ce87a70fba1ea43ec85d3147a28a465085690dfa28d450a869f197f0fc465ec65317de1392610c805099e308265dc1bf19722f8c32a4cb9815e06fc18682c291ff257447f4cb787a2101a65ac4c90b2932ce04c80e09963133c26385d0995f0c8c1744cad906620dc1cd8bac99572c6c2a98afc9953329c56a855315a1329e2ab856915f5325e64b8ca714d21a8456b4ca78d5a1a7c5394ca5810a022450e8a250aa618ea651cafd0d122bfa650c05301121cac3c74c9f95c61a9c5994c97992e2cb264ec98b0d36268264dc30d007603da64ccb090a9a2bda64bcadd0d4e29e264acc9515b21a9c53a4c958d1a1a3c534443f8a3210fc28f4c938b86016a648c3990e9e20e2647c3970fee20da646c79f0a0530062a78c0099171e3c1398784991321d448d861c990f07b417648f9928e23e2642c5f108321472641c6f50ce53206316811098ff175c30e4c7d84b6016a63dc22b04de089a63cc90d0cb221ec4964c778f5a0ccc3f64c7583c20bb262ac6870d6e3152639c747175531c64b3880c98df2f8c1634c3f866630fa636c2910419315662a899a98d718fc3d24c69900620da60ec875120e13a244bc01f00363072439c06310e6225a633c4b50c413196095859a986b133c61a4c47988e13b2631c90712ca246a630c3cf0839317e4b3881098bb17543104c5b86421fc262cc12b06b1231643e88c4917f255445f4c5797e22f1262ac01f003a195a5fdc39717f5314e1938c2698a32d9c46a4c4f96ce2422613c38b184d313661988bc989730dc44e4c4984f601da623c9090c46311643b891c98872434408887b12d531061908c3f8f5a1fba61ecc3711c530ee1af835d00b530e63d6832f0fdd30de4b288d2986b17ac28c4c3392ca249a390c72100b530c64ac88a39246228a617c6bd0fd530b643b8952914f25744534c2b8d862f92614c79b0a31309e15882ea984b0aa419082ea9847235c10488c190f22302610c5fb08da166a391c72300b5307e19b87ec983b16b42764c1b86460bba1b9c37506e530664088c1792a230564b28962982721d44b18810982321a4453811a981f154c42e87ea981b1eac2a687f0981715343f74c098f56301e2a687ea980b2124601c32f0fd93006263851a97ff155c3f54bfd8ff616525fdc2a906360baa5fcc4c70a920de62f9851886ef0ddc1bc805a97bb0cac5ee4bf788de166a46dc87d11b50dce1b9805a97eb21ec4864bf390aa1fba5f8c4e917df24ac4a3890a97db0b0c5f5c90d124623625f4c8f517cf25944834be58f5a0cc43f84be39716235a5f0c5fd0a3d2f7e2d0881097bb0ac41764bdb856a0acc00b48b9929e22e25ecc3270fd92f5e43a88d3058d2f465e888c097ab0c9c3f74bd387fe116a47dc87b11f52f4643c89570fa92f3e2b187ea91e3253c4784bcd898e152c28d4bcb85520c841764bc990b21faa498c96f12612f1e280814900b52f161f88656978705242e74bc1908e15b43f74bbf898e153428c4bbd84c608ba5ddc8ff12ba23ba5dcc675176f1c7c02d4bb5880219e25d6c4a317592ece11f86f297631bdc36a4baf8dfa1b4a49bc96112de24da5d6c27f00ed2eae422883297532c944cc8a2516e52e9e3988b1c974b24c44b788ba97470d1c2cb4ba18f460d342ca4b9f874a0e8c03b4b9d8f5e2e6e32187a497331d345cbc83f10652e56493896512a12e4e52980af15192db65b6800297230afc0d9867a971f0e94303883a8b97172c02d4b8d825616525c5c87912552e26290851716a52e1e33d86730d7207625bbc00303822dda5b9c36b16e52e1615b82b9002d2e0e1b5871a97031bac12f805a96ff09ec0d8488f911e221e027886d90da221a433c86700052df6322846f0de12dee3228647002d2de60018b77809e219c4ae888496eb20f441a4b7386d2016a38dc71b00b52dc6381880e96df0fc456a4415882a11a41f04b6d80c621ac4af888e96d7223c0314b69901a2d9e43b896696cb0f541e886e896c7036428d4b6185621e925afc041044d2d760e582d896b703042814b5986162a725abc2fb153a0c2c54042fb85f60c045414b558d3a2cbc59c8689168d1a7634e8b290d222cb234ec68b0d3a2cda5a9cb5316aa2b942968ae896ab14dc2938afa96a72bcc58285231645) (q (ReplayFast.packedGroup 6 0x36ce1a586f09b6321240438085072e0c9c1e34821904234ba6d7ca310e8e1e2a605c7ab181536b603289b901f2023c0704dab92da236c15f4da98eb61ba26d3c0c1022536962a18da2904320846bd4da382f6368630e8d91902231ae60a891a91a7021404180d910eb0cb408848219b22021404180510be617f42e788211a52283443a8a010a9e0364088832d199921d66948a0d199a28d43fb87b10be62894263806900ce20f42a68c410fde2824179832706562844502817b05220e8441a8759076e238c43a88d3057e06fc6354d9f896a150430d4d9d814636526cdc1bf057d365e1be876b0e5e20d2410c0510be617f42e78d911042365a6ccc0d91801208602885f30bfa20842e74d97907e35543fb87b10bfa131c044808700ce019402980510f1e1e2c4188a2d0f9a1efc5068a390d620ac43d28d6d025a0d640d782409b2b0f8c2814d93837e19526c8c0511a5e35ec2f985fd0b99363e2ad8a009b1b1b8c1ac4d8b8ab630fa6c4c7bd147131ae1588c6b1451361e37a86529b0b155c3f84d838a7235826c0c0af058535fe29a8d7d896a186a6bdca411af31f1451648dd92aa237249ac955126935de11f86f09aeb06fc15f8be31789138616184e10cad35ce06c8325022135c606c81109adf01444bb80d901ba031a0d1c05312ee068c0ec4d41810e02146a04d6d8022004c3244c89872220d2483cc89120d21ee30e892110f623a41db4c458112020c03489b912ee108c203845492a731144a94d6b8f5228a40df82c69ad306fc32b4d678d0e1ac45168a3503ca3596148820a9ac7139c486c90d10f623641604d6182f618726afc06500a2027c0964d5d80ca26e404d80e29ab7346c50e4d5980a225dc04a80c89a370e8468d4d5787be11c26aac089010e1d1c389878a9aa70aac3d2481b8dee206c51a4d3d85221daa66bca250b5a2032668c5ef0c7133061f884e498f3175c30d4c57869a1e9243cc32b05d9206e37e8cd110a228f22b5c64f14621484051881b140215ac51e8c791432315c2b78a1507e213a44858879125619645e286f70d0e28d44288cd098af28e4327881b140231e450c80a30a42335c50e8559142a1a8c1f88c568ad71bf42b58a1918f3159c2a78cd5147115ae2908c79147234f4512856b1982285269ec5211a7d31e62908d3d0ade289450a85ad07e231e42734d5186621fb26a7c17b18cd353623985909a9711cc2cd4d498fee20fc4114d3b8fee208a40dc81b1999330666e83f117e1206e07580a30c9e3304290805112ee345c50e854d1a1e286406580c70596004400980951a76192c51886f50dfa1bdc51e8a351a26206c475c6490f4921f643e88ea9a8f1d743c64d45907a350e3e38a409a830e441e34d3f8b5a2da42734d3d8a4215a42af8a1514320fc469dcbf10cb1349e40188349a0b2d9c663464f999628e40d98a31010e02140418d270c9e28446828a09037e281419b822b0fc60f1c51687c50f9a29041cb8a0c9a0b0cbc6828a1d0aa615346878a2514320dc451e8d378dfa16b46624b6796ce24a2682c087010a1f3c3e38a0d14820e5c42483c68c9f349c6658a390c9e21d44a08a311a0a34dc51a4d3982f60c4c1db4d378dee34c450a8a2d0f961cc450e85531a6b2894699c4b50ed134c62ab8d2f9a2e2872696c4b50ee134166938ccb1472193c43a88f5113a06cc66085211a2e28742a985570ab615346878a25142a280450c817b1a5a1afc3f48a05037e06f40db803b0626282421a8d0501ed34b66658a391a2e28742ad8a010aa628940bd854d1432155c50a8d0f1a4e193c43a88f5113a06cc66085211a5228346958a05037e06f40db803b0626282421a80f7064234162588d049a57021c041832b045534a63e68a2c9a4f332c51c8d17143a155c692ca150d1a28b2691c7c9141934860fe83ae9a3f0fbc3294d1d8b3a0f8c2824d05937225dc0518d1905b20f244b1c2ad055e005a327c64f140a06fc50489631a09334604480870dea1bdc6684d0594620d9c6824d1b8f9e283268cc9b712ea01e405380ad16f1345e3e58a2c9a2b0d6c5084d138112021c034806710a2208c3c587f70eb934461b38a3c8c9f193c5164d0f8aae153450a83f1143134363e48a409a1705d405580f090d7257c435488f911e018a683c0c105822822493c247076d193e518864f146a1bdc4934cef86c22842493c689124e06cc3298cfd07c633bc50a83f119ea2862677c089010e020c03480671372155c3618225045611541958cee8c9f06cc3278d070fce33f2684c17307020ed2683c087010608ac3f18cfc9a0b331c51e4cf1866208aa327c9070112021c3278cf10dea1e3c681c6bf19f9340605582c08c9f06cc290808701061a1c345868d0c9e08ac51c8a150662158c2b78a091432280467fc0af09d133c649381b30ca60f8c6788a1507e2286467a8cfd8f7e28e267dca1106e2282267cc367141133de1d0883499eb1534679c7cb143933c60448087010601a403389b90d82089422a822b0f7e28e4195855719df07e400a8422998333043d38ccc910b22140274ced837e2f12660ccc1143233ae3d58ccc9983338c6604ce9815e339e4088ce592ce21dc46a82c099c71ea46664ce18f862832660ccc1144a28f42d68a310112021c0298a290e561bf46658a390f5a1f743ec8a090f1e28d4406896710ee) (ReplayFast.packedGroup 6 0x2e7c7288033006a38aa72bc74f1cab0e8c41a4e519ca22e7a729c7f70c0a2e62728c9e90f9a2722727c2990e9e1e32726c023004e140a725c535198139262ab8c2e9c8f1ac433e4c4b98960b02722c4c70a9a140271fc8450f4e14242c58d490dea376c5148d5506c20d9c5088a091c7e1dcc3f687eb05e615342ad8d0f0c9e28645008659015e390e49788db058138fe6ed8a290112021c3fb8845106a1e341d086870d7e283450282f51c792e7e03b8b9f1c7d39061d48e3f8c0e20da71ec1bf1c6e364a71dc9f500ed38e60b3851e87bb16542cb83dd08e531366268208911b25744464e3797c60afa71ac3d108e538ce58a856315a538c601181450e4138be41d883307222192716c7c10b152fbe2728bef0cad38ae1588e2987420bc2713c59b1c4b0d4c3d24e238d120fc42168e2197d2139270fc83d1bd9387637e880c9c370a443b84e19942236c45204dbb8112020c20584111b75385e34486529c2b068c3d24e1385620bc2705cd170b15258e4bb89b912c52f4e2b18bd29c131c0c1f88d6b901a2e1662784e4921325544844b7b8ed2334c4a0492b8d3e2034494cb670ca91b964aa89288b1726e4032882119f6287437287fb199628e43d384cf12561e945c2851f0b16156c1588cb2925728744108ccb147233ec5c2858b0aae28542ad8a010a421b942df8a190b3a28b45bd8d6b0c8224aa5bdc82119f628742678b850a3e28b44bb89b916f603747004d6b899e1fec28f8a2d0aae28542ad8a010a4228643d38065137201a470480e11c1624ae5148d0f0d1a193c32b892b128e242c27680af19f12e1650e8ccb1472162c2ab89b900d22e141ed841c970b332c51c86e50f4e33ec3fd8a1d099e20843d28d6b19f6287426786e50ff6332c51c87a70f4a25dc4dc83d71709162e6658a390dca1e9c67d87fb143a133c41089771372145c6bd883d106e162c3d283531c262e122c5c0670dca332c51c8d7b107a33ec3fd8a1d1042133c3d38069137220cc28b87eb0f420f6c20e86bd0b161d64370859a913f255444f4e1387ae166a708c8490fdd35ae1a6859a8dcb1b946e04ca590b630e2372ca3d143a332c51c8cfb099e20842ce86e50c1e16e42a98ca51432146428b88d310ba03746b78a01142238443eb87ad141202bc184881112ce255446a82c71ad606cc6958a049c23284451e897713723844504832105520b643f888090f4a2dec1ed8661034a1922708c0af1ad30c2467346e5947a28746658a3919f6133c410805112ee16742e9854d0f562efc28b88d301ba38447098a4110021b940628503079e382c201843b1ad21fc2372cccb14721b946204e13947a20942a688d30f56133c0288977137201a46b487ef0fe2218435e841d18c20f6c28180c50552384a6b4ca2d0f5601444bb89b900d20c841958a09018a2814408850312ce0f8c630895517a624a4514868f1ad1384e40487a49c2336c46bd48f792aa23da707ca250b722862706c63f0ce5382e4bb89b9002e2f6c5cd4e098026025c6a54def8d161a5c5148a150a9637ba373c6e706b12f6e4bb89b917b5381e26787a49c0b0aa43db87a49c071c0c66c4dfd87e213b26e2c97713721edc4b187a499f72084044808500a233ec6e285cd0ba2207c31d4df18112020c4dc806908b2116c1fc84229b8b37c44108dfd1af229043fb8dc5106d38063e68a0c9bff379c4734dfd903e37c26bec52b1af937ee3448a2c9be333ac410808919f6021402885cf0c7637c451c8df9908e35ea6f8c821011233ec04280510b9e18ec3de8df0982f305c3ea4def8d0e1a5c6f743bb87760ba26fbc63f1beb201c3d24df38a8e1f526f8c6e514812f4e35b8bd29bdf28545e9c08901062f4a6f6c7f7106537ae41e8de98f8a29026f3c9471289379641e8d7a9bc714ac2088de1896a10b26efc06700d218fc3ac4ddd88e21bc26edc71d0112021c4288d5b8d621e3a68dc4c70a2d33ee41080511ab6183c3178d1b143a32942a48a390ba2167467d4dd992a21f5267dc555140233ec2a48a190a420d9c5048dd7815e358a68dcd431ab618bc02887c11472157c2e887f71042346c41b44d98022005426c48919122018a6eac133023533ee18b831119f5374e1d088369ab701442e685cf1042332c51c854d143a356c6a14dd18fd20f1a6adc7f7107a20dc2a68d5a9b9f0e4441b4dcd8f8e28724a9c17b0c3a254c3ea4c8f9086323a490c9231241372e6e38a310c7e28a46e4c703102d371e37c880c8dcb1b946e2c3a11b8334a45064dbf802604ac6a54dbb88a628526dcc6f70ca921de49b86d48b17162c0958dbf0f491b960298051103e1b9415882ab141a0dec4248dba8dcb207c401882100d2014c02886e506f6213442785d30b9e13246e046e5903e36e43178847109628e4401882100d2014441d88770ba21b940288dc690ef28f451c859d00a220444b38877125237146e3ccb119a9371603480670f4a36fc05d850307c61d6451a863f14522d546e1c7030ca536e640f8803104201a402885d30b9e13246dc88451b8320ec372c7a51b7e004c095859b06b21b942394dbf80d2019c4dc897716f61d626dccdb91b7b28346ddc7c3147136e6028881f0ba6173c2648803104220ec3d28ccd100601a403389b912ee211461287590dc62dec04b83589b6f021404183330ace369a6dac59d1021))) (q (ReplayFast.packedGroup 6 0x3bc60af81909ddf09e413e81b09ddb1a944a94eeb894212741f04ee9806e00cc28d4ee794b6295c72e8a4a9dcb05ec30f4ee394b6386c5214ee1963e16845884edf81c2146a76cced91dbb2d1437e8b329db71cc43694ed98ca62cca2b5c56b14513b5e37e86529d873b0c59f86fd16593b5659e8ed38f9a2ad2768c4a50c1601c43ad4ecf8c8e0ab43d24ecd80de01ac3064ecb89963b2632287a49d8f05a40714dbf9b7e3b1c2a0854714a53b1e56a8545149536fe5918a5d0a862b7a689cdbf1a252e9e5d38b1e808f020c0234ec59d8a299417f8a429d8b0c4c17e8a469d871be43818b2a9d832c6c2d08b0c9b7f36fc57d853314a53af600a81ad1d5b11c43794e9b8c8a191c00b4e458a06051c27e4e3d81ba0baa6dfc52d0a8a293a6cdc95f0a5a26c269fc3d11d59344e5918b050a5e29724eac1a113a927f6522832d150127e63448a7493eb2aa41968a5493e30b6412d81da93db100c27e49e9860e366a4f2c63f09920ff44f0c46f07c127763d5856313b31adc3f842538dd2094c37949d5849e07624e8c1bd0ca9251630f89450ee127363478e3c9393148c69f49c1908e3af24dec8091b7d26e67058d12802f26a400b49b1932227024cac98d137925de4c489b892df26144b74965936225924afc99912bd25764d6895c929f26d44a7494d934a253249ec98b1279248e4c08922923325ec48c49179342245a489c99d122524464be891091db2654476407792ee01da470c97711c100c60108030938b009474d497384da3912023c021008d010e0108042808b0084022403d80f600f201fc07b007d00f6014803c807f00a401f407792e601da007c00f00ed003600680768017002c03b401793e2005a4e0c9d9002d26f64ea80169373273400b496f9392005a4b2c9f9002d257e4f0801692bb27d400b494f93fa005a4a6c9ed002d24f64e880169247271400b4919937a005a48bc9e9002d244e4f280169223270400b48ed93ba005a470c9b9002d01b6036801680d701ac00b4037806e005a01ac035002d00c6018801680df01bc00b40338066005a001c8e10005018e48c806290e324f4438486f929e21ba45ac94f116922664a788989107253c44148b392be22ca3e8c95d0fa1231e4ae88c69137257444d48a592ca244a44ac96f1221224e47688a49113248c48b47d1929a1f42031c89500c521c64498062809f2224027400390e2000a437c86f00052ece3238807176539de4038e769aeb1a9c6ba492b8e0624aa65fc68d197d359e17e8d66970f1ea45c34e038d26380a6dfc4d71b7d32b601b8cac9a170c246854d138f4e344a650c08719413a7e19d8e9e928f1ae44a34e478f52391a729c3251ca53ae63478d929c7f1eb471f4c91909a324214ac07f052905f603e817c852701fc14941c7803a071a0e1c01d0385071600e81c4819f00ac06741e7805a079a0f4c02d03d1104e017841287ef007c1fb43f5803e0fd225bc081096d2e663fb8b98807b006401e403f803200fa059c01b01652e863ce8ba09d271adc7494e9b849e3a6a722c0871d71234e2ad88d298e71ffc6394d558f563912630c03718c132ce41f8d54977b00cc6594423806e108a20fc037083d108601b8420883b00dc20e4405804e1012023c031008d2e3e4018b8e8983022426044c581121312261c0890985031601180c4818f008c06340c980460322151c08705450a8604382a0854f021c153418f810a063a0cac0850329010e0188042832f02140cb404580620112121c243177906460428190975b00dc5d640e180660382071c03301c5039e01980e681cb00cc07241f7806a07da074c03301d1100601384008197008c06542a5810e0a920efc02503bd064e042819283eb00d40fa41f9806a07e20f9c03503e52df64028b7c880f009c2034403804e100a204c0270811077601281dc83b700940ed41d9804a076274ec0231d3939464048e50996f009c65b4ebf8d723a4275ec5530fde3aee3ca85169d7309341524eb782f60c241d84eb58292174a759c04102213ac623686f09d5f129424b878c8f0f1e1c24c878e9d5b1bcc37482370e593a1623684a6928f0cdc742493b928e24ea60fc791183d255615f88d592aa235249cc96512713aae38a805a911b22340314ea98be620da445c04f1232222a753c6f9101d3a962d08ae6928b25144a3891e9d4739ec3b4486b90d6000a750c5a11b8d21b6149804f10da233274fc6c30ade1fca74ec0910272032274dc1a103b919f62d0880c8cef19dc3c9867c9d331b0c2ab87f29d2f105c28d4e9583660afa749c5571d231ea43f84e8f882e145a746c5fd10753a261f1840b1d113a2e094816c9d1312a42294e878f521ae43f64e858f521fb2741c6c30fe53a0620d85169cff11ac1f04e7d8ed639ee4078e79982a250261dca19131a30ea73bc35902762e0273ac7ff0dd539ce40286ea9ce31a8469e4e6f9cde1f243e78b089cdf2a8c3e38ab49cdb2cf4735c7c715fd39a612f813b00b5399e0b3816b177d39962d988109cc703cc078817b14e200ec56a4e6184f209022e4c5c900b50eee1e283ba9cbf21143f54e5d896a1cc434986f90ed1396e29184e49cb30b640a280c69ca70e5406a82ea9ca3200c58c4bb5976a009c33c4e3f8d7e354265ec535197938ae0a485cc989300d46244b9f9ca6211471f87f71cae) (q (ReplayFast.packedGroup 6 0x428e3a7874d00ed42862a9885d1871427e06b8192998306fc66082c2a13b015c0108025044e08ac13782a4a1370cec3f75099908e425e4da90958f8a2682849cbbd00e61072848c291211f1ce473e508d804600847cb50778012001c00289170012001c00287cd20ed422e160908991aa4182843c9b5210b1f1448b5083837e1a84148904911ca0eba4c2c7cd13094206089810f02b6064a83fc02700423f4622b8fd108b5241e0bd890719bd41f61f8907b837e2fba83cc391109220da83bc2b112dd41d63e58916a0e71b0c3f850718dea1c0c33d899ca0df12742cc506d82be064a835c549201541a638c805aa0cf016439550658d7a116a1ecc3d9092a108a63ec8230cea052463e505984b64162831c1230b3141864b3880ea0bf12fc22c505d879e108a82dc4bf0c79416609d837aa0af09441ac50558f56141a829c7b703aa19d2828c2910d561dba827c1bf20914136738904b98662502824c6e50ca9411e23c83f4a08b2894006800b12bd2dde0dc8b76a0870ea4071470f8e1e203a820c32105d140fe3818e7a995b32b428b503d90923d8281dc84f1d5140e60b080e082af055c5b540a5814a0b024aac30912a940de42d8f9ea06b00340078032831b063408950338046009c28350318a3640be2508c609f3b157c7ce502d810201ec21a8a12a057023c062502990ba3c82813c7ab0f522baa811ca0f144e408c505502590ba2f52811c85d0f522f52810c961112a15ea664c3091991407e09f80c4a03b140c80dc43b20330f3c2015017899216e428050158d4206fc6dc50138bea17c47b45011805200b44f181bf0411403e7be81bf144d401e31f8717004a009c33d48219042401a806c023004e26342e285069043021404488210c79402e26385009ae706342aa8d72a01325043b45007810a022431d50058dee194a801c30f060e2b22800c55d0b7213247ca4fb785663eda0b8c4b50a863d5c25886210b6605c27ffc28d0ee13ff6385880e9ff70f8c72d4ff998d620327fbc3ff0f6a19ca7fac31302f60ed27f9c5591e953fc61e884029fdf31ac30f4c8d8f52158c35b83ff191a19e27f6c4110859220e441804e9fd7186c0a886229ef706cc7bd4fe9898e152c27e48af915e05f27f3c56f13b13f963d486750cf63f8e35b84009fc30c346644fdf8a421fc27eec3ff0a053f6e146870b0ed53f6634387f09faf020477f4fd58ab63a424ecc7a913b13f4e25a87390ed121d606c855b10e905c60b8888e9fa312542624fcf8ac63e527e6c54d09921eac6aa84fd1f6a0f3c65a8593100a126c2394fbb9f7616427e5c7110ce53f267c683e89f8f135c15a87a49f8b12843054fc38a5612d46be81350c413f061598fbf8c8e1e927dec03b08613eee0b28598915f21c4457447d8c4211f430e4fb99e96295a7dbc1f105d13ed609c809101893c9e01780291e4e273a5f5cbeb16d5274638789d09f670f942724fb19412002c007800d12453a962d68ea49f5f0ffc7d6c4c70a053cae3d58f2a9f5700ec07a4fa98d1e195a7d3c00d12213e96006895c9f4725ac490861c896316c42584fa196ce203a7cfc7a90d622f627cec3270f561fba7cdc0a31aa93e661ff86769f2f03640874f958f6a0ffc27e4f93836a2de27c8c3fd09f93e3e267855b1e953e3605484e69f033e047b043e9911a0fa45b54f8b952a1ce45484f8987e210c21f4c88507d221aa7c3cb210e662c7a7c2cbeb1ea9330646c88a317ea235c47c80af0a7200ec1f88cc11936185c21a4f838c7e19d27c0c3390ab61e5c3ca8e5301b2146417582ed0bf60e4c00681f29ee715bc7b94f7f8ab63ca27bec07b00fe08321f4c3e909c93dee1f1867a9ef3283450088d314393dde1f8865a9eeb1ce45614f738d6e1faa7b0c3391ec13dc62ab845a9edf1dac3b482871dfd3db635887ec987b02bc75b8c3d05813dae05882c09ed3003c00580349ecf00ec21a4e698ff6208c73485949ecb127471a4f6384b607627b0c55b0fdd3d7e3588b1d0e722c825f5c5af0b56221a276cbeb09d93d760578bed1ea93d6e6bf8a5a9eb314d455b4f57896a150c30d4f558a72337a7a9ca2b13ce223a7a8c4a11ca6182a7a7cc33186e195c6ce82c29e9b131c2a78f4b81b21462258c4b10c353d260d986749e8f19e4339825d03b13d1614883ae9e87036417541e9841a082c0cd81e89e830a4469c4f3f967e12d456d4f3d893e11c279ac6b11e6a12d459b4f3b98c6139279ccf3915d2149456a4f398a4614ac5674f378d6219d279ac6b715b11fd619c87f4913322644544f33852234b2798c4cb07fa0f82797c2870edd3cb634386549e57159c794c32d0fdd3c863d585671e413c9e25a84329e4b020403e86209e472c6c57e85d716192886510800f001600344764f2186721fba78fc7c715113c7659987c715f93c6e19687ec9e330acc0f94f178b560fcc2724f159516175c5444f1395d22b9c2eb8ae49e23242448a4f0f9e1e0c541858a629e1f299c1878a828bcf3c3c7888b0b0bce2bea788c5db0bc22be2787cb271612175c58c4f0d8a060f3c28d4f0b9646168458a4f098c0a181c0074f07892e128422c4f059dd20f6c28d4f0394ce1a845634f01847e39da77fc4b3095e223a77ec44708961e2277dc95d0f8625ba77ccaad0dfa2aa277bc16502593bd618c803b04193bce59385a11631) (ReplayFast.packedGroup 6 0x211c4c290770742200c69382e9106e09f48534217a01a25ec02b8216a01b42544da860f000e0014004912912462614806898d004a41dc075911705d643ac4b287a7107a1fdc89b87ef106e143c2b851378f4e1fdc3f785571d8e20da896c87d1d6d015602a802300424202806d00d1f5a085a882c3a11a4d421e3d5855f108e1fba806c009000a001c80650078fee20fc41b4c1f909241c24e0c7ab130a2f5442a903280ef1eac4c280550046008479585670226043c864815b0c6240cc42a819280af015c4c240258012001c0028025210d015e2ad908c804b001c002800905e6447c4d69129124601dc4c48307061225f44bd89171382261402a802300420ea401282e7021244b4087402580ae00840128223044e1afc80349c1930a41dc17580d91f3d01de179911f135a261483b839705d601dc06c8217a20a264203bc98505e641dc1cb82e905d621240038005001244a4491805512320c344be81ef183e085c1e3815b01c6064403b86051382128c41c5135800e44c2899c3f10b5a1392896c56d0325307e0048005000e245c60f8f9ea2571e4441b4c1f930a0bcc83b82e903de0bac0038005001244a449180d901be246403b83090c0a25dc4248c1f106d44a683b8023004a1eb416c511b81b2155428d50b78b221294374507f8ea2180441d40ff8012001c00280ff0f52403688f895ca00f09c41524eaf8742398e41d8779106d39361929114986b03642aa8c3496eb063c31d40ff804e009488f89ad1d5e03fc4d4871d1c8d03fe0038005001203fc48b8985074241c24c5c27b03e503fe07f89890ebe3abc80389a5223e26b44c280270012001c0028025122e1cc44c586770cf21bd43cc879f1c9a2dd4195909c96eb00240028007122e07cc13e87c516ea26d2726c75f000e0014004912d1246261483b82e905e20bcc196832b019a246448882910d2a1dac4a1889f201a1fac7268853131a266483f8539015e398a806c009000e0014290900d007624f42b48563133226340bd80af01e1403607980f5015e05ec806899893173abc80389a50012001400389170e6203fc4c4911f135a44b4491898520ee1a1c35c86b71222262c1488307223607cc17482f10fd20cb43f28919007642dc06f8f9ea16f002400280071232033402a80e3031e3eb44c6853d015e03cc44e88a117ce379c3b784a9216d446e4c48007000a00248968923060e0a444c586870e621d7c4c2907700aa01d403884c322360ba417887e9065a1f94066891901c6063c01d8fad131a14f405780f3113a22845f38de70ede42de25a8999216e18f288dc27d22361f144da91278fee20d288dc83d20e31f144da4f9f8f96264207fceaf130a447c4d6907700aa001c002832710aa0ba41758e870fde07cc038826f078e03fc071855303213abe00380050012421c4c2911f135a015c013802520e226a44228f9f0d621fb433c832b0f32446c1d383a9054201dc8518eaf175541c688b8009000a001c88f89ad0ebe44a448b8687224e24444b29071130a41dc0138025225619ec3cc863f134a1cc48978977064e21241748835226309f40f9512f852239f2896c98520ee008c012832105b144ae8949127130a41dc02b80050cba1ca43ff87a522560ba4178832d0fca20dc2888ec6a2571ffc004800703e601d413e827510764474379512980ae009c01286770cf218fc3945127930a0cac74386b910924272892c3af2247203c890cc1511c5447e3df89a0a23b163423848df819a309a1c4c8df0711446e3cc898520ee001c41a883721461d3c0b4911983e60bc288bc3a11309444e4269112a22b03646135113872e20d286ac5210012001c00289911b3614cc86a897aa223200c83b80550b9e1624301860121de01da838c009000e001437c870320e2253431f899ca14f17dc853510f8d621faa886c5a51021442e2d284e6a2130a44883c4b50edd44160048007000a41d2881c1bb057d44066908916a1ff015401180210a9e131c87ec10b20da146287dc5ad102143e611e83589a431efc4ae48dd910600f216ec2f512ce25b446a88dd10fa0afc69082dca1ef304c47150f584ea1baa879c23d0de543c613f83aaa1df08f41d183589f2706ec7c950ab804e008436090aaa1db175441950c9804e008c86450eb815e16b429c8d62a1d309e41ac4fad8a9a3eb2873c6bf067924360578529121a337a872c7ef0fd61ae419e50e387e213a27d6c02700461eac7d650e185ea33a2869c009000e00146fe893d1b9226a435e90d29bfb14f46fe4cc1815e3302819c055004e008c28190330992173a86fc7a90d6e43762b487eaa1b7216c35e87f2a1b306fc86bc6a71789435619a818ca1a7009c01084bf0aa2116a868c4c90a09433e31180f7096a00fa64ec02700421a1c8558c9ca19b131c726500d8f4e00240038005132a157c80650cb8b6a2032864d0330f2a13fa0c6c02300420632863c56d031911961e68464877b0ef431b50c58f3620ca861c803107543061cd884f0bf220da85fc7cd122d42f642488031b9d26160048007000a261448b50bb86fa42e62ea883aa16f16742734ded908237b2856c7a3215942d614184a90ee142ce2f78836a163175c6be50af83de0e4c17750ad8aaa1462838c027004a41c2431c36110c542ae25f845aa15317dc5cc50a78bf201da852d08d1361)))) (q (q (ReplayFast.packedGroup 6 0x14a466f50338f421e641ac813b1ded336637b8cd8a01b131c80650138f8a2aaa093c4d70bfe049c2ca500d8f56153427e4fad8292016a7cecf9706d217227cbc7fd10460dac3904f858dca195a68fc4bf0aba18ca386c70d1a3d3da61cd88369e0b0e6441a4f01941a0034005800f12dd3ba6320864312dd3b362dc906a9d57007c00e865a9cef02ec061812c9cd313248378cb49cb3026c7634d9b94020034007800b123134d60bc85af0c390f6622d83d908ad34860a280c499a31f2c5444c9d8e622a4a649c8371d8e0bc2637c44b080106a60f086b9145228b43618a150d7e28d43f487e30fba1a1c029872718de1f743f186bf00a61ae4393872d0ff2019c0348e1f106a0e840fc80150352191c0d386f3223a1e92637c6f50ffe1cbc36c8c6e98fb1f343e58a0d143a3dfc154854d0f4a0b6404a899098df31bc34284110f9a287450683a1056220dc28587a498df24cc49a8c331286194c1f88a19210e34d260fc087010608943f48222978f0ec41db826517730a3c4474bb78ec60eda002c00520252e1e00290348e4700143914b83800a41a25c0c00518f92dde0028bc696e7001473449c1800a3da24dac0051e0101b6002806c935b0014766406b800a01aa019c005006501be002806e806b001401a49a9800a3ba201bc005006d26960028f048b9700142e549a1800a2eda2e4c0050b9126760028e76933300147554991800a3962390c0050e4126360028c92931300145dc4985800a2e1a02dc00500b526060028b808e37001438d4881800a2e0a01fc0af02f641c407b8f85110200fa4bec089010a33424bdc2f7139914ce2b280c489bb15940854157800a1e8c0ab437790fa0eda1b9c00506e5085e12b82a4831b00145b941578a9a3ba207fc00506ed03b6381865480ef050c0c84063890e055a02bc0631192090a013c739122d00961f983eb16ed008e35e90dc804302bc85140098d7e1fca003c397207500164c28009000e001401285210042260410b8321063e257448c853f0a6626544d887b92199008601285210012001c002802705e600844d6802312f601dc4c680ed01fe24f44cc818d13120c1c4be90ab0d864272011c023132200844d689850012001c00283090a5214bc4bb89951332015642e8f9c804700844d682f30a42002400380051f5a015c4c6891901da03fc1868309127a26644be897710ba3a0a010c2f30a42261401180210012001c002830b061e0c444bb897d12f63e5c86a40279342002400380051a4201540128521130a0024003800501fe2664013897d0656245c076893d21561b0c84e8c1f0fe503fe4c28009000e001429c852312f626c41968056804f009c80640ed8a4226140048007000a14f429290a512f5009e07f899d037e015401289850012001c002832d064e24644c4853d0a5202bc49e89b1122e44ec3478027117a238c6378fa909ba0b1c46c88d517ea259c869896510a6392400b8291041a03b41db405581fe26740128521130a00240038005132a43242ce805512ca27044d2880d12ce447c4d689b50656244482786a1193a26a24dac7ab21321fba4d2c005000e0024012899500aa259489e894d0a4243244d2913f1369270602a8521130a00240038005133240cc3d5895d1b3615144bd908d01b20c9487f40558a4243240048007000a1ec42e290cd1b3626444e08055135926964d280ff133a202c38189a90e8e26141d08d271076212c88849c18a42002400380051b3627044d6513f8012001c00287bd0f8e26b47d689b080ab14844c289990a5e25ec1968054a27b148486480ff133a26140048007000a1bf437b896513521ec42e290cd133226446cd852f135a25ec4288f28896f0a447388e1b1a72122425b5137907e20d2012c025134144d60b080e2a2331a8482750d98f621e92851c3f117e2436283bc7a70fd500960028009000e261410b802506563482838c1c1058d3ef620e851e9f3f25544b34025804a3e7a476c68f08220fc47de402781fe26740df868f004e00840048007000a1e9c3f08965058e235c5c58eb9178a1c0c49e89a9097e4192012d07111da20244c280ff133a0024003800512221a3c89b8989004a41dc1d085fd223220dc41d872f214644d400b82f101b2246489f8999227a009407f899d0012001c00288e511ce30b46f387d51ce226b4381883d12c944fe0048007000a211c690513d8012001c002891102f634e41d8829106fa26a488c90a31075103601d840ca27703fc4ce8bd7837e2f5a476c0050012001c10b898511da44ec89e8980a27700240038005122203fc4ce913b17c63ae2476c0050012001c47680ff133a24443478217004a261437a913f124644ec46c8c3717ea25443ea89ad065a3eb448c898d015e442c27389650b3a167c3fe87a71046214c4cc513f800a00240038217130a44f61908d20a277002400380051222085c01280ff133a26140df913d065a3eb489d8918a233261483b800700e2037c88c513d8012001c0028d20a27736044c6513981be0bc24d2c0ff133a002400380050ffe1fdc4d286fd12c944de0048007000a085c4c283271a4144a605582c6a1eb07cc13e90f4a11b42344c251178b5a3822853c15b078d42362a7908ca12f1c0c66e4c75819a31d284ac17b01e110362068430842f002400380052202085c4cc900da12e) (q (ReplayFast.packedGroup 6 0x153450c497d945a317425b481b945a12dc40d8c5d1449240e2d2880c90371b64514863f0d62206c37a8ddb147a19040348425083a12dc290879f0f26345c50e854d0ab6286450085ad101a259c4b5889f124235e4520884521a61fb450882f302f643ac30e8a090baa38fc28f8a05019a3eaa40dc089010e019c03487890f1e21143ae46d98db212dc395ccf514591b6636c8a350c9612dc0448083143245143958a150aae1af4622472b945a1b6451a84b7103628c468b8a1d0aa6289439589b9147a23b637e8dae8e5728b436c8a350c96014c3958b9f1bd1206e36c8a3510361afc50284b70fc60fc451689030a420224043897d0f161bd43898653147a24b46d788fb144a154c2b68a1d11da280262ec55319e5206e5168cf3145a1b6451a84b70112021c2a98a25103625f43c486f50e2636bc51e497d945a1b6451a87471bd1206e25b8553144a28b436c8a350112021c03380691462206c6d78a3d10a22e7c6a34903896e240c2b18d2492071a1c32584b70112020c8a28a2d0d1a28542ab8c448db337ec3af864b096e382c3cf87930db2282462e8a2d19f228f438187c51482334c88e8903143214142b580bb0c8e191447049038ebe317467c8a3d0e0628b43e28a4119a6285425b85211c16019c0328069120636bc65f8a250b4a25f45104cd3943a192c25b80890106158c8a28cd3188b31141ed845499a712dc2b18a190ad228942d6856f14021484705879f0f32019c03280690fc6334c68885d50bae20cc51087590dc21642688c91b0f9e1874506817b227d33e636c8cf898bb28b425b8557142a154c51284b50a9a28642ad8a010db2282429087991a6224b44908d11120636bc4108a3d0e5e1ce41b88a41142220cc0bd8c5c9a231c0c6884d31896e153450c8557142a1b645048e031a211b6632584b71c161e643c980870106014c15d86d91a62191c6978a2d03ba155c2a68d0f142a286432986571c061bd40df8a3d140a208c3f387e3045534c6518864f1b711b6625b86d91a62285236cce0b096e192c36c8e19143224b447d852107e2390c500855b0ada287451284b5085a10445164e439c1612dc32586d91c3228641f8892d17ea148467f4e198f3e1e4c89d46d9925a2fd425b8a2d19ea014415d86d9142a028c29090e314311b662b78563019512de3cf87931c1612dc50c84fd07aa45045148e19146a140405183e30db2019c0328069145a1a248a3864711c202dc05d8a011f6237a4424883d142228f418487031c86194a8a3d1411452386451a8a2d0d121e7c3c98e0b096e286427e83e30db228c43e28a41107a28f476b9143971625a45b851418f3e1e4c70584b7143213f41ea850100d2190c7e78a2d083a2384047851b19e538663cf87931c1612dc50c84fd0db20224043806700d2211470c8a290c7e197c33191409c331e4c3cf8e0b096e286427e83d50c96100c35e86d9108a214442d85010112021c033805300d2386447086470e5645063ae87889c33014c02880bb06f537ae89083b0896f1b643cf8089010601a426d8deb1452451425b8a3510a2211442c9065147a29045128a150b5a14d451687cb197e287437e8a310c8e1914470841d0a36037469144b79bd628a436c9143096e28544818a2c926716b46e34903a2821a7c6d78821147a1ce441e8a40896f450c26d8deb228a1b640448083084a116c22986870fca1b0c20583db140a28b46bc8a41109220f44238a11147a28942d68cd311c624cc4a08e191c361cc42598a310c8e2384661808b140a28a43d08793136e25d432a86531d7206dc1f58a0910de27c448180b5096e28028a2c3d5080d336634f8cd8a28737ac51486d90e06379451e4deb945a1b646f58a35108a37a26f5ca2d0db237ac8a0ca25108e37a289ec12b0b3137ae31f8a31227a28f437c87930db237ac3f88a2d0e62190c04480870106019c2d691111b8e28544b3896908b6116449a8de70cca102c70c8a05065607e41124e198d2a1a143b581e50f8a0a4470c8a0ca27f36c4508513d9bca1b626f5ca2d227a37ac51e513d8d72281435b8a150d0e28b431f8a310e621be48888a2510ba44bc50851119cba16b46e5c941182a371a410c4b507e21da482586528db335ec4108a250f261fac705879f0db228d435886bd145a28a450a911d09fa28646e58a3d173e33ca6e5c7271b5f16b429a8cbe8e4f022404386f50dfa36ba36cc6d9147a1d7c3c987ef0f32019c032805300a201a439388351bbe28b451487031b963ec41bd8db1066e28344bd8a049b9728b461ec3211c011c9e51e8821144a1e4c3f78e0b0f3e014c028837d077228441bd833106660b445028a010a020a4450c8ff50b5a238c60a8dca8db30d9c3c98e0b0f321fbc41180530ebe1fac32e87270db220d41dc8a1106fa28a437a8821144a0bcc3cf806700ca01a47d89083140a0cec3618a01223a30f4888513b8ac64474282511f973e34ba88ec3d50805444627e8a18a1ff154c41050d586c228f2869ca2d1b623802866c7b901821402864c45920ba116a855c42307b60f5c37450a58d7e427619587eca1331bdc369508d85da262c1754d77900e35da49fc93f05b141c61b1836500b541be3db82ad0c860b6433a893f828a097c02d487390e624fa5bfc6470db609745bf899ca0d30adc15c896ea06b0e8c3a9883a99bf) (ReplayFast.packedGroup 6 0x28b46bc8a41036e20f467e41b7813a2e2c4b48a2d1af2290451e87bf14722114707409d9af2290461e809d145a06dc51a8c7d147a35e452087271e5a274204ecc3d036e28d45168d791482019c0328069013a284442689d107d63ec40df8d0314090fae68a809d9af2290451681b7146a2de461e8a3d0ad631146fc8a2502f6307c3a387ff01d60ee403c806700ca25d40348ca10f4a0aac7d881bf038206e41848cb319a616742d885b3110e233413288e511c6235460a83eb079202742ca897d1a5d334e6fc8a250e8e1ffc40b896b12da248443e83b106fa20ec41a85d50bfa2114689861c996737e4512806700ca01a45108cfb0b42203c845896b12da028c490887d0a020ec4290837d21721872650ca2d036e28d46bc8a41187a28f463e8726983f33ac5bc426587620edc13282948c9f1d1c3ff884d191115ae5bc8a2d0c9e382c2b587ab19f915ae61e8a3d14621bf45bc81b7146a192c044808300d215ac50a9187194227443438c1f0ca532860db8a35145a35e45208c7d908a33f22b5cc3d147a28c437e864b16f215ac5164c3d96f206dc51a8a2d1af229043258e0b0fee32cc41f87b110461bd461e8a150ad71a3432983e30ad631162638cf2987b35e4520883f0fee382c3d888230dea32cc5168c3d0c9e158c51c868b0ca930f661e8d79148220fc3fb8e0b0f62208c37a8a2d0112020c72f845b1be228e41f18def0ca530f63258e0b1af2290465987b1230e20fc3fb88230dea022404180690d0e1954329864f183f0f8c669845296f306dc51a8b79145a33f46bc911f14812de650c81b7146a35e45208a3d199a211439389d10d0e1af4622865293a335e4520864b0112021c3c68747194106de4e88ceb036d27460db917d147a28b434480ed03661c0c6fc8a25010e020c033806500d228646d78a1516f233343d687e113a23ec41158eb914092de66fc8a2522fa28f451686890e0636bc50a8653036e0f8c07680890106116c67e89d180ce019403486c30f5a34c450241b79af2290440181b692c71b0c22d41b79bf228b4344917d147a1c0c0768653036e1d7c4e8886519e6382c1f181b3145a03ac6fc8a25077202240418d0f201a28646d78a1508a6116c20b87e50d8628140df8a0912c61e94269899093a306dc5168d791482212467e41b7945a33f4516917d147a1c0c344865301da06cc075806700ca01a470581b71f623ae45028c1f232a464c3f743eb9bf228944db807912ea0c240528e6516f106de516917d147a1c0c344865301da06cc63e8a0513a206dc61e875f0c9637e451287ed0fde1b24290856314320fcc1f585ad1a32139c6278dc898fb0ee41988c7d0fdd45f651686891af2290470587f7199628e43d3883d10460d9c37a8a2d01d635e4520806700ca01a47d88eb90caa194c50281b32322465460fc64b010e020c0288225183e1b0c50a83f1143241548be80c4a32b28b410c87eb2327343c6795191810e020c3f687ef0352088a8c6c0112319463e41e87a70fee03ac1dc82f30fda1fbc8c78a1106120c4c17f8a09140a28340d48bcb05521e942868d5ca31f019c03280691b620dc450682f91f6146360cf8990a317134c26888e0a3130054203518789960fe42b5c4fd0ad614128c2c3f10b5a12da439c19b0ca91d1643987449a7728f43d38d3aa3070e5c657518187420ba21bbc377129541563d590550a02132c201517f9e4230e4062517d802613344f6517b802603128bccbd51ec203828bbc30d1ef145d63f382ea9ff33fe430e517384920eda8b8c48308fe188a7a7c4c70a9a3d3a8b7c30921d5357e15880650f36132426684cb1abe23841ac81a705d20bc419680e2a2db0aa4820516b8ffa2d828b4c4cf16c1459e8b187a4a2cb0d5c3d2516389ae1354470516187ae10728afc4d30f491c4e3898822a2bb07e41114d078146341a8adc5790da5456637c912ea2af01a426484cd099611c45d988e09a7f0ff469f51558eb639ca8a9c5b7102116d62da83ed09c94546042808300a2044c088808f0191453e19687f097730a245dc514d8e160a3c3b5514b86fa0eba78cc2eb1e320bba8a4c6f50dd1451e1cb88369bf3345c6fc51459212259c8865141834e0d6289fc4d50f4943fe7fe8886a1c7135c09588090b293fa63568c6d80760c4c6364fab87c619ca6fcca1d199637e451c4d238642348a641c3e31905390e0578e3f90223866627910a9bf337e487f4e0f96e228d26fdc3b91aa5027604e8ddf856e23826e5c48709221da26dcc46f0b21365e1488d8f9b2e0eba6a3c291076d34c60df8fb09a4b0b6404789909a230f6c20e4cf987b6108a67ac2f104320baa669cfe90845185e30b83b68a4f33ec2c5852d0a4e383a62ec6fd0ca931161f88a14973f305488649b98e0628d24bec06700ca01a42fe85f31442168451243b98772333225bc70319890ee651683b9142a12dc2ab8cf2903721f47a046d98df235aa1dcc0690db228a431f864108e628c45168e0b0f3e1e640338065103628d46ef897d144a35e452083b90baa387c2c88a3d144239742d08dca877335e4520881b146a25f451284b50db228a4516863f14621cc43498ddf096e148470587990f2626e451e883d104620d437a865d0ed21fb44a483b9124228443e58621143a05ec6c749b9896a148472e894912421f2c30d8a1d0b5a))) (q (ReplayFast.packedGroup 6 0x16ac27887b5077201440628d7b099a024c16145ab807a28a41bbc6b90f6a0dda278c03d14521ae4043808309e1144e15c8dde89e3075467843778ace0b5e19d87f08587200c3d2409d940a0274516803d14521a6434d8a3917a6285204ec09d147200f451487b505860ddc15882d686ef131c66a42d794720ee43d28803199d0b2e1588df6858736f404ec72b007a28a450287b5058628b404e8a350d621fc204ecdf9144a00f45148bd3142a027450085430076382c25a817111ee3d9c21983e31b76403450e41719bf2289425a891d1286386c696876914220a1c146872f1bf228944db807912ea397439c873b146229040b887ff109243b2161ca05013a280401e8a2917a6285417982c30d6228d451682cb14220c9c70042cb9bf2289425a82d685870bcc6fc8a25007a28a45e98a15140a027450082c3146a12d41658a1105af05ec14883771c350b2e01e8a290f6a0b2c42487ea859729041e2803d14521ed46038dcc858700f451487b50112021c03380691cbe0b0c508885b0f1e1e34388875c858729041618d2314110b0e5008df9144a05ec1d682f3007a28a45e98a150a86281401d8e0b0f6a0aec407833d12ce25b444f887d01ee0ec4051837d0a0235546af409d9c1600f451487b500ce01940348db70ace3ec404e8a350d620b0c508880f060e259c46a87f1065a341c39342c390b61fd204ec03d14522f4c50a8df9144a12d404e8a111af606a64248f20813b39ec70d403d80ce01940348d79148202745008ccd0b6200f44228a35058636dc7d882cb12ce06a416589691bce259c3728ccd05861eac6bc8a41007a20f451e8845146a0b5c2d88e0b013a28046fc8a2506761fc434386c3142a28b425a86531cba1da41f18a310e5e455c27e42cb999a35e4520803d107a28f42d8880e858735e45208ccd007a20f451e8845146a0b5c2d8809d140237e45128a1905861eb419987f1059628143618a151b5e28b2165cccd1af2290401e883d147a37e45128a190b5a211451a82cb171625a46e442cb999a0b0c6bc8a41007a20f451e8845146a37e45128a190b5a0b2c4a08c151b910b2e6668d79148200f44248a11108a28d414887ad107a28f416b809d14020ccc3f88687010a020c088864b00a61cb42d882cb1bf228941dc808900d234b47388a150e5e28b4398865314620f8c3ff84530f4a144c85542c39af22904666803d107a28f46fc8a25143216b44228a3505ae16c404e8a0100ce01940348fb109e245420d4d119140900f62d88ccd013a28046fc8a2500ce0194034803d147a06a47d885ab13a21afc35e8a2d140a285475c892d17ea0b0c290856722662862161cccd0b5628b401e89d10d7a285451e85b11bf228941618daf14310b0e2d8806900ce01940d48fb1007a16ac4e88ccd0d7e28145168eb9125e236c0df86bd1c16192c3d590550fde028c17982c28b5701a4033806503523ec401e8a3d0b623334705809d140228d416b85ab0f563cac3f7872705e6028c84545ab807a28f451a8ccd05ae01a4033806503523ec42d8809d140237e45128a1922a216b4278c33b140a205c0df86a112510b5e666809d140237e451285210ace15bc50c9117142906a601e8a3d0b62333404e8a011bf228946db8c3f143214842b785ad142a32fc516403d999a35e4520911f199a1e9c6bc8a410fee0b2c1dc87a50b6202745008df900ce01940348a35007a3ec40d48d5909e213242638f210fde182450882f3067620dc502837d210506a6034806700ca28d401e8fb1199a35e452087f70b62027450081a9140a06fc35082d705e60ce48248a1111ca250c6cb42d7835233343d3864b013a28043f787ed0ade1b220d4cd7914821fdc6668e0b0f4e208c16583b90f4a027450080850106019419d87ef0fda04242ad81a901364604074403d859633343d385b1013a28046fc8a2500f225d41998db718ee30fc1b88a190d0e14842b78a11142a0fc425a82d705b206cc7bb892d18662fd447d894109ca10d470d8d2d0b5616bc01e828f11050b5e6fc8a25199a02745008d79148230fc2b78a15096a36dc50c83f11c160dc4508852118ee1a1c19987a70fee208c2d880a305ae13a48c8890b140a379c70d45b1999a382c6bc8a410dea26e42d88d3a987b1e9c41149b9999a35e4520883d108a26e451e42cb987a0b2c04e8a01199a30f419982af0562021404180650212044c622c55b01d130f66228cef0f2e1e746228ccd1c1635e4520883d10461bd4034806700ca3ec41588a0d0c96014c17a82b703ba30f450289cd145931166668d79148228f463e8845109228d45088703188931f651e8ccd013a28046bc8a410b62311450883391a813116034806700ca3ec41588a0d0c96014c17a82b703ba30f450281bf21120afa61ecccd013a2804043808300ce0cec8ae4c1f87420baa278c4f11ab12f860d081da8e4f021404180650a021c9c0854b7998321f524bec23f0dd5149e6fc8a250a4214dc29685271432287406087b9201525ee2678be0919b413c8304727899a131c07443eb97ce13920dbc1ed05d102760db83eb147a16c47d0809c8b6335e452087030e4e28d22b5c70312f50fae1b381b71af22904516809d0f7e28e43fb892f1c161e9c411918f11b6019c03280691f620afc0df8a05036e28b46bc8a41036646441958e00836f) (q (ReplayFast.packedGroup 6 0x3794705805301661ca401e8a290106199c3378a35077235ec3fb87eb0a4216ac1fe84ef0a261e922d5c08300d202cc71a803d145219bc6fc8a2507c610941dc806700ca286420083d30f4a0d341a18599106e28842ea859f0b173cec6bf44f18df20142044c4f11af5021e01e8a290112021c6ad44f1a1a63332255c4c70f49103e2ed85a10c350dc606c8c1e810700f45148ce3145a33f41dc803d1452020c339808500a602cc39486791a2e28740338069145a1d641b88de907721fdc41e8e1f0fd61fb428582cf1c290dc650e803d14520ee40e6918b1bd21fdc41e87a5068620d21a4c2b90f490c962ad83330fe10b7601d83130419020e0418d2e859b37e4512806700ca01a42eb8a211002458c6fd40b3807a28a437a871701650a16158918083c70aa406c831f05d9068e5e882088107020c51a803d14521ac4666415181b20c9478c410980220312042c03d14521bd438e80b2810714242c58687007a28a46fc8a250772019c032805300d212d46658a390f521ae48068a05145a28640f188e5123a250c0418fb1021202140a88a110522386c3b786f50e5e1cc439c89850cf628c452081a11ce9054651681e505b637e451284b5007a28a40a886f500a228f438b8a310e621da20a8c06900ce01947d88a19007a28a43d483b900a6261433d80110366025450083390589025601d8c231b0102162848a0500d2019c0328fb1021237e45128535096a28347bc81a30076228446088f908660b74148876f0d06082a041c5090b1640345168a05007a28a43d48067010628341a482a90642234c14581d103e60ba41be82851e8a2842041cdf9144a14242c5900d143214d401e8a290f5212d41dc89b700f225d40f2808314020c0c01d808514220dc451e80510e121c2c2d686f51afe188c33d815102ee06cc4438209118623ec219840f16d61cf47974085860637e451289b700f225d4148817b1c361dbc684862322e61cec39e8bea810700f451487a90772021404183330ab6044c1ad8a110522386c3b786f50e621ce433d8a311482074416687ff0129078e6658a39007a28a451686b903c61f341a4ca2d140a14245068f7906260b7650882859b6237a20f1c687199628e401e8a290d7214242c5900d050a23dc45f889f1bf2289450c8535145a28143d484b51a5228347bc82a90642234c01d8f6707da0f9414581b303a20834104908d051a078c0668d1901e50a2e15489911a4a00448464285913e286451685090f9a068e502806900ce01947d881091bf2289429a8a0d1ef202bc64d803b02f603cc50880cd18a5042617b91768167014451e409d8f5e208a04ad18b0f4901460288063807a338c514405185ba0d6c66681a312da21f44b5892112c222544b3889f121212ac6fc8a2514220b7415d8109013a28642d6803d14520ee4033806500d201440e88063012a287429184e7050a1e948b18a210bae34d430e857d02f605cc04680b31132046a142c8031a850256506832109e22814508803d145237e451283b90a12462c7498f790f4a285429c817b007603d406683491849018e01e8a2905ba02746fc8a25143216b408484ab0346259c484896b124225b443e805103a20ee43e78a1d23161e944018d0c80a313c45028a11143237e451283b9136e01e44ba85ab0f4a014416c8333140214e40bd8d3909ce1394311861d07620a1414580ad08f6221c0314051943200f45148df9144a014405182d1012a139c06385351fce28522d5c349100629043e48a0d0642309416c8d6f1b9912ae6fc8a2505ba042404e8a190b5a205c666896712120bcc508803d145237e4512806709e2281418982fd1ef2283429184e701460b640e887c714820e84172c1f305d10b76034806700ca3ec404e8a191bf228942d68ccb14720b747aa8a0105ca45441968dc085cb156c69742dd813a28646fc8a250b5a2da20d1c09d143237e466b4109821228e41588ce082130ae40844171815e0be41604109855604245028df9144a027450c85ad007a28a41dc806700ca01a47d881a305ba280429c80af05ca05c433c83e309da042450282dd1402027450c806900ce01947f08fb082e300f451486870d621adc51a8a1502e228b2172cdf9144a16b44848f5485bb027450c8df9144a16b440b89671212235404e8051019204240d1806900ce01947d88a05143237e451285ad1016174c01e8a290772021404182b1141a0bdc16283391422205c8818f6b057e0b040da80a905ba042c2ad87e9143a3fec33c42dd92d62484506803d145237e451289b70112020c03c806512ea033408080e905ba0dfc1c082b711c20f24435886716d6221425582e50c3614d450a83fb082e114a172c79d0f4637e4512806700ca01a42ea85d90a2e28841eb8590858b01440648085010601942d54109813a28646fc8a250b5a014401e8a29010e0214041806700ca01a435c84f11f6203241728a11066e08ac11481b3101a259c46a82c5140204242d842c5815e0b12172c06900ce01942788fb1007a28a435c809d143237e4512880f12ce235417282f3067643ac50042e5810e0214041822b045206cc16282bf015e0bd45008a0d02130b94084472790920cdc6a045b180a213c406480850106019419d85aba2a23114084409d999628e47058a2d013a3554679409d807a28a46658a39013a) (ReplayFast.packedGroup 6 0x2a445558b29146a20d441d88450fb62cdc17482eb16e21c0c0b48967013a07bc88c8a74946b1f3c3e58aab0f562bb43d68a91040201943cb8791143a20dc51a8b370e9e02742fc8169163a0bac19683271473295c8b78ac2946b1e443e5806504021f3c5558a1d106e1cbc3d48b290f562bb43d68a910f2e1c0c51a8b1d0bf2027413e82e906560c9c53a8ac30d4244ba51ac7030f9628ac4f387cf155628942d6852315b220344b386e51212139c7c68f551cb602c452b80250ade0cb432a86870fe528763d58aed0f5a2a443cb884710921f6c58e8ac305d20bac8b7827d14ae035404e4a19861a287218ac315143128463ce8a1092a715144a940ed8d1203b2518c2b51c791d5e01e813900b51d563aa80750ead208634f8820945b0c1c8414a298e0639f2512c69f230928763538cc0804b00740124a198a8a3bb250ac3d51a7d28463d08ebc941b132c7864a09933e3d4a4a9c31712a52816183910294031abc77a49a58f3e26924e8c80520fd270640390ee93731ea47b949b79006395a4bac6471aed238619190ae91a70f3482348838c823cc2393c49b22c1198e331911c89db025c81c42018f521f2c59487ab15da054c032879104021d4425184a509321d3459a8837166e211c3eb87d9163a16b42918e090db22b641dcc3e308a108063e587a916521eac576815300ca1e4441a883b108e1f5c42287d90942125c58e8b370b5a148c5b88e0912ce2b644848ffb08a1054e3e587cf07422aaa059c457092a116a04ec03d001a002c0078916810b0c1c6ba4083807a0034005800f12ed01e665d8a5e80d3025c89a406580ca019e3e087cb167101963e587a71675018e55987a71561014e01e8c4880a300344e0403d80c600f45148083142a014435b8ccc80a3014c034806700ca02747d88dc100a20c2c1848a3909da2802028cd7b199628e40288a3d107a37e45128053007a28a40288a3d199628e46ed8a3500d2019c032809d1f62020c50a8bd3143237042768a01015e01e43f6832b140a0b1c1488c37016501e60d9808500f102ce4718d38810b01a40338065013a3ec401e8a29010628541dc867907fe28646e083e31bf2289446c8bf5199628e42768a010a7233fa03ccdc1007a28a40418a15077206cc33c83ff143219d40598a31010a28d41f186f5199a01a40338065013a3ec40298f6b1bf228940d989b700f225d42768d2b1402281429c817b015e440c1488c1d113a238c4a080f101ee3fd40a982011ede386c39b8efe89e3224c48742c591aa021a028cdc100a21bd44418a19058a280466684ed8106285401e8a29059b0cb47f342c580a601a40338065013a3ec46fc916f1449014e5088ccb147201a40338065013a3ec402982c514020be45068db1148200f45148083142a0bcc7498dcc858b014c179803d1452020c50a8ccb1fce28e2029c06900ce019404e8fb1007a28a40418a15199628e45e98a190d6e1ea45088df9144a0ee40298339140214e40578cef147a01442d686f50cea19cc0d983e309da3602029c727199628e450884f121aa01a40338065013a3ec401e8a29010628547498a1d17a6286435b87a90772014c02882cd0dea243c33a88db036607646c08011058a2802278ca11199628e401e8a290106285474986b70f5240dc5ec8a3510aa3f9c51e84f10562309c5188d5d1bed1c9e01e8a29010628546658a3914220cdc7498a1d0e4e350a44cc5ad1eb91c9e6658a390e4e2842441c083142a00f451483b91fed027604e8d148feb0c6c1cb82e88a4f16b472d42cd80a21bd40418a15007a28a41dc8673059a0ffc50c409d9b82020c50a803d14520274290852714720c844ec45279bf228942a285271401027604e8ccc8e570aa48a582e8813b0aa401e8a290f6e020c50a8df9144a2f4c35b832114321fb47498fe7143a28040bd8209013a247448482cd1a8a28f2166c03d145237e451283b900a216b437a8fab1cb508263db801103a2264204ec03d14521edc6fc8a250772019c0328069013a18742d6859f147a28843fd9166813b00f451487b71bf228942f082cd1481022644f88bf01ea31d4104408785ea0afa041c7f5147a332c51c809d010a021c4228a41007a28a41dc87a91bf228940448a1101061094033806500d21f1c3e48a1d141a3de4395854302f60ac43d288091442176c435c5a11b4120664018b608feb0274042803d14521ebc6ed8a390fea29047168d488feb00f4514809d1bb63622395c3d3098e10022d8c6b520a516ae40c8860813b02746bd4513856e1e9204ec5131bf2289404183e3084a00f451483b900ce019403485ab14621ffc6658a391c161ea404e8a3d0b62286420085350b5a0f4c1e887a50de20d5c2cc8a21170a44322d8c513007a28a42d58a3101060ee403483fd0b62132426684711aee23822d8c03d1452020c1fe8513199628e43d48a350b5628c4516869300d2109463087ff1bf2289425a83e30772019c03287a51b8a2f6c7d88a0d0b621cac50e852b1fd91cae01e8a290f520ee43ff87a517b6382c034854d1aaa146c68d80931b5a17f447087ef10563af22d8c08914220bd401e8a290f52382c1dc88f511fa30dc46282bf058206cc05186750a021ae42b38a05140200ec6b345ab946a144c2788a3d199a02763fb803d1452382c41e809c8a27333405980530e52))))) (q (q (q (ReplayFast.packedGroup 6 0x5040c94c7d83de0ba263dc0af061242520cac193032a04fc020810e933b00f43cb8793047a267263bc14506f531d61958359034e07ca624c169180d31161d38b5e983b18145e8c75110652d7e3a98834945b09fc3ac47db8c0a1f6620c8eba877300f4006800f00162592100c40708ad054e423879117a23aa2032c7a700ca054c59d87cd07422aca0a9c06502a61eac3d487ad0f2a1e4410083b90c0a1f6c3e687d917a220cc3a8874d0946127c76185170a42156c2ab8a2d16be2bac5788acf15de40fc72e4b5f9d8616b45af8cbf165a2f4e8888b2a96bf2a7c5428a4b072e45bc55b4a2d8a421eac3d487950f222ba458d8ca9197e16742d2859116151f66302837d0f561ea43d687950f221e4c4238849108a20b43ec8ebb093610645af8a2d15d22c6c5908ad5101e2d9c7014a2d945a2bac5788aa1150e2ae45b88f4b12da44b45264a2d945a36bc5478ac1155245bc7a58a5496bf1bd43748ec2945b2adc54f8a8522de3d2c52547db84020ee430287ab0f522bb459487db108e21143ec8b1d166e3aec512841915b11f6e3ed8ac30f562bb43d68a9104020ee430280650f2a1e445e88833163a128c8b785170ab6295a3edc03d0f522ca43d58aed04020ee430280650f2a1e444248cad17a220cc2ab8b1d0e9a2b645128b36877308040328b5f07722b0c1cd839901390ee63d4806504022d7c59487ab15da1eb4548837d0f2a0ee44238845105e1f5c3ed87d9163a2cdc28c916f0e0628b4512816714ae29d456c8053013a0104138822887731eb4032820116be2a441dc8aab05ea1ea45948a2b13ce1eac5768bd1163a16b48b7881114ae259c48488d5010e0b047b581bf015229d4012833b1d32139429a8ad897a300f43ca87910aa617cc28c88331d762e160b38bac96bf0ee43d587ad0f2a1f345408aa116be0e8c7804b5f8736059c3038a9d0a32154c2ad8bd3154d0ee601e87970f2a0ea41d38053001a003c00589a9170e1f84176420180ca01e60a98aff0f9a0e8455140658f561ea43d3879100ca01e41008afd15ca2c1c5af85f70942129424b8afb106a16b442287d70fb22c0c6518a2507712d7e03287a700f2080458387ab15ca1ea457e8791106e20ec42388450fae1f6439784a309322f4457d8b03104216b465183b995a20ee425b42018f22181441b883b0fb2128c75d407980ca1eac3d487a70f5a1e5c3c887d304021f3403c8847109221143eb87db170a20ec5af8c1d16622c1c5928af515322acc56585fd14823d0c58b81ef14be167c53e8313037e3d7260ec03d0fa61eb43d487ab0402019403c8847109221143eb87db16be1e445c2883b0fb21e5c3c98c1d05d605a402881f103de31d46228a89152a2a345478a871e8614543448a250b5a010c25b8a8507c6115a622c7ab0f521e5c6118f43188a299c5248ac715822ae43448cba988b1eac6248c4514d5312640789670dca1ea475c8c49204d31d637a90f51d85312640789670dca235475c8fe114a93116538916f1485308e57e8abb160629b43818307139930763e68aa915022a8c5538aaf15422a7452085ad0d121c0c512916f102e09bc54f8a4712ce1b9482780ed14ca06cc020822a96bf1f343cb82e915522a045538aaf00c62a8454e85ad0d121c0c512916f102e2a7c52389670dca413c0768a6503662d7a5c2c0790fb21f6c3eb88451092211c3e687ab0f521e9c3d687970f2a1f4c397882b170a301c1748aa915022a9c557806315423c0454e86890e062894897827322de2a7c5328a47008208a2603c27d00a12e165c28b0715662fae06f8518970b2e1428c80df01ae2a045538aa117b72a745e9d16f148d2e165518ae515122bec55d82eb01aa28768b78a4e80f31f343d587a90f4e1eb43cb8791106a20dc03c8afd15462b945838a89143a09f45e8805102d20bac195832d14da2e145274051807a01425e8c6fd0e062c043a38b02943b00f43d6807915121e9c58387ab15ca1f3455187a915fa1e4441b88350f2e0ba4178832b065a05a45368c93149e1a3c0058cbb0ea61d3c76140798f2220dc41a87cd0f561ea43d387ad0f2e29043a9874f04fa28745988af515322acc5a18b490d120ba437b832b065a01e453e4a1d8f2220d413e874f0ea61f343d587a90f5a1e5c50e8ec3165a2bc454a8aaf05d20cac1968a7914b62e163478cba948300f43038f09001a002c780803500660bc250ec75f0f2220dc2fe8ea9106a1eac3d4875304f209f47618a1d147a2dc458d4a3d9d4a203250ec7a90ebe3b0c3e687ab12ce25843728895147a3a9450e4a3d8f521eb43cb8aa716362a341748eb9065629c250ec5d50f2e1e441ac8115027615f477b8aa5012e0bc2100c0650f561ea43d387970f222bb457f8b3b040228747548837163a175430385fd0b5a027458787530e9e09e4761880d12c228d644a857d022a0d6250ec2010f522ca43d38b3b00ca2bfc3d58aed0f5a2a443cb87950f26211c42488450fb220ac50e8b1d15862cdc28c8517155628945b8916f15b2259c52b841711aa035c0698917010e02740d98eee84031ea459487a71676019457f87ab15da1eb454887970f2220d441d8847109221143eb87db0c0e2c745618b37013a28945b8916f15b2259c52b88d51e862aac04381b3037e29d40208c7a80cb1ea43d687970f221f3c3e580650402) (q (ReplayFast.packedGroup 6 0xe9c7d590c3167629d435584e315860a4483f872f0ea62cd437c8e7c916733841d380dd180e07c441d80330f363a3a271c2a90636213c1748c071071066e3df8b372106295c6d880cd0f822b642a386a903362ca42718ce1074e3eac8618b3b14ea1c0c18c8c311be6028c4a88c33182a33744068aed0b3a3c243dc850089c71efc59b85f301ba0aa41d088b309c629d418e82e903da00cc2688e8091671e4475d84a310751cae114822704aa0a920cdd083008a1efc56c8b371b6217cc06e82a90f6e066c03a84e314ea0c740ea8d251a36106c03781ed05d2088c1cb821689c71aa484187bf14ae033418c84e3072e0b841738ac3052237cc4ad887d0e55138e01d83190d52151c2f987bf1f562cec6188df3014625444ab8959182a23e445180f502de07a459a8dc70b3a41ac31a8aed0952138c7b341e98ffe1d4441d419b8c961efc59b8ad90d52420c52b85471b6217cc06682bb0f86338413083a71f562cec8618a75063200ec6f9895112ae256460a88c1114603d40b78dcd109e2b0c1488a01041607a40cd88b711663ff40e350c385520c7463e41db999e2042063c991018e01640ed4c31863200ec3ea8c3101e5068e18c803b034536c63df8db08ac315846b78500a1731edc0e882d8a15f052428250ab90ca20ca84ac7b703ae24fc33d50899cf6134428f50838f7e1ef43e08b3d063e0aa41d08f4315fd41fe1d090c29acf1ed46b342a384de0a8a838c9b7106a1d34670506f86de0db46dd50479aaa05146dd503f817e36ea805d00b0b2940e665a900b824636ea7fdc4d509ae245a296c5370a5a3c245764ff590b639227f6c32d0656010a7d6c54d1a353eae3fb88411d513e9e3d586c30ac63e9619587f0860b1efc3e18aaa86030c145248301148d0c1618b830515393e8e2b186bd1cbd3e760e686789f2f0a447fa423b847600327c0c79b218a20d40b585f7073200327bcc7830c6d0d7e1af835d1b753dce4118f6f86d61c8a7a9c45f111d3cee12f872c9e630da42e54f2f831a2c1a77ac83f1dd9215e42b8ef49e5b331c37e88769e1b0d9c5834f09898e1efc57f4eff86d236ea352c835106e09e4252800a8d331a94539869916511a9634586a514e93bde591859f162900f601e8fac927f00f449f4ef5807a3e72776c03d1f2d3af601e906e800b00f40024b87807a2e1a391c03d0e452e0e01e8b8296ef00f45bb4b73807a2dca752c03d1f0126d601e89b4801b00f4006400b807a002a007c03d001d39ee01e8f088b9700f42e549a1807a26822e4c03d0b91266601e89989c6300f47184721807a1c824c6c03d1319262601e8988808700f40214045807a01125d6c03d1759260601e8980910300f44404e759cea2cc43d38b2e9ceb1ebc3d48b4c9cb733ec54b87b7165d35c61948d7080b700f42e0805a9caf131c2a785029c7b096c0ee4e3b898e0ac44018bf90be6152406e80df1076145c2518ce104f238b61ac8e15827604b2709c3291e85383e18480a49c17212c7544e018c82190c4ae4dfb807a003c7d24df9900a1ba26f8c03d0c02180c71d4de9807a37a43038605001537be37e8cbe9bd300f43038605001a3c244ae4de5906a301c1784de1807a172c3944ddf807a07543db893f20a5376e55381e516393736261863a9b9300f42f988031d5220cc1d28bad0a2e147426980e09b8b21647244dc1807a41c26dec1730bc63e8a38dc03d0e361baa6ddc03d00b5063601e818c9b6f00f40078fa69b131efc6c48db18f822bfa6c4c7bf15861d7c3e9880b0f7a2cf46db8db110ca200c6c44db78a4215442aa8ad914ae1aa418b87d49b131efc3e18aab1b1220dc1d483a7013936c64018d890f7e1f0c555875f0fa6202c30385f30a1e027443283a7106a301c7094d89900636226d6c1d51321362630287bf0f862aac3af87d3101636247a685550ab22bb458e886515b216b425a8833183a1aa43978b351b2f1be46e38e790ed1362630285210f7e2b0c3e18aab0ebe1f4c4058a57062e1f543548ad90aa221946e94d7b9af2146426384d3018d35e604780e09aef0d6c5654c4d989a3ea26bac2f70d1e06fc71b865686f3154c1bc4d6f807a171c02d40ff807a03fa5c0c03d0e3a2e026b3c03d07fe19cc33c8e4504ba016a004c33710b600226afc0dd05e1357615c82b71245356e37c8a929ab305ac0b18bfc9a8b106428b4d438bee35063a6883286e700f41b94d3f82ce028210fc03d043e010a69dc493098134d60b0816706b134c626186329a5f0e9441b4d2b99a22a42694cde70ed5348e3cb816902d60baa657c1ef195d346637a8cbe8b170fc429a858a9a2f1a7c25b4d158aae1c9a687c2631535328e651859a9a1b154c28b42638f8a2a4202bc5ad1c3a25a449d8bb11bce259c37286fd0caa1da43b5819d095e098c02b4cfb8f5a2a443e28cfa9a0f30546634b7f807a11bc091812b00b62dfc0364d038f922a0267fcec3101d33f62928cbe99f7019454d4c798a4631e2679c2f5060e2992678c0590ba52e1601e8837170a20ca677c49b07ae11c2675c69f07e214d46f04ce38d1a1a2456e4ce1807a002c5c34cd7837e021a66acaed14732a4451c8b1c993b2a5464e8a9099a71a3c3448a78999f3a9457485a5161533361d1883a999732b4660c493098932ce65b8cad8b361644651c13d0ba5241e29c89069943) (ReplayFast.packedGroup 6 0x1a8e1e487bf019e2bb451589e7133e1f0457f819b1522382420d841715b2280445b8a57062220643da87b116522cec3518df312a230cc60a8c370e1a1c3c6808885014a312c15f4d9583de0bc2625c1b910cd20663df8e090f82033c57683db1e122062500c3a70752003a062c5031c8a031245bc0d91e9a0ca43e1ce7b0c9b07bc17740fb8a0a03ec27e442b8c52189427e430b8f823c243ea86530a42365210cc7f721b1033e0cd87bf1522033c188830b0f7e1f0457f8ac31c9a295a067ce090f7e1f0457f80cf019a036406f80dd14ae14fc3e18219167610ac58e916f15860e5c1918a01116e2cda215c7bf1c121f0457f80cf01b2295c29f80cd01be1f0c10c8b3b100602bc06e82c12116236461b86f517ea228c4a884e709d2442c07987d50b3a0f8c3268b0f0d0e10ac59484cf0b222b6433b8551039a145c1eb8032916f02bc29f87bf0b5a139c7ae890f17ce24240d9889312a2259c07987d51b8e22dc01c8687166a20ec11381e9180d1f0e05785f30c0a17f458e809d161e07bc2cf84e71eba243c0d9889318f603cc561803906460a5c11142198f7e1f0457f80d914ae03343df8e09191e2b0c057853f0f822bfc1d08fab163a312c63d40cf8f821efc57f8e09019e08640098d5f0f86076c3038e8e8f871074302853b894641fa10cc7bf019e2b6429d87c115fe136c70487d30f8601c41d4860710fe245c18d84d1079e146484482b105d6384c108821914ae15d40578fab1676422c16086f5186e19dc4a88b290d461f52844c2b11d0121fe15981ed1d011f0e3df80cf1c121f0c43f87c10f7e2bfc70485f309a2226c28c83a703de15547d582f114ae2cec3ce80af1c1620ec59b875321062cd23e1c7c10f7e2bfc26d8e090fa62c743e1891709a2226c1d381ef11c20bbc561832914ae15d428c85d50bfa241c2cf8b0e9137003c20d9088819f1efc7049097019e21fe48b87c3856607b471440cf8f821efc57f8e0909a6357c86286070a32154458e83a90f821efc57f8e090c0e052c15a808b03f61f0c7098a3114ae0c8c29f8ac302f645bc59d87f7200e2cdc067859d0b3e049c58740cf815e3d544878be71126246c07890cf019e226c43f50c5801610647474d5f856a0e9c0f78d5ea12f1f043df8aff1c12134420b851b0a3e42244bd85590aa217544708b0f14ae2c74561859f120d420e37c908a9fb70e847044ea188de37e2747c1db0c0a002a746c53f0a76292a740c3a9227138263df87bd167936c615882e89b5b0e740064b958ef22e5266dccdb0fa936260a280c89a531ebc7a34cdd828a032a618c2710f15305e1b98b5083371efc3de819b16792e560b584a504fe2306005800f129d1de6252816b04fe00320edc0dd09a6147a0e3c78d0f0a0964150419b8f7e066c6d880df17f62b0c154819b075236c406f82eb063a0bcc17881e117f6181c038908305761efc3e981db06ce2cec4018837107621943978bf914ae267c5158a7503e62cdc57686ab0522066429f87d512a2255c60a8de71182454c7ed876b040a1c2438181c7116a013a0edc19b075236c406f86070f7e1de40ed85210a3214b458e47799006382a0edc19b075236c430390070552037c175831d05e60bc403887bf100641fc41b87750ef207cc59d81ab033e069c169867506b212ac34c8129182e076a435c17b10d5066e1d0819a8f6705040c7431ba112147c2698916862f003c005800d1361066e154819b05d60c7417982f117f6420c18b87bf0f82295c57f8ac314ea17cc5fc8fab15da2cec29f88031c1620ec59b872f180e1aac14881e90faa2cd44ab86f91a510c5e0cd8bfb21061efc3e083170baa295c57f8ac3163a17f4587817b0a8a1efc61843178552066c1788bfb0fa60d9c4018837107621943a68c068337420c3df87d3019a36c406e8a5703362c742a283a110060d6c561831702f62e5418e8a7519ba20dc83f81a3166e219414887b3063623941db4cdd8baa17f45878c3186ce21ac59d4b959006037415482e9172a18142fe8ce104ea38b25cac803106e41fc0d1836710c9280642681a3107122de40087ff166a3a84587431b966e0aa4616831b0faa0c743558a748fb7200474646cd90ca20da18dcb37113e30b407887d501461a7435582d903aa29d20cdcdb101ba17cc0cd8319a0fe068e3a7874d170d066e84187bf14ae36c406e87d3166e066c29085510a922b6457686a90fb63eac59d88b714ea1b3418c8df312a230cc60a81a303660c6c84b8b2886371edc753880f166a1bd47c141a38d520c646f98957118200ec15481a3041a078414882e906362b0a45bc7bf166e36c484180dd033614842a885490fb63eac59d8aed15b214342f982a9063a430c1748b8703da07a40198b35116e26440ea8b291c1216742d28b0f100211a42c848b79f562cec2a48aed0aa22b643c887b720762ca46c48b9519b11f6e0228ad9166e295c15487d306fa0e9c1cb82e105ce2b0c3ed8a750e561b143db8dac8fb71aa418b8df312b6138e43e8f4483371efc59b8db10be6420c52b80dd05521f4c0cd84e308321f6c25c85171a36134403788b705c2264410481cb0d8e010c22c48b78f7e17cc20c8d1b15da14fc28b84cf161e1e6c25c8fab03d240ec59d8b351586169418b8dc70db2259c1f18c2d08a21a1c3ea44e38f7e2cdc6d885f319c2))) (q (ReplayFast.packedGroup 6 0x66c54880a514ea0c3c70482190266295c18d87d50d562cdc1ba8b3b1826246c30e817b15860e5c214c84d18d10dd68038b990752027218dc95112b2304c4908b3b0c3a323c0bd8ac2826708643df87c115fe033c185819b1522029453a830f1456267c7048f4d15da0c443ea895112b22f9c61b88a5182624842738f8d09ca15f459d861d0c3604cc23d814d191e2b0c5028c1111090c4606c8a750d0e1aac3578699166e2b642ac8c290a3a3d2c20b84190f3e1e543d184d3122e027474083a9033e20ec41b87750ce90c2e29085450a5a3ee210cc0cf03361efc54880a514ea0c3c3e08aff1c120e9c1858915114a2424616891b0432295c06c8f4d15da14dc27287d50c3610a43558ad9166e15643a78c2910750c2e2be8115074e0ac440190e920fd033e0cd87bf1522029453a830f0f822bfc70485d50be6181c30285fd163a027458783a7019e2cec2d08c131236254410c8a5701b220444b088950afa0454158880308fa0d6210cc5450c3a186c3ea817b09521a1c3558ac3166e1d3c426829b0f19033e1b080ce8263167c7aa40cf814a1efc53a8e090f822bfc3028607013a0e9c18a8b370d5617f458785f3163a066c548830f1586033c52b80d9026216742cf8aed1e121ec42a78c01043213f420e83e307fe0c6c59488d7037e2e2c32b41318f7e066c5488e090f822bfc3028607013a0e9c56180cf14ae03640528a75062a2cdc14885f3163a1aac13085fd161e17541878a2b13ce267c3de831106162bb43d88c01083a04c41ba88e312820ebc1db831b029e186446890511c3622542bd86d1091a1d1223ec27505e10dd661b831b858227a40518b2907fe395a098c6ab061e1f544a88959186e22944908a050afa187430d8131029a3f5a185c30f0f7e14dc18587d4862b1fdc3a7913686231efc3e08aff1c1217cc58e8ac30c0a181c04e82610bfa2c3c2ea819b1522029453a830f002a0864576853706161f5434386af0d322b641fd86411a510c2e4a8895917ce30dc452892109ca28147b5857d0af6187430d8479029a121450442198f821efc57f80cf14ae036470485f3163a066c54880a514ea0c3c3d8854f1802283420b80a315b215043578cda819f1efc3e08aff1c1217cc58e8ac30c0a181c04e83a70baa029453a819b15221f4c075834114623edc48b80cf062a241c4a98b2915da1a1c3da83fd0c823d1a067ce090f7e1f0457f86050c0e02741d38a311f6e245c2f98b1d0bfa2c3c2ce859f15da3c2415887b105d6086428783d509f90296704819b0f7e1f040fd80cf15222bfc4cf8a2b15da3c24052830b0baa17cc30386050bfa2c7404e8b0f074e07bc6af89170566384c8c18a5715860c4459d8219035e40ca188c5a114022042185c0a50f821efc0678aed1e122bfc0cd8a911c121f4c7a68a5706223f6c18d8ad90a96068c28b851901be037404e88b3122e0acc1ba8b3b061620ec3c887ff018a2cd41f1843d07fe10ec59486fd198e259c3728ed70cb22d540d9829904490c2e3df87530e9e2cd459b8ea70df2420c4b380a30dca235461682bf03663bbc3c9864316521a7418543758fee1ec410c883b018a0694139843d0876089218dc0a50f821efc57f8e09084a0dd4039807101be21fc20e831a86eb1f043df8aff019e2bb47a68425008a3f6c0528f091c121f4c1ba841d013a076c0f789170566460c23e87f7200e08645ce883b034a1b14139822488fb1efc3e08aff019e2bb478481db1fb638243e988030e1d0dd63df87c115fe033c5768f091c120dd42a4853b0a2d0dd63df8b1d1c123f6c0f48b3500ea066c54887c115fe033c5768f4d14ae0c440528f090fa60ac4401907f106e1cbc251874d1d1e2cdc48b86a9096a07b46f9918312ae21946f38b9d0ed21bdc59441a38a963512052ce09074238244018e090f821efc57f80cf15da22dc0528ac30646001c0d18b3b1086323c3038e7b06ea0a5c141c191078d068e3df8e090f822bfc0528ac30646068c73d81ef0509068e3df8e090f822bfc0cd8a91019e2bb40528ac3000e2c7445b8a5706221a8c0098f090a3e20ec68d80df0346152c59b8ad90d5237cc4a88c151022203c75385a10e062cd458789e5165102960cd87bf152238243e08aff019e2bb445b8a5706221a8c7848a2b133e20647d587b1163a15140bd82830a3e20ec68d9007019a1cbc2a58b3715b21aa425a8df312a2255c4ac8c371bce228c490876f0ed2342c311828f22e21674052888485071efc0678aed0d461f0457f819b1522382473d81ef0f7e295c0bd854506221f0457f847d123a249444f88d5185a21f415f87d5076e06cc3438283044a00e402280f5019a2f3223ec7bf0f822bfc2fe8b0f1cf617540bd85450f620c4478481fb08fa1874310859d0b4612a43b388cf186e0b0415f80a30382312c28248cf91c625441db87d5051e1a1c59b883f1c9d1d9e18887bf1456267c442888b119e029461b88e3076e09943b38dd8814b0c441e487c11e121efc4f3899f0582029415f80a310ce14140dc8c4b87fa2ca2500c17b0a8a0c444b3896b12da2354616892110fa0b0415f87d508fa188449383b70156222c3b388cf04c920661d687bf1c121f0457f80cf15da22dc52b86a300263c243e98b3b0e1e17542f985fd163a2c3c2a2886a8e1f147c41d88371a36037c2a481a310c9) (q (ReplayFast.packedGroup 6 0x254e4a98b798ece2c22506c007169d1aae355801523121acc20046d18c021b42355c8090f1a1aaa500ca010ece2c9c5718b45167a3b648258e5c94031d9c5a549e596622cec53e8ab31aea2a624adc7c5163a178457f495796962c0c2f08b208d571aac00a8fe32311237658388d78f962cea467cb0310ff1f2c59b48638f962cf23b3c7c51cd91c3e4ab8b088d5720243c688cf0cd61c3c40483e30d5617ec24e85ed12ea218c43f46ab919e1c3c1f1818d11ae1d9c225843b0892237423686ab10ff21fc4accb510f8a2cea43fcb5312a621fa4abcb270a4e2bda4a9c7cb1cd925465a589258f8a2cda46ec9750eaa129a46bc66b0c860adc4048e068d5718cc31a83c10d55234658285e11645233e404878d2311218e4318822918316b458d48b7916e2304526852f15d12306291852914a522de57d8ae50a72293a457cf9710fa24ba43fcafb15ca2c0c58085ad0db1217e40c87cf10871f3457f481995461f2c55547d590122e8a387c8090e1e1e361a38e688e1f1e3438747c1953e2abc5568aab1cba2a9a3c6c66d0c860e8415b80750ece1aec0fb834503611d9e00a84008e1f180440483470b2e39a465b46ef800e2ac43e78b048ddb001c54b46d18b221abe26484068d57005440486ab068e1652355c4c9080e1adc0c6885e888f111c20046a99676169458746a38dde1e64376469d82263afc02346998d663fda30bc80509aa36e2309c4d71719168e3cf851b0a32128468845418bea17c429dc00d118114b62648e691c6a166226fc7490e963382246c78b0f0a09b412686b50541120e3db87a5055a0abc01b447d896a365a22ac7930f420b62216c8cd150110a60e68bb486eb379c47c8769190610b218dc17902f62372185c619076d0c163dc80c11cad001e003830483ff32dc22a419b81a602820a8c14f115d04d680a86f7209904ce0b282b1024f0d641288240819f1b5411682b106b1029601a82f0800f38240cd87bf0f822bfc067800702662cec0938b37014a16743c88801161e16842d28b1d15da212c7a68bf90a9241ac06e901f0c6d02963df8127166e04cc59d8007019e1f0457f80a51c12066c3e98fdb1c1620ec41b8b1d0e9e1d3442685ad013a2bb406f8f4d06823c62093c7bf02662cec003859d019e066c54880a514ea0c3c3e08aff1c121aac1d081351586054458e830b0b4216b43ea8b0f15da254440084cf0b221f6c60a849f099e2004753880f166a1c0c370846f0ea62ca404e87b5024e1e94159806a826b1efc704819b1522029453a830f02662cec1d0875f000e033c515899f0f822bfc3e983ad052207fc4728967075e0edc753880f1ffa053c09a8b3509061ffc0f48887107620dc456875310ca027430780df02fa3c64075834083ff066c3df8a91014a29d435580070b3a033c18787c115fe235461682c113d21f540518b2909be0c2c5768b1d0f6a41aa099ce0907421efc0678e09191e2b0c0528a7502662cdc14886ab0fee001c0cd8a91061e1f0457f8fab10762c74397830b0faa255c4ad8de710fa185c8284007819e38243df81ff1676001c59b8133a00e0e9c1ba40078f7e033c70481ff1676323c5618007163a1f0457f830b02662c3c267819b1522029453a830f0d560a443ea895912b6248443e8d3914ae3d2c18d85591b3e2b620ffc7bf1c12033c0038b1d0f822bfc1858133161e20040cd8a91014a29d418781ff1586451c4268b370d562de20ffc7bf019e001c58e87c115fe0c2c0998b0f099e066c54880a514ea0c3c408896712da2354616887d057e1f5435781ff15b234e47f98a56800f38243df8133161e2004067819b1522029453a830f0f822bfc61a800714ae2b0c2148b3b1022259c46a89e905823f8459480a315da1ed47664429899e20047d585bb1bda35641d38591093e0272099c7bf02662c743e08aff1c1210a459d83a11f5510a660c87bf02662c742bb80cf03362a440528a75061e1f0457f8e0908522cdc35587d50a4211f452b80d9062242b44278ac310220a444b3896d117e235443e82c1075e0edc051837d02de0bc408581e10072082a23eca9114ea0c3c3ea85210a7e37cc5768ad917f2346c20c80df013a0e9c71d4429819e066c3df8a91014a29d418787c115fe38244258151158620444b388d513d22ca41888a571fc22bb478487b517f2152406e80c507fe2b643578df2862303642aa8c290a3a3aa441983a91759054640180068267033c0cd87bf1522029453a830f0f822bfc704830b026617742ec831b06222b0c1cb815112a21f543558429166d05463df8e09019e04cc2ee85d906360c4456183970f822bfc052819b152229d4185847d02a2295c5f38c15026219f45768f090562200c8a3884d166e371c3818b3516521ed46fb447d861e1efc1308c91166e1aac3ea8951182a399433e8ffd0e122822188c7bf1c12033c3e08aff0616066c54880a514ea0c3c51589e7133e20444b3896d12122354616887d140a0afc3ea81b503fe0edc69c817914ae3d341888aed04c23f2218dc7bf1c12033c3e08aff0616066c54880a514ea0c3c59d87f7191e2b0c23e83a7200e0c6c41d447d8f7e033c7048b3b191e2b0c3e08aff0616066c54880a514ea0dd483f830f0f7e0c6e59b86ab0faa256c43e89571bce0a4439790510433184c1db41338f7e1f0457f80cf0616) (ReplayFast.packedGroup 6 0x259c4b486e51276194c5958b2d1db62ca25d1cdf3073a2e8c4a9519b90120d0c3d286491a5218048c951998d621af42014b6589aa20248cb919285870b0c8cc8b5987aa0f4426a88090de2323c5b283550b3605ac5ac519990120b0c26a83ab07a2466426a8809232546667849197874618040075195846e1bc28c9c3470b35454e35a86c108050b0e161835322a646461ae805a8b2717ec67043ab82d6164a161c35322a613e41618c6f1b3e132440482b10756463e32f87a487570e7480d83ab1d1d462e32f84c923132024844c3430f490eae5d183ab02ce05ac28e4ba3873e2e8c2fd800d211146162fe9183175a20ca161d153230a197c1a984f909920b0a8c3cb070f9e2aca8c2c35318de406c1d091830ddd3a1630087511d090b0e1a182c2a30717f45d15153a2a63c228c0c809191e08dc8bece730de211b43ad517782ce33828b9d1631d6945c655686f9155d454e8a98078a2d31be48b3c731225d458e1b4898ca2a717f48a951618b0a37e4252875a98df13cc63751578de209446dd5153880231bc21d8ba2a27b2c9c57b8a9b159a241c53051358b7a36ea787cad115f62c0457f911116053ac654a8dc71525389618e90aa9a0309fc4194c31836201b25cac31f21552d66252800e846b201411a800d0c8e3ac2418cf0f1d8a2b22355c27f1861165e0038df08b1b342c2c6459380e6058c71a859a8b1b30cc60a880d1cc90d4e3558597100a2e54335865f191e16341fe84c90b260d4c89a914b00de3fcc358875b227a39ca1a9c4c9100a0d4c4188e7306a21e921a9c4c9100a32d41a98df68b1b2e542c68b590d6e3c225accd0102d6165c4028b950cbe323c2c691191c4a12945ac8ff29a0316342cb8b950cbe19b430b8fe51e1116365ca865f0cd6165c68088311c4a39cc2c6913d86a237da680c3a50b2e20145ca865f191e19b435586170c2601bc7f28fe2972b455c6808593227a454c8a584c90b2e1aac5ca844b07f245844d887c7129d45868a589a8972b164c7f88e25094a2e548aec7c50139455e6808593227a454c8a58597100a1aac1d088310bfa18047808b650f9e26c28a9c3a322a30e746f9513d9a02165c89ac805068e32d2680c597100a32dc68083450de13fee35e875a9c4b20146fc86a30f3e0d542cc4b598d621d6a3eac4cf21111ef60b1806b09ae16522cbc18d16b2202432f866b0b2e1324712852c8b2f1aac5ac87d50b2e197c33586870f7a1ac435c86b7223244e489a8df310120ac41c587a509aa3fec4bb8965129e253400b89110e82456289ac80907423f34856cf011cdb1f3404e47bd8d562d643ea91350f7a0e2c6cf4cdb9012184c85685908f7b44d42cb87bd07551f5640480751cda38d466d47bda26a1f542cb839d227a0fec3de914b8016127489c47bd92ba1ef44a7513d8cd6197c1588809227e19ac32f9137223241d489cc80909ae44f283ad075136144de4049168a26b0e843ea85fd0ddd1f564048613215a1f52899c8110b5a2bbc7538af0a25b2d145a88af715c62d2c59e9111164d447e28f85170ab613b2881caf31682440c5a64d9f800e367c5a75117a22e2bda1dec3bf077944661e88400a10b14648428ba2a22f2b8c2928b08a2072b7c5918b3922222d1a877c2a91a4a0bb2876cb450df22d2a875cae521d31f2c57650d9957643563e58ac28b2f01cc71a8596a1a72a545488a85151a2a4c8888a869c0f1f145614b599c0e2d62867c53b218b1f1c18b50ad9c6a0f4403750ab85520b6284bc85b17a942262fd800f001626a2842c0dd20a3106c01b459380e6164a802c09701c53eae5a18741167535d659487cb15f926b64d489ac96b32d6465b85970d5635d48028fab080e003c2fd8e6ea03f002c00b4fab9aea3eac8028cb70b2e407c00785fb12a540ce29a8afaa03f32dc20286c30c92407c26b8ffb0f8a253a80fc2b1101216643d2812b0fbe00cc8465005901232dc309859109aa3f86842894e9f5735d465b85971f5620247f04fab9f563fce0058fe3800e37ea7f0c591099e3a3a6bac809196e165c6ba83a11f9a3c04670897b1fb71f3c18b4b59901232dc3558e6d19b50bee17d8ab105ea2b2217dc2fb16b11f5e3eb87a49f9b18042c88fc989aa135c0374fb996662bdc5718b51169628945934fab8bf63a3e0038e8f169d3c260038ecd96721f145a74e8f8f8e2c12736c4d509ae01b2732cb31168640145a44e4f8f8a2bb453a8b2915b22a4458e8a1914ad382e5998af715c62d4459e8edd1b5e2c9a704ced916a1365e22484089aeb10ec1e784048d571aac6ba8593001a20246cb8d751c0f20241a3852c9be7320c76a4ddb8f962c1a6eccaaf0f9e2c0a2c9c16b02c632d42c988051c6936e61488ac09a173b0c6858b309b3f001c3e48ab09b2f191c6474d758d56005440491890c8619b46948d59001a04a40b585931c6a08fc20086eb0d661d6a6acc2b704f6351611c81b09a530e8c1d2800c9a172d0c37b8b489a0320243cf8cdb868e1662647c27f04ee1baa641c7c50f922aaa2cbc16b02c6164e2c9879b0b2d312e1d483a7001930b67e68fac8193043c088813f019130660038c1380ce2c12608cddb14e130061cb90aa9747133c28b4b9d90c62c22460c44b0876145a3c6c8c115d51b4640086d08d5720243c686aa97331f145944b8d8cae3b5c54981bf14ed)))) (q (q (ReplayFast.packedGroup 6 0x475c20283d109aa20242cc8fbb233a0f548d390b7046a0d7c17286010bfa47142c6885f05622d922c6c6af0b191f7e5708af514fa2cc45928a1914bd0b961af91d7080a0f4426a88090b3246741ea91a7216e08d417291c50fbe16346f982b1065631f22c6c3e30d0e16323efc3d50cd61122172c3d109aa20247dd800f0bf628048ed82e50d861022172c4d510120f447dd800f0bf60f5400a91cf1cde1e5c3ef82e4a3b70f5433591c894030f8c34383fd07f228028eccaa70b5a2a82844d089163d475e11a90b7216617ac4a951cf901247265b08e6ea38b0f543d58c56a36720043008603106a1d3c00751a7900a112a8ced0b70d621af4204840507a21354404859907aa42dc3d5880918ad45fe0a2917ea2a72b5c575853d14a944064028ffaa16f101426a9153002a185c66d4f799ef218d27b2ca87037e29aa65bca9315de2b1458f8c7b14b12e862f58e8e8dc31f2455446c583de0a02360c7cb16011abe1a69154889713547dd90b71ff6003a202c6c10d5e20246e0823507c61a1c37084050c26164466d91cf174211741b4919922aa100c65b8d0b08961b0c3d585010f4a34840d591b313ca467467f44058dc21abc4048f650b32048c77f88090d5e1b847b28599069a3eec89c86c11b8208d488086c50c0217f4006918f22aa10143c981ab080e100c22585011a4246cc42f4405901245543eb87a523921eac12d84050d86077a8c7c845136d1b1640486af0dc23d942cc834d07c61a1c8aa86c512b21f1459a8d0516514556335918ea2033d9489c91010bfa41d2880cf6523891b8636086af101208d488086130b2216548058ba10252096c8aa883710761b843eb5155a33211b47f08647234d440611a858f22aa44042fe86c720e947563e589b0a3a31c0c7d08652a20308d42c79101238b44e47f05101a38a08d42c786c10d5e202424e86e7196e1eac88087a4a38b08d42c786af0cd6197c85b91011bed468e2b58910a2cb45943785155a3321b068a986c08b1f20244ba858f18611b9e3d088090b1e1b9a8a9d0351e11440615c834b00da455281ac5fd183130c615b91c48d8f180c15c812b1382452a360c6c10d5e20242c88595201611b43639153046e04a440486131742096c81a8c310c8e3f8281ac129101240d47f146d18f7e0272363c6d10d82202411a86c71e121d1c41d46d18d821abc3358ba11bed1b165998b451a0a2d42360cf09220247443578235234604a436291d50d823fc4368800d0e9e08e40f58299050147568e8843b0d951b168e886c50877112c21d91831831474e5a08b4d1a0a2cba8e8c8090cd61abc32f85132201473e404900aa2031abc66d8f65227244028e6c80906d2402a8e3c06d0b2d1abe357879f238e13243368fe4a3971f2c58448778df221dc75351c9901220dc69386011dde1d62161c2c314f946ee8dd8af0a38f133c60c4d47967e2b146a38a76a38b08fc1ac51bf95821bf4562458d9a1616343298b8b186625a44a08cff14fa2cec5a48b4315961cc473850898b5a2bba2c6cd0b16522cc45968a7315822cac3c68731052216348df4d059a0a3b5a6a2c00d03e2351236ccb3715da2cd484486d8a1db2d1487691669a8b351400651c39bf23fec3ad4a01940223728e0d181211936a64028ffb216e36a20d2c2a9064242ac3d281a513e146fe4a0876aa0670a445144f399e722b448198ae4a37b422457651bb969216b45905089a1122cea859c801108e42ca8dcd1830fb6128c20e51b7899e17ac2c851b585523d0c14551b385d203e417851b180a2338417751af894210728d6c6f90ed546ae04b80329ab7356c54a425184a206c28d4c8f91ecd23464688b4ea16f201423690b6a34f08ec6184c1b806600d460d4f759eea2b1a618ce73180e30c43ad51a5980e0bba8d1c8010b2a16643008e34a3431f3c57f51978f460bc40289197006909263b782490ed1467e5268a6b1e822ae28cdcac31a8e29d28cbc7a3231707c417851898f962b92792cf25144536e66dc8a72a303023c01950898b5a2c727fdc6e904f21bc20e4c1c903612d965b281ef05d20bc419490049d0b17ac68d4e27893e38d2704c51b011e26a26cbc7c91e012e8e28d87a501ba191c0194b878f460bc4174831f1cb12d9e17582e9006607c46704b6580162e1c02882f096b32c8c52e853915e51d065998b4516a238245b38e1c858706fc54c4235846a13541ea82c30cd646221d5c3ab0e721ccc59a43ab966e1d0459f43539afe2ada161c809046a2d6426a83ab07aa0f441a982c309f22e8a1c8c4d51012465c71342c3901208d45ac84d507560f541e783d105860d4c2048d970d7a2d943aa803d00b23a143d385d322a20e42742c4d517472d942f6c80908932d846f94391801e17b425342358586202411a866b0cbe19b47f284c9211108d65d18353058646641f186872036101c20184c90b72170427d85bf00b6113c22486c3046e08d48c0864707221614632cfad12a522be1cf839d09bb457429d439190121a8c13f8ffb094a3194037423586fa0e8c1c883a51d0a064c11a800b208a33841dc80831b6e005c48984dd0e06194c4578d9a8b2713247d685930a352e8e1618ba30cd6197c336918b1fc92e8e1a982c3233231bc2ce83e30d0e406c2038403099213e42df86c31a1637045d183a12336279422e8817233b) (q (ReplayFast.packedGroup 6 0x48560ea8e24a4272c845788ac7152a31ec52d521195fe1cc4581520f954e2a845408f55148d4836251849f07c201ba905c07300e21d62600cc01107548260ae81670221481e4009068a40b20041d291d700d5480638f89a1024645524aecf09206a4802363cdf10e9e0e8c400895d0d8e0ae42c451eb88da47aa901cdc1152d480678488011d5e164a8ffc9990d9941c61589070a3fb28ac8f18a12a0e30e848388de4a3f300340078912a2ef1cbc83f45ed8bfa45dc8fc45898b1217b2844d089168545de40084cf23ea11048348e630e9e45da8fcc801099e17f48fa90691cc61d3c8fc8740a3f70e9c41a51f98bfa20040b381630b3611045d051f78746476c036444b8c8a11bc22551f5900217f441949e189aa27828f9c0d300653fae39e87611fd62daa012c0a9004947c670785af004915165f38f548a7f151429f8ae8a3df04ac03751ed898a114a8f5c2531a7d066e264812b0572066a8f4c25f00b5479e51881b71fc1479611f81b09c630d8c02d4c6f8f2631ba128c2b704a1174e0a385d297c7195c5f180868e271fec2df87b10e26208c3908e31027614b48685045801e4112831cd6d0691306e19181b71462306a750c08100fa188a0dbc2b3036d25768ed84c9100a3a844ae8715133211bc02d9062a3c7020403d8a1b082210ca8f0c35f1505066e05b819aa073191423782529a7f201481c46138572184c69f800aa3bf048c2cd4ea1a3b625743228ea0a3bb201409582b90c2630841ac85ff047a002a8edc647056e26d28ebc2b90c25473e1cf839d19b540e602d90389b6f002c6db51c7a0de2a628e2c35f1571470e6e08a9881e3033407849e18c8a27828e0c2371b7546ce03f807d076d361e2678369100a26348054be18d0e0f8c6c38234849f093c5f04fbd90123ef28d3c1790c45056603e807f076e283a09bc159026e063a68fc5b91a3d468e0df8c5c9abb24e460a8e1d1aba2eba746c0dd082e00da2a3ce8d149a151c567519d95b22cdc6998b1c9e7f2cfc58f8f3f0ed124fe3db893e81a30344019519985521edc33d82d90c82190c8e0493f8cd224fa5adc4c916b545f687a919903e245f2220c51f088214628ccc1a721e945ce3338234a2ab016c65a5075a0ea2b827f1c3a50746002c7f1510188e644e285bc12306f541d656785ad15a93f8e1d183a51fc541a63008d40a00b1d3441c4dad873e36b27dec2b706b20a04094800c9ce713546fcc46f07c237e425191c29bf725d411f81b108da39cc13e875a9abb167422e85908c2704ac309905700b644d475a4415882a01ba68bc7950f2e165482b803c99b7002c6fd4cc5856241a2651c74b047a39ca637cc8f16c931960948eb50b292e86393851e96cb1d2c4ce4741801e33847de46cd88da1d246fc466d9b822a6a335c1b3058d076e0ed84f28bdb415c02d459784b6016a27dc25b1b7511a6234800e89e70b9428f409585ee079404a444983ae36ea21dc25b06f508ce267859b025608cc118803708360b7a172c6410c8600ca16fc4d5001e04a42cd423585ca458c279843b080e135416f8235089213ec40090b3196513ee279843b0892101c26a901b05be20246598d0d12a51126404823505ca13cc21d840709aa0b7c659901b09f63c2221dc66d0cbe13cc16f82e5046a2024224843b0d6e3f9485988372232135441e8ca288770b948b1843a8b27001c59c87cd1561160e57484b5159d10ee224843b0892202427982df05ca08d488c840109aa0f3c2cd813d0ba613ee60c84f99d5218bc8c14449901219b432f866b09e63c247f284d5089113ce2c182df05ca17b480d8fad0b26200411a883710921f9473185b90b7e016c27d85c109e613e426483e31b821b3422783f90d86165c0948193022640141a682eb10bd165e2cb90571aba0ac415c906913ca244c00b91a3122d1b367f8911d18ae166a2f6c593100208d42c182e509e6132435b83fd22aa46e4158885e8b27160c16f8593203631922c9c2e509f2132432f85ec8b073c2417282df046a160c40085b90b7e0d7c3664583846a3c2440082df1cc5101601b80330a390b7e16f8ba10bd645cc17242df974217f42f582e50b12161c2c1823509e6016c16f83f920ae165c15c89ac85bf0b942df84f3080a1eac5d085fd0bd62d942c285870b0616741f1868718de406c88e85930a361e9488082df0dc30d7c43042df8fde0b7c3a086e10f922abc54f8d17156531be172805b0bf610142c485870b0608d48aa83fd18c2164c2cb82b900d92e86172916312a608d420290b305ca3ad45b28ba105ca016c11a85890b0a161c2ce90570f4246541f186871a1623746628d7497430b9402d82350b12161c2c1915507fa165c15c907496cb101411a919916ca21148d94b6585ca101435886bd081216fc88e85870b060f8c3438b650f5616745b08c830e812d9617284050d621af4204805b233208dc5be440585ca458c20282e51d6a17bc5d0440585ca101402d84f3079e16242c3823520ae0ac437791831b3d280611b803c880b0b9411a85870b061014203915505720adc8e38f08880b162463785870b06016c2dc859720ae0ae42024597856e08cc1ac440580da165c4d642e5880a005426a83d107aa42dc8d38a0105ca336a3efc7df153128063fd8c3d0b320d343eb46af8bf617fc00745938bfe16362a6859285cb) (ReplayFast.packedGroup 6 0xe9474546d98f960d54874895310be1d7c5618a91031a2cec58e91bd0a4628ac4f3899f07424aa459a86d91d4e1be44b4896b1392379c49080b114720b3456c92691afe12d41f685df17721db2954d22913a247fc04e52a7859a295a662c051001e33847808cc51c51490e9218b50876b0dfc14483b48b7716ec77652a390121d7c8c788452546481c8b7928d07714a9653482cd14c94a8e4048a5b231e2114903928d1b353f2e3d486b11f954a6e0918358a51b180c69748e78f922a82308c3b711c6239c60a8de7102e18443b651a7a34e221a10cc2190edd0d560c68354a09b413475c4fc79ada3f1a8b1ce1b0ed21cc453b506185121daa6dec80922c6208a1aad28d20c22a445448a87151a2a0c5478a990f8a2a6c6de922906aa4a647d84dbd95222a5434485ad0a46270c5038a931d6232746de8056a0c3418446e5299874a47fa830d0611ae948a694c82b9025627028ffc12918624a82830d28d23fe43ac83089e714562bfc58e8ac3237a2cdc2918703102e259c48488d50a4e28e427383f1004a2b64043856f15560cb43f886870d86413c53a5061a5361c0c9149060a54301c430182df240948a638186e5121203b470b922915762afc4e58a0f0a4616b401284e6a45348a494fc7cb15f548a638186e51d7245bc3e5922914da293c94ec56f05af1b0c16b529b8f962c0a16fc46f05bd4a664048753047a47dc3228fcd88de1bca1aac8090c022744236875117663f247e6859b19e21cb41aa86a2a52f33c43964c7585620bac63a82f0a51b4a344a9513f8c8a44fa94ac56f0d7a1fc2946c809231e2114903928d2527180c948c09d251f1f2c18b528d908a01e441b51ff80ca254a8efc80908da477c8ff528b8f2a31bc38a8eb5201531964048c64a5131f1457b526f8ad2276290fc84d10024a249038df1243e49ba944c801109a20dc903921ea50f075475e92858456089c13781f89f9718fc7e552838f9a2a72940cc6b1afd49fe1d392708c9b0ca43264e83866e3a0a93ecb330e2e2d1292dc6bf24b5416e2b4905a853f0cdc14f4c8b90b21af425f8c8a96bf0e645af527b8f9e3c0293cc3390ade436a93bccdf14c149d63e78ab4a4e70e64938c84524df1d3c41a47fb8e621fea932c00b001e003449e52578e622bba84ec6c3213948ee31f8711191d111e42887a70d62111c3f5521d90a21e9c35f925689231af42b78e5e890f1244243876c8b5f02c42d784e68c27202430948b381be22ca838c01120e1197632f865c8fab17fc3ea401980fa0062099c16b026531be3c88c6ea2cb20248eb46618ebe1982823c03d208d31163ff8c44807f0c2401f50e58c824992309c12b0c254216403916487230e941c84e2f900638ba626c68f18991e1e3d490e48b7716ec3c35071856a48ea5bfc68924390c6e7e490848033006418d413380e204ca34ecfe70d391b7e36f8b7e94831814520440d8d3610322c4c80320e1161e2c38588882b3f2420a44f9900213e216fc80905bd1ef60b587bca30b20048c24d4585663512010c53d0041402e403900a98f714e463d4c798b3e31e271dc3a11c752dde3da8b76a3ef1d4c8fb4eaf90063aba68bc7911a2d2d6e3dc8b5aa32b201c8ca41db8f3e076a279c79f09e53f364008fcc9d0b1524742514ba296438a7c0c84f1f01411e12f9046a4b3131c0d143118be60c4260ec7ff18391c6e3fc871a8fa3001c3e8524f875a4962916c5eb249d42e63d5922c9863201c61842fb85760bea2a0c5f30a813e8e15690b888f31eac7d1446588f21192936c8250ecd39662888e58a4d70f44238403d84be00f2934c5e302e61872933c73b16d5468658e8b37166a1fec56c4d158a32345428f4e8da3422aaa5c0c5570a323a3428b498d957e2b143fd8ab69043156c3f847fb8dee2082223c8510f4e1fec38e8b81187a19044c6825b04ae391c223878e8f0f170c4c6872104ae1e3c3c384c097031fec5c050838f8a2bb45488b3714ae2cd4834c0af21052e864008833106e41a43a78ba0a4cb1ca43395263a4c61a6c3498a78a4c72b7434a8a689d7b074475e526190921fb292fc56d24b549760ea83311d7a08ac113829903f1453e2b6914ea4b70cec3f95259a4960bfc522525786761fb292ac3331fcd494e7eb8622a4a30cec7f3524f899e154c28c8d0d1002211c5c24c038f5a300a926c7ad06421fb214fc29f045208ac0cf8e3ca4970bd417c8a489743200426785570e82058c0b38ba10b35492658e87c5164d491e5669243153549163478c5ca48745bc53052418d3629ca91fcafd15122aec5368135160148f65478a631ce22a0a91dc0dd211948e62b78f28a46f2a6c571907d14fd48d617b830d148d48ce670800b019148c61d38fb6a45f133c2ca85910e4e447a13dc27b03f146665a4873916a10cbe3d6832f1c2119861d5873116891976330865d233141061548071072a07cc820522d899216e42af84fca03f003480f4209855a0822896c7c5225948ae1f88ae2a3f3002c8fc522996062bec5688ae50e0636ba8a3c849228d489e0d980a3215548962b68f289d9f067c01a41a586421eb476782a9034a1e9484686452301488e1f88b8ca443004c0704b73899216fc3d88b72804b02c4012521f87320e6c66d521d85121cf4514521b94d629c45318a6718f6290a90cc49f08e5485e58f817b14b1))) (q (q (ReplayFast.packedGroup 6 0x279268ac851256d111e08384471a2a041c22385570b1e37ca705c6fd152534563668df298df133c94587d90a32319467046cd8aae0cac8ef8d1518fa1f642e9c0df19c116ee4d480e11d2d111e6e080cb0d7e16ec2e98b51164e2bdc2238b33167a2b8c6d786f51c16041c84487930e8231bc36685ff0a7542268a592468f1b204440790890dfa1e3288fc4cf223e166a828c68d1789174e2e98df291db2afc55b8ac111da2b123a0c79325161d027dfc2b71f7d16ee3d388510b7534568ef832b056220242678bdd0a3e345417581ed0b360e7c029812b20a1477e1958c7d25561f523a0c4cf23be31943a045d39b82041c06592c10ba64b2e3e28aed163a2b0c52b8a9122de2cea955c32b18fa4aaa964ca4b14b237bc52a52c18f4e214485245d386560ac464392c0888f041c06584470ba637ca896c0af01ed1f7626785170a321f7420c912ca10b421456785391495421629a854314993f2e26785170a321c9c36f4ca38f522024267863f1f961c4488c8ca3210a166c3578400a58f2044559514b867620822e9c7a9099e0ac4195913718fa190432192b10256037451880a1073e174c8a552bd898a1162192c7ad06494ae655c8a4d05fe2a82943c6b906624a1a95acb1b16422b5466c8b1e9b532f2c0298c2497a70144395458f865641ca065c1070b1e06346d4855717a6032c6f952afa4c62cdc53a86ad15b1337655b91111589032e15881071b52156c0c688610b1e133c3d491370c82190c7f0812b01ba02848d0908d064233740a380caa3430cac743512d89da352a6d4cdf30b1e0634430810718824abc6fc8bd31f724aec8968b3d159a2ccc5a58a7f168a36a454d512d87562e6409a87c5147104d65a18a9915962d2409a8a7c9f730cac74c4bd39bf23ee45e9912d07564682957c4cf0f521fac89b86b70c82190c2d180dd13514aae2fd85ff0a1e01445ee5297a2722cd201fc539007d48be4d281ab05e145f622b83d504011f562fd85ff001a1f5263ec2b1073a31f289ccb3714ea1bdc7384edf85ea0bf45314e9d94fe2d146d4c661026933c65408aad153a2abc09a8a64931b2b1c4c68ac099bb438c89c85fb08e52d9e09584cf2576037466e47dd899e145c28c83d70dbf13b42cd458f9b82041c95c880b0b1e19143238fe123ba04ac61088af1be5163e2c792ab2572202c0838b671dbe1f747f08df3020e133c40482b70f4a155c95e9297256a202426785190fb216442ca80df0dbe33825b3c58f25564ae44058809020e133c74e8da9255e3f8415b87a50fc233c42fd85ff1be636b45b34cf1856e202408392c71bf645f40ef8cf1245d4b1e40484cf252e16542c8812908da1b7c3a0517d847e20248be89750dd636c4236827f0eb54abe08392b91d3a202c40484cf23ba0ae409587a518421f849638df29d3b4aac2c792b91016202408387dd255e3a7494b8df31e764ad62fd85ff1a8a09740ef4f3b899e145c39385908fbb4aac95c8da9020d163e95c880b10c24aac08384cf0fba155c3618e9f1d321fac19587930f2e36a476f89a9047e3cec2fd85ff001a07ac0e4872d1012323c2c74f3b899e146463280e09dbf20248ee812b18423b7c2ff8f3b00153b7e75a90e28fbb041c3ee87931dbd337666e80a0a50b3ad49174edfa56a37ca4f0d24315991f7695c92ab1016202408384cf13c201146d49285056e1e9476f87e10fba4b246f9422984e608a2964d1e703da0e743954edf8022202408384cf1d3a4a5c964922f0bf617fc20e8edea59308fc15b84cf0656479c0f68dad039217ec80552859012133c7f092af23ba0ae409587a518421f843ee92c71c7a4a12963c2b901ba0e741cf805105d936a64058809099e11bc6d492970b32048c962c25f06f54abe40484cf1fc247740958c21083a145c28d85ff19c23cee79d8c8e93c34ae440588612556041c2ad833b21361e5c4f092af2587321c6f94e9d847e202426789750dd611b4393875b04fe163c28b4c8781b2321a4f0c809099e11bc6d492970c2e16647dd8e9d1942043428a840913c14abe26792af1fc14b062ad8f8f1e860e743ea52bd856220240838da9257a37ec95fc25b03bd4af62ab84cf1fc22e043ea839d23b94aee1588f8f01b20cb47a185fb1b5a423295cc18d12b14ade4408dbca56b20241589137065644fc32392b1146204ac06e839f18424ace02982eca56300cc01a82eca55f034c095851b18421072956c55b099e3e3c06c91370bf6344428d52ab820e1ea431f92a3a26e37ca946c3c7032305040c84cdf9212337a083c35f020d4a2619c8fe6a42f202494651bd8f9a2aca8b3c29122c3448469c4d47958a485c6a3510796522b045398b31165643a634a9166a17f0e840db4bd3965a2ca458d8b3117a62b5a787ce791ce13ba65cc8b329bf34a245764da989aa11bc6d48df91ff645846594a1d8c86190485f8ee88e53016439448438c7e0aac0e891e4820f370408343558cf608d433a410786aa041c5728abb1512254c50e8843154528760c68b0715f61ea41d090e9143a1ac44228f1b2545287657d8f0f059a2872874d22913a247fc18b4e8b8d26441a36ccf39059a22da083c35521d21f2c58e8953031a2cec8de881112d6248451c8107166e1b64397885f059a41fc56c85d51af9041e3d486b11cbe463c42287ed240e0404083809d0c06) (ReplayFast.packedGroup 6 0x1ea43d68cfb0f4e3e3c0c781c910b2137c31d84bd17ba25640428ab90fc2317a042c2e715c62b34599808514fd0b9e64a881112ce1b945cc922304a71f1456c41c9826e1e4406589530bd61e5468687270b3604a42a98f3b226a08cc2ce85190f521eb467d87a70f2e1e4c6fc843b115e2eb4173831b04a606c40e48d0b036632543aa893d101a24a45cc443b8f4e1e442f587951a1a1c9c2cd81290aa63cec2ce87a90f5a33ec21d8d0b12b2204c4b386e51b8a32544ce9223209e29a26e2c32b17ba106c8f34bdd97422f7263ec52517dd2f766708bdc98af216435f925e97430cac63e4b678936114249ecb3d16962b3474e8b328eab342c5a88fab1e1d10ee3cb87931a2e45940918ba1258a10ec6fd8fe083bf010419d80c8826f032c4a985eb0aa60634404813710ba3d848128c0f1f961b0c0ef87dc826f032c4a981371b821d5209bc8090bd6133c2a985191a1a21646e287ef0e4e166c09b8fcb01fa18ec25e8d1118ad04de40485eb099e34346e287270b3621642a99137255a344409b84bd0c75137e26f89990d451d5606589530bd6063440484cf0aa61464686893d1f3e106420b8b670eaa418c01b82b70f4a06bc0d58d3519c2454415b88091f7a0d6412b90b696cf133c5b34f9f8196254c2f5818d127a343c6fc88090aa63cec2ce8f9f1a1637cc9568959101a259c372900b167a2b8c5a58e031665402e6518e070612420a7cfc0cb12a617ac267818d16cf2d9c6f9493d9012133c2f58d0d0aa61c847cf80d3082e2e043ee893d006d3e7e26788090bd634342a985190e4e166c09582e5254531664048c589ee31a5469e4f65a47a2a52787cb3b16622d245658a99209a29f2776c6410c8601b274bc6410c8601ba394c7292589316615c8c589c3f20244ea929b0875325664a8e1f15ad393e1168280853f216435f829f24be011270fd241165137be1788dbd80d20d626a6d067258934560388075101209e46038359044a048c21d4cd590122d8405286412201332e3e5809c996715b484d86c90fd52f76158832b17ba014c1754cad8f8a2bfa651c7c514ad31be5b28dba98cb44d48054ba188de185c89a803d23292d9e40482b1227e3efc7f0812b23ae166c23688ae814b1c841588b610c820b940524b658cf209743394965a0262ad24a6c2f519cd24f615c8df685bf0b7c0949165186201aa16fc07100e60b7a083c33b1d7d032e08384cf019617f44009079129a24f42ab91830a32106420b8b85107a2114665895f19c20e8c91487db22ca1cbc6038613056e1c846598d0b12ca03844bb899d16ca2b0c59b8a7516762cd47388d5d12812d963e689ad95662a745578a6523b23c3c40b499d9a16441c59649778d86452a4b2c5570d5e163c14280430fca3dc24a6c065019524f608380cb0bfa24f442285ed17421faa49ec107019617f449e8801129a4a124afc073171e0e948ff920a929b041c06585fd127a2004267907f16c231944a6849f195925362fe8801074220dc83f8c071a220a143f39182927b20042fe883d1c3e4adc41b9217074228b45d6849f223d0a6e14d83932519248e02c872c9233268c4f58a2f111d23b64cd89e3144e223a309c0370066147a0efc5571012133c28b85190832105c30982b70c8e08fc7df8d350f5a1ea426e838d133a0d740ef8eee8c27133c202918123ba0e3430948e7802e257c49e911112991f5617c8d808f1b0cdc42d86bf0fd91d062ab907281970d7c06546af81b20cb49598f428b872cec8288b30888f1afc8a540cb9be6170c3d387a90f5a1e5c06586af0d7a041c2ab8447099e4aec021878d11ce1f541ce8b6711da105c22b83e325962cf453f8b51168a1d0459948ed840226a428a918a91cf1ea43d687a70f26155c2678b810fb2319495f8d448f1b239c3ea8c6e8e831a3c68245c38b8637ca390c6430a25034e28c851701a6105c17285131351170e08386af0aae032c35e87f10b86111c40484cf056244dc1908fed0e421d048be90630832105c01b8dad245e3ad428a8d4c8e830ac42ab84cf0c82190c5b389a88e430ac408385571012133c7df913f17022d9c4d646af9be61c843d387a90f5a111c065810725761f7c3578741157223b456147418f5a1ea43d387df19f61e344b386e519aa1f843a08a71163e2c6c37e8eb88e8342143a047e18f5a33ec8138a4d1eca25523a0c5ad22de4b22357c7a70f2e041c3a085fb0bfe239c3ea86af001a002c3f092b091cf0e745b247219b82032c2e18447020e1c8457b8acd164e2a6c6f992bb24851c866f9872111ce032c2e18447020e0ac489b8919157229345358a8712ca2d9c491496595ea2bac3c681bf1f3d248e320864313292466223810712322b0c55f8acb156e2b1484285ad1bde2b04320864312ed2466223810712ca24645488a8d150a2a4c84285ad1bde2a3c320864312452466083891914331f1458e4919a10a16b48b78a5725921904321891892cb0ac408387df0c82190c5b389648e43111c08392bb1be5170e4288dbd1dda170c39048e7888e032c0838ca311ce393a4f2cab71492299c5608a19150525de1588b6712ed248e1588b67124524661588b671231239e0658d15020e328c22392bb13ca422474b88e6a1131f245534e978f9216b45548a9f14ca2a049638c9507e206fc7c2896693cb2bd45988ae107e2)) (q (ReplayFast.packedGroup 6 0x203c957896712d2413c6f38a7914e229a453a8e5d14ed00d606987ab0992200415483210f4a35b40cd81ab006a0f7c1c881ef08fa38c42c8447d8c02180c007439183e609f44c5908d1d8e20ea0cdc32105522f2c82182e881a709cc41e866304e6211441e80770f561324400885f0bfa15345df8fad12be36740cd87dd0346034c20b891705ae3384685899d07461f6c3978cf108e616442ce881712d2379c3e692971585066e42f85fd177e09cc41e884512be36747d6854d108e01dc3d584c910023f2c79d8727122e066c2ce8bcf0e42041c17289a9255e0ff41c88e570fb6028c07c872f18062b1c55f8ab708fa2b12601cdd11c6a2cd45558a910df2300a71ace3519e6339a71ac7cd15013746557894d15292f3e7d68bbf0a9a1eac80c8e57014603e45e78687104136763d584c9100248a47df8cd119c12f3e6858bcf15862b1c55f8ab7158a12d43988b7a979f13245e78d9d155625345484d9d9b3a3744672c81705ea33926e8ca8d151e32745428a931aba250472e4d9d954e2a7c55684b514392f3e5e78a949a432cdc9578e1b14e9300e17a87ab09921fc48b98c029a2b4a0c5614cd1899220046684d058dca03b2668c6010ea211b48f5859b0c8a47ba665cb3719271f345574c59832604fc0a18500980713f4281859d01462f4e6728816979f2cdc5578b2d167e0bd46718d051b3a422a5add2a1198928763988ea293631f2c55149298c7e359a114cbd3180e08a248bc567099243348f485670f560ccc5ad82350fe11316264856307fe359c67c84c508a1220e2b18c2a8cc746f459d42c98f560b221dec7ab077909ce139866305b6311490b83a113a23312331c2730f5648a495b92170cc6274495487cd1989198e40088830cc620ca441c7510635198e2fe885e8bdb159c19e443b9fe21a8c7f886630de509ce264880104e6180441b843b10650b262b3909a84e7200413982c90eb220cc8fa929285930b242f68c08859309cc42f82db242e3312139c2c9136e09ca352c66304690b2626488010b7242e42f78e350b2109ce4008e55100209fc41b85fd04e63cac42f427384f209fc3d584c9100231640c686a50f4a09cc2b182830fd61fbc3928235018a0b24281427390021eac26486a50f4a01c4397827f180e09cc13c8c59106e17f421082b1008a20043d584c90f4a063441b85fd11060aac15b806d122e1c944948235018a1fa471e82229253011471e8224922f1eac35c83fd12524392441c4c905560adc668806d11060ff42c289168d4b2004038872f04fe301c13c8c59031a20dc2fe87ab0f42324c35283bd100201c4397827f180e09e462c818d1dda1c9403b88370bfa1e8464986a50f5601142c38dc104e609fc68a8d21046a4342352ccf90086287439286a50ac64af411a91ec922f348428246a5943a370466843bd8ac61b0c3f543498f962aea14bcc33096a402203bc8011f0e01dc75a88491002002c1cc86a518b10a0e3d586b7179d01de4008f87122e0d241b083bd13623ad40d4884910023ddc6e88399052e20dc41a80430bfa1cbc1398cf9050601b43218c030ac64af48bf807698071b2460142838692212440081a91d6a26c448b8f771ba20e6441b85fd19f220d4139872f077a0a5c1b084c90c82332c1418c03980633426e8c8490eb2322248bc3490c8e191448b86450c8e2124037880116be37421dec5b90abe17bc85983bd210d374675a80370b1a4a3a1a4c7ab099220043d282b709923bc440087ab069101de264807722e61c9411a40778f56141428180771ba13bc64008ef11f0f180483c4ef190021eac26487a51d6a06a44248f771de22d7c007809d02ae47527bbceb5109220048a38397064e17f441a8ec723493bc675a81a90f5620047bb83371c22421c2a69291052f0cdc4248399052e20dc1e381411de13dde40084c913623ad40d48849215a0e6403690b3106e20d42fe872f04e6332c210828318060d8466883fd115d334646e8dd9255e35d46858cd11e8b29d43e58a6c99a33d1466887cd1d72412c3e04f4595b22cd458e8a91096a4054825876885071eac26486c9110645cc2c2850509fa05143f48282999706a43d583f90ac60cbc06249b19d6a2124400920724e60034007800b006e163466589b09e070e5c1938f189d6b212440086031ed135463d68d50880310044574c5b8f5a316a74ec7a710a61faa063c0c713e10f76094860300e60f72736ce791c35387e574919f15e137ee42d8bd89b8b01c403582b9024d35165a58b330d3e2b8a315c1331cdd189e313862b0fd5345e93a8b08826b04d45984b65965a296c53c802115b927965608f030ca524f657b927716111c5611b87150dd51f8662e87e092531ea45b248af8f523d1a1eec8091d6a0f720cbcacd1e8a29fa072c0e5032e05b2409c00f001a184a3f0cf7715b51d5657b8ae3153629fc530802116651b367c38b2689bf279455f443b893e464a18dc3a5074639b466242e79a16205c494899c81970ccc5e040858196021491680792165072624f87210b3604ac74b920c810b0d7c0424137892a18ea042c9530196154c09b85eb010a1f643ca8519039237ca119c12902ce345a0e4c7ad0f4e1e5c3ca879317021b3406f8dad1c3e3512042cdf3026e1e4406589530bd61e5468687270b3604a42a98f3b226a08cc2de859d0a32) (ReplayFast.packedGroup 6 0xe8c4de836706c22d0441b883b152e2b24603859305620bc440e80cd01b244dc52e8e0118f62cbc5aa889d0dee30cc61b85450ca647c432a433f963a2cdc59d893316690c66400874f172d07fe66081fe85f71edc6a941c9806a021481a41a3831a2cea0cdc58315e1043694f8b1c80ef4ad457440358336072401a85ef1096347a01ac077021a07243a3803510020c647f1883a821b00d40e48077000e1b1a03bcdc1033601dc1fc8b9b039200d42648801021a389c3a7874d0b22166c4de805b0252257c6a3410d973641fc01a8592814b10542cd40779736072440080a51ada01da052c0350392066c4ae88010f6a480429985970ced01de3628b9b006a07244ae810d067e170402d895f0da202940d1874d00ee28b20d1c035033607244ae8b9b067e016c4af80a5021a1b1438981a308d102960e487130336132440080a505f511a602d85c112ba28b425d8469000e20c454b8b2f04e62ce44e68a7a88d30a74601433f8d8a2e6c26488010b22165409484692432066c40081c9006a25745cd86c5126e152c83f86ee821b2e6c01a819b0392257426488010aca0bec0868129074a068c2cd8837082a1dfc22842fb937a04ac3ee859a821b2e6c0e48801033600d44ae86c50aca24dc02d895f0b82167438984c90219068e40083a5107504362b28193145a12ec22d804105f6068c19f80a301d2043217dc00705f528b60078d46926f13242c88595025211a423987dd89762d9a368c19b1002152c3ee42fb952e2d3413982fb17a51b165cd81c90e9e200466641f1874e07c415982f08c07281c8078a0285330a643624453965a2c6c52a8a731b7234e456041c983920c640e48453253200d40e492291fe5114e26484530b7e4732300c2fb16ae2a5a289c6bb1f3911961d38d9488a7180c30081c9006a48a43688df08393066c0e485b90bde2004264859108ba00d48008b5b1a16001c5a08b47169a2ce43988480882b126c1eb8d4a82c7482c0b1883a866b0cd475941c99b822e6c0cd880108ca1ed41ff85330b7e10540cd83ff0f6a00d4264880118020ac41d087a503921d648eb8eec882b2e6c232880103361ed41ff84c90a26140c49b8415025602dc2cd8cc10936114422986bb0085144e5cd84651002066c3da83ff0a6616fc0528415126d02960cd854b0aca0044052441583360ffc3da84c910023a5c2898414926f066c5cd846510021ed41ff8533006a16fc02d8e2f145a24dc41b44659736066c21280350992136c4008577000e2d045a38b23165e1bdc0c68b4d16aa2ce43988d5d12821da425784650b3a164422e848088cb371c25b8969127611945d745338992165487181230a6524de1ae886489031b4c49b8cfe88cb234c5dd846488f7120423d861a8a67132427e853321a1066e0038b9b033600d469f922906320da436fd29919b50c663a8846d176633420cdcb9b099220040cd85b90b221c9c7428cd283372e6c01a84c91002001c56f8b4116462ce40cd8b4d0632487c5a384b50e621a4c37c8e5d128224e476d845d0b2216745bd431999a600d40cd8b9b0dbe0c6402d895f0b250c6626488010b2216548718f3b0e4e04a42a783190a3d066e5cd8035099220042df8bfd0b221c9c60c8f3b0a3e153c2768801099216fc2c88bfd20fe0d9c7138fb50335257e1d08d9c8dbf00d4264880110ca38bc4af8837074228b45d69185093e147c2a786de9b3b200416d82b120fe415c3a7874d0252331218cc31909d935b64268dce9a8f003477d4cf185620eea66ac3a3106d334e01a8c1898074b143c44bcf874e19325cdc03520692e3605f8efe96e72d245a1909916612d6e4208b728e2720fc38949e58f623bd2324ca8d152a34b454245fd89821e222c2c00704e72d0459786fd1699066e26485bf0f621412072c1bf152d034e5e98a8c81672c6c56b8f5714a902962648013057204ac90280e721c613dc0504077874a04a4072403580ee1eac264880104e6211c41e884501a600d42fe8f8f0a9a2efc06e80df014a068c5c08fa7189622cc67083911f821f6c8b68fb71a161cbc61680c505e63c3c2ce83e3133a205c4b3896912da1b946f3887d13ca2e346a38cd32271029601a85fd1f5a153406987ab099220041d08b6107b646e201ac0d304e6211441e88470f56132405280b3033600d2262d05d257902ce2b189d90d6e0ffc7f680b3098900d606980a50f5613244008585065a00d41fc83a116c20ac432481af035637ba2c2c273108a20f439280d3014a3e9c2b187ab09921fc411a84fd0b0a20bc4c5403590021eac0698fc7014a158c26480350189262e15885868b0b200483f8b61050a06ac89840a584e620f446e80d304e620f43d584c90336029223ec3a71075066e16d8801074248a47df89d116b50296052819a88430c1c521439185662e6a052c0d304e620f43d584c910020e8415880a522ca18042c38cd4814b0e84052419b84e6211c42280d3107a1eac2648d0b0e4a066c2b3832d0fe21a1c364823509fa140c2ce80b7102e25a46f3839120fe1cbc79f919d0f962c0c57d8e5d15a10e463008603105e161421091b1036e07bc03682e90f420f820cdc07704e6211c42280d3107a1eac2648801006a34ac0cd832b072241fc1d082b120c6482c07182ea87231804301882f236207bc17782e9056a3b1a0cdcd0b133a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc00481070f0e366c42c854320890f761ee91f924ca115c22c83ff097e265429b90448e3b1c746a44e559caa1fba741c33b213639563f886bf10c138f62b387ab05ad27160a485d0844727144b982229c6b2bdc2d68b509bbf0aa46ef4e31985e1392717ca8509b6183c5258cff006a20f45698ae120ea389e621813099ff2b8c5428ab709b6292c0428ad30b3e176c48346fb8df63ffa42ac54d0666030c0608cff021e044c42a909e9c030ccc15488751e8605746504df195ce2c2c5128b169bdf010c22d4dcfa19201cc7838dc38c6618ec0a1818e9b3b128c22c4bf386563afa3a1c7a717e51b4e23087430da5365642e85691d05361e01e81490c8a0f448ab4d6d89961ed41fe8505007a19ea6aec7b51f21354e50f8035147d352e2f085d7156a00d45524d478b9e3552341c2910d2612d401d817b0c46247448f88bf11ee379c6b284330d063a2a68fd173217134068b88b7a99ff131c2b380c3122e173c8664cf18abe405a66bc0590b9d33565a885db162d022601d861d123a227c044922701ed334e7798b5093e32bec58385a115f1031e4f8808f018d334647b8f66999b2ba418c87dd09c932d677c8ab298ef3b745a84c65961a2c5c37e8b10986b442c2748c2f95c20fc4598486987e221a21c1caa507062af2601ca4f15f6358455d4c019596169455c4bfd90b2154c3f54bd38bea154c28c4b9b89e203da5cbc6bf17c92dbe2f9863296cf26f463080731af12d6e82b8c7696af202465a4a2d85822a6a4afc4c70a36145c0b4895e93a325ec6bc498993120da42e5903f1aa927362ce900c931327344c4881f2019262626386b90d8626f44c487ab223a45aa4dec54d098e26f24e6c54d098e1eac1de8c090fde0b2435c8331065625744c489bda0622efa4c4c95f12f701cc0b48c611f59257e07080130805257626387ab0a06031404780130ff32efc8d7851a8e272834212841515ee2ccc484895f0e261fe4593897b037e25724bdc90916662bdc212841512be1c4c3fc8b270dca2f1464f895d94fe13a427280af0b5a298490e8b508ff32574389c95f084a105459986e5169635143898b270ff2370c5a8471395ee2424042871316311fe63728af7166633645a287f90f4e257c21284151212214c272859d10462cf437a8e1692bf1b944c4895f12f62d424afcaf70a7a298429a8b27084a445c2908b3311aa257a4c4caf70a6a2c9c4aec425082a2ccc4ae8b3c92f72bdc5998b4b1c062cf24afc7a710a648947b0909b156a2b3466b8a7e92bb2bdc48486e50d1a2f140df8a7f18ae29844a7c0af0a7a13a249bc0d901910f0643a83c11e85223e28184c707b119ae1ff85630f563f3c283879f014619ac33c484f837e1a84381904890831adc59e8b33037e03b2418c8d519922bda40ec85b185d204e77b8af29003333c58b8b250b3e2bd23eed08515aa14f452947c3905e1f0a222c445008d1f6e3ca87971e960bb417585f50be2014a2e4c7fd0b911ede3fe87a710a6172641183690b911dfe83788608e27167c27246ef82d21822306c7a10f460f82304c609006a183236fc0351e111b462738ccf0b3e2c5a363c499094a18ea362c4cb099a253a21ac377008e030e06183330ace0504089401992162f9c47c891b086a006431143b5810a0cc454d8af706562ad419d8a61015e0cdc56682f316320ed45938e9d16a216944a643b595ee2a6c5668a6122de0ed483b8b50876b2a6c5668a6115ee27ec4d9860f02f645bc2cf81310a722d4489e8f5d121e2f9c42885dd11b621f448d8b4b1ed60ed449392528bdf0a4487b83ae88fb145c28d86050c0e02640198ce10ea62842236c7510839105657b922b1665033e20a8af280cf367c01ac035010a033c236800708fa200403385ef019e20cc41b8753074a336a23ec067108211f227cc2ff14b911f600380cf24521b7a236c46d0ea2019c2f7880117663f24632859b207247ba1eec00f203d0b7e3a9847c819f033c60c84f90b25033e00383dd19b6485c1ee800719b6033c09482de819f001c5a0806710822d344258b470df20f7466d85ef100204a41d28ea712d224ec41d86ef0e5e033a317c1d3131113e603385ef100213e2309c709219513e61d0907f093e128c27c91b68b2b340475443dd87ba019c2f7880119a90f7660c80671082001c5a6884b168e2d0437c884f159200d457983a31d4e164c3ed8b3912ce25a461a872f11aa379c52e8f7114f6430c6648a9685bf133c03385ef10021654052862f0a2d0b163a791fa80cf00d4042806683930b144b34067806a001c5798b231832019c0e488010b260e8483f8837031a2d3416f85ad16820f743a684a3168e21944bd893301b2259c52e890906b63d5454b45978252352a2c8c71f0f11160e5618ad9221229d21eecc19099e019c0e4858307ba164494c453f8a7e293429b8a528b230f740e48d871831160e005881287bb30642678067039200d44de85910b060f744094591874a34a400786128b0707240338c190fb6401c3ac454583ca082a16fc2db0742274416f8cc48a671edc90a446987da223a20acadf07e22cba18ccae916de2c6a033c035010a01c403a81c91002019c1cc88371076301c678859280cf019c40081c9074620dc41d874f10c9019e00381c906322d1c0338b05006a2bcc5918a3713e601c403a88012452) (q (ReplayFast.packedGroup 6 0xb743f4855b0a9a294c01d835b157e0c4c6368d6503660a2c60841918ab61fa42a682090fc61ea4145904103ae06441c5916d05460f1a16ed06f10522c7435688bf0ebe2afc14882dd0b571f3455342dd957e1ea421281fb008e38041548c410642197452982dd03660a2c26385ab0f4920a63d4842503f6011c35688bf065e2afc1488d49154e38041548c4106421974529803b06260b746b281b303c20a2c1748829095535263e68b1c9a8707dc8f24bf781460b447ef84e689ab13545fb4ce18b42408433e4cdb90961e6c6a1472b8e5601c41144513899a132c03587950f3e0ffc2894b5987f21142224c7b9089219d229fc53f16b1151e2a38a5d15e614f456f425d84ba1cb2662c80d16a132862ed8ae8982f2b542ed8ae297f32ccc58d85db1619266e755899a89af066c30d406f89ae1354035406d82d638e2035c06b00de01b4013411f900a047c2cc4bd18e06305a5e6cf610ab603643ca87970a363d4428c4b9f8a92145a27fc4ff0f2a141a5bac03515f128864248bd893532c1c4f88a4f14da26968b38810932b2cc43508a7c90d72c4c5818a5b16422d2429785d710d525c63f88fed1e0d0c7e18f8f4292df2dbc5fc85f30b8e037c5ba49638aba3e52489c84b0be620e2488cacd006a2af2473c89512c106560208f4b01b235c40af819490f7181c302802690af1e8c3cb83fd018921463cb87ee904f1ea435c92608f6f12d42d08b7a8d2f009c2fb8bd08b933dbc2e4468b90ba1fca313c8470fd516565578aa90d122aaa2a0ccc902e22a7229dc3a9004d13ce35189810f160f7c25e847089c7495c57844e187e2292a26eca57166e2c746a78ad887bb2b9c57c852309cd0ee60208962862f3c1c95e42658b3e3d5c6318e4a84b31c0c33e420185ba3dec7b341df8f56452a065c17b0a86188a04ec5f30b29020e3988f7080a31ebc42b403784b20a92018c17504c9009e0058ff2802f167c7ae400f91021eda006c7170f6d002e005800d0a75002e662800b1fb50036862800ba15a0034007800b03be009c2ad8d9b001a003c00583dd132a33840288bcb1f6202bc2a99045062e005c2ab926501960c9c19580831b6e05ec1488c9b113e239469c4027804e00c404e8cc480630034007800b006e338428e80270be6411410080831352133c51083dd132a167c2ea8795019600c43f7883d0772101430e816f02f604446cd4405973e246a04ec00d001e002c01b8ce10a3a009c2f99045062e005c4d484cf14420f744ca859f0baa1e6c4d28031080a20f43f2882b07724af4932809d1afe239c48d8c1508e2452433e4405801a003c005803719c2147401385f3208a080404189a9099e28841ee89950b3e17543ca840521360cc46cd89071f61101617982db001a003c005803719c2147401385f304020f740188db7080a0cf46c48ca1021510161008083001a002c0078317002e0a4401b8ce10a3a009c2f990451352133c51083dd132a167c2ea80cb1b16366c0bd887a8403003c005800d1352133c51083dd132a00dc670851d004e17cc822879510923d8461c8bd51b363ec47808131121e236c0b84027801e002c00689a9099e00dc670851d0f2a14ec3058027010621745ea8d96804f003c005800d135214ec18b8017004e00dc670851d0baa1e8c028820112de465c176837d05e60cac4138db709c625c218bd0ad19c2314c270800b001a003c18b90cf07bb15341ee431789ba366c0418ce100a22f2c7d8800f001a002c4ca831710a221641dc916f20890c5e006800f001626542708405065633840288bcb1f6213746cd80af006e00c42a08317010a13cc29b8e490aae182c75d44f3801a003c00589951b6e33840288bcb1f62032c01b9265214647e43d486b117fa100430584f28a8313843e3853a8a6f15a429b44e1908a162226ec32d080b003c006800b03bf0ac495840cb880a032c7f981df24ca002c006800f0a420f7418b85311b361eac2959045244a49ea202c1df24ca032c290800f001a002c1ee83170a5641147f9884709b9077e065800f001a002c6708037179a4a42065cff30a420034007800b006233844ca8405062e148c29490451b36077c9198da90f5a3c0406582018f9214ea0efc00d0016003c01880370a423fcc4ca8405062e148c822852524ca14dc00b85291b36077c1798339065a0ccc19d80831e023ec46db829104021adc489809d037e079410288bd186630dc27042019fe60034007800b132a101418b85291b360cb47808031006e148429190450a4a499410087c90a76211c86f45378d7a417a202c00f0a42002c0068ff313521e8c20290450a72366c35790ac880b003c290800b001a10148ae854087bb131c4d441df8a420034007800b006e00c4343809d03be336c34586970d220f720efc09d0d0e1484006800f001600dc0188ce10a6e005c34486930d2a47e493289110f524af422b84590b1e0ffc943899503be366c29483170c4e101229bc6870a420034007800b006e00c4670853724ca35241008bcd0a6e4994290800d001e002c01b80310d0e3524100809d12261a3c4888459097e411418b8e3d0a5e366a6a4c53724ca1484006800f001600dc343803108b212fc822845719c21ea41ff8e5f010a265430585230a3a0c5a29bc09d0d0e1484007800d001600c434d868d122247e45f9925d0a42) (ReplayFast.packedGroup 6 0xb8c04a8eb30f461e6c3ca879f0a16181c0139271196e20d43f587ef1dde087419e4cb78be6131c04a84cf1fe2181c2ea883d1056200411d8e8121a632dc5788ae9159e2bbc57384e30d263aee37c87b6996f32dc55f8a5321c22a9a740cb4914be2a64592835315e932de7178905120e3452482ca5b2222296211dceb30f3608ec75d42e389a6134417186070c0a39648cb42e3812a131c26787a30f361e543cf8837107620f442288470e5e200417182f105d23a0406682f30fca0cac9578399120a1f7e3a88753004d0e665a48acb14be2a645928af50fbe2b8429c80af06e90b8e3cd8837108a131c04a84cf108e3fc441e880110763acc3d181ed07321d4425182e305d603344828b491596297c54c8b2515ea29f4570853906121a0a482d2af1fe232dc55c8ae9210a241265bc7dd120a2b1c66e8abe920b20444b3889f196e484c8b4921a85c71f9c171851c873313443d1841d180e037c8ba851c812b2eb47f98849098e133c75987a30f361e543cf9001217a175428586070c0a1fac70880270d0e0cdc1cc883504f23bbc0d9890514a22c3c5738ad315162a9404a8a6e920b3b442cf89051ea628d63e6920e920b28d44824f819fb62bba5d6c84909a63acc3cd8795218240ec2a985f31f0245e45d650019fe63ffe2d58b1c9fe721243cd879517aa142c8a34d899b122bda768caed0f9a2a82461cbf5118533fe67f8ace840312d41488f7b128622fc47b8200988f3b7423845bb8a2e146c0b48ed10c161274374442789a2005400987410aae105c19585170a3605a42dd437582f612d40658c47123a247c44f8375084e03da7f8cac314ae2c3c59b8aed163a2b647a9859f1fc13f8e35c92870662377a214c64308513f8663180ca9fbf493c9258a829b531ae48a59287066236a27b9c7fd1ee53f6e52c8b1102622a4a7a9ca57161e2c740988a9088c311847a94ec78f8e2aea4a7ca4307e2253a1cac2eb05d20e547634fcb81c609f41cac01103e5035601380d5072a3c625f6c0af17d932866508ae692bf146c4af81691af2140a18ad0a9062a0b1429d4fc98f8e29b2050c0a100d50c5618a8f3b200d2eae01386090e9e2eaa06dc90714ad00ce06d80329ac32a346b08a828c930a443af8a850d5a1922644c80310923222698cdcd028634c214dc07105353f1e53b86fd14e53ef67b7883489c313845264fb78e5e26027d8cc1d188a390672080269e2b2a2478a85e1006a2a6a49fc5530c4d18b674887ed0aa621821e0c55b1b160ccc35c82a910ea03640f183c1063e24fc84681a71c024824029862d1dba14627d5c5530fdd354635c8d509f3f0a843c44f9d855a0abc0354f91a1ea0bc279dc5f71e753e1e26c87209ef71ab48844f77906e20d49058f6f894a18226f6c7f7108e3aa42a985f307521fbc6f682e1175b2eb428e4f6b8d6249322bcc0cb02f615e43104f51949a2ae4574817b1c3e2184474803512422b9c4008c7e9e6f18fc3888f369e7717e40134cd199a2247215cc2b900d53c5e3d5855f17913c3e35f87ab06561fc42a689529e0344841db4eff96a22c9c58c8cd30cfa31ac85849298ac624a242bc2bb0d9e2ccc3d488571dea13243628ef91df649f45a84efb8f520aec77a84c90d8a3be4179835f032d3be611f863f0ce63b749358974832f1bd43888b831696203c4b6887d032e0df477bc13b1861215e40382bb1666136c3d4837706562ad477b8fbf1bee0ae403588570f9e326277bc4c71cdd3bd6403863f1f7e37dc7a382b91de70ff40354ef18fe21fbc35e88608e931d243a5802697af0c1c5eb4eed8f922a92306c5571d661462221c33b044a0114221844d0c193b763cd879f0dd6127c3784ebb8f3e13442678eac9d6b1ea46fb4eb389a6134403543238646309a755c807073a43e274ec0bf02921402743c2910d420812742c567066603040874e0d80b640326dbd10d163136262cf8b189a331f9c1da44d789ae2ba2636c50910bd0a961528bf919f602144e1897f140e2a2c54a8a8f153631b454c825912ce25ac4b68909124221f47258a85253a23043a08a4510920bcc29c8a8309ce3c5c6db817b015a17642ee8bc698db200c67d8d89107a23046368823150a346454842a597f233ec6c482a50ffa0d9c54d883d1ee50a96152832b066235c64c88a809abf0ae48af49918f9a2a42152ccfb0d72452c5fc80850e823a1c0228e8510c235c415581d506c6264411592871abe0a926b8d085153235c448e891b121230542728a3d1d620f8c37a8e0c9d0b0d6c4138a9a97f333ec0428bf9066e0d843a0835b15162a5454c8a850bb610146bf4e3986b62a126f8d1451b352fe64128cfb010a38e42ed8a8b16260d9c19888610e823a1c5698df117f138e64128cfb04c60d9c19888610e823a1c2c5c7c50b1538ae5898df1161936de6bf8a85253a360c5224da98e8201122c5cb3715b2162c5944d9b95ba392c59643539eaa2f9c48d890706a5365e5458abd1616241c5284d89810a38aa6b8ca95148a2a3454180cb1509353e5938acd1696032e25a80ca98db2304290909b0fb923063618bfe818b170404240b9817201aa047cbbf1182140c04780c48c2f185c871806a982302145668b1914c24434414c83112cd1b464848f39021a1b4487547e995ee2ba4573819b081d197670c890285bb1ea435681fb117e))) (q (ReplayFast.packedGroup 6 0x131c3ca8bfd0d0e1ac45768ac315b22ca455583f1037e2f8a0ccc55b098e134c1968936830b2dc4427896682ef000c3ca8f6110ba2c72001c1850006131c57487dd151a294c0578353099e0d844008b25014f310c2734003812a131c0018af70f2a3acc26884cf03d6029c58c8a6102622f9c48d8ae3169612d46c4908506a6186c31185d90bba066459e817715ee04c448588f91bce2b8c5a584b5147e27ec4d982e31d161da4124826514fe10a45e88b3284cb0a1c2348f66833302540018a61099e131c6c4908515ee1e5475984d103d6029c58c813117ce246c5718b4b096a188c0bb861b0bba17644848967147e27ec4d98b3d0e7a2dac0c691990c2643fa001c4c7000602ce3e28aec8007000c26780ad8f8a2c3a001c7951d66134426784c7012a07ac05381850f3e02b42ed859f210a06640598265137627fc4bc8a5b148635fc25a891d1236247c48488a51bce16bc2728f8d0af60f941f6800310ce24041c6888484cb176c2cf813117ce246c6bf89248167167c2ed80b3210a292c5348131061a2f9c48d861b0f8a3d7479a81b3176902ce0c5890f17ce236c48d8b651afe02cc5258cb914d102b626384d11d661e5421485db0b3e162a053d0850332281c4e1897f152a29145458a87150a2a6c25a859f0bb63d5c132891d1236247c5478909114a379c27284e70af60f941f680ad014e000c4338901110a0e3453184298d7210a21c6c6ad0df6092439f846686a7061404a84c7099e0d4c0c6838c86a7133c2638095030a07ac2e18cff031a0d4c4f08af686a7200484284d706a6176c2868cd486a73a043948a4906a62b1a394c90710224a0452d44d79002328457a8d9109ad170e263818515d21f7452980af099e2c2c5d483c3999e38fa0f5c185012a131c75984cf031a20040f5838d0786294c5748b0b164a204405787dd1c310f0e0c68801210a0f0c55c8a4d15ee32846d18af4878706341c6880113c20f0c5658a5f19aa241a1e1c18d071a0f0c2ed850d957a45bc52843c3831a33fc8428199071a20046cb83c31bba04c47c684e50b5e225c40889bb07ca25844b5886f112a2484454857d0c3a05cc08d43c3831a2004621438d900229145458a8d150e2a6c54c85390bb636446b04223964e2bdc58c801714c107ae0f5850d18a6088a170c8e70af907ae3ca885b012a2f546f9418ba10a3d5427284e114a9061626784d309a23acc3d1879b0aa606c442e8185031a062c20e82e10bea07aa170c18d10ba1e546078553098e133c269851d22f2056c4e28f788317131c26785f1097a18ec319818b0ba106162a981b110ba06143ca87ef204a0b820c2c073030a17d46e642e189a6134407082e10a3a107424a83c30c750b8626784d31d661e8c3cd85f103d7009c11c838d1c5906c62a984d309a23acc3ca81b11cb217d42f881eb0fe21ecc195822283d706c42f885f5004e396475987a305c207ac43c822285c306c42f885f51cb2154c26984d11d661e5417088590e523502170c1b10be217d40c680951cb2131c26984d11d661e8c3cf86c90b860b843d9c33d0e5336b48cb45c3899e134c759823b0ef2385461842e185c23b3c1768df285c31ca47f24223812a37ca0d8c0951be6154c04a8045098e133c75987a30f3e0b8442c88530f660cac0f68bf3044606c46fc8d0f036630040578c1115c230bc29e8bf10b8530466878df9180202bc6088e0704a60c2429e82c711b22fd4274910b07e22c32600cca314c11ece04a92af0f66292452d8a5714c2297c5218739052239f437a86f90e5629623d9c0950f662562395c4cf09a21cac75947b3a55e133c75984c709a21ecc5788ab915ee2bb45358739225e1bd437c872b15dd1ece26784c71a1e02bc3d98ab7157a14f46008e3e8f67133c7598d0f255e134431b85a50d522c4c58c8a6f0e7244bc37a86f916221cae11f8c4712e918de057881112ce2424273853d04a62b8a210c6371492108452246378c6e0c341848a668c6f2a0c1898a6285c3154c268821d0a3a037c2a982e10f6618da170c4c7099e05240c685d0843b107424a80731b85025626384cf1d661e6c3ca8095043a1cac7f985530be620cc6e48c4b0946147417087ee9fe706341bac79b1d66133c2638095043a1cac1ba8a351a5135063f590e70fdd28d63028d4086eb025410e83a1098e133c1ba472b907a2114423872b108e21147f8883d074224244008a349f03297c5928f5515e9377655c8abf1eaa2922171c6870d26498c671842915ad087604a84c7099e1e6c171821d0c0a20dc41e8845108e0dd6400872b12120dd4907472b900224744b3881109bf2d245658a5f164a032c57043758f9a3fc2114cf81163d08761718095098e133c26984d11d661e8c3cd87950f3e107410e883710762114114851d01c213b4618920a84531cbc4238845107a011429087e70fc608a43ac83750e563b3c0d3822b006e37721bac80103ee0dd455c8abf14922a0c53384df061a2ed40d98f5c86eb4abc7f888011d8a0e647ed8375036647927edca9514c62914546868315090dd6408896712122354043920e84531f8c3f38847107a20043978845008a01c43a98eef045206cc957837515963b141cc4375a55e1f8c2908ff11002434c2d58cb71c5e24140578d15061237441ba82e6996f2bc455c8a6b149a2b3c95c8682843b) (q (ReplayFast.packedGroup 6 0x131c06c8f4b16c6229472284a1083a215470887c320da011c43a485591ce1eac2b3887f1606131c7228f2b114a3d2c19687f1006e2154836886110ea2624023485590fe2154581490181822e52473c037119e231e06c89bc9153201c5b048a5898e10ac7a54897942a100a43cc3391c2221241cb87910f2e0ba441b88351ca61294603485586724452420c035108e2c4c2d08b208ffb200c14283a1108e20dc69385f90bee301a3d9c7ad05620cb42b780d9063e42341d08dad190a3bc2222c4c701b20cb41588b630f66111441045cb8ffa0da444085cb18791ece1758111021e482405f81928eb316b462185268eaf1eac2b387ee8c630ccc2ad90cd10aa18c46d346138146339a234c59d1f350fd60d9808f9b56204201bc951000e2d1c59b80650f961f345818aaf0aae163c047803707ea1bd454a8c5b18820c8435b883d20e2342c74d86fb09a211a43ff824f1d9e1bac416916c811f001c5a38b370f962c0c2ab87cd155e01942638613108e17cc49f92251882023a309cb370f962c0c2638007168e01943e68aaf0aae163c53c803516262c843098c091e560a0c6208bd5011e2cb454a8ac70c0a181c0138c450e522d243fb80968e53168432d461396422cdc3e58b03098e001c5a380650f9a2abc2ab858f14f200d4589883d10922d2456385a10c261a1c35b8b2d0cb62a5439489670dca1bec59f8ed707c61cfe806872b9c8a173a394c67d1a161bee40181a48cb7204462889e88c272c8401a8b13000e2d1c41e8b490b4221245638b370f962c0c26380650f9a2abc2ab858f14f2316c3f88a9505e60cb44088ce712ce25b405188d510fa140c4f483ff08a50fd60038b4715e200dc1fa883d1092211c5a491bb158e2c84408916f12ce296c46a8007168e2cdc03287cd253a2abc53c82cd13d22cb21fac0351626001c5a38557166e01943e687eb0fde230455786b705e629e47bf8b2d14b606fc00b8b211bda342c14ac7ff1f6100de01a8b13000e2d1c2ab803700ca1fac46086870d6e184c53c4037800e2d1c578883d1092211c32d8b4923762b1c590896712d62354490803714f20a548b78a5b13d22cb41668cca852b001c5a388cf152a0fd401a8b13000e2d1c7498294806f109401a8b13000e2d1c01b8cfb152a4a741988c2b14b61d04290817b18fe2c0a309cb2d15e224945a586fb0cb6259c37286128df7233c0038b470aae2cdc03287cd0fde2abc190832d152a32ec52d465b800e2d1c41e8847169246ec4064613965a364c4a888cf152a001c5a3829507eb0c846654295852a29e45968a9519f62bc41218b210b3e0fd456e85570fe21fbc343883d166e2d243e6880d155e259c3728655036611a61d091b487eb167c1f886a719790a565968a9519f62bc4198874104862b74590859f0a6a32fc59b4243908e3eaa0ffcf4b073e3f1201fc18d08d100de56e8a3313de269c0fd82bb006a2c4c2d0867d12ce25a44b6890911aa24ec43e8037167e00fc179833b066e0cac52d8ac7155e3744098817b010e028c0558af107620edc0d9892707020dfc14a8c8d08c2232c59688c70372090c36b403f806a2c4c56e867d12ce24241fa86c300ca1fc201bc03516262b7433e896712120fd446a889f0d8628cc4d3860f03f61ffc30987f10fe63afc3c987950f5621245968af1158e00fc52d8041006e06cc0438aaf032a233a01bc22b044e25cc13780370de233bc0ff46138656332a1fac56f0ac6296c0988af086e3342c40689691bce0dc464e923c86e3342c40689670dca26743298655133625a449d8de711aa227c48481bf037229bc5338a7714ea26fc50191631db61cc42598e7d10ee118c2f583f5007e00945218ce51392299491f82b106e117ae47788c7048517263618b4b1a1e210453f45c3810a1eac3f8818d006a1fbc68f86b110c202143d584c922e613f48c880848b2f0db4364458b8992016c27e85010eae14b2286c0c12101135e3d585631de1133e2a68b9686db00d40c6808506da1c9485c823512a616e42af87ab0bd6452c5f28c2c86db00d40c68725010a0db44a9854d08d21b0c11a895d201a0b2402d835d10c111a62a687ab18121fc419b886086db063401a8725010a254c19887ab006a15345f28e55046a0db470643ed9f42196a1f2cfdf148e2a041848a9c871b2a9c6a58aa286d720242cb43619f6a2d6a1a9c33116b90b8e1d28026850f3cc47b9409785620e846e98835094a482c3ac8de504f20d641b580970259099656d8f7b14ed07ae3ca8003207a06646f9417780061e540bb8f61207a2174924417782ee1f340f542498d62397a0f5c1eb0332000c2ad80eb0f2a063454f8a81155e111c5328aa7098e2a842678aa5156616943ca8bfd10b21a1c35887ef13ea0fc40df8f8518bd06660018eb30f460cb40cc8c87008d07ae0bb80030f2a1d7c1248265008e06645538a6503d62a741488a81060e133c55284c715421e6c55985a50bde0df414388471d510a1e2638ab30f2a3acc268875f05c62ad484786f50e5645c2132c55b1d661e8c3ca909b0676321c553884712c909263e6817683d7214c2e48cb282ef000c75987a30f2a05dc19d8b1d17824b0a0bbc18d163a05dc5488a750006011c0cc8aab0006011c0cc81eb166e1f2417b84c7099e1e6c5768ac316761aa459e85ef0be6211c1be883683d7) (ReplayFast.packedGroup 6 0x3bec4ee430b859a29845a88af70b4a0a04566882910190a0616683271d262da449e41d9815e14f4885411d9fa62b4a04dcf5315d902666f98095812a026c38b89250d2e02646e087a9170604bc38886f50c7e047433482810c92076415c83c90d6e1a1c400839910aa198c26285070e320c2c7ac8ab88617205c4b4896d1bce21f41c88edf06151c66534853514d50c2e148830b1c35141e4ef8a8d132e288c58e8aa714e22afc574850705ee33942f7873b0e7a023c0548381036a2db2262c8550d0e13144ef8a8d132e288c58e8aa714e22afc5748507101a0bdc67285ef0e761cf44b3808f01520e0448481b503760fa2262c8550d6e1a1c262867083b31ffc3d284d103b119c635b8ac31e6a205c73c8d20898b4a0c40b89691bce1f341c8439990021e1c2108ff108020e645a48a7d164a2b84565868314bd100684287dd15d10e667f8842110022f0406983991925034e5468a53015e034a1ccc4211c5e12d41cc8abd15060f4e33e8c4f1bb90e667ed881722de25a46f38ee28503026c42f41c98f9a2a8a08ec0950136026434b8dc10f5218fc14081c9023a19e41fd81d910bd0a9e57f869514d907663ff87a51abe3acc8fb8d42823b1ffc3d489250e322e0c388867103b23e1c08e875108322ecc6608450823b004400a91f7001634a408e41c98c7e1ffc3d482810f4a1c446e0809b012a1fc43f58849067a215438b89250d2e026440086f5255e0a9c00a8f87176a05dc0d9839915162c5c5528abd0392205a1cccd150cc619f44b3896911aa379c1c8808717c50e465328f33153d0a9e20083d3115d0a066e080950e2e249434b809910021bd431f87a3056e0ae445783cf07c60fec14081f51e720a9c59d8d6b15d90a9e79c8801231235ac46e41f59cf6145a04ac09b0e2e249434b809910021ffc6e087a90e2218fc2908391255e13142ad80950f4a19245e081f50fc60a0415c82a7177a226a153c63f0ffe1ea404a87a50c9210843888717124a200437a82b7171e22bc39783e31ad60e62140c7ff124a18fc03a87531422100445783d121e507d63888dc1072213142ad864901361c64153863f0ffe1ea404a87a5183a0adc0fa897107461d4c11e828092e321ec697800a8c931ffc4248b5f07363074303800a898b0e4404c86970ffe370449287170e221bd431f835f0f523e1c262446d8f962c721c8c35f07210e6e3ff884916be20cc41b87510736002a1c8c0990aae15bc35b852101361c5c492869710021ffc6e087a90e2218fc19e89a90fda3e1c7a383e30dea3d44272890912ce205c8c3409b924a02643ff8dc10f5218fc23686490d6e155c1c88f4707f601ac15a87a5013642343f38c4503e638a2324cdc10f5218fc32488d7833222a2324c46d01321a5c3ff8dc10f52249438b87110dea18fc1c8835f098b15c442a92af098a2f4458344c58ae2215495790d9021a200446b89710a4219f44b3896912da24246f3887d1e8a43ac3248291060e13946c783e30fc622ba236c717124a1a5c04c8dc10f521c4437a8c1108da1b64262832d059a23749578855136a2f4657d8af914da2b4455d867d052213624dad2af0f521fc442a880121b226d43e5880d14ea3cd473649b596162a345388ae9101a0f0c148830712da028c43e869d02de0eda4b8ca6f15a60a4440b84d99cf234b2262c697013211b438887170f5230444928dc1008626a426287cb1fe10e4626c8390898b1adc23680990d2e1ffc6e087a9124a1c4431f83a11f0e3d1c262897103d111b65c18c2d1d660e8477b41a1964a2b2c0bd8a5e813302643ff8b83136a30f426684cb09de01ac5e881a10fc633da0d0c06b0f52249431f8679034211b261ec099185b1ea416549b581321ffc3d48b830c7e26d43d28fc11c8a0ad477949b581322e0c31f87a3099a132c0358bd1074226d2608c84917a92fc64b388bf1ac92f463a987511896002c08ec11d186121ae4358ac68a0f2c84538912f157d11b63ff86f308e2127483f4157859a1adc2b183ff00860f6449440999b821ea45c18bd1109202644ee856307fe0cf405f850681331ffc3d48925170618fc42f84ab098e153472289bd07fa02640ab847d035a33bc23686f293532c0c57d89a915752f8e3248a62821702fc2b3810a97a32e0c4fa885e8a0f00f42834bc195da32dc5744ba98f9e2a9a421c63f03a2210c8ed8d5903ed1a5e3ff8847172a0e941d18696972b211c3ff8837106a1d4c79d4b6b8d2a386c5bd8f7515992d7634a8e1a93eb1ea42a684c71812199c72249e994a6176c52846a98d522bb24cdce35164d26262d68f5492ff28c40db806a92f31ea41c849258dbe2494042495798621de45d949259706048c40287190f6a249249bc00716992496264805b0b3211bc48fcdf705730adc15c48cf8aa23212157c5090c1e175c157895683571e8417681ab2119215642a855b119d21560c688cf166e215464948e7a28a442a42ac951065a21540a9824290ab254443c8855010a2c4c5788b490b4a00dc59080c917e637c2064c0d9065a011c8388e0101911f6e06c87da914b0aac6fa4855966e2154649487f907a1eac14346318be6145a27dc0bf0b821402157c035162503a606083330ace1eac02380c31b4e3a140ad863101d20abc27d82d88c63131c3188d8a90ab239c795832d0ace1eac01b887f1606)))) (q (q (ReplayFast.packedGroup 6 0xf0a345c3270d152f26051808f178f06cc6464bc18ace45ea5dec56d187d03262ad80c88283139c05183330d3a05048404bb58d6e3fda5d9c7a90d622f225d1c0dd13792e6e06e85a29703153474845339bbe14cc75e806b8c8201aa5b6c25916d731ac0654b69908a42925b3c9bd0a0528e61f1895c94630cac72a4a118f56159c3f84707896a34cc3b88dcb04ce2232147c5350d3e0fc4383828f07d6250469640059d66078c2aa81ef00090c563fb831483ff1eac3cb8795065a156c06c8f43010a07fc28d4195865215640ca49f59e7620da49fc153127d1cce37c87330f6d15562aa8f4a936b2ca456c8b3b15da289458e49a9907a449a4cec12d0f49258e5cd84e692af2c9425a8b4892533cd458e42e790160b9a482c60f17f122de88b923689031b3c2404097806a025a0c8d0a1032111f601a847c8fbb202c4ce4719806a39ca36cc0bb174517be18385ee82c705940b141f589a207d22cbc5970dbd10a600a84288d8b0c246c042b38566321a34bc1251b8913ee7598e0886a7132427d42ad855a0d4a333c03512a5181e7598b808a8f00d471d44cd85623aaa18fc2a9063d0ad62658d5c846705a4119412d89960ad205dc2b3025901ae05d806a824304840354125824a01aa06ec0dd00d502de05b806a816b02d4035412b825601aa049c09300d5027e04f806a856b13340354091812201aa096c2b500d5022e045806a8027004c0964011802204b2070c01101c1038e00880e285cb241452940538552134c2a386070c0a014c1758a3105ca1a5a2a3c2a90cce1aa417580df180e41fa121c54704861002341c3130d051aa61d480528ccf134c33380dd1d2e1a5e4018e048cd329bc2d28a6a8ccf0aa460f44d38f46134c60f451d8832156428e463597063b72283ce930331134e75984d30f461e6c01a80df07420a140d38e2c898b0ff448f44c38ffe01d4038860905bd126605f85c707fe13fa236c0d30036254a1e4cb19156a2bdc56685a505ea023a0aac0af0cb9006e37a87110e2e2e0c09789251b8202540ab80d30d2e43ac0aa82a510020f24244880d12ce25a44b589091bce248424c925121b23ce4273801b098a11b475085e30bae177c58789db09862b4a262caf915fe286c4eb8afb15a217742ec84c38d2616d45dc8d2c893322dc2738b931e2a3d545278f151eaa175c5284489962e2c942eb8b06879320041e4880d11b90f260aa82a5100225ac490885f0db20f24166810d1afe0f4e56887cb15b10f264b5892112ce24247a987cb18050a9642a886a82ab0cdc413895281a7055c04a86b91b821ea44928b83025e1c5c388863f22960f240aa80d317e6155c46b4155900226bc5a489f714762a6458b8af5164a297c29c8131121e2f9c449887d123625643248acb03420c2463d89070c4605542ec84b3178d034e38b892502ae0f2440080950f521ae48a58dc10e221bd46f9864907ca122406982a507ca034c1e9849914710f4e1e98abc893345bc3e68a468913055c76843c9812a1ae42a987a9127e061e5f98df282af025435c8dc10f5224945c187110c7e055c0c383c903be15344ae8bf307fa26f4244803f0b8e41ac5b38d790bea3eb2244c7ff0956424c23e43c990be061c6164399961e065e3e58af8830f025435c87a90c7e131c26684cb00d6073433c84ef17e6217a0abc6b90a2624a204acb830132047404a85c7030e055c2638962830f02543888b83013204743d4863f0abe171c40382b116c23b2c266806b0282061c31a84c3092612645d94187827630c44ab849d1b5902561af87110e2e2e0c04a811d10c227d44a9411d8e2e02544ac8151124a370438886f5023a2a545458a911f16298c543890312d2379c7b891e0823b054404c89250e2e1bd431f811d059a1adc0c387c50f522c3c53a86a914ae240c057830d12ce242446a84eb07c619e40d98d80830f054438886f515e22bb453587390d2a061a08ec1510e221bd4957811d15e22bb45358739030f44bc8e2411d8e224abc023815101321c5c492809517061bd408e81870f8a065a1c8c85514b5065e52b818910ea39aa0c3c6f50e221c5c5c18925012a02640a88047255e04743d480af030e19745898a6f161e1ce4897835f1579061e95785210a7a409456e8ad914d2424455b411d900220344b389691212379c0c380eb015e1004885811d1625061e400880d12d624844b48de7032e21540c3811d961e047458541979496294c4f48f5a830f259c48487a9065a065c7948861030e21d408986d90146442a0cbc55b12a5054604c8717124a02546e087a9170604bc38886f516a22a6c58c8391032e2bdc2d281510a4220344b38909221602bc530855b1739054658c8b510b4a2b8c54d8b3d169620344b3896b121224840a88b27239635fc09881990baa3d2c530415196a220344b6887d12d2379c5a58b3d14fe1a5451f89fb0c1e40945668b6b225e0c1c14885ef09121cf431b8151076d065e54d839115c61c5c5a88711124a1ea45c186f50732199c1e48e4503321b1458484c517aa3cac2108196898b1ea45c186f50e221c5c4928b5115360f2472286c514fe2d2c77f885d159a0c1c0cb43c989b60f245a5439989b62a6c1c88ae30e2e1c445a587a9124a1bd41cc87f10793157c77f8c9887332a6c38b8efb16a10e464928b190e2e2d4437a86b70616) (q (ReplayFast.packedGroup 6 0xd8c6b7400582ba154c2fb8005020e011c2a98107064a1a1c61f885310aa01e46f983c112b218d41d587c514ea2b0c8ac8b348c6b2b3453f90ed16790746155863f1d6a3acc0e8823f10863bbc31a875a800b0574192833300f21b240028df2816b3acc05a86450fad18365a88b33082a2c642d284b6800b0acc002415d80f2057430781771be6154c09f85550be22f722fbc85d1ec105760ae83790d9116160c28a7e86f303f40aed14f04b503f62a98107008e183c0bb80fd0fca057406c825b80f237ca0aecc810a3104de33d825b130903f603c92251be501e6307884700f202743d48bb30c4e1fbc35b8585177a05740bb837901fa17cc28b81371b9916160ae8079108e17dc6e444b98df243a20b3c73d24cd027604e815d8bee217a0a9c09f11d502763ae8079108e17cc0a987ef0b0a027403984190972233c363851701fa2eb46e1409d8b0a17cc03c8847013a30a43068d29106d027649f884700f21d740ae8167004e200c04e4167a416059c5ca4585908e01e43ae893f02ba054c3f785f30c1e1b24198817706f234342518b850b0a1ffc905415d8be61d3c3a6877b004e18ec0ae815b18523aa23aec8471006349c41983a31e7517e641991fb1e7517de423880307421ff46e98d271d520cb42fc8f3b0bee09e43ae45ff955205563e68b2880f3154c03c85530ada211c5ca81551006349c2ff883724163cec2fb827918da1d7640182b11b7a3792181d235148a0c0c54046fd8112169467e41558aa6055458185ff908e200c8c789f482ab154c2af8b9515ca1bf457f8b010ada293c29088470e62055454485ff1e7631a20aacb010df200d40aa8af88dfb154c79745ff8aa617fc8c78b028bff154c57f8f0d0aa615a45688693172a2c042af8ae5006a2be429088470c1e1be42d28cbf19563544536835b225e2aea2c2c8470fde189c3648cb31a62373419b818e8a53154c812429b90b60c9c14d83971e0614a43ce82e9072a07cc41c80e30efa429a294d1472226129437744e9871636c2248cc091361111e55584470f96043c55144478f8a2ad2222c74d05c70b8c41b442d98663054329880d07c62732204c54d10bd087e044821f155210242168aab1c7a1a3c532442d8f564a54075833b0666299446689fc8813087c54f8aa90f560224555868d0f962a8c22380e9085a299210fc5670f560cb479590970fe24a5442288590d7e011c60f821f0ace1eac54887cb088a2a2210fc0891dd2159c3d5832d0fe21a1c4668a750f8a29fa044c80b190e202c00382730112312c10f8be31d860194248421f8112312c761880b000e09cc35e821f190a31dc23c8c4f0a7214a461e893f17f1087e405800704e63b0c10f8c4f0112312c23c8c86843f03ac0448c4b1d86202c00382730d7a1bd420484e90aae161442c84bf19161fcc3c78785043e36743ae45858112312c405800704e613a42ab840918ee136c0428c651d861af41e18c0718b6320a274cbf9101617fc204c80b000e09cc26d808518ca1694721880b000e09cc76188450112312c35e8c0719f649347248cb50f9e2fe210ec41716b104fe2fa8bea8113202c0448584822337ac408410f908a463c4018a3512e1022637e880b01121f3465a408998fe2fe421281110112043c0cc813f1e9640bc5b1413f86be044463f8bf9084a043c37e8ec310162f8c09f8c3d10b2102410e85f30f8a31da10ecfad079e087209fc1110112301c4058c9318ca0d7c8df8ec30b4205ec2a1881112d624848b7861d189e17542ed87ab18ee3abc72f41119016324c6328c7f17f20d7c8df8ec30a4215342ad8553189e2f8c61e8ccf02f60f0c60384050c3a17542ed8c77108a3abc926410f98fe2fe4212835f1d8602240cc84e9188a3d2c19680d916c6011c088810f0942057c09f81930d5e216442844e98112301c4058c9318ca31fc5fc842517c6257462780af0b4a14f471f40899016324c6328c7f17f210941af91bf1d861eb4154832118822e5c42288591f8e13a40238c9518ee30f470085db0b422f8c0bd8543011132962a6832d06422572650c54d0f561fc462d832d12b908d611a90b89927202c01a8c8798ee32163e286fc98ff1f2c37e4c7d8a9a329263dc1b3051531ae4258803136e3cec4194c53873e009a623c5f10bea009a2ffc7c718ed17ee2ff85fb004d1bf659486fd1669311662b844724b621140ff4c3d987a2c6a380c7010dfa23b261ec6fd163d2fe658086fd15f913a662284e917f230f46858fc7180e0c3c139885b05e60bdc65a8757189e49e46258047179a32540428c650b4a314c57e8525188d314e37e81bf07e231f45804c4f95de1bf45754c4b95b61bf456b4c47988e242c5c58ced1ae9311e27283f11ae913a661e8bf905e6342c5988a7d1b822a6416182f7061e32d4139927910b6011c57087570d4e2bd46178bc5125a2fd42748bcd9ae63a947b08065179913a657a82f3160e149427284e90146431c40087c7006a2d42622d06f187b30f453e8acb060e470a61ecfc7188a30f45604c459f8e1bf45628c3d860e37046034c1f8182159c79580c310b242025fccbf91f8e2f8c18991bf17f23f1c5f1830d06b6301e7058a8e97f329f452f830d15320c4c6bb4be394b21bf452a4bd19e7620e20b0cbd102c200425e8d1ab02c2004a3b0c73b0ec2469c7f543c3815e) (ReplayFast.packedGroup 6 0x21aa2c0c849072e28843c88834823721c423088ab023616023abc7ad18091b9e4d486e707423762146c6ad051a1c2c69646e7907a1fdc3be46c1958e2b143988ac289c7138c57646718b3e366a2f1c61715b9147639886c08a1b2ca45958731165906f60c681bc89b313ec7374435957a1684565430589b2371a061c3330ace030c28641bd837a0eac207851d0c2e0c1435c865f006a01e42f18ba7086a2cd458786f90b4219c221ac0470e6229dc5628ee10cc229641328a93086a2bbc29a87cb1602156c0a0890912ce44ca132ca7705222044183896912da379c43e83b702f205cc13244358ace0ccc21a850c8cc3150c341465f8cc22cf22f1c51d07561cbc2f18c891679178e3978c890cc10c160de851d0c2e103c1d586871a161b242cb81fb060a0eb419b865f0e6219844f589a3145e2cac5888079174e3b845128259096e24ac27183ef0bc61eac580854d1c21197e1d68617167a2ca44cf8a2b13ce2c3c03c8ba7136a168412c87ab096e24ac70883ef0bc6153457f43059a16185c20783ab0bea1b9c398866116562b1452c807906762e9c7708a25096e138c1f187ab0eae1f2c5808e57060a028c64e894d0cbe2ab2373c3ab081e185c68585f5167a2ca45878ac314ae01e419d8ba7136a19f42d087ab0eae25a44b584b71bce24841f190b115fe395c18280a3193a25343e0865f856603647a687c3016d17d62fa8b3d161e2b0c03c8ba70cfa16845b545f58e62198403c85f5174d185e56c873115b517d65958ee116222db4562451d881e0eac0de872f1696332c1c88add00f22c842a180351626168483f8c890baa368c563448590060bea219c06b0cbe140a0dec1bd006d0e5603c8c11064e0e5c4248557106a20e43ce839505d601d437741bd8d6e342c20783ab0d861a1c0de8b4516562cd453b803500f22c445d3825912ce25b4372887d0caa3ae40d98a9319f610cc1548321090a30445fd85630ade3492242c3212156028c3618a77158a0a4469c8a5912022bbc4e487b3160110ce59a87cd155906f635b8d0b081e0eac36186870e621cd439b8b3d165229d401a8079161e2e9c2d08259096e259c4b4896d0dca379c43e91a318ba327467d81b3037a10cc5558485065e155c42f448594ea279c4cf8ac305fa0a4470d8d091fae05e48cd4433806a2c3c35b8b2904b225b443e896b12421b0c53a843315fe155c1978ac3052234e43d98a5688670aa419082d9014600d458785a113ce28ac21285d71392338457688d30ac62404477832f14ae2234561852f24d1103e59d8b490e622d0a16ec8050f560ac489f82dc86df466459d42dd8f56132440288a91f82185c09584cd0b3239a401387bd0dcd076e15880d91e8642340d5823f1b5a14743bc849d0de5066e2a984d11a1a146c2fa9220832306440568b1883230b74467854d0aa6156c2ab8521090a064453089e914b629346c88d7e83232544290854d0aae156c2a988cf05ba12140cd83e3081e10543f485d518be1ea453f86ad0076153457b84b50a42242445f88f70262442c2198a9b0146102c154832103b60b640d98fe9159a06441b78c6e8fd336447ab440f896a3644207448595ba305c5718acf14961fa46c8861d02f62adc2428909026238e2242c91512ce371c12c84848fd3066c3668ace83371b34526819b15e229ac3f486ad19a11b3662184e48cd3353c57144858bb615ec2078f5708f60f3424283f71776119a16ec55316420b7437c8b1f0a121c0c655863f0f52155c46b854d0aa62c8416e86f9163e14243818cab0c7e1ea42ad83210413082475988a885bb154c5908a71164e153457485091952233c405855b0aae14844068967121219a436680851616197416e8ccd172621847af924c85bb20344b3890915d219742728ccd17260f8c3d4863f05ba19cc1b78b828cd3154c590854d119e20344b48de70a1232a453886ad1a7a2afc2ad8ae90a4219a4585865d06b62e4a467c54d0aa6021466746598cb2194c0df86871f4a29e2436c54d0d6e2572421c84303ae2dda421c7b510860b62133c7690ee2091c133886c8e0f175c2f089108bc712d44b4896b1bce24843b48771048e099c43682931f86232c2f1870690a30ffc35b88478ac63f42421c7a11ada3e72035c64300d51ff61fe867a8fbb299454f8f7b15391f5e40183588f1f20241ac477d906620d41d1887a8ef73cec17146698a9a02121b8c7cf151108a6589839102622a5204ec3ad0576202c3af82290df212e47538731140626fc5358a6f0cd2259c3bd86e512121f743df87c50d1203b4701865314f629fc012809d19ca442c53889ad0a720dc41968a4284531d7c1d68a770d2a08a43e2863484531d7c5778a77075a2c4488680071682259c48482bb030a1f7403c877d0451099653b869505222b6c1328d2d0e761cf4384870b12311df63e687cb155a2c0416680c88ef7259c3df89691bce242425c8a7b0f8a29fc03c8a711312397452187cd254918ee32080dc89f7131c00285531b8218ec27d86250b8e2efc7d6902b2032140a27dd00d203200146e0906b0aa6051427d475d8f8a061453a458596a22ccc2c28b4a8c77001431d85f70aa630243ae87ee89f745ec08484fa8ebb0cac36446c7898e154c80e463b9812406c2a98dc1000a25722fbc4c70aa6343428d85f51af2488420185028783))) (q (ReplayFast.packedGroup 6 0x39d44ca82910ede2f5c4a04189831229e45968b13037e443462886c483131d745948a731b722c3439c8695221a39e43b741058ad2060c0218104830715a43f9832d04b5041622d8459079e43743d587a9080d008e31e80230bea15a435e88590fe612fc31a905b0c6604140c181891e0e14dc01383cf19162684203463d8d7a216425f85690fe617d483281050c7a18d6011818d010a2712011c8590f56008a2fac4bf10b21af42b480430a6e116c1e785f5080e30246e745f58ad22eca2e4c56f059a1ea435b8e5f1be50c2e185859d19a613247e7430b85ea2f244a6428183b20b3464141d9831a2e7437381d90f560a045a286c112ce1b9446a830b15c613ec2fa8b510aa62d2c59e8693030e18d2185c7ab16a20c2c2e48c0e86172d2c54d8b510dee298426387ab0aa61be456683090616163c55a8a2d010e028c0d98503191a0f8c5998e1716790c2e5668b5106162d2a37bc7ab20524a74566830b94fe12e459e41d985022d145a58b510df21b9c54d86c112ce1b940428b1903b22b8c37b87c116660c2c76a47c18aa62d2c80a8a7f0d860b5c1da870f8fb637ca37bcb4b16a21be454d89090dca298437b8b33202a29fc6ca883115991bde57b8b510b4a2a6c86f926f06161bdc42e833c83b3021458c8af71536242421287130f520de40ec8a6085032d145a58b510d8225a46f38b2705022b8c72e8b3c85030a0453f86c30e1e00fc7d38e6e8e1f0a0453f8b270dce2a6c5a886c112d624844b3890915ee266c37b836d163204c4530929d0ade1ef4584870f18f20f8c25483b88f7b07fc6f946f78d861ea4928893d0e82346446042818dce2a6c5a28b4b0d82259c3729015166619644cd8af7164e2d441408acd10c245bc4dc8a6085032d2c37c82811da91966141865925122182373c6c112d2379c5a28b4b01161b9c53f87bd16661bdc350835b0f811ef60458b450d8225a46f386e714fe1ef4571818d16961ab43d68b510df21f043f485f58bea2cf23f4cb4b1a662c9a3e0cb4b1a7a2b323dec6b7167a1f3455a8c5b0e6b155c4a946e78dce197c3bc818d0e691de62a98b9c8e6b1b9c3bf8d508dcf0cc43d686c112ce1b945a28b4b01162ccc1b686f71632254c3a08ae31a8a336457b818d09f62d443db8b268d8306345a28b4b1d4e2d4232fc3311d7d196614189dd10c20cdc02188508c2f1eac35b83ff1702040c72b40ab8a7a02aa2fac7cb0f9a2c242948ab48bc706345a8451d8f9e2a92182c6f9060914364b48ea689c70c4c01d86ad02f6150c25a88a311f6248407b8f670196028c68e440f865a2842192cba915f509965f389091236259c40684de8237131c2a687ab223a140a055c0af10d1022e05583ab0e5e197c045840f0fee20f43be80ab02361cc458087cb02370eac055865f0e5e022c207883d0fee025c3be8e8c811702ac1d5865f0e5e046c644808a823702ac39883ab0cbe01e45d380350ef206f43978c8910061b046e08c9d0cb2204452c896711aa046c508833b065a29dc1328aad030a253404387c10a19046e39783ab0156197c64486c100f22e9c01a87791b82327439888030cb2296404e811b0bea2b6a08dc72f075602ac32f8c890d8200d46e08c9d013a138c3988079174e200c3bc865914b21474512855b020e1432045c6c101560eac32f8079174e00d43bc8b35161e1be408d8a57011605ec57f852f0bae3fe208dc0ab0756197c03c80350ef20c94408811b12d60cec49085e30c2e17d6032929c8bc70eac055865f037a28442718035161e2cd403c8ba70ef242c451292111faa1432192c0ab166a1be41d5865f006a2c3c03c8779174e06f464e8cfb06660c9450887f115fe28f42b785d712d6178c4908d7c823729d40558b350e6e1b041d5865f00f22e9c01a87790e5e20442f7830712ce25844b6837d11aa225443e919b02f205cc53a89e71456267c01a8b0f100628143de883a81171b041d580ab0cbe00d43988079174e1de452b808b134a29d2045c0ab0e62295c04583ab0cbe00d458786f900f22e9c37380ab0756197c01a87ad06621d042f180451fc617d2045c6c101561be439883ab0cbe00d403c8779174e06f43c9808b2296295c08d8331181a1d0451e8b6b0bc5046e0de914b14ae0eac055865f006a2c3c03c86e7174d022e3cf87990f261b04055873113ce28ac4cf83ab0cbe00d458787350e6e01e45d38779037a29d414887e9064a20841968c9d05e62aac40881850bde25844b6850d0702023c44a887d0e4219040dd83b7011605e408d47e981561cc453a86c10756197c03c8ba7006a1de44d28a568f83028c5e34779974e3b842d08731161d1d964088ea71dc11b9e64e80ab1006168432c87311b8e25ac4b6892110fa2b0c2c0c3090b0119665498ac510220c244b5896d124221f42c0c72f02f60ec41db837d0eca20ec2ea861e81570eac0de872f07222d2c01a807916262c843738b490b42370454a877901561604563817b1022259c4b586e5124245bc57887ab181a15347f6907f0baa1874772854309522b7422d885107c6342c32c8b2c81572cfc1d58b4b1b821cbc3738b49152a00d45898079164216841c88a33134e27bc55782f919122b1c6e8817b1022200c055808f022225844b6837d06fe0e0444a887d1076249c3dec5d508c215ea3bcc72f0dce00d403c88551912) (q (ReplayFast.packedGroup 6 0x21bc1e690990dae1cdc117440d900e2204411411f80de05240a2811f08de0282203c0b70a050c2e00a864703050b4605d87a4858f49242ed80ac813b0d7c6e082c7031a3704168800d010a0c2c4ac842112a210342038ab9013a2bb2219cabd013a2c3a206cac5013a2cd2203ce07013a41a452b430b95322a0c5318a95150e2a2c6ad8a931522240c73c808282a318fc33a81510ce50b466e08281058f18fc35b87a9012a021433a8673100e05464ea83fb030503de35b87a917fd003616880f70d6e1ea416381d90c7e054433a867307f600341858dc113aa0214403818282a30b44163815103b10c2e31f86b70cb21c5c7fb42c78cda063416887a901ee003453f82c7159a207481b92790a42158c91a8a6115ee266c6eb42c7831a2d4416880f7001a29fc18382c7133620444b388310b922982163c18d16a22c9c163830b15690b1e4ee83ff0506158c35b87a9059a3fb45308457111e116c05184a909761e045da8e470f3e190c67c81b31f9e181c163859d0baa23644908ee485a303dc53f8b331b822a6c59e868f080e0d7c168818d0d7a3b542078043081a2d445998c771199103635e840f15362b340c687ab0ac60c1c0df840d07c638dc7d4440d900e0ac4447845b1f6a12ec5ad84cd18a5101e53f8b331b822a6c00680f70bc62c9c0428b19167a06fc1048407169508261048258880f2bdc59380851b12196c56681bf24f22984186889887d7201c15c87a485a3063420342099a0a259a063d18d018d07ae2658b8d0a0103de07b8b9c823b030442140f7808e003407b855b023a2bdc3d584c71be6231c196887501b23d2c7228c2720d9047607b800d09b604740648df2823b370410480f70ab6136c3d48f6110b6076408e863f001a02140f58807123e3efc2dd8727079e46544c2420994fe327c26d800d031a266c20a8b33164e2b8c29a8dc120f62a6a0c4c0851b1103de0c68df3031203dc19382d1082a1ea481b81d90c7e0fac1048a9a87d70aec00188a885a30624006899b01ee2bdc53f8ae314c200ec593854307d622743368327061a02bc46f80f281ef06245308acd001a29fc1898b2702f62bdc571803b0a860b4444e80f7015e19b2168c18d16a22bdc60a80851b6d062653f8ae314c200ec0068b270a8628fc4d989fb0a9a131c76a81890a363eb406685d505a22b340bd831303a22274450889f186630dc47c891d086606345a884b10c3a2cf42ce8cd30b661a6c8068d5507c6028c206844b0d62316c54d82c71c1e3e4a225c3e316a20b7476c4433964e319c5a542d1898e15343d58327212e30340ec82cb0d91062676a84c70a9a1eac53f8ae314c200ec0068b270a86102c0c483e3079e2cf44de869b019a10c447e889303a22b341939097181a076448f86c883a305ec18980f483131eac263854d0a06028c76a8a7f15c6298401d800d164e150c650895d03122ccc364818d026e2d44566817b062603dc44e8d07168a201c0d241898a9a1eac65282a91942131c7228433212a36ea09bc54d18fa2572082c4c70a9a1eac4af8fac801b04140068b4b10b204dc3d5855f031231040748d1718122ecc3f785f705a21b1a0c4c95314fe2a6c0068b4b026e3c5c3588b33037e06345a88b3d0abe1eac42c810515c6131c3f782f3031229844ae803b07c631347d481e5125e2e2c55a88db12d2447445482c70112028c40a859d20a9062609b800d16961eac42c8584826f04dc57b800d169606345a88859020a2cf40428b190b4a06240e8844b16661ea4887444b95c629fc34d88b715ed07460c4800d169604dc42c810517661d546f99225065a1f6a0c4c00d1696216409b8c411da904de2a98952801b1de43af81d903122ccc00681d110ba370409b863f02a2112c4ea880712ea1bac24f875b04fe4164618444b826e00543af81d903122ccc31f87a906aa201c2fa41379b821d7c0ec8189166605443af81d903122ccc0068b510f5218dc09b86130d162c64042844b19e1184e3af81d903122ccc31f800d03a229fc42e8acd15360c1c31b810516a2011c30986c08897201c04285b9089602da360c30705221ea4408896d10fa0edc0b781130fca3d8c33a468b8b3a169457b812d07fa18f605b8500826f1d7c0c48b330f52076431f81368c6f1d7c0ec8189166618fc3d4813714c21d7c0ec8189166600345a88a9b0f5204145718635025a131231acaf7010a02bc29e88e7163118ce40388a905623b2c09685f5847e060a0e8c95303122ccc2fa855f0ebe07643d48105000a131c31981d1214213144ae46338f52131c16545f58ebe07640c48b33001a2d440828af70bea29844a98553010a2c642d28df3188218dc54d41d18ebe07643c3836503a117d60c48b330f5216169128ed483131d7c0ec8189001e2d420c4c64b101604145718a7f0d5a1d7c0c48af7010a183229bc7ab09f5116606b8bd283131eac27d8b9c820b0624082885310b2101e2c2866c820b0414336436f847e2602082c1050d7a07640c4800f0b09041659e8569020a1a2c7694189a1be1adc3d4856910a6217442c8b51159a076431f8151176a19d40428af703662c642d28189079219b20c4c6b718b60b3454d8a61105220420c1c6eb1e7a1bc2082c5690fd60414254802300f2060c3d38cfb0f521eac3e980851bf2300405785851c0e06245a48a7d06de) (ReplayFast.packedGroup 6 0x1af47fa8dfb10bd0ed602e805f00960184024804d1412148484b87cd14150c3e02e805f00960184024804d14120624507885b03c630e429090a118fa233c5118a17010a3a842028a1e83c71f2c50d418980ba017c02580610092013450481fb00fe01f41d68189140e33ec0f182f306260bf44ff8a0b252a284c023869b183e285c0428a1f221a259c4b688f710fa0ecc1be831f0525078e8d9818919f60eb402e805f00960184024804d141207ec47288e91242078c343869b1426008c0558e5f147e082e02e805f00960184024804d0f8a2822055ca23101601f404085210156158c31180351001078e47b88bf113e33ec503805d00be012c0308049009a282403f807b00fa3df410581b303c2079450582a906422f2c16c80cd014603bc4ff92950182078c5098a170527286c29291e28313017402f804b00c201240268a0903f60aec18391b311ca22fc0c488ed0d1e180a0c4c189145e0c1c8d988e511aa1ea474a8f3683130c1c8d988e3182a239447b88d5117e0eb4405805d00be012c0308049009a28240fd807f00f602040c486f50e021ac43d488110526284c34d8f7d041606cc0f286751c8e282c320864307c640b4217852108222e6c50d42938b3a1ac4011866b010a2002111c3f909f9081e46a866a8407063451d41d98f8e28fa0c4c307224646ca055c521144628fc7928ea10bc2233c50d4041837e01fc03d8203040e0c1c187830d0d4e283c51b89ff24f2284a01fcdc1140d003e1fc8502801b003c0068189007e3654566818d16a202ac2b4841515ee021458c910d12ce20c4530804112d2379c3728b4b0d860ed49378b330e062cf43448e1701da0f8c0d983b9216a08aa0c4c00d001e1b0c11140ab801a003c01f856918562a6a007c66d001e00fc055885903b218fc42e8189001a1ae40c68b510f520a4c530914f010a0f242368f48852706345a881890c6a2b8a055c00f001a468401f86b90312119c2a98e6e801f2ccc0c48af715c600fc59e868d10c62c242a9841516960764149800f0fde1e9c67d8b510e0602ac3878a60801f062457b8ae3007e0034198833b15362984055800f0e062d42233c4ef0019105601f800d10b216ca149cb3315c62cf43468189010a2bdc01f88530c19062601f841510a62d4429981d91696157c3d5800d05262f943f88a9b03122dc442b4189801a00fc2af87ab05261fc41958ab517ca2a6c20a885d159a14cc0ec818912ce235404381b31f0600fc006855f0f560a4c3f8832b0a661362149c03f0a661eac149800c882b00fc299855f0f5600343f582938d720a4a14bc8590d7e1faa0c4c1890c961eac01f829389f6254a111c03f0abe1eac00687f1065637ca0c4cb33031211b40ec4189807e03162af8bb2807f254c59e81890f5616140ec8b4b04462c9c006803f098e063434386b90d862d445998ae30e060a4c062880509fa225c5f0872f052d0a4e2c28b4b164e00340c4803f0d862b8c25a86b9166606345a887030d0e1eac0ec86cf044607ec4d989fb147e2c64669825904121edc25b842d12c21cf439d83ef07ce246c4a088951a5a099c1d680cb0915099e12382670526232c47f888d08ce045c2ee857e831306342c28b4b167a088c0068189173a041c59986890676021457b860d0f7a1d020c4ca61164e10540c485be882b105457b85851696088c593800d010a0ed458c8e910fe204c459987a712122d444b382588b7f10542c28b4b04462c9c00686b90d862ccc57180850e262c6448e89670cd2096419b874316a110565938af70a7216145a58223001a2a6c1988be51856197c0428687082a362430684e50e862f9c48d86688b0b088c593800d031a00242998af70b0a27845cb8a9a8b0b14cc111800d0d7e0ed45ce87bd1041141e3d590cd122e141a299c00d1e1e37ca283ce9d0b9d122e7418a6085f31ae42994223967a088c26d87cb1931088e39a866d0446259c0c6848b16a1088e571800d0e26178c2908507173a2ad4405899b15ee2c9c15d86b90f52452c5309247015e0be43c681d90b0a18fc58c8223221606cc484867512ce1bd4662450790162bdc59382bb0d721ea41958b9d1042141c4f09037059607622ddc7ff0c7e1d1c37545b38d7e13be1da87f285a31ea41fe84ef05a1164641a8f030ea21bba27bc3371d7d0c0e15d830314ca0be452144ed957a40dc55244b1904a1f144a88df3165240dc56140c5806a03146f943559012016c2c3905709da2efa14ec3f922f6140a062c035001a03147878084818b0ac401a80c5001a0a7404286c306da20143d584c90f4a0d5408d895286ab00d4006832b010a1eac2dc85bf09ee0d7c72a429d810a00d4006832b0b7e16e43d586e10fd9031606284b1006a00343d48085056213246fb8f0f03b1031606280350dbe16ec00640c5806a0d54321863f09620034062808503b2268402d85b906ee074c14e8e4707fe011411281f900ea09f4260859086ab00d42d985c1006a17d4258808503b20d5402d45f5806a003450645c1806a283401a87a9001a021402d85c10c5d161601a858486ab074c1aa45c989b602122ddc6b90dbd16ce3d48a0c8b0b02145a787d3096300d4506449f895e176430d448f825a152c7228dba8917266c4084355924a0d52225c4130916123c2bd440d9e621032117c7a11721013e445804f1192))))) (q (q (q (ReplayFast.packedGroup 6 0xa4015802f06420c9c4e189cb03a222744508be711f204c421889d307c621b4604401781de01fc3e589d70f8a27ec03287cd138e3dfc4dd807913be00d44ed89e303b226fc34781ab05e60c844e181bf2022005c45e8f4f13a506ae0ec89bf0d1e03bc3e289fb00f2277c01a89db00ca1f2c4eb807f18161fbc4e985570b3e273c7258be90355076607787c513f601e44ef803513b601fc3e589d700ca1f344e38f7f005e42941958fb913de302c12189cf096a274c2cf8e2283631ffc41a8833191e21ea0d5c7cb13ae03bc03f8029005e302c3f789d30a423e220c9c6052009062619482b280ff01fc077c00713e501fe077807f13c61f2c4eb802d005e00d441e8079108a21244ed89f713be27bc4e585a10d120964104896712d606cc47b893512421a1403287cd0e5e022c4e387ff0312270c19090ab028a064c37d879f06de3aca0c9c9df005e1d044e78f2719d6032c29089d31376131c28341898f96275c422802d00fe278c4f78689005e01e44ef883d13ee00d44ed825912ce24d4342808b0ffe1f344e3806512da21f44b589210dca1c0c2d0884913960aec75c8581137e26ec195855b12ee03640cc851b0a3203d625087c3083901fe016802900fe26fc07a89c30f8a27ec01a883d00f2211442489db13ee277c4f789cb0b421a541838bf1102103d607a836713ed03d607a80ef006a01e44ed85a113bd03d603f89bf0f96275c3e287cd13f6271c03c8845109203d419089df13de272c4dd8e930cc2273a07ac07f109201e43e589d724aa011c70087cd138d01fe03f80ef8f8a27ea03fc7a90f96275c35c914b137606344fb8029005600d449f88451092276c4ef89ef139616840bd807d13862044184896712d6242444f8921026203bc07a80cb13a6028c2908faf139d01f63d486b9229636a419881d505f2014c87740618c861904203405f9e2a2a3202ecdc1151501363d5899c80971f240064049801a343c44182528043017402f804b00c201240268a0903c6080c0108a03000e28dc03e8331140e0cec4ff82f30326283c8d988e511c6235460a82c11992028c50b8db51aa901f60c98007146e0084501807f00c2017c02e804d0092012c0d58a2300fa1eac606818d0a9a1d0434386b90d7e28ec72a8a1311da28cc41287031aa634b473c867c80fb06ac5118007146e285c0428a1f0b3e01f450985351d42246c0c68c15031101f60038a37010a287c0d58a230042280c3618d850f4e28ec03e8065147d06ae0038a3700ba017c02580610092013450480790f8a28fa0c9c05d00be012c0308049009a28240038a370042280c19b820b147e354c03c88271092288c4768e9914261a346058a1707e2167c29a8e21205906268868a3a82bf1e7c3ca8eb3033e19d20acc803109631ac4db874d0ef504de2898f94810301ac33c407d80fa02042ed85a11fde204206ac6f9143902ae15487f48043008451b805d00be012c0308049009a1efc504407b907a0a1a020c4c70ace3d3443a815f18b100fe41e85ca8043080c01f80211466017402f804b00c201240268a090d2a01fc04080411286259c3b78739147e354c03c8bdf144501060fd80ab008e284c0108a330082289c3d482bb00ba017c0258061009201345048695117e23dc17b8a0b00f604dc06a8a17010a0a4c0cc8f4b000a21d45b184a10192057c608860a81ab0084519805d00be012c0308049009a282434a80ab11ee284c06a8a1b02b2478c2958a2282b301e40ec40d580ba017c025806100920134504802114661a5445f82f7141604dc19680ab00f607ec0238a130082289c3d482bb00fe01f404081991b32231c7a5800510ea036439384fd1c8a17542508a2302be06ac2ce8193128a1abc06a83050dea1e747fd8a2e826f017402f804b00c201240268a09004228cc34a80ab00f622fc17b8a0b11ee227c5098041144e1ea415d807d13fe04dc50b81590a8614c45118a1b00aa408c0d8895d09720ff448f8a2e82b340b451c91fc826f02bc29e8c9a80f723dc44f807b00fa14848fe855b0a9a27fc50b830d225902ae40581370aae158c2b785690156286c50b808513fe200466f891c826f00845198041144e1adc02e805f00960184024804d14121a5409b81b30312250c4a588bf10fa0bdc50589d905e60c9c0ac41898f5228cc03f80810ee21dbc37a8f83011504de0108a330082289c35b87a90576017402f804b00c201240268a090d2a07ec03f8081026e22fc4a187710ede1bd40458739100e28fc01a8150826f3df417987f08083017402f804b00c201240268a090d2a01fc04081bf0e0603b482587708043017402f804b00c201240268a0903f601ec03e8189141e01043d48cfb0f5a1eac4768a17010a06fc3478a1f0b4a0084509927913fe0c34057860312c622f42908c3721b61f541938a0a8043017402f804b00c201240268a090d1e06fc0fd842507e200845e2907d008e27fc496853506722fd451184eb0146431a020c189141e216c02e805f00960184024804d141201f41878a07076a0ee4509869b008240b48fe83e31ec204dc4ff8a17010a02bc50f8c9b09e2442a020c05d00be012c0308049009a28240c48a0f061e281c1dc8a130d3623f446282f714160c9c81b838b1b6223b40f0804085ef017402f804b00c201240268a0900fe01ec17b85448773) (q (ReplayFast.packedGroup 6 0x24c4b388d50582021c05181b30a0232342ce80cb15a5024e2a680790f5220443b2880f0b3a1ffc31f86f51aaa0ad42558183035a024a113c2f512d62364408846905810806056800d00f22c2c001883d162e0eb41008af900822944113916f15cd089e1d680ad001a01e40208a51000621145898b0b0f52131c2a68bf314de010c7a0885111d2138c56940418f520b342ad8bf3008e01040644201844e2b9c10083ff15a60f8c00180ad001a21145898079161620f458b87a9161e1a4c6f188f5182a0e643b24201844e2b9c2848003015a003442287d3161e0c0c528846d04022b4c71986b713ba3fb41ec4201800602b4006884516261a4c100446d8f52022c1ccc63f02ae18ca100c003015a00344228b1300f22c2c25a883d162e1ea475186f50df22c4431f867304021ae45374303961e000c056800d108a2c4c41e8b1706ee29bc25c80951621089e00180ad001a20f458b8845162601e458589930b5a148c408896712d225ac4848de7124245bc2d7926914a20b3456985b51afa177c1e48b0f0d263a2c696870b0821085e3ac8af8812b1ea431f80950c65025e0ea86b90662089c10b822a8007025c00687c90bee2a948d08a6f012e0c0c55e87a907322c4c301846d1efe06446208b0f000612e46168b1089ab1f1c00643998f521ac478d924d14a22a2c1cc8b0b17fa11b604b85fb00190e663588097001a0c0c55e916f15ce30242fd4097812e0e64222c8251ca2463c22288328733185c236808b1626025c03c8b0b06062af441b837d161e18bc528839901ee1f345698aa5234229bc26a8f968c5f2c3c3d487cd154a3dfc0cb4617904a394204bc8251ca2025c309c6131549025e587846d16220c0c55e91a114de1624589809709722c5a2c4c3a11a4e129493f858902d216460b28c7488db11b431f87ff073206c460e875312e10c0e2fa8b0f0c2e0c0a276c6490ffe2d7c03c83970b210c0e587830315a617d403c8b0b075a1ea45888613154a13b45ea818d16262c5c8888ae70f96153457c462b96222c2c589808b0d5a1be469946178c92065a309c7cd161d0c0e2fa89470f520a0c4dc80f70d6e294457c875714422a2c181818d15ce01e4400890c8c1b302c0cb4603850602722fdc7c715f117de0c68b168beb02b400645e38f9e2be22e5c07500e218220f3c30f1172079a2e0c8b322d916fe2b1879b0f321adc6b345b3866e209a2cdc8451ed5166652885d714a5161e4e889bc8403150c10045858efe31022c0cdbd184915fe05d80dd21190f661ff845708b6125467c83d91acd15e64bd89bc8a8b406c08240f19aaa403405180f1137914ee5e185008a670aac11f804c8a2708cc416882f094d04762b3833302390f7e1ff89dd1f9e1adc1ec84ff0a260f7a298c79f1fed14b629683fd194914b62638ca512f22e8a295c7dd155d101e0bc8173080d149605d82f089f712d42bc421784de085a27ac60524b113be03a874d1f3d13566ff8f7a8397072c712411d818204747d1812c855f0abc581446f8c2e2142233c4670d4227e2233ca790d1e2cda1efc10300850e3e56a8a710d5a2c821b5ca63150a1ab454a4233874e14ea094c54912dd047e3598f9882030224407406790120dac00a8101025201c408f803500ce0294315411f901201c4094810100ce029401a811f06d613242cd83df2391029626485fb014a3eb2033c4670252132440480710bf6047c1b5859b07be2d84033410186d61324404846f0c8a3eec02d825f232903e608080f90a05047e1b58015025201c440487970466047c1c784ef024d11ce044880c823f04a41b580150f2e1ee43d88233023e05ac5ab84f50992202426a80a50a2e11ca08fc12900e2202482b8127023e0dea239c7ab08cf00d4747436b82520dac40482b922aa415c01a8467073e367a233c12906d620248aa80350572119c82b436b86d60ae40b5816909dd0dae2648809057201cc1b5816b0b0e11cc7dd44f1969a331c59744ef901204a482b8c31023e36ea26cc721123e1a5a245c7b5099220241fe891f0a59119e1cf8e671cdd118606c8bcf1bd1112639e906080df2024037812b0b3110c65918b0511a2175c01a8b1482a311b40a8442f8cb2027220ac38b0525099e00a8f6280431f1453a4017802e0084133404f8042005c02744118042005c3b04167802e00840b344078042005c23044058042005c7c943e98042005c3a243c9802e00845dc40258042005c01240578042005c02b43b9802e00841f443b5802e3f5a1c5c01710cd0c3e00b802111210be6010801711190bde00b802110e10ace0108886852700844424287957e1c1c55d42439e7e2cd43498ada841722244b5881084071ac44d0844883c729ec5978b39248a2d020ecc74f122507463c586ab054106ae53d8b2f169a2d041398b3919864912077cd2706b205947b7407f831a2aca017c7ed0fde155c364402d8de61274756402b909a28d4015400f9f3a1e8c3cb80c1001d00ae6488026802f005c4f34029912e403200bc02d005e1f2c4eb807f01de1f143e689fb138e00d403c80651efe276c4ef89bb002e03dc8d089cf137e150c34d802918161fb44e986b10b3e27bc793866111e6272c4988649037a1a12014c0ef00fe1f2c4eb801701ee273c3e689c7234226fc34d87c513f601e44ef80651efe26ec2a1803513b6) (ReplayFast.packedGroup 6 0x177440589f10392179c4228b03131e000479187a9077a0a1c04583dd0df219f44b38969121223546f3893b1cba3b6c568845f253a293c0e1805f03aa025a0e1c17b0612184489483c8812f1ae43d483310cbe220c04b8ae5089a2fdc22a8678817b072423485e7108a2c0c0008f230d7206cc05e83dd0df211a42f380011e461ae40d980bd07ba0724422808b00062bec2ec85dd101627c458187a9077a0a1c40681fb12d225b46f3893b10fa1b540ce8e5d048a2b440e2929d1162293c17c817b051209a41d940bd8f5218fc00d867480030ef40fd8469000607242f38845050e202c00082a500be1c0c3448b7112ce25a45bf86e5126a379c70b80ed1b9606e43e58afb0bba0c3c47880bd0f9a0ef42ea838d03ce45dc34240bd8796104c34087b680030ef43e582bb077a192c0fd8469000607242f38845050e202c2ea8afb160627c42ee85d9017a1c0c344820912ce25a44b086e5126a379c44a8449061e22d4478846d071a121c0e1800110e641fc39787b708961a12243d177229911b63e683bc88d300d4227d26d001911164018dd2877b2c741de8afe886729c41de8a6c87bb2c7c58083bd8bc2175c0068035000507260e4895b0019072608680350006175c2ea880315fe374c0e4429ba4720c9c510909d05360ba4175920b1f950ee6677841d09461ba2113c41b1cfd08061ff869900c31e7c03040c38f261e7c28040bd960e2bf45818b7904b22dd2030c7b500c102d63988edb0daa1dac2f588d280bb48e43648f1a800717dc10085f5016a0e6c42483b9162601745378003161a0d6c5458b0f09da15ac55240b587722c4c02e8a6f157a0a440018b0d0e0617d403c8b0b01862b9c5128ad3042e29442b783b91626000c586805d14de061467d8a8b066630fc3f8805d14de000c58683b91626061454582ab0bea01e458583b91626000c5868703018628f44b386e500ba29bc55e818519f62a2c199880b10022c3c07681b3044e25a46f38d3d0e5e242410087ff05b2028c05e83dd016a0dbe323836e818701745378003161a2af41dc8b13030a2a2c2fa880b00f20ef406180c10666159c0238a11089e2f0c27f43bd80ba29bc0018b0d07722c4c14885f50e0601e45858a51042f4584407420187722c4c0018b0d0e06089c02e8a6f011608048978abc840308041dc8b111626000c10b8b0c87730ee42fa8845088a162430943b98c2e17d21c1c13b09990e06381829122490c0e40383651f6e39f2160c30d1b01089e02e8a6f00062c343478b0e842f0174537901517161432100c35b151507362b187ab100e0ac476584c70db23f0420c860701ba182c038839f0b21065e29a907c80bb0634587819700ba20040dac0790305065e58781970c260cac30641ada01a161c6aa4197961e065c0da860f0f5601742ce818d0a9a403458b83e3161e06b4589885b108a00345188eec835b000c58687032286385a02ec05d15ce06b40e68b0f1b82000c0cb82c9077a1534605895d065615120e6c05d15ce06b43d58c090fda2be4195851c835b3704545805d15ce1eac0d6818d0d7e216c4228859162e2af40068b0b102225ac4b6892110fa0734528817b1d6e0e0c1958a31181a14842f3861c839b0cec50841ad8bee2c3c5898003161a1c0c02e8ae7102e259c3728e1707c61f14006807910161f2c57c81478f56131c2a6873e80bb000c586805d14a2051c74f8ad307e206b4585818d162e136c715925b0ab6085a0a3cb0f028e2c4c4228182828f063458b81ad161601745288003161a136c3818b0f0f8a36bc0068ad3109215bc16b8abd0f2a33ec40b89670dca24240768e17004a33941ee81951549017602e81470a7206d658581ad80f217d20a3c5f7014f02bc05340938c7e131c3d488a5123e0ad41fe85cf028e395c43640038006024c55e88490be9060e3e2800c8217206c487409381260172056c63f0f521ae40ab86750ce607341fe82b9009902663d48ef5025a055c77c4093800602b4006883d162e2114589807904022a9417a818314a206b457c855b020e29bc1488099012611bc4b3896912da2b4c46a8de710fa18ac16083b70ffe028c0b7810a8133026400180ad001a2114589818314a206b457c855b020e29bc1488201154a0bd441e8b1700f22c2c3d4899315ce2004408808f129a17bc4b3896912d625b40d981b50376028c05880a906fe0e044848de7124221f41dc83b5076e186c0b784870d3a1bd437c87e50cea18fc5884099800602b400688451626060c52881ad15f2156c0838a6f0522080455282f5107a2c5c03c8b0b075a1ea41138811011e25344b681b3014621f472883b702de1a743f2810b013219e431f8432813302b400680791616000c41e8845030629440d68af904022a9458b8b1305ea156c0838a6f0522089c4a680a31ca220444b6887d076e05bc0858ae70a6a2b4c04781b3075a0fec181879f01323f92181c0ad001a01e45858003107a21140c18a51035a2be41008aa5162e2c4c17a855b020e29bc1488227129a028c728881112da21f41db816f02160eb43d4891f0865042e2ad81070f52131c2378e571a8e1c8402383fd23e6042a113c0791002185478080928133026421941ad840214720c1c201154a178c056800d00f22c2c001883d162e0804552916f15ce0bd44228b130f52131c2a682271242))) (q (ReplayFast.packedGroup 6 0x2b2c5988b3b16921a2401d801900f200d46c282f3065a0cac1908a5f14fa2a64161829101de200457a8bed1f0103be6c28fed05e6155c3ff8079098e13d47e08233257a181c20584170a2a02ec17881e1040a2e94342403b9676006401d85571bb500ee0328b3b005e1fc401d832b237900ee032802f0fd6212472f808b167604d462d91bc805f2cec8de801900ca1af436186b7007621241939239005e03361ca80cd09da0e6a066c397109201e414d879d1eed00ee59d803b1bb501f601a82a900fa0b640a283a1050a30940f98161186101f637d879f0ffe093c03e916d105a0974375407d833e07ca01dc07d0ffe00ea03ec0190d7a2b2c59d86b716921b0c53e8079164a2d0c685807d0106252c43e8f410f66297a01dc03b0fca1f8c00c86c30d6e033437d8eb301a61d4c415882d0ea2170478c40d38742476a066c03b0fca006403286c3019a1cbc1d082b123b63acc764857e819b2b2c00c86c314fa2a6418386b716620b0c01d87e50fc61af45a48b3b0d0e0a440ed82850086078474388bd117622fc61989311286195c3428e890edd00ee00c86bd0d861adc01d855718820a5403ec08b026900ee00c86bd0d8601e440183a10562111441a8f7701de129436e86e3047e1bbc7c8401991ba0064422803b0e9a1d3c013887b100634ba01dc803003221143be401995c201e459280350032297c01d854316622cec03e884911ba192468580cd100232fc57a40cd9816302419b86c880fb2cec6ed803500f2006401d80d303422b2c0328b4915c22cc434f8b2514be150c4ab8003098e033403e87691282252449c89210196188427d859d0baa2dcc0d6900d1f5a1ffc7e083cf174501f6263854d1a1601f43a88753004e21ec2bc8fad12ba3444452407d9a161ffc03c807c81a72c945708a5f0a86200457a84df18c638c2066c07901161ffc397807d806a2f0c014401996760064565884900ca3d846ed401996922b8403c8b25006a26bc59d80cd10022bd429a801900fa2cc47188cbf051e2f9c382891b082101f600c872f01e61ffc59d8ae100f22c945a48035019a2bd43e58b070ab614d4400869300ca0eb403e80410c7e034c53e804715661bac374829105fa079488c867b0366275410288c30281006659d8ae100f22c945a48035019a2bd43e58b071002255c0b78ae10a6a1a4c5988e31185e32fc147890b0e0a379c7bd801882df0eb403c816e81e72cec5708079164a2d240668af50f962c1c1d68b430ff605bc59840cd9676376c59d80cd15c22d2434983ad00f2255c079816f808246f2079cb43011601e45928b49006a000c4d78b311a161da44a1894112921b9449c892116e62ec4732865507c60914806859d01e6175443d861f04c2101a079c4c70ace3d2c8de40cd91ba0334078c7ff01e2225c2bc87de81e301e401a8146819b23743ff856700ca01e401a811d0c7e034c25582b9056e0ff415a8cd7130900ee03e8a7d00f2297c01d8acb03420c4c03c8b2515c2150c5a486ad12ae00d459d86830f9616744008b0701e2403445083e3235100ee8e3884900f22c945708a5f0a8601f453e803b16761f2c58380cd18160c9c8de40cd94fa0c344248079164a00d4001880115ea04c405791bd121e258c1cb8327112605bc07983c7019a095c15182ee80fb1ae43d488dd2296297c0fd8af500f200d440085b3164a000c03e8a9902622f9c48d810f09bd07ee46e86b9181a0cac33141d58f52200c39041c9969a2d045a38b390e6221da0e2c5cb107502f632084d10909025e32083d10ce5017e00085d50cce42f42f34001839211a42f38845017a025c4b3800116e23c8a000c1d508d2000c0e285a1132e202c4f885e50bd2333c3d585a90b4e025c4b388e5050e000421981c90bce211405e829100be0c1c3b28ffd101e0ebc31f82930dea0be41bf86330719075604b8967101e0004219828708d2202c0e289f1199e04742cc8313000616844cb85e50bd216a42d3809711ca07242f38845017a0a4437c870b07ba0a4c1d787ff0c7e0be41be837f071a0aa42998580838b317c04bc0970f960ef20e1c2f70711025e14380010866072423485e7108a02f4148880b15f627c404b872f054e070c02f8307102225a44b68de710fa08620e1c1c908d2179c42280bd0002025c3978afb101627c40e1828708660a4487b8d39149e49545688f7b1cf2204204bc1c908d2179c42280bd050e0004219880b13e2025c3ff85d510760df414890f7038a0eba0e1c001086611a40e485e7108a02f41438f23012e1ffc2ea81c30e5e20ec1be8381038b0bf483f838c838711a400084330392179c42280bd050e1a848194097839211a42f38845017a00042198003050e022c1ee86f9012e3c8c7388941182a24e48ad880c817b0abc590409787ba072423485e7108a022c46a80010866000c14386f9017a167466785a1012e017c183912f0d0e19ac1c74097839211a42f388450002047402181c30d0e025c1c741c3800210cc143846907ba1be414881c90bce21140458e7c817b0f740008433050e1be46e389691bce020c1de409787fe211a000c3bd0f960002043c13b02c1000623480011e461ae43d485e7050e202c4f880bd012e1ffc31f801b20a619cc02f83e31022259c48488d5010e0e345f982d10a4213945724097817a11a40018afb0bb2) (q (ReplayFast.packedGroup 6 0x28d472040f580a602347d880890aae148402b804f006a000c00485ad09b6202c04580c901ea099433884e708e6434c051896712d20c84855924d0dca379c0d986871a66195456b40f58aae28848a386c910f6143c47040c9811a00242d684db1016062c102826480af0194046404f811a0cb42ad80d9009e1e543cb8f4b1e860bb430286a8809f02342ad887901b20cb426d8f7f009e03240c48eb316c603d47a5404f811a3dfc4228855065a20842ad887901b2014c94e804f0ffe076a027c08d108a1a1c01a8003001216b404584730112259c4b4896116f61b9449a8de71276225425484b318aa1dac6dc8655096e091c0a88d3d14ee1b5402b819d0bba15f408c8117009d0546422808b1586299c5628eb903fa2ebc541868508ba3094205851280a702343d48053207a0102029c0db0f52023401a80030012014c0a886b71d262884190832b158e2924541807702622b144848967126505463d4808d101605441588df706ea0c84269415180a6036c0468009032216cc0a88ac28323036c045808d006a000c00492af03222cdc56c8ebb16690646004805301b60234102815199ba2b1a029c0db011a002426d805302a2148429c840117e60e4452b8a4300ee12e452c405380a602320a8c00901b602342d684db021a010c0c886b70aae05447e8419185620eb406d87a9011a00d400184db1fe206646fb90d307860b94525410d87420ac440187a906561d0421484d305d618ec5b040db811a026e42288030b121112046c0090b5a136c0068df3011a026c3e2810d1b82036c042926d15862c3c5488a750bb6241c32d8a5700822ca20a8c3e30d99036e6e080090b5a00346f9808d0136043435f87c509b602149368ac3161e2a448a585db01b504363e284db212e37ec193903710b61e3429086870d7a2ca453a8ad924da0fc40868f7f17de31ec548409b89b602140018cfb1be600242d68e27013504363538196813700343e2926d03fe295a046c4db001237cc04690fb010a259c484800d0f8a1eb404d81ff12a50236046844e818f1f1c601408d9be6002400684db0b5a023415d8905010a202c0c88584811b02344b389091be6003426d8085018e1f147a940c790163dfc7268860811b43ec004405d811a3752023d10d00050026063800d21120174004804709b6031c04e9251101646840d08860818f3704546805d0f52002426d80350006333c06385b324a22afc5298b9307862534290858f154d031e6e0800900ba1adc3d48047164229c458e8077163e3ffc25c8a21157d01de01a86b70f521ffc0a8405d808e2c8400484db16361c0c08686870d8629c492480771a922a9c190805d157e0a44514872f174e1ffc0d2879f06ca0c0c1b78285015709d40f9405d86420aa43d6884917f602ac02e80c680ef136c0428b1b163a333c92480770b55043658d84db010a2c7492485ab09b6333c004807718b61f2c6534077808e2c843818009253e31c42ab8a8d0dca3ae453880650b1d011e26d8085008e002408685570d7a397c4058ff500ee28c45388d8506422a341968b9314a63fb455f87eb09b6000c667910d12ce242446a84eb0d8a0f8c0d981bf20ca2c6c3c0867680ef002435e810d0aae011c72f90890019011e58e85ab0f5a002408684db010a011c5c98a53199e33ec03b885b1ad22afa03bc009021a136c35e8557010a333c3d48b1b19f63ee43f98a71064e196c55f40478d7a155c58e87cd154e0cb40ff88450fe5002600481c714322c9c324810c801308640e381e100122bec26a8b1b00122bec56a803500061bf458e40098432071c2ad807710b600240238bcd1ffd01de1248c3d09b601dc5c5896914322c9c01a8ccf1029092610c81c703c307840f2420599122124193844509d2309c2528c4883cb286400641c789b6370410281c716420794087810c848b1ea412441e589b6202c00681e50ab61f2455380c903fe28c210ccdc109b608162008a53151a136c04283c3000507ee0428002838f2b5426d81c716360c6434f91d0838f071c08680411ffd071e50c81c7164d07963e38afa83c31ea481e810c8343286459381e106b606820f0c8490f521adc07b8a210649071e26d8401038e294a0d0c0351616136c20081a114a5071e01a8b0b09b637040d0c3c31519014e1908053050905be5468a95148a2a145438a8f0b3e3f84725416b929e29a20a0c18d003104d62f887d882171eac2b190728127131c3d487a505720ff42a68093124a1c6200cc01912b103be3d486b701de207427b842e81df217486e403b9fce49542b78079006a0ffc1ec803b0132040c66b85031bc214c201dc56307bd00be1ff814680332cec8de803b00ca00bc00c8079164a00d400182cd1442297c56580ef169223746c2832b1fda0c8453e8a9910a22bd4085813081df00bc0328a211596006401d82cd14be01e45928035108a11e4724859b10022bd42448907153100ee032802f003201e401d87ff01de21147248c730e8e20d458385cb02d61f3c5d58ab3097628845b481c681df00ec032802f003201e401a80ef0e5e198c16d8a2111ba36142ab8fed06420e8415880d320fe29047838317047a270420b8121258a11c435140f38ffe01e401a8427098e13d45c782b91f7e009c07989c081df03bc33140f3812204846a340ef9676376c01780651442) (ReplayFast.packedGroup 6 0xdc484910b03f500de26d8967221a07ea002c04f000a015c0048079001a136c40580850006328c1298d0f015e14f48a28c34800b00dc027800900f200349128859000a49b203bc5c9008d017642c8d4080af002403c8df3001201e44a980570d721ac42e48003009e002430781770a520014210805d00fa292415880af1bee01da03ec6b10b4a013c8868967121201f452d8add015e14f4273407da21a25b443e89691bce1ae435886870b4a013c0048079001a0ac46fb81bd229a00842f78291225e0e141c391ad0ede0edc3848adb14b212b40ba891880bb013c02b86b1001214a430781770d721a1c2e480030b4a298c541808d1529015e2e480030b4a013c004860f00ba015c2a9817717fa2fcc03e8a6315062a541b5808d85220b2c54a800900f200341d58a931d6239e48d64077956e2b1c03b8ac480fb00245fe805d101601e431682f3229e169400687c519d2295a03bc6f90a7a197202bc00900ba453c2e48079001a01f403b8ec70612015a03ec00900f23c7c0064077800616940048079001a1f1c6748a4e80bb21745ec404f89b607ec2d28811001201e4006880b09b6013c3d4856917660274077858f1b824a74681896711aa1f242a08a4680af1f1c527404f801201e44a9804f001201e46f985690d7a21643f98fb9064e008a027c4db0012370404280030b4a15a403c800d009e343c408896711aa015c3ca81350f92259409f8bdc80af163c4bb896502e23002027c05719f6136c04280030b4a002403c800d06be381c0278b2d0cb629e202bc4db0012370404280030b4a01e40068d0f006e14a4703881112ce2354027885514b62cb453c81bf0d89013e3ae8b98806f096c004cdc10011007e1a286a28013013c02b8037003e023401a8003104a00242d6805d1556267c03e8ac310220bd44a6916f12d225ac4b6808f0162295c6f3892110fa156c122810710aa29d48cd85ef052206ec0b9837f076a032403b8b3501161be43b640c9958629d414885ad15b24abc2c18535060a127c1f4407d80ae1ea401b808d006a202c81e86491ea624244b3810f067d017602b8037003e023400487cd00ba212432480f7155a2a7c888810f155d017600f898300ae00dc04680090b5a2f6c4088a9d0ab6259c4b4896b048a041c48488d51bce24845578cf314ca0afc34a84b9052206ec5568077153e1f7429a85b5082234b202bc037003e0234004804f00ae017442485ff00ca01f43e68aaf17b628942ad8185153e0b5c532407d80122cdc5618a25030a45bc56c8a7512ee295a02ec057009e00dc046803500060024032805d16522cdc12c8a250e06259c56c86e51182119c6c98a7480bb0234032801f006a000c00487cd15522abc5128209153e06fc4608a6480af0234087803680a7200c4db8a3510f60b8a027c01f1ae100de42f801f803e013c0468009006e35d4029856f07a6289404d885480a70234032801f0a42013c02f80090b5a136c2b8805321b236840bd8a570f96293a029c3271092498484e86bd019900de046801f0a42013c02f8035000600243258053011a019400f804f09b6015c2b8809b006d015e1968855108a3db2029c5ad221a36844b3896112d6242444a892109ce13942bd857d08f635fc1e6814d07ee0174477401f809e017c0468035000600242d680db00a644344b58921019235fc00f805701d614e46c190d51805015e07a87cb254e2b6200fc0090b5a013c02f80db011a014c01a8003221a25ac49080c912ce1b9402b8d750e0601f4695801f02a2023a00fc07d009e35d4405808d00a60e8401a800300be00242d680db221a258444a857d022a0ac4401905706f604bc69589670dca24244b589210192045c1f9801f0e06015c16d882509b6070401282930da227243e8858f184501f600485ad009e017c06d808d00a6202c01a8003221a25ac49080c91aea1c0c4b48de712ce1b9402b84db0642316c62086870caa06cc85580a30da227242c78aff157629b47b881bd098601f20a8c65505e63f6208bc7030a4e385c57f40f5949e0b3456840c98722360c563405d914e0172029c397064e2124608912b0f22348c7de404f811a026c02b808d01ea30440278053001216b426d880b0192163c08b832118b63104145868703660b9c37d807d24623aca08ccac7158208245614117811a00d40018009022e2b1c5608ac31506299c0df8208822f023401a80090b5a20444b3896d121221f4114811722de114c4278a42822f29145318a8f05221c0c10b40c980ae023407a8c11009e014c01a8003001216b426d90850232032408b816f228a062a08bc32b0fe2023401a8003001216b488689671212139c0518e250396084c5e5916d01ba08cc1d3841b03e9032602b808d01ea304402780530d92316c06440f580ae013c029808d001216b426d880b0aae03d442288490fce0ac408b8c9701920a2c0d982e70ffe1bec03e850b05bd04665638ac1144a2ada064c08d006a000c26d80c902de2a0a064c0090b5a136c0c580c916ca243c381887d08a5045e04683a101ea1f9c0468849108a155c2908057009e014c01a8003001216b426d880b05d60ba406f850f03de009c0f4808908e6022c064826512ce25a44b5898d21a619c43728de71242349412181b309023b9c27d8ad715b2338c3f040f5811a200c04680f524fe)))) (q (q (ReplayFast.packedGroup 6 0xb645598965036601e41048aa680ff015c08e8aa90182018401c86870ace1eac35f82ad155e04b486685030b3a207c1f184b7156501de1d6806100721f9402b80770d721afc0858aa9155e008e0118aa701e201fa03bc3ad00c200e43f2805700ee27743588aab0046026441e8df281332abc54f8aa7096a33cc53283ad13062acc4308035154a1684408896912da379c43e852b051a2d745db80c90e1205e4159407794ca0184554818d15660614557884512c900e602b85670f5600e43f8406180fe018402b8567059229947908a9d0f561fac4058aab01321ac455784b9155a18fc3e58077154502660308aa700ae159c61f8a81059229947908a9d1552404c55a80350e522a92030c0570ace30fc5408f2100462a7202bcaa1000a01fa01cc33b14ca0ce41998a810f56159c3f5818d156600e401a8057088e218202bc859155e061402b8aa88073063455985670f560cec5328333150203cc5578185155200e4313809900c20a0424c8b8281330ccc079856700721eac313815d1cdd00e619d8a6506662a0419c8a9d031a2acc0798aaf030a2aa41488aa505e62a9c2d0881112ce25a445f8de70132214401c8103191a06cc55586950419026655787dd0132022a04ec80b0281018604e8ff707fe0182079c18d1566001455085670f56397c4b240f18c962a7c0028aa110161d7c381869f1556259401a8aa50f6e022c3e580f1154502d601a8aa500f22a9c5548005154211e4557825912da21f44b5892112d224ec6f38967126a1b943818563084a2a74523817b1556165422482091c2e0f8c0838a6511061b0c54083e5076206e41be80b5155a03cc39787530ea23a8c01384a9095e052c22881e708161a12079c00515422a745238079154e05ec01a8aa50b421eac40587ff1076175430e852f01e62a8a083c035154a01e45538005154211e4557825912da21f47a08a9c81ef06a44b240f58aca080206dcf3113c90336099914105e103263b18167011b0ebc0a783b680f72a1c18f8ae48047008c0a0403b80762bb400281a280771ea4561803b14ae01ec03c8b1d006a2c3c59d85a1019100ee5618b3700f22c7401a8b0f104a04741bb8a9114ea0a4443f8b3b007602342d088110bde2b64957896912d60c1425a8de71242186c7bd849f0bba09ac1f4408d95860474548837714ea0c1c2b387a9166e01e458e8035161e2cec2d0881112ce25a44b5896d11aa379c490887d2336186401d8ad91a423dec85886f501162bfc31f87ff011a08bc255403b80f20ddc3d486b708de00ea064c079163a00d459d800515da1eac06485210a5e150c57f8ad9098e3f3c1ff872a819301e458e817b166e00145768d910c3a188c06585d500be12a44948ad90a9a131c5df821d015e359c3219180818b1acc1ff855d097e02cc22d81d3008502ce35983ff0aba12fc6b781371bdd02be3da8fdc814f065404ac1891d65024e1b0853a80fb003403e80050f5602ca03ec05d101628c46f9404783a63e6200bc0171586011c3e5810f1575005e561898700ba2afc4058ac71c0e2b3401a8003086a024c03e8ac1023209643818689096e06fc4b4896107c6299c6f38895012a2adc25a87b71a5a0fbc1f38e5d0e7a1cec00b40959016001455c87ab0b1e2a743e78147157501f6561807d0127001455c854d069101f656183491c0e2b3402e8abf00fa00d40018ac71586001455c83ff156e1a4c0468ac501163aea046c3fd07fe131c01a87ab02ae1ffc31f87a5077211f203ec005157200d4405814680ef201c049404f900e013a02ec02300f2011e703800c804701e40068c8300ee06d459480470abe1eac03c800d00ba163c3ae8023166d0176023807700f2157c3d5805d052e14dc4a9405d808e01dc02e807d036a2ca403c800d0f560aec53a875d192a233459b86f5011a1e7c319408d900e1eac1588ecb00fa2164912855f115227b42e38d6f223a266411b85031f6a0d641cf82570e9213ca03ec5b905b9017603c800d0f8a01e400680770112203c4b38b2900ba1d7453a8b37209e008c64a405d80ee011c2af87ab057601f442c8c57214a017203ec079001a1f1c3e48b7912ca3e9c29b407780f2011c2af818700f200343e2825b008e031403c800d0abe1eac59b8a75052201dc02b859d012a20441d58b3512d21be46f3912f0eda1a1c9578fd909520ffc7f6845a80ef01e40068047018a096c03b82dd012901de53a8307166e0eac59a86f91d4e44bc4b38687040e4aba02bc55f0f5616e485c88090992122c15a87210255013e11f830a808f01e401bc00d00630014059400992ce235470783090dca3ae44b6887d0d1a194c4aa870d07ce07040dc838b119600c414940059b820024002807912a50016004803700f2001406c8df2800b00240028795006e11642b6879700f214642f886af1be500de0028cfb0f52013c26d80850006169401b8a5522a6029a01bc4db006e0214001804f001201e4006804700ae01dc32e853d04a501de26d80050f52021400185a519f6013c004870300ee259c48488d51bfa13ac56e8651053e1b1455b4057808e136c04280030b4a013c270914509d5011e0028cfb001201e400680af194500de0028cfb009e00dc2e4805712ce011a02bc6e5121223540b581bf058206fc86b8a4a806f001467d87a9009e136c52a9153015e) (q (ReplayFast.packedGroup 6 0xc9c1908001031a0ac440480310f5613243d285630b16016414e80210c8602bc35b812b06c20f641ce80a4804300040c68019006a00ec19380310f560c8419688090ac6162c02c806902120ac426487a50186167401b800d00421f145618b290cb62a42034c03b06420cb40188563000213243d588090b16016414e82b111d500ee000818d00621eac01a803b13ba158c3f886bd0e4a08d41af84d6807700dc1588001101200c43d584c90f4a00ec2a68c0d0d4a40342818e4500b601a41ed8d11094215fc7c78363021101a6018800100ce16347d6839d131500ee3338000806f000401a800d00623e9c1958037181a49b201bc6b90d7e165a000c2b1006e200c1d0806906562e8485f82eb000200ce04381268003000c0c68019006e200c04d820507420ac4034832b05d600c485f812d1f4e01e43d58ecb015a00ec8d580d10066460400087d7008a1f7c4b98d271786141428083e30a421f8c11581b300f616844208ec1163a1c0c34483ec80f720444b58921180643643e584dc80d300c40348f3100f601a401b83a1040a01e41588cd7029202148b68c2502c202ac3eb407b80d200dc1028079031a335c03d808582920dea03dc03707420ac48b68063184901a601b83a1040a200c158818d00d201ec0698c31047e1f7c09d8d35184a013e962804e80f700c43d5803710060ac40348ecb031a0e841028079025a013402a8df7034a0d8489d809280d300dc40183a100f200c43d582b100f60134042806901ba0f548064069825a02748d5806907aa03ea04ec8030fae415c0938e610389021601b880300620ac4026812d031a0e8410280790f563094175832d06c2024c6aa85050fce0f546e988350d2e3dba03dc0371006026c1d0807b03e231d409d8163002101ee01b818d1006026c1d0820500620ac4031828522da0cb41b0807b1aaa038a03dd20b02d241fa031c1a7010e1f5a02ac12d0f56159c31e403782820d7c01b4041827204f46aa403b898e0ac44038ecb1f7e037201bc0371016000c006803100820b1c703924910c216847958ca302f600ec0318cac807700c43d582b1006e00ec405800d00820b1c92488611e5601544038ecb098e153460486d91f7e28c462086c90832181c049839f0c1501564a9854d00a9010601d8037001a000c01882db0082087c4a9854d1432176c02ac00d0f8a2ca402a8b3480cb305433e40558006168440587ab1462003470e896b124200843e28ac314ae05ec30e854315b2135c19087291521010601d80310f56201c1588ecb101600dc4a981cd0806051a01dc0310f560e644058037001a000c018803b0cb221848d092af1432060c59b8b350e662b6201dc80b006e00c4020803b03c9010635883ff13ba158c7f6814707b100ee00680030bb6168401886b1081e1d7c32587c50962295c6d28ad8806f00c402a800d00ba37041314031806e063400c8005010a00c403c82050742200404d8af1102225b443e803b0a12010403d8e1e808300145748a6b030a2bac020919e8077063400c800521d500de0c68037003100c604e8019000a00c404d818315d900c600c8005006201e46fc4031803200140188aeb15e21c0c0428801101a259c4b586e5124237e400c800515d20214400803115d61c0c61d8ab906560ac41d08aed1c2e01943e58ae50e82384c56780cb09c100c600c800518761f4c8d08031021621140868ae50f9600ea018c0310031045e00a84cb009a0f5427e8bc10a09042e0068b4e820f118c22f841482071c442d840ff8c8e25f207bc54b015d03ce20c802681e319043fe40ef80ea08f43518d570dd500ae426802b10f61d3c782402b909a3da401540cd9d6608fc76e40c998620594060c13b0021025604a8554805f04b4111802e808f1aec02340b5856202660438358810312fc359878480ff3cec43240778ede1dac125847f0565018640183a105621d347b786ef02ca033202bc0350007000c0038b14805f04b428080b91b75008e3ff87b5095620ec1a886ea801f015c204818d156600bc8098ab500f22a9c01a8aa515562aa40118a65001e0cbc54081bf0412111c557400fa0262ad403c8aa7031a2acc017802314ca2aa4030800f148e041c0788aaf108a37046a0402f805e37ca021cc0d098e15344ae850305aa020201cc0430d6e27742df856307fe03bc1ec8457067a131c20b848300d602ba017c057001e008c0218079005e2a7c35b856307fe11e47e8402f831a015c555802f0d622114248402f80462994555869b156601e45538035154a16840078a47155e12d43e5866115462a74324808b1a01008e0118aa700f22592011caab004600e44d8402390be008c2ce860f00ae003c0c6802f0359008e3078057031a2acc03b807f0a9a00bc54f80991502008c03e40998c1e063403b807f005e2acc02b80611b52133c55480f1155d00be02b854d1566003c4418a8100fa00d401780b480ff003c5238077153a05ec0c68ab30c1e0e340318aa280ef206401cc05700c2153401c4023953a06345598061001e291c5408811004625ac72f892101962aba031c52f1b4101863e987ab00c6001455040238d861afc55786b91552008c54e4039866e38444b2400f80ae003c540807701ee2a72007c06100721f9402b85670f56030448b811d154a2aa403f80e915561af400780ff155e) (ReplayFast.packedGroup 6 0x440028031031a153426387ab09ea4a741fc800b0572024a018c18d003215343d58079052e14dc2128d9500ba0122014c0010043003c087804a800b0004007818d00320014010401182820044002802880231ea4263854d0022005432083fd056a391428180a3006204741bb88af0d6e0de401b872304ce19ea01bc11d0b3a00642e785c3067200da018c54d00220ad43d484c707fa140c7228641000245ec17d80bd101200c46bd8eeb0782182a018c01107fa1ea432084c70a9a3914281917b05f616fc021880906ce0ad40188bd30b9d00c603982fb101216fc3d48e4504060aac1b3815b02d2173c6b78dcd0fca4252008c4c70f52000400887210b7e00c46d480e9007203840398169083a3eb201cc54d098e1fe2018c4c70f52004439085bf0a9a0004018895d137a15e407040318022190c01881cf04a2131c3d48721101216fc0ea854d00020ddc0fb807500e2107412f8d1b0cea03f43054031806236ea01bc001001e01546b84031898e1ea40088721000216fc2a68e45137a15e474e80e08023153426387a9006246042808149006246040088001031a096c6a34011806247cc263918101ee01142a687a90a02140c00882b90036000440491730b860d54052804d1b82302413d83bf04e21994112833c8063004415c854d098e1ea400d8001177e146c05084a1017202dc20e828307fe06342df842b006200d42c5865900721c7c02340318b9e3e52008c54d098e1ea40088091235603dc5b340118082131c3d48721101205840088165177d00be5608ab7157e2b1c34f87b6805b153426387ab0a06100c1e781048037063400c8005003600a60008aed0f9a003a010c7cd15d9006e0008029003600fc737401b8036008409684c9019200a40008dc1005a0e6c737402d986204ec027402180421eac4038fbf005a00bc090812b024a1f7c01b803b031a35bc1ae8dc1006100ee0c685ce806f1eac4038fbf005a00bc1f58091123e14140618563080500be01687ab100e0d34765402d8f56201c7df80210036000401b8ecb055600bc36d825f007a220401683fd1b760d7c39681dd028a1d2c3ba87770ee614040fc87ed088617b2016c7ab005a1412017c7ab100e006c01080371d963efc02d8067005e140c28280690abe00ea034c81f081900be0178dba80771eac01d85ce80cf1eac4038fbf0036008401b803b00b63b2c155917b0ace017c03391c10c8a201c3788bc307a213f201dc03b16f9019e206881f03d5017e000825a80b705143d5801b004200dc02d83d1215d016e3d588070036008401b8ecb0c8a36ca014c02100361eac4038001098e3efc823802900b6048401b405b8f56131c2a68e4500b219141fc83fd07a20f3c0828ffb0a36145c1a980bf0ac207d406b84a50c1500de4038036805300a46dd4037857236341f54029a08e1eac40384c71f7e153400d8237005213f46aa8037005f1e8415c83d1232900a600d84c70a9a411c1b482370f56201c000802920ae1e8415c919516fa361c1eb85cf0a36145c0cd80f90c4a1fba014c01b098e0d741b48363046e1eac4038fbf00420d347658029024a173c3ef8030804300841a587ab0036476c0108237025a201c0268df700b6017c27e802f2239017e2a6800110bd016e5008020807708f411b880700ce34fc02d8027093a39a40378357227d008600d91db0f56201c01080290f423f3415c4029900e3b2c095878e8043006c8ed87ab100e008401480379d9602441ac40298052008400d91db025a1eac40387a105560ae437983d1005b13f42b3814522f500a6010801b029236ec12f91db100e1bac6e0818d06be1e84322809116b50086014814906be0082014c01b23b604b43d588070a0214142b184c50875008600d91db025a1eac4038dbb00420fac38d8715142a1414281855f0b9d008600d88071b7637048ed812d0c7e0da401085cf00f200c2010c7ab018614142b1843a80370d1c4038021005208fc185835f005222043d588071f7e131c11f8647002a370401092c5089e34a43a8802d18e6006c49140298f56201c01483431d95002e1d283a3001500a61af812d1b82008400187ab0002247c1f58029006e063400c800d00f211c424e805f0b420c9201bc54d025a00a4010800d074621ec6778516805300dc3d5812d07d6247c1af8dc10042000c4038001001a01e41d283a3004e00fc00c803b108a20bc02f859d0b420c9427a802880bf0064007805f0146460402a8bbf06e1017e42f84f5023500ee0068037100e1df401d4055929a005a01dc00d007e0e9401b82b906be04b46e08001068a1a8c962803d0172015407380a0806300c400c403786be000401b8e67074a39ba01bc7df21e100c602e8d0e804300d4006c00d00021f240074001856200c43d58001006a20242648067001a00847658fc1025613340138c210ecd0086000818d0562202401887ab09921e94010806900760c9c1968321006e0d8408d8666806f00ec1908001031a00640348021065a0c9c01b82b1101200c43d584c90f4a00d40068067073a009c03d81231f6a33c408d805f010a045c20190d0810b13242ce8473223a25ac28189210a42031a03dc18d0032022401a800d014a39a42ce847312ce3f243e38f1d15122b44353904e80d3000401a80311012008401d852d089d008601d8fed065a))) (q (q (ReplayFast.packedGroup 6 0x3fc0138eb308d6126c8f9851e80171c442dd4009800200d44018011074202d41168029000200440178021006a000c0ac800906b61ee4400800b0e9e41fc2ea85cb01b2001c5a6827316462b2452e8af300ca246c6c1400b87420ac440180350066018c169828480130004017879300221e5401087bb00160024009874d004e037c60c401380020044010802f0f261e543dd800b0012006c83f4009800202240ac875f0742200c01a80370e9e02d4426907f045a08e408085cb12d2037406c85151276001c4d58b41165e2ce454b8ac914ba1b5c004845d15be0fe41f0401180020ac41d082eb05e200bc0108803006a00440d381ed06b20064169816302b2002c0038b2f1e1629ec54b81bf03550046000801305620e84178802f0f2a200c09381f3064600c40b18011004e128c252851f1831004e000802105620e8417582f1005e1e54401803500ea01c401b81f108ca09f413a907f06b20f14169813b06821eec00980b70076172c0ac86250c522d5427f83e3000e010201dc0351b32153c2f9841d21fa173c21e84fe805f00841d082b1100600d40178071007a0bc40f8827500760d6201ec00700020084017803510060e8405a8239007a3acc5b080dd07aa09e483f85f301b21754118822d00062d345a08273167229745918f0b0cfa01944b4891b12761b543988b4722262b240bd8d830c3a2bcc2478dbe807b0004017803510060e8405a827920fe08b42e58159005100de038807507420ac44018035220a379413c80b4805f00041588803074200dc01a8033005e06bc3d2803f045a018c0108007169a2cbc1398a7b007a203c397896720fe1b9443d81e3170e0392020c00123a500fe1d081b70652396483f872f056200d4401802f045a0084003803d80022d345a08f2d165d00de01083a10562200c01a82f1006e07b4093803102c600ee0a9813b002500c640182b107420084175831d06460bc40f68d4d042a33d40ac803b026621ec03080310c1100ee191815905620e84175832905e6008416d907f0e5e1d34013814b000e000401a8003104a2d345a08b2f04e62ce45648b231e1629744078f2d02f625a4088893b04d21b4c0e14037800200840038b4d16822cbc59c8a7b09e21a3c4b386e52346480a018c4970f11008615883a100420bc44018031034e09d41a78126806300c415883a110060d6409d802105e200d401b8465064607b40b180110026009c25284a3013e147c0164037800200c415883a110060d6401082eb05e2002c01b81631bca0f140038b41168e29ec56484b9167100de1d082b1100600d40398075003207ca018c2b10742200c1ac813b00420bc40058035134200c401b803b03e621ec00a819f0032398c33b807302be147c28c8439083900ee401802b00160084018813b1342056408a82b107420bac178803500ea01c40f8827d04de004c759907f0baa00ec01c86b3083a3704000803500060d046cc8ccf05c2204201cc7890cee00e426084370a3500ee1678f6280733bf4260403782b20ac41d082f1006e07cc13e85cb20fd00de000815905620e844018359022a0bc401a80150c86067c00c807302ca108c73186770cea0f8c3ca87b5171200da018c001027626840ac811505620e8417582f1100600d4232831d19ea0ca419181ed042219dc1bd83e30062344c01b812d0f6a011c2b98092806f00d40018ccf1022259c4b08909112a1394789857c806321ec759851920fe147c21c874d18c100861d082b1100600d404c800100420e841588803006a00c403a827904ea09b483f9105050a0eec01b8c6b0b96037405e85110a2a03643208b61068211d435a83e107f619bc2fe403780020ac401a8803074200840188279220a09d41dd907f10ca17cc0164031824e090402c816080430e841588803006a00bc11c8020805f34d400c4021845a00840ac80010053001c0e4402180020ac401a83a100c60a14010907f088a00b406f80270e9a00a2016c001183100a61e288648043000400dc87b183100660608358802f1ed425540118002349c03f883a801f212c31c400d847a0e7414c400b800224da002c91303261d3c01340018002217c00080210282017c0088001001e002c0028154801700047ff400580360044002801708ce02242168941001a00d4001880b00be153426387ab06be022c000800f0b4219f44b386e50ca60f8c806850319ae028c02a801909ea002c7b28803006a0aac255848f035e00da00cc467011200bc79f87cd2271005e00287ab0a9a005c19b8e110019005e0088005006200040078d49002200140c680310052006c1b680030032022c00b80890a9a131c3d5802d03be0b5c42a86870f6e141c542402d831a0064014801100360db4001801701120004007867d132225b443e89691276379c0088005031a00c4014801b06da000c00c800d1006022c044854d0002003c1558c2b17ca00bc01686871e7e1b54773822d05fe05ec1d8837d006f1f5c0b18e76802f00140c680190a9a1eac00b878d021e01f200bc0050a9a1eac000800f002e0cdc708804a802f004400d836d011600140c680190002003c15d80310112153426387ab002e203c17a8969001a422c6f3893b0146140c28085cf028600dc016840303be0b2419d8855079e044c1218d1b03ea086c11086d5105620bc72740379006) (ReplayFast.packedGroup 6 0x948454003831a005c003803f004200c401980490b5a00640008013008a015400183091022012c02b802f12ce2424042803b014e00b2009c18d003200041d6801300bd00660c68007007e00cc00b80490b5a00c4010804706be0064408804312d224ec0018057002a339c04780a9004a06e40e08d37020e2ebc33f8022800706340038045002e012401f8031006616b4408896722de00bc37280190006008408580231b5e3ae43e38df30076012c0538036802f056402f40158b6e013a007c07f0075002606c800f00122384079400f831215647598b628013060406b8559066900061af8000800b1a54348804a800702bc00b80090dea0d7c001801b013e00b4013855500be212c01487990f221e740158551001e08cc00280df002a147a007c84b00e601d425e874d001e1e2c3c2818f0d6a016415040158466318420e803505e219ec3398015042607ca015c84b027e2dbc00284bd046500a641b85f90e9a08ca00dc009002e017c3cd884b19b60b1411989f48007017c0048003097a01d41af80170dea015c42580791e761d340328bd10f161e1404086b503a2006c12a809b00fa107c04984a680070024001802d004f17cc02e4003802e002400180288037016404c4003814a027c00180510011000e00b80090006009c01a805e8007005c06f801b0012000c0bf813d00c605b2001c02b0132000a015c0590132015c02f401b802e002437a85c50b8e35bc032808700563d34658854900361ed420e8c6100fa140c0eb917a806b08cc0ec40298052042a015c9530053212c222401b8b8e17146588b9e8007000c6dd4017801202bc64181590215002600480ae802301b47a6400986be00b4035810b014200ac021801b0dea015c024802101b600fc2d08009002203d42a784c710061c8401482b923e6168c00b4029817a01f4018800107e9004602b804901b600fc2d0802f0022013401480bd00fa0fd4018402980ae01140178803098e014c0bd80110b4200a4401874f0e9a20b426c80268013036c004402b80d6042c02b80a1004200ac01f809700f500ae405806b02160024006401b80ae008402486f50f2a1e5c3da8e751cb600cc37f85a10056006c0d9835f008a45bc047802f005a0034179805501b20bac176804b04660ea41d3820f00da1d3444d80710f1100ae02b80490b421ad4359804b00760d7c024853500aa20446b1808f12ce02c405489091f66024200dc0570f6a00cc02485a10f2a1e4433b83e300361d3c016802b10f60114408916f12ce00bc0068909006a139200dc7b50f2a0d7c33b83e300ae00cc02485a1008a20448b78967005e00b4006890901b213942908535006a146c01d887b0942006c1378038815f0274055406b904a017a027c0b119cd01360758045009e013403f8699014601ac6b48030815b063400440ab831a00fa01ac5211e9600d2052c7c7006d0286325809f831a019204bc149012d027602186f90081021e04e8087134203d204ec0c501661c7c08f409b862204a204cc5770ba1025e2bb85cc812715dc23b40038b7a000a03bc693096a035200ec01d00ed024600e840481170e4c65740898c8a089a043c565093102162cf8e4a80ff131c07b407d8f6a03c203dc7af0e3901e641f83148027004c004406f81b2062475985552236311c0f7864d00de09dc13f87a10f3a02ec1eb86f280e3147c24a843f083901be06c832905d90006000860080db00042304069800214fa033c001019d0196000827280c700048e740618002440a02fc0011e1101760008ecc80b7000437640558002400a027c0011b7d01360008d128097000453d404980022c8a023c001135501160008ac8808700045a0404180022d1a01fc001169900f600088648077000456f403780022c1201ac00116a500ce0008af28063000454b402f80022972011c001167100860008b2e803f00045aa401980023c24005c0011832002c006c0010b25002e005874720fe003443d400b80321d1c3ff803501de1d1c3ff887b1076007c18d80010032004c1d6800b0e8e106424d84950d961a8c3c4824d09dd007e3ff874710f620ec00c80210636007c00c8013075a1d1c249878904ae13ba010c7ff0e8e21ec4198019031a0564009800b0f0603fc00086cb0ffe21ec41d837d006a3acc220851700da15642a580271002129c23580dd000e00047628b23169a29740bd81108037106420b82330a4900660008c19000226643a3859320fe0e0c43d40138002001c3278ac8802300041808ab109f22b22005c159000e002c00c801300021ffc3a38b23003200ac564801114ba05ec388863f036220fc5a680351e161ba400d80210f121acc393883b004615d428b83a5019a08ea014c11121763682010c0010e221d1c31f81b1107e2d343ff802b1592002c136824d10f60a8441d810306fa2a5c18481108037000441f8b4d14ba192c01a8003092634ec3c184710d32025c29f8af30786396a00cc0010022297459187ff0c7e1d1c38886e908ba192c01a801b092634ec23886b30d32025c4098af30f5e396c00c8f111ea9006e00087ff0c7e1d1c38886e908ba00d400d8b4d00323c2c105401180220004609401b80161c443a3883f06e6123200cc001006a000c2188b4d1e1615ea008c00b0022004e11e887a80231ffc31f87470e221ba441d923b074a)) (q (ReplayFast.packedGroup 4 0x2c02080ab06be011402f805b00ae0004019910d12ce235400185f3000a0024179830909a6155401740058be6001404a8cc9005d002602f80ad00be000c2f9860f00160d7c00380ab00b6011402b8001006644344b6887d12d2379c4b388d50b4a01043ff80151992023c017806f00960a442f783b7011a0df40be883b115a1cbc00e400380160d7c00380ab00be016c0228057000200cc88689691bce259c48480230082000c0248295026202740218009005e020c053804a80030d7c003804500be016c00080550612012c008802e8003017c2a380070046002c02080ab06be017c02d80570006012400082950b42010c67380770146003a005c05f0016005a000c05f0002005c005801e8003017c00080170016000c016829500190006003804900be00840008013002f02b400640138156015c2d08031001601043818259096e259c3728d93009600b426383e3001a0e5c60d808905620c8c04585d2801306340304003831a00f2000c003000e0084018804100ba007c0098001031a0bcc01f803300ae169401080230e0612dc406806712ce1b9448480ed1d720af4025802d221600240228309005e01b404a80a6801314841cb8009036e25fc0348eb3082e18c2009c041031a00fc01980570b4a008c3818031096e20344b386e501da) (ReplayFast.packedGroup 0 0x1b82003401680070046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  intro h58 h59 h64 h93 h94 h102 h115 h123
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3143 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z967,Z3980,Z967,Z967⟩,(R Z1741 u102 102),Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3352,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1158,Z4048,Z1158,Z1158⟩,(R u6 Z1923 6),(R u59 Z2611 59)⟩,⟨⟨Z563,Z3670,Z563,Z563⟩,⟨Z1382,Z4127,Z1382,Z1382⟩,Z2166,Z2762⟩,⟨⟨Z771,Z3908,Z771,Z771⟩,Z1540,(R (R Z2301 u41 41) u61 61),Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u94 Z3204 94),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z996,Z3998,Z996,Z996⟩,(R Z1797 u115 115),(R Z2460 u64 64)⟩,⟨⟨Z417,Z3436,Z417,Z417⟩,⟨Z1210,Z4066,Z1210,Z1210⟩,(R u71 Z2002 71),Z2660⟩,⟨⟨(R u93 Z612 93),Z3762,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨Z1405,Z4143,Z1405,Z1405⟩,Z2223,Z2794⟩,⟨⟨(R u65 Z824 65),(R Z3928 u115 115),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u93 Z1573 93),Z2332,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z187,Z3293,Z187,Z187⟩,⟨(R Z1053 u69 69),Z4014,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1833,(R u121 Z2522 121)⟩,⟨⟨Z463,Z3512,Z463,Z463⟩,⟨(R (R (R Z1292 u25 25) u30 30) u58 58),Z4095,(R (R (R Z1292 u25 25) u30 30) u58 58),(R (R (R Z1292 u25 25) u30 30) u58 58)⟩,(R Z2059 u102 102),Z2692⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3827,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨Z1427,Z4159,Z1427,Z1427⟩,Z2240,Z2817⟩,⟨⟨Z863,Z3946,Z863,Z863⟩,Z1623,Z2362,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3314,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1110,Z4031,Z1110,Z1110⟩,Z1866,Z2571⟩,⟨⟨Z521,Z3613,Z521,Z521⟩,⟨Z1354,Z4111,Z1354,Z1354⟩,Z2132,Z2738⟩,⟨⟨(R u71 Z723 71),Z3873,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 (R u93 Z1511 93) 94),Z2262,Z2862⟩,⟨⟨Z898,Z3964,Z898,Z898⟩,Z1687,Z2388,Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u93 Z3150 93) 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,Z3984,Z975,Z975⟩,(R Z1745 u102 102),Z2430⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3375,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1172,Z4053,Z1172,Z1172⟩,(R u7 Z1968 7),Z2648⟩,⟨⟨Z574,Z3710,Z574,Z574⟩,⟨Z1387,Z4131,Z1387,Z1387⟩,Z2170,Z2767⟩,⟨⟨Z778,Z3914,Z778,Z778⟩,(R Z1560 u29 29),Z2306,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3241,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4002,Z1002,Z1002⟩,Z1811,Z2467⟩,⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u121 Z1246 121),Z4070,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z2011,Z2664⟩,⟨⟨(R u93 Z622 93),Z3778,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1409,(R Z4147 u115 115),Z1409,Z1409⟩,Z2227,(R Z2803 u102 102)⟩,⟨⟨(R u65 Z832 65),Z3932,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1579,Z2339,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3297,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1073 6),Z4019,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,(R Z2537 u115 115)⟩,⟨⟨Z472,Z3524,Z472,Z472⟩,⟨Z1298,Z4099,Z1298,Z1298⟩,(R u121 Z2096 121),(R Z2696 u115 115)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3831,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨(R u94 (R u93 Z1458 93) 94),Z4163,(R u94 (R u93 Z1458 93) 94),(R u94 (R u93 Z1458 93) 94)⟩,Z2250,Z2835⟩,⟨⟨Z872,Z3950,Z872,Z872⟩,Z1640,Z2371,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1124 7),Z4036,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1889,Z2580⟩,⟨⟨Z526,Z3618,Z526,Z526⟩,⟨(R Z1370 u123 123),Z4115,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R (R Z2141 u41 41) u58 58),Z2747⟩,⟨⟨(R u71 Z730 71),Z3877,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u94 (R u93 Z1516 93) 94),Z2266,(R Z2880 u64 64)⟩,⟨⟨Z924,(R Z3968 u115 115),Z924,Z924⟩,Z1698,Z2395,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z3990,Z979,Z979⟩,Z1754,Z2437⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,(R Z4057 u115 115),Z1181,Z1181⟩,(R u7 Z1978 7),Z2652⟩,⟨⟨Z578,Z3733,Z578,Z578⟩,⟨Z1391,Z4135,Z1391,Z1391⟩,Z2209,Z2780⟩,⟨⟨Z787,Z3920,Z787,Z787⟩,(R u93 Z1564 93),Z2323,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3257,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1032 93),Z4006,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1823,Z2477⟩,⟨⟨Z440,Z3488,Z440,Z440⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4074,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,Z2022,Z2684⟩,⟨⟨(R u6 Z635 6),Z3784,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1416,Z4151,Z1416,Z1416⟩,Z2232,Z2807⟩,⟨⟨Z840,Z3936,Z840,Z840⟩,(R (R Z1610 u30 30) u64 64),Z2343,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3301,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4023,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1846,Z2560⟩,⟨⟨Z503,Z3563,Z503,Z503⟩,⟨(R u94 Z1307 94),Z4103,(R u94 Z1307 94),(R u94 Z1307 94)⟩,(R u121 Z2104 121),Z2703⟩,⟨⟨(R u7 Z695 7),Z3859,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u93 Z1465 93),Z4167,(R u93 Z1465 93),(R u93 Z1465 93)⟩,Z2254,Z2846⟩,⟨⟨Z880,Z3956,Z880,Z880⟩,(R u65 Z1673 65),(R Z2380 u102 102),(R u59 Z3024 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1144 71),Z4040,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1900 u69 69) u102 102),Z2586⟩,⟨⟨Z550,Z3645,Z550,Z550⟩,⟨(R Z1374 u123 123),Z4119,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2147,Z2751⟩,⟨⟨Z746,Z3886,Z746,Z746⟩,(R u94 Z1520 94),Z2271,(R Z2885 u64 64)⟩,⟨⟨Z935,Z3972,Z935,Z935⟩,Z1707,Z2413,(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u94 Z3188 94),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z3994,Z986,Z986⟩,Z1777,Z2453⟩,⟨⟨(R u65 Z408 65),Z3415,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1196,Z4061,Z1196,Z1196⟩,(R u71 Z1994 71),Z2656⟩,⟨⟨Z593,Z3756,Z593,Z593⟩,⟨Z1395,Z4139,Z1395,Z1395⟩,(R Z2219 u123 123),Z2786⟩,⟨⟨Z792,Z3924,Z792,Z792⟩,Z1569,Z2327,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z141,(R Z3262 u123 123),Z141,Z141⟩,⟨(R u93 Z1041 93),Z4010,(R u93 Z1041 93),(R u93 Z1041 93)⟩,Z1827,Z2485⟩,⟨⟨Z454,Z3501,Z454,Z454⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4091,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,Z2042,Z2688⟩,⟨⟨(R u70 Z664 70),Z3803,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1420,(R Z4155 u115 115),Z1420,Z1420⟩,Z2236,Z2811⟩,⟨⟨Z854,Z3942,Z854,Z854⟩,(R u94 Z1614 94),Z2356,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3307,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4027,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1850,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z510,Z3569,Z510,Z510⟩,⟨Z1319,(R Z4107 u115 115),Z1319,Z1319⟩,Z2112,Z2727⟩,⟨⟨(R u71 Z714 71),Z3863,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u93 Z1480 93),Z2258,(R Z2855 u115 115)⟩,⟨⟨Z892,Z3960,Z892,Z892⟩,(R u65 Z1681 65),Z2384,Z3090⟩⟩,⟨⟨⟨Z315,Z3335,Z315,Z315⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2591⟩,⟨⟨Z556,Z3656,Z556,Z556⟩,⟨Z1378,Z4123,Z1378,Z1378⟩,Z2160,Z2755⟩,⟨⟨Z755,Z3903,Z755,Z755⟩,(R u94 Z1526 94),Z2278,Z2890⟩,⟨⟨(R Z950 u115 115),Z3976,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1721,Z2418,(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u93 Z3144 93) 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z972,Z3981,Z972,Z972⟩,(R Z1742 u102 102),Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3353,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1163,Z4050,Z1163,Z1163⟩,(R u6 Z1925 6),Z2613⟩,⟨⟨Z567,Z3691,Z567,Z567⟩,⟨Z1383,Z4128,Z1383,Z1383⟩,Z2167,Z2764⟩,⟨⟨Z772,Z3909,Z772,Z772⟩,Z1541,Z2303,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3205,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z3999,Z998,Z998⟩,(R Z1798 u115 115),(R Z2461 u64 64)⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨Z1212,Z4067,Z1212,Z1212⟩,(R u71 Z2003 71),Z2661⟩,⟨⟨(R u93 Z616 93),Z3763,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1406,Z4144,Z1406,Z1406⟩,Z2224,Z2797⟩,⟨⟨(R u65 Z826 65),Z3929,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u93 Z1575 93),Z2333,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z188,Z3294,Z188,Z188⟩,⟨(R u6 Z1060 6),Z4015,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1834,(R u121 Z2523 121)⟩,⟨⟨Z466,Z3514,Z466,Z466⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4096 u115 115),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z2060 u102 102),Z2693⟩,⟨⟨(R u70 Z674 70),Z3828,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u94 (R u93 Z1455 93) 94),Z4160,(R u94 (R u93 Z1455 93) 94),(R u94 (R u93 Z1455 93) 94)⟩,Z2241,Z2818⟩,⟨⟨Z866,Z3947,Z866,Z866⟩,(R u94 Z1625 94),Z2365,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3315,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1113 7),Z4032,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,Z2573⟩,⟨⟨Z522,Z3615,Z522,Z522⟩,⟨Z1356,Z4112,Z1356,Z1356⟩,Z2135,Z2739⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u94 (R u93 Z1512 93) 94),Z2263,Z2863⟩,⟨⟨Z902,Z3965,Z902,Z902⟩,Z1693,Z2389,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z3985,Z976,Z976⟩,Z1746,Z2432⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨Z1174,Z4054,Z1174,Z1174⟩,(R u7 Z1971 7),Z2649⟩,⟨⟨Z575,Z3712,Z575,Z575⟩,⟨Z1388,Z4132,Z1388,Z1388⟩,Z2197,Z2768⟩,⟨⟨Z781,Z3916,Z781,Z781⟩,(R u93 Z1561 93),Z2309,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3245,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,(R Z4003 u115 115),Z1003,Z1003⟩,Z1815,Z2469⟩,⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u121 (R u93 Z1249 93) 121),(R Z4071 u115 115),(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,Z2013,Z2665⟩,⟨⟨(R u93 Z625 93),Z3780,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨Z1410,Z4148,Z1410,Z1410⟩,Z2228,(R Z2804 u102 102)⟩,⟨⟨(R u65 Z834 65),Z3933,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1585,Z2340,(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3298,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1076 6),Z4020,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1839,Z2541⟩,⟨⟨Z473,Z3545,Z473,Z473⟩,⟨(R u94 Z1301 94),Z4100,(R u94 Z1301 94),(R u94 Z1301 94)⟩,(R u121 Z2098 121),(R Z2697 u115 115)⟩,⟨⟨Z686,Z3832,Z686,Z686⟩,⟨(R u94 (R u93 Z1459 93) 94),Z4164,(R u94 (R u93 Z1459 93) 94),(R u94 (R u93 Z1459 93) 94)⟩,Z2251,Z2836⟩,⟨⟨Z873,Z3953,Z873,Z873⟩,(R u1 Z1644 1),Z2374,(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2581⟩,⟨⟨Z527,Z3619,Z527,Z527⟩,⟨(R Z1371 u123 123),Z4116,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R (R Z2142 u41 41) u58 58),Z2748⟩,⟨⟨(R u71 Z732 71),Z3878,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u94 (R u93 Z1517 93) 94),Z2267,(R Z2881 u64 64)⟩,⟨⟨Z925,Z3969,Z925,Z925⟩,Z1701,Z2409,(R Z3099 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3182 u30 30) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z3991,Z981,Z981⟩,Z1768,Z2444⟩,⟨⟨(R u65 Z402 65),Z3386,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1184,Z4058,Z1184,Z1184⟩,(R u71 Z1988 71),Z2653⟩,⟨⟨Z579,Z3735,Z579,Z579⟩,⟨Z1392,Z4136,Z1392,Z1392⟩,Z2211,Z2781⟩,⟨⟨Z789,Z3921,Z789,Z789⟩,Z1565,Z2324,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3258 u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1035 93),Z4007,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1824,Z2482⟩,⟨⟨Z442,Z3489,Z442,Z442⟩,⟨(R u121 Z1257 121),Z4075,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z2025,Z2685⟩,⟨⟨(R u6 Z638 6),Z3786,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1417,Z4152,Z1417,Z1417⟩,Z2233,Z2808⟩,⟨⟨Z845,Z3937,Z845,Z845⟩,(R (R Z1611 u30 30) u64 64),Z2345,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3302,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1093 70),Z4024,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1847,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z504,Z3564,Z504,Z504⟩,⟨(R u94 Z1308 94),Z4104,(R u94 Z1308 94),(R u94 Z1308 94)⟩,(R u121 Z2106 121),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u7 Z703 7),Z3860,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u93 Z1466 93),Z2255,Z2847⟩,⟨⟨Z884,Z3957,Z884,Z884⟩,(R u65 Z1675 65),(R Z2381 u102 102),Z3052⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1901 u69 69) u102 102),Z2588⟩,⟨⟨Z551,Z3652,Z551,Z551⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,Z2154,Z2752⟩,⟨⟨Z749,Z3898,Z749,Z749⟩,(R u94 Z1522 94),Z2274,Z2886⟩,⟨⟨(R Z947 u115 115),Z3973,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1710,Z2414,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u94 Z3194 94),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z987,Z3995,Z987,Z987⟩,Z1783,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z409 65),Z3422,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1198,Z4062,Z1198,Z1198⟩,(R u71 Z1997 71),Z2657⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3759,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1402,Z4140,Z1402,Z1402⟩,(R Z2220 u123 123),Z2788⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1570,Z2328,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z161,(R Z3263 u123 123),Z161,Z161⟩,⟨Z1043,Z4011,Z1043,Z1043⟩,Z1828,Z2486⟩,⟨⟨Z457,Z3508,Z457,Z457⟩,⟨Z1269,Z4092,Z1269,Z1269⟩,Z2043,Z2689⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3806,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1421,(R Z4156 u115 115),Z1421,Z1421⟩,Z2237,Z2812⟩,⟨⟨Z856,Z3943,Z856,Z856⟩,(R u94 Z1617 94),Z2358,Z2998⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3308,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4028,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1851,(R Z2567 u58 58)⟩,⟨⟨Z512,Z3570,Z512,Z512⟩,⟨Z1322,Z4108,Z1322,Z1322⟩,Z2117,Z2729⟩,⟨⟨(R u71 Z717 71),Z3864,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 (R u93 Z1508 93) 94),Z2259,(R Z2857 u115 115)⟩,⟨⟨Z894,Z3961,Z894,Z894⟩,(R u65 Z1682 65),Z2385,Z3091⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3337,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),Z2592⟩,⟨⟨Z557,Z3658,Z557,Z557⟩,⟨Z1379,Z4124,Z1379,Z1379⟩,Z2161,Z2757⟩,⟨⟨Z758,Z3904,Z758,Z758⟩,(R u94 Z1533 94),(R (R Z2297 u41 41) u61 61),Z2891⟩,⟨⟨Z951,Z3977,Z951,Z951⟩,Z1722,Z2419,(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3148 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z3982,Z973,Z973⟩,Z1743,Z2425⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3372,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1168,Z4051,Z1168,Z1168⟩,(R u7 Z1962 7),(R Z2617 u49 49)⟩,⟨⟨Z570,Z3707,Z570,Z570⟩,⟨Z1385,Z4129,Z1385,Z1385⟩,Z2168,Z2765⟩,⟨⟨Z775,Z3910,Z775,Z775⟩,Z1543,Z2304,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3211,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z4000,Z1000,Z1000⟩,Z1799,Z2464⟩,⟨⟨Z424,Z3439,Z424,Z424⟩,⟨Z1213,Z4068,Z1213,Z1213⟩,(R u71 Z2004 71),Z2662⟩,⟨⟨(R u93 Z618 93),Z3764,(R u93 Z618 93),(R u93 Z618 93)⟩,⟨Z1407,Z4145,Z1407,Z1407⟩,Z2225,(R Z2800 u102 102)⟩,⟨⟨(R u65 Z828 65),Z3930,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u93 Z1576 93),Z2335,(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨⟨Z189,Z3295,Z189,Z189⟩,⟨(R u6 Z1063 6),Z4016,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1835,(R u121 Z2531 121)⟩,⟨⟨Z468,Z3515,Z468,Z468⟩,⟨(R (R (R Z1294 u25 25) u30 30) u58 58),Z4097,(R (R (R Z1294 u25 25) u30 30) u58 58),(R (R (R Z1294 u25 25) u30 30) u58 58)⟩,(R Z2061 u102 102),(R Z2694 u115 115)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3829,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨(R u94 (R u93 Z1456 93) 94),Z4161,(R u94 (R u93 Z1456 93) 94),(R u94 (R u93 Z1456 93) 94)⟩,Z2242,Z2832⟩,⟨⟨Z868,Z3948,Z868,Z868⟩,(R u94 Z1626 94),Z2367,(R u59 (R u57 Z3010 57) 59)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3316,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),Z4033,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨Z524,Z3616,Z524,Z524⟩,⟨Z1362,Z4113,Z1362,Z1362⟩,(R (R Z2138 u41 41) u58 58),Z2742⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u94 (R u93 Z1513 93) 94),Z2264,Z2869⟩,⟨⟨Z907,Z3966,Z907,Z907⟩,Z1695,Z2393,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z3986,Z977,Z977⟩,Z1749,Z2433⟩,⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1176,Z4055,Z1176,Z1176⟩,(R u7 Z1974 7),Z2650⟩,⟨⟨Z576,Z3713,Z576,Z576⟩,⟨Z1389,Z4133,Z1389,Z1389⟩,Z2200,Z2770⟩,⟨⟨Z784,Z3918,Z784,Z784⟩,(R u93 Z1562 93),Z2313,Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,(R Z4004 u115 115),Z1004,Z1004⟩,Z1820,Z2471⟩,⟨⟨Z434,Z3470,Z434,Z434⟩,⟨(R u121 Z1251 121),Z4072,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2017,Z2666⟩,⟨⟨(R Z628 u69 69),Z3782,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1411,Z4149,Z1411,Z1411⟩,Z2229,(R Z2805 u102 102)⟩,⟨⟨(R u65 Z835 65),Z3934,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1587,Z2341,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3299,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1840,Z2553⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨Z1303,Z4101,Z1303,Z1303⟩,(R u121 Z2100 121),(R Z2698 u115 115)⟩,⟨⟨(R u7 Z688 7),Z3850,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u94 (R u93 Z1460 93) 94),Z4165,(R u94 (R u93 Z1460 93) 94),(R u94 (R u93 Z1460 93) 94)⟩,Z2252,Z2840⟩,⟨⟨Z875,Z3954,Z875,Z875⟩,(R u1 Z1647 1),(R Z2377 u102 102),(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2583⟩,⟨⟨Z545,Z3620,Z545,Z545⟩,⟨(R Z1372 u123 123),(R Z4117 u115 115),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z2143 u58 58),Z2749⟩,⟨⟨Z735,Z3879,Z735,Z735⟩,(R u94 Z1518 94),Z2268,(R Z2883 u64 64)⟩,⟨⟨Z926,Z3970,Z926,Z926⟩,Z1704,Z2410,(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3183 u30 30) u58 58) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,Z3992,Z982,Z982⟩,Z1773,Z2448⟩,⟨⟨(R u65 Z403 65),Z3388,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1186,Z4059,Z1186,Z1186⟩,(R u71 Z1991 71),Z2654⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,⟨Z1393,Z4137,Z1393,Z1393⟩,Z2214,Z2783⟩,⟨⟨Z790,Z3922,Z790,Z790⟩,Z1566,Z2325,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3259 u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4008,Z1037,Z1037⟩,Z1825,Z2483⟩,⟨⟨Z450,Z3491,Z450,Z450⟩,⟨(R u121 Z1258 121),Z4076,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z2028,Z2686⟩,⟨⟨(R u6 Z648 6),Z3787,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1418,(R Z4153 u115 115),Z1418,Z1418⟩,Z2234,Z2809⟩,⟨⟨Z847,Z3938,Z847,Z847⟩,(R Z1612 u64 64),Z2346,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3303,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1095 70),Z4025,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z506,Z3566,Z506,Z506⟩,⟨Z1309,Z4105,Z1309,Z1309⟩,(R u121 Z2107 121),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u7 Z704 7),Z3861,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1468 93),Z2256,(R Z2853 u115 115)⟩,⟨⟨Z886,Z3958,Z886,Z886⟩,(R u65 Z1676 65),Z2382,(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1148 71),(R Z4042 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1902 u69 69) u102 102),Z2589⟩,⟨⟨Z552,Z3653,Z552,Z552⟩,⟨Z1376,Z4121,Z1376,Z1376⟩,Z2155,Z2753⟩,⟨⟨Z751,Z3900,Z751,Z751⟩,(R u94 Z1523 94),Z2275,Z2887⟩,⟨⟨(R Z948 u115 115),Z3974,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1715,Z2415,Z3104⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u94 Z3197 94),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z992,Z3996,Z992,Z992⟩,(R Z1795 u115 115),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z411 65),Z3433,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1202,Z4064,Z1202,Z1202⟩,(R u71 Z1999 71),Z2658⟩,⟨⟨(R u93 Z609 93),Z3760,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1403,(R Z4141 u115 115),Z1403,Z1403⟩,(R Z2221 u123 123),Z2790⟩,⟨⟨(R u1 Z798 1),Z3926,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u93 Z1571 93),Z2329,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z162,Z3291,Z162,Z162⟩,⟨(R u93 Z1045 93),Z4012,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1829,Z2487⟩,⟨⟨Z459,Z3509,Z459,Z459⟩,⟨Z1283,Z4093,Z1283,Z1283⟩,Z2045,Z2690⟩,⟨⟨(R u70 Z668 70),Z3823,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1422,(R Z4157 u115 115),Z1422,Z1422⟩,Z2238,Z2813⟩,⟨⟨Z858,Z3944,Z858,Z858⟩,Z1619,Z2359,(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3309,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),Z4029,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,Z2568⟩,⟨⟨Z516,Z3575,Z516,Z516⟩,⟨(R Z1343 u25 25),Z4109,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z2128,Z2730⟩,⟨⟨(R u71 Z720 71),Z3866,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u94 (R u93 Z1509 93) 94),Z2260,(R Z2858 u115 115)⟩,⟨⟨Z896,Z3962,Z896,Z896⟩,(R u65 Z1684 65),Z2386,Z3092⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3339,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1920 6),Z2593⟩,⟨⟨Z559,Z3660,Z559,Z559⟩,⟨Z1380,Z4125,Z1380,Z1380⟩,Z2164,Z2758⟩,⟨⟨Z761,Z3906,Z761,Z761⟩,Z1534,(R (R Z2299 u41 41) u61 61),Z2892⟩,⟨⟨Z952,Z3978,Z952,Z952⟩,Z1727,Z2420,(R u121 (R u93 Z3138 93) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u93 Z3149 93) 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z3983,Z974,Z974⟩,(R Z1744 u102 102),Z2427⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3373,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1170,Z4052,Z1170,Z1170⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨Z572,Z3708,Z572,Z572⟩,⟨Z1386,Z4130,Z1386,Z1386⟩,Z2169,Z2766⟩,⟨⟨Z777,Z3913,Z777,Z777⟩,Z1544,Z2305,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3235 u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z4001,Z1001,Z1001⟩,Z1803,Z2466⟩,⟨⟨Z425,Z3441,Z425,Z425⟩,⟨Z1215,Z4069,Z1215,Z1215⟩,Z2005,Z2663⟩,⟨⟨Z619,Z3776,Z619,Z619⟩,⟨Z1408,Z4146,Z1408,Z1408⟩,Z2226,(R Z2802 u102 102)⟩,⟨⟨(R u65 Z830 65),Z3931,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1578,Z2337,(R u121 Z2973 121)⟩⟩,⟨⟨⟨Z190,Z3296,Z190,Z190⟩,⟨(R u6 Z1069 6),Z4017,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,(R u121 Z2532 121)⟩,⟨⟨Z469,Z3517,Z469,Z469⟩,⟨(R (R Z1295 u30 30) u58 58),Z4098,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,(R u121 Z2093 121),(R Z2695 u115 115)⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u94 (R u93 Z1457 93) 94),Z4162,(R u94 (R u93 Z1457 93) 94),(R u94 (R u93 Z1457 93) 94)⟩,Z2243,Z2834⟩,⟨⟨Z870,Z3949,Z870,Z870⟩,Z1638,Z2368,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨Z525,Z3617,Z525,Z525⟩,⟨Z1365,Z4114,Z1365,Z1365⟩,(R (R Z2140 u41 41) u58 58),Z2745⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u94 (R u93 Z1514 93) 94),Z2265,Z2878⟩,⟨⟨Z919,(R Z3967 u115 115),Z919,Z919⟩,Z1696,Z2394,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z3989,Z978,Z978⟩,Z1752,Z2435⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1178,Z4056,Z1178,Z1178⟩,(R u7 Z1976 7),Z2651⟩,⟨⟨Z577,Z3715,Z577,Z577⟩,⟨Z1390,(R Z4134 u115 115),Z1390,Z1390⟩,Z2203,Z2771⟩,⟨⟨Z786,Z3919,Z786,Z786⟩,(R u93 Z1563 93),Z2317,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4005,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1822,Z2473⟩,⟨⟨Z437,Z3472,Z437,Z437⟩,⟨(R u121 Z1252 121),Z4073,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2019,Z2667⟩,⟨⟨Z633,Z3783,Z633,Z633⟩,⟨Z1414,Z4150,Z1414,Z1414⟩,Z2230,Z2806⟩,⟨⟨(R u65 Z837 65),Z3935,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1609 u30 30) u64 64),Z2342,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3300,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,Z2557⟩,⟨⟨Z500,Z3550,Z500,Z500⟩,⟨(R u94 Z1306 94),Z4102,(R u94 Z1306 94),(R u94 Z1306 94)⟩,(R u121 Z2102 121),Z2700⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u94 (R u93 Z1462 93) 94),Z4166,(R u94 (R u93 Z1462 93) 94),(R u94 (R u93 Z1462 93) 94)⟩,Z2253,Z2841⟩,⟨⟨Z878,Z3955,Z878,Z878⟩,(R u65 Z1670 65),(R Z2379 u102 102),(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2584⟩,⟨⟨Z548,Z3632,Z548,Z548⟩,⟨(R Z1373 u123 123),Z4118,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2145,Z2750⟩,⟨⟨Z739,Z3881,Z739,Z739⟩,(R u94 Z1519 94),Z2269,(R Z2884 u64 64)⟩,⟨⟨Z929,Z3971,Z929,Z929⟩,Z1705,Z2411,(R Z3101 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z984,Z3993,Z984,Z984⟩,Z1774,Z2450⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,(R u71 Z1993 71),Z2655⟩,⟨⟨Z584,Z3739,Z584,Z584⟩,⟨Z1394,Z4138,Z1394,Z1394⟩,(R Z2217 u123 123),Z2784⟩,⟨⟨Z791,Z3923,Z791,Z791⟩,Z1567,Z2326,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3260 u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1039 93),Z4009,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1826,Z2484⟩,⟨⟨Z451,Z3500,Z451,Z451⟩,⟨(R u121 (R u93 Z1260 93) 121),Z4090,(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,Z2033,Z2687⟩,⟨⟨(R u70 Z661 70),Z3801,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1419,(R Z4154 u115 115),Z1419,Z1419⟩,Z2235,Z2810⟩,⟨⟨Z849,Z3940,Z849,Z849⟩,(R (R Z1613 u30 30) u64 64),Z2348,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3304,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u94 (R u70 Z1097 70) 94),(R Z4026 u115 115),(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1849,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z507,Z3568,Z507,Z507⟩,⟨(R u94 Z1312 94),Z4106,(R u94 Z1312 94),(R u94 Z1312 94)⟩,(R u121 Z2109 121),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u7 Z706 7),Z3862,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1471 93),Z2257,(R Z2854 u115 115)⟩,⟨⟨Z889,Z3959,Z889,Z889⟩,(R u65 Z1679 65),Z2383,Z3089⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1903 u69 69) u102 102),Z2590⟩,⟨⟨Z553,Z3654,Z553,Z553⟩,⟨Z1377,Z4122,Z1377,Z1377⟩,Z2156,Z2754⟩,⟨⟨Z752,Z3902,Z752,Z752⟩,(R u94 Z1525 94),Z2276,Z2889⟩,⟨⟨(R Z949 u115 115),Z3975,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1716,Z2416,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u94 Z3200 94),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z994,Z3997,Z994,Z994⟩,(R Z1796 u115 115),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z412 65),Z3434,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1207,Z4065,Z1207,Z1207⟩,(R u71 Z2000 71),Z2659⟩,⟨⟨Z610,Z3761,Z610,Z610⟩,⟨Z1404,Z4142,Z1404,Z1404⟩,(R Z2222 u123 123),Z2792⟩,⟨⟨(R u65 Z821 65),(R Z3927 u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u93 Z1572 93),Z2330,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z164,Z3292,Z164,Z164⟩,⟨(R u93 Z1048 93),Z4013,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1830,(R u121 Z2519 121)⟩,⟨⟨Z460,Z3510,Z460,Z460⟩,⟨(R (R (R Z1291 u25 25) u30 30) u58 58),Z4094,(R (R (R Z1291 u25 25) u30 30) u58 58),(R (R (R Z1291 u25 25) u30 30) u58 58)⟩,Z2054,Z2691⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1423,Z4158,Z1423,Z1423⟩,Z2239,Z2814⟩,⟨⟨Z860,Z3945,Z860,Z860⟩,Z1620,Z2361,(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3312,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4030,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1860,Z2570⟩,⟨⟨Z519,Z3610,Z519,Z519⟩,⟨Z1351,Z4110,Z1351,Z1351⟩,Z2130,Z2736⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 (R u93 Z1510 93) 94),Z2261,Z2859⟩,⟨⟨Z897,Z3963,Z897,Z897⟩,(R u65 Z1685 65),Z2387,Z3093⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3351,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),(R u59 Z2599 59)⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,⟨Z1381,(R Z4126 u115 115),Z1381,Z1381⟩,Z2165,Z2761⟩,⟨⟨Z769,Z3907,Z769,Z769⟩,Z1539,(R Z2300 u61 61),Z2893⟩,⟨⟨Z964,Z3979,Z964,Z964⟩,Z1733,Z2421,(R u121 Z3142 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
