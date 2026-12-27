import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3358995) (lf 548899) (lf 548899)) (node (lf 128654538801323) (lf 109961363914776) (lf 128654538801323) (lf 128654538801323)) (lf 12175328519692063703115) (lf 131407277777095)) (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 116561655005256) (lf 34638307581975) (lf 34638307581975)) (lf 8855378520966094717072) (lf 139104127639781)) (node (node (lf 7969714099905612644488) (lf 3539321) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211759) (lf 139654889193596) (lf 35738356211759) (lf 35738356211759)) (lf 136904298930377) (lf 132507192107241)) (node (node (lf 123708011454621) (lf 12885426183) (lf 123708011454621) (lf 123708011454621)) (lf 125907840311491) (lf 140202833862875) (lf 69826438225983))) (node (node (node (lf 188423) (lf 3293473) (lf 188423) (lf 188423)) (node (lf 12684992677) (lf 117659019165736) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 128108608430249)) (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953542185) (lf 131955623329876) (lf 35737953542185) (lf 35737953542185)) (lf 120960776315028) (lf 9298226494919463764140)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 1144019871287591070) (lf 122060556427466) (lf 9445818464107210014896)) (node (node (lf 125905692598437) (lf 15704342535) (lf 125905692598437) (lf 125905692598437)) (lf 56630687899719) (lf 9371954918370892693662) (lf 141304358969585))) (node (node (node (lf 237585) (lf 3391789) (lf 237585) (lf 237585)) (node (lf 12819226795) (lf 15301640244) (lf 12819226795) (lf 12819226795)) (lf 15906611405) (lf 9150666052578913616040)) (node (node (lf 30238650343447) (lf 3375461) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261784) (lf 128657491050586) (lf 136352328261784) (lf 136352328261784)) (lf 999917878962077846) (lf 69826438291503)) (node (node (lf 8117414157133615939732) (lf 14228168788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197728433) (lf 123709890978005) (lf 140754200363192)) (node (node (lf 95668787273862) (lf 442385) (lf 95668787273862) (lf 95668787273862)) (lf 127008023109831) (lf 123709622460577) (lf 9482770506747171700960))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (node (lf 132503030849705) (lf 16107044918) (lf 132503030849705) (lf 132503030849705)) (lf 16040714443) (lf 62129722712141)) (node (node (lf 18143619751945) (lf 3342701) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311925) (lf 138553766936676) (lf 68723839311925) (lf 68723839311925)) (lf 123709622509781) (lf 140203773452495)) (node (node (lf 12819095703) (lf 16644087928) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 8265136760400524181660) (lf 68726792364093)) (node (node (lf 97318121808009) (lf 15435874321) (lf 97318121808009) (lf 97318121808009)) (lf 12101460473106039095304) (lf 130307766132933) (lf 3383707)))) (node (node (node (node (lf 13020217476) (lf 3162391) (lf 13020217476) (lf 13020217476)) (node (lf 7315267629) (lf 15033630744) (lf 7315267629) (lf 7315267629)) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 139273) (lf 3162443) (lf 139273) (lf 139273)) (node (lf 11437260579666835849238) (lf 125357748158536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1744981) (lf 139104127639725)) (node (node (lf 7969822190145161560200) (lf 3391869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823350956063) (lf 9150593986187843240136) (lf 141303419363561)) (node (node (lf 8265006124671624773776) (lf 14227767303) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125908377215173) (lf 123710025162911) (lf 141304358756543))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 128654135607336) (lf 1433647) (lf 1433647)) (lf 7315497029) (lf 136904835899593)) (node (node (lf 29139004497941) (lf 3539287) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119913) (lf 119861129461846) (lf 66524279119913) (lf 66524279119913)) (lf 1761367) (lf 69826572574827)) (node (node (lf 6241361941) (lf 10201636888) (lf 6241361941) (lf 6241361941)) (lf 35738221944865) (lf 120960977551514) (lf 9445818463007429755056)) (node (node (lf 1368103) (lf 16643981319) (lf 1368103) (lf 1368103)) (lf 56630687948871) (lf 141302345490653) (lf 141304358904001))) (node (node (node (lf 368645) (lf 3391797) (lf 368645) (lf 368645)) (node (lf 16040583343) (lf 16643981364) (lf 16040583343) (lf 16040583343)) (lf 6376005711) (lf 131407546245323)) (node (node (lf 47832446984211) (lf 3506533) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819341467) (lf 139652607492186) (lf 12819341467) (lf 12819341467)) (lf 122060220711062) (lf 132507192090831)) (node (node (lf 6375612447) (lf 14630821978) (lf 6375612447) (lf 6375612447)) (lf 9445602264933595545776) (lf 121510733455565) (lf 1153058409375531192)) (node (node (lf 26940786663461) (lf 13422362641) (lf 26940786663461) (lf 26940786663461)) (lf 8486466157489772093574) (lf 8302034753247350751392) (lf 9482761497348356702400))) (node (node (node (lf 385041) (lf 3375425) (lf 385041) (lf 385041)) (node (lf 132504104607917) (lf 109964048269376) (lf 132504104607917) (lf 132504104607917)) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 84628054252200188107194376) (lf 3375473) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570810909) (lf 136354877866086) (lf 68723570810909) (lf 68723570810909)) (lf 123709622509769) (lf 8855513644349823500462)) (node (node (lf 1318945) (lf 17046741118) (lf 1318945) (lf 1318945)) (lf 55530505150531) (lf 1826911) (lf 141304224522429)) (node (node (lf 128105521225897) (lf 16107044881) (lf 128105521225897) (lf 128105521225897)) (lf 128107668906181) (lf 129757943210180) (lf 3178765)))) (node (node (node (node (lf 303109) (lf 3375385) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 131951596797976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129206509461699) (lf 136904835916005)) (node (node (lf 1187977) (lf 3244369) (lf 1187977) (lf 1187977)) (node (lf 31339772813337) (lf 138551887888456) (lf 31339772813337) (lf 31339772813337)) (lf 1531274456747122708) (lf 139104396091597)) (node (node (lf 1270064574955225115) (lf 3539325) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 11732696719070564040734) (lf 9150593986187843141784) (lf 132507057856689)) (node (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (lf 8412670170696942895236) (lf 140202699612375) (lf 140754602934462))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 13758980293) (lf 136905372803241)) (node (node (lf 83417800140907063963435012) (lf 3244381) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 128657222615126) (lf 66524816023577) (lf 66524816023577)) (lf 1540282755513507862) (lf 62129856897103)) (node (node (lf 12684861595) (lf 1089588) (lf 12684861595) (lf 12684861595)) (lf 11806208975238511067168) (lf 68725718605909) (lf 206716306915384)) (node (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (lf 118210990497987) (lf 123710025179297) (lf 141304224751809))) (node (node (node (lf 9887797121271134814212) (lf 3522869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 62125695672361) (lf 13422362678) (lf 62125695672361) (lf 62125695672361)) (lf 7449731143) (lf 130857723322570)) (node (node (lf 118208171548823) (lf 3424615) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564843) (lf 16107962480) (lf 1564843) (lf 1564843)) (lf 48934106603545) (lf 132507192058031)) (node (node (lf 6375858207) (lf 15301910628) (lf 6375858207) (lf 6375858207)) (lf 9445602263833815416992) (lf 139103053766813) (lf 1040491)) (node (node (lf 10920724715757726105608) (lf 14362001425) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 40136939708425) (lf 9445746396616225063072) (lf 3219847))) (node (node (node (lf 9961593105864873607174) (lf 3522881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8855301943827497320592) (lf 15033958464) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12396576851988690042896) (lf 68726792429645)) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559197) (lf 136355146301546) (lf 12953559197) (lf 12953559197)) (lf 119311441666201) (lf 1974385)) (node (node (lf 10625612834976808796176) (lf 10200743943) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 55531042054213) (lf 69825364451407) (lf 140754468700348)) (node (node (lf 8560118005452542083208) (lf 16912449553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262142083443769540) (lf 129757741613220) (lf 3293453)))) (node (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 15906218155) (lf 11274715176) (lf 15906218155) (lf 15906218155)) (lf 1053955576194228418) (lf 132506789404873)) (node (node (lf 1543675923) (lf 3473749) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 15034122324) (lf 66524816023607) (lf 66524816023607)) (lf 121510599237829) (lf 9298240007368016167116)) (node (node (lf 14698143899) (lf 3441023) (lf 14698143899) (lf 14698143899)) (lf 140200686117039) (lf 122610379350219) (lf 141303419314385)) (node (node (lf 55528894308389) (lf 15301640199) (lf 55528894308389) (lf 55528894308389)) (lf 47833655337027) (lf 140202699579599) (lf 141304359002361))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 14227767348) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 9150666052579048063144)) (node (node (lf 116558702747780) (lf 3211615) (lf 116558702747780) (lf 116558702747780)) (node (lf 136902151184537) (lf 139652339056726) (lf 136902151184537) (lf 136902151184537)) (lf 122610110881943) (lf 69826438324327)) (node (node (lf 14832378013) (lf 12885991488) (lf 14832378013) (lf 14832378013)) (lf 141300197744825) (lf 68725718556701) (lf 141303956185273)) (node (node (lf 56628540203047) (lf 11274616849) (lf 56628540203047) (lf 56628540203047)) (lf 127008023060679) (lf 123709890961617) (lf 141303956250849))) (node (node (node (lf 1286277) (lf 3473719) (lf 1286277) (lf 1286277)) (node (lf 97318524526761) (lf 1835062) (lf 97318524526761) (lf 97318524526761)) (lf 14966989007) (lf 130857655943338)) (node (node (lf 1253401) (lf 3359083) (lf 1253401) (lf 1253401)) (node (lf 104466222497946) (lf 126459138850916) (lf 104466222497946) (lf 104466222497946)) (lf 66526426865737) (lf 131407411994831)) (node (node (lf 14966595743) (lf 15704563818) (lf 14966595743) (lf 14966595743)) (lf 13356277955) (lf 139103322218701) (lf 2072701)) (node (node (lf 92919941079177) (lf 1835025) (lf 92919941079177) (lf 92919941079177)) (lf 48933703852041) (lf 195720318328868) (lf 3449251))) (node (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (node (lf 11363464596172608667668) (lf 131954281152576) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 123709085556937) (lf 132507057873125)) (node (node (lf 119307280490633) (lf 3424633) (lf 119307280490633) (lf 119307280490633)) (node (lf 139101174472877) (lf 138554572243056) (lf 139101174472877) (lf 139101174472877)) (lf 123709622493337) (lf 1657386792662171728)) (node (node (lf 123705863954585) (lf 425991) (lf 123705863954585) (lf 123705863954585)) (lf 112713432342723) (lf 12913288357382577569822) (lf 2089087)) (node (node (lf 1342097980676988962) (lf 92369177608216) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8560262142083443769480) (lf 196819964190758) (lf 3244303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391763) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 12175328519692063694914) (lf 128108608413863)) (node (node (lf 1695919) (lf 3457353) (lf 1695919) (lf 1695919)) (node (lf 1396149973103861798) (lf 117661166649416) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8855446076609906966672) (lf 130307900350669)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738356211743) (lf 123709622395033) (lf 141303419363565)) (node (node (lf 123708011454617) (lf 12886007872) (lf 123708011454617) (lf 123708011454617)) (lf 125908377182403) (lf 123710025195679) (lf 1720444884026638398))) (node (node (node (lf 319495) (lf 3178789) (lf 319495) (lf 319495)) (node (lf 15906218149) (lf 119858042454056) (lf 15906218149) (lf 15906218149)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 46730922074131) (lf 3424599) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953542169) (lf 136353669906516) (lf 35737953542169) (lf 35737953542169)) (lf 118761551593620) (lf 9298240007367613317292)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 1581121) (lf 999920078253801626) (lf 8892402629997261095088)) (node (node (lf 94569275629700) (lf 15704580202) (lf 94569275629700) (lf 94569275629700)) (lf 47834057990211) (lf 9371950412022486253726) (lf 141304358969569))) (node (node (node (lf 368657) (lf 3211569) (lf 368657) (lf 368657)) (node (lf 16040452267) (lf 15435874356) (lf 16040452267) (lf 16040452267)) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 47830836387863) (lf 3391845) (lf 47830836387863) (lf 47830836387863)) (node (lf 136351858360472) (lf 131956025983066) (lf 136351858360472) (lf 136351858360472)) (lf 122060287959190) (lf 110621361574202983892762670)) (node (node (lf 1302559) (lf 14362001413) (lf 1302559) (lf 1302559)) (lf 141300197695665) (lf 123709890977997) (lf 140754200232120)) (node (node (lf 126455112851590) (lf 1187894) (lf 126455112851590) (lf 126455112851590)) (lf 7896134315035445444742) (lf 141302345441441) (lf 9482770506747171700928))) (node (node (node (lf 1679533) (lf 3277119) (lf 1679533) (lf 1679533)) (node (lf 132504104607919) (lf 16643981366) (lf 132504104607919) (lf 132504104607919)) (lf 14966972615) (lf 62129722712109)) (node (node (lf 84628054252200188107210772) (lf 3162479) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 139653278580836) (lf 68723839311917) (lf 68723839311917)) (lf 119311441764553) (lf 140203773452463)) (node (node (lf 14966579351) (lf 16912449541) (lf 14966579351) (lf 14966579351)) (lf 46734143692867) (lf 9298167940976811278492) (lf 1711436585126035516)) (node (node (lf 128104984289445) (lf 15436226662) (lf 128104984289445) (lf 128104984289445)) (lf 12101460473106039078920) (lf 130307766132901) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3211543) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 129206375243971) (lf 127558852591782)) (node (node (lf 270353) (lf 3244363) (lf 270353) (lf 270353)) (node (lf 1515577) (lf 128656283091016) (lf 1515577) (lf 1515577)) (lf 48933972254741) (lf 139104396091621)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 69823216672815) (lf 8265118743802991411352) (lf 132507192074449)) (node (node (lf 8265006124671490523280) (lf 14228185172) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 125908377247941) (lf 140202833862863) (lf 140203773386943))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 131952670539816) (lf 3288719399) (lf 3288719399)) (lf 7315628109) (lf 136904835899561)) (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279119897) (lf 15034138710) (lf 66524279119897) (lf 66524279119897)) (lf 52232775721031) (lf 62129856929871)) (node (node (lf 6241624093) (lf 11274616837) (lf 6241624093) (lf 6241624093)) (lf 11806208975238779568176) (lf 122060489179290) (lf 2039929)) (node (node (lf 30239321546787) (lf 16644104312) (lf 30239321546787) (lf 30239321546787)) (lf 98530627489893313900199942) (lf 123710025212065) (lf 141304358772929))) (node (node (node (lf 368669) (lf 3424565) (lf 368669) (lf 368669)) (node (lf 8781505959783715651750) (lf 16912449588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449747535) (lf 131407546245291)) (node (node (lf 47832447049751) (lf 3539301) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 15302656100) (lf 1548459) (lf 1548459)) (lf 1777753) (lf 132507192090799)) (node (node (lf 6375596059) (lf 1835013) (lf 6375596059) (lf 6375596059)) (lf 9445602264933595545760) (lf 139103053766869) (lf 1040509)) (node (node (lf 31339370061863) (lf 13422960712) (lf 31339370061863) (lf 31339370061863)) (lf 8486466157489704943750) (lf 9445746397716005191840) (lf 3162371))) (node (node (node (lf 647185) (lf 3408193) (lf 647185) (lf 647185)) (node (lf 132504104607913) (lf 116561118134336) (lf 132504104607913) (lf 132504104607913)) (lf 1712209) (lf 62129722662957)) (node (node (lf 88520954929289) (lf 3408241) (lf 88520954929289) (lf 88520954929289)) (node (lf 11658900736126696652828) (lf 138553901154406) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 136904298930391) (lf 9372026984762365821102)) (node (node (lf 35736342749209) (lf 1187847) (lf 35736342749209) (lf 35736342749209)) (lf 55531042021443) (lf 52232909938767) (lf 139104127525053)) (node (node (lf 6789194545579406164104) (lf 16107315312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128106595131529) (lf 129757943210148) (lf 3195149)))) (node (node (node (node (lf 565253) (lf 3408153) (lf 565253) (lf 565253)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 129207314800843) (lf 128108608659657)) (node (node (lf 1319057) (lf 3342673) (lf 1319057) (lf 1319057)) (node (lf 66524279136309) (lf 139651399532616) (lf 66524279136309) (lf 66524279136309)) (lf 1531272257522401300) (lf 139104396091565)) (node (node (lf 10671595675) (lf 3359103) (lf 10671595675) (lf 10671595675)) (lf 12953575599) (lf 1794139) (lf 141303419347153)) (node (node (lf 29140078338083) (lf 14630838362) (lf 29140078338083) (lf 29140078338083)) (lf 8412670172895966150788) (lf 122610245099679) (lf 1153061708313116862))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 442420) (lf 7449468967) (lf 7449468967)) (lf 14832738507) (lf 132506789159081)) (node (node (lf 117108525703317) (lf 3277149) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524279021593) (lf 131955757547606) (lf 66524279021593) (lf 66524279021593)) (lf 1540279456911376406) (lf 62129856897071)) (node (node (lf 14832345243) (lf 442373) (lf 14832345243) (lf 14832345243)) (lf 11806208974138999439392) (lf 51133398294557) (lf 206716306915384)) (node (node (lf 56628540153895) (lf 17046757502) (lf 56628540153895) (lf 56628540153895)) (lf 127007083520195) (lf 141302345490641) (lf 141304224686305))) (node (node (node (lf 1286289) (lf 3359031) (lf 1286289) (lf 1286289)) (node (lf 62126769446957) (lf 14227767350) (lf 62126769446957) (lf 62126769446957)) (lf 7449862223) (lf 130857723322538)) (node (node (lf 86871620378758) (lf 3457383) (lf 86871620378758) (lf 86871620378758)) (node (lf 1564827) (lf 16644833400) (lf 1564827) (lf 1564827)) (lf 66526426882121) (lf 140203907735759)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 123709890928845) (lf 1040475)) (node (node (lf 10920724719606218145800) (lf 14362484822) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 48933703852101) (lf 1876069) (lf 3227907))) (node (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 8855301943827497287824) (lf 125357211287616) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 101715631349909) (lf 3252619) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980123837) (lf 138554169589866) (lf 16980123837) (lf 16980123837)) (lf 136903762043033) (lf 62129856946257)) (node (node (lf 88521357631641) (lf 10201653272) (lf 88521357631641) (lf 88521357631641)) (lf 55531042086981) (lf 69825364418639) (lf 1153060608667254972)) (node (node (lf 8560118009301034123400) (lf 16912621692) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7969930299079227113608) (lf 1892455) (lf 3326221)))) (node (node (node (node (lf 1613957) (lf 3178785) (lf 1613957) (lf 1613957)) (node (lf 11879686309) (lf 11274731560) (lf 11879686309) (lf 11879686309)) (lf 1053962173398221003) (lf 132506789404841)) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 31339772715033) (lf 125358553464916) (lf 31339772715033) (lf 31339772715033)) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 119857371906203) (lf 1105925) (lf 119857371906203) (lf 119857371906203)) (lf 140200686117023) (lf 122610379350171) (lf 141303419314353)) (node (node (lf 55528894341157) (lf 15301927012) (lf 55528894341157) (lf 55528894341157)) (lf 56629748359235) (lf 140202699579551) (lf 141304359002353))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 14362001460) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 8855486620552901755048)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 136901614182553) (lf 15034171482) (lf 136901614182553) (lf 136901614182553)) (lf 119311441649815) (lf 61030076833871)) (node (node (lf 12684861589) (lf 13422362629) (lf 12684861589) (lf 12684861589)) (lf 106115691323553) (lf 12839352759550854397980) (lf 141303956054201)) (node (node (lf 88858040197222780681601030) (lf 11275477032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 118211393151171) (lf 141302345474265) (lf 141303956250817))) (node (node (node (lf 1417349) (lf 3506487) (lf 1417349) (lf 1417349)) (node (lf 106114751783085) (lf 15301640246) (lf 106114751783085) (lf 106114751783085)) (lf 16040730831) (lf 1941613)) (node (node (lf 18143619768341) (lf 3391851) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548349) (lf 128658162139236) (lf 1548349) (lf 1548349)) (lf 48933972287513) (lf 131407411994799)) (node (node (lf 10671579287) (lf 16107044869) (lf 10671579287) (lf 10671579287)) (lf 13624713411) (lf 139103322218653) (lf 8389501021)) (node (node (lf 128104447402149) (lf 1835153) (lf 128104447402149) (lf 128104447402149)) (lf 12101460473106039095364) (lf 195719848296484) (lf 3482023))) (node (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (node (lf 1387141674337476644) (lf 136352327729216) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 132506252353741) (lf 139104396091627)) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (node (lf 139101174472861) (lf 139654083887216) (lf 139101174472861) (lf 139101174472861)) (lf 136903762026697) (lf 1657386792662171696)) (node (node (lf 123708011454623) (lf 1105972) (lf 123708011454623) (lf 123708011454623)) (lf 117111478853827) (lf 12913288357382309134366) (lf 8523735135)) (node (node (lf 11745468587) (lf 10200973336) (lf 11745468587) (lf 11745468587)) (lf 8560262142083443753096) (lf 1612349146650951718) (lf 3260687))))) (node (node (node (node (node (lf 1597573) (lf 3522835) (lf 1597573) (lf 1597573)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 113813212455107) (lf 130857454854342)) (node (node (lf 927837191354318982) (lf 3490121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1396149973103861782) (lf 119860189937736) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8855446076609906933904) (lf 130307900350637)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823350956087) (lf 136904298930329) (lf 132507192107217)) (node (node (lf 7084274890716363292816) (lf 13422362631) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 117111747322053) (lf 123710025162959) (lf 141304358887647))) (node (node (node (lf 581639) (lf 3195173) (lf 581639) (lf 581639)) (node (lf 15906349229) (lf 15033761832) (lf 15906349229) (lf 15906349229)) (lf 7315529805) (lf 132506789388489)) (node (node (lf 46731190509587) (lf 3473751) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023605) (lf 138552693194836) (lf 66524816023605) (lf 66524816023605)) (lf 120960574849172) (lf 1957999)) (node (node (lf 6241394717) (lf 1187973) (lf 6241394717) (lf 6241394717)) (lf 35738356260913) (lf 122060556427418) (lf 9445818464107209818288)) (node (node (lf 125355601207428) (lf 16107044871) (lf 125355601207428) (lf 125355601207428)) (lf 56630151012419) (lf 123710025212121) (lf 141304358969537))) (node (node (node (lf 630801) (lf 3326257) (lf 630801) (lf 630801)) (node (lf 12819226791) (lf 15704342580) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 7449976939)) (node (node (lf 47832447000599) (lf 3424613) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 136354072559706) (lf 1564861) (lf 1564861)) (lf 118761685827734) (lf 132507192090855)) (node (node (lf 2214846487) (lf 14362386518) (lf 2214846487) (lf 2214846487)) (lf 141300197630113) (lf 139103322218715) (lf 136904768684216)) (node (node (lf 126455515504774) (lf 12885426193) (lf 126455515504774) (lf 126455515504774)) (lf 8486430125394151096454) (lf 141302345375905) (lf 9482770506746634698944))) (node (node (node (lf 918828892453732484) (lf 3309887) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 106114751766697) (lf 16912449590) (lf 106114751766697) (lf 106114751766697)) (lf 16040714439) (lf 68726792478821)) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 128658296356966) (lf 68723839311901) (lf 68723839311901)) (lf 136903762043093) (lf 9372026984762366017742)) (node (node (lf 14966841503) (lf 16912523388) (lf 14966841503) (lf 14966841503)) (lf 55530236715075) (lf 9298154428528259072156) (lf 141304224653533)) (node (node (lf 128105521160357) (lf 15704342545) (lf 128105521160357) (lf 128105521160357)) (lf 128106595147973) (lf 128108474179749) (lf 3211529)))) (node (node (node (node (lf 73733) (lf 3227927) (lf 73733) (lf 73733)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 401425) (lf 3457357) (lf 401425) (lf 401425)) (node (lf 35737953558581) (lf 131954818023496) (lf 35737953558581) (lf 35737953558581)) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 50029725442067) (lf 3441021) (lf 50029725442067) (lf 50029725442067)) (lf 69823216672799) (lf 9150593986187843240088) (lf 132507192074417)) (node (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (lf 7822338331541218279556) (lf 140202833862815) (lf 140754603065566))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 136350717116456) (lf 4228259887) (lf 4228259887)) (lf 100344827939109294114947140) (lf 128108474212521)) (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953443865) (lf 125358687682646) (lf 35737953443865) (lf 35737953443865)) (lf 52232641372183) (lf 62129856929839)) (node (node (lf 10805813403) (lf 11275378728) (lf 10805813403) (lf 10805813403)) (lf 11806208975238779568160) (lf 1810525) (lf 25233924184)) (node (node (lf 56627600613411) (lf 16912449543) (lf 56627600613411) (lf 56627600613411)) (lf 98531217785703672605851654) (lf 123710025179345) (lf 141304224751857))) (node (node (node (lf 630813) (lf 3473717) (lf 630813) (lf 630813)) (node (lf 1450033) (lf 17046683700) (lf 1450033) (lf 1450033)) (lf 5302214727) (lf 130307900137643)) (node (node (lf 84022336846697872777953286) (lf 3359079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548443) (lf 15436873830) (lf 1548443) (lf 1548443)) (lf 48934106603593) (lf 140203907735783)) (node (node (lf 4228112407) (lf 1835141) (lf 4228112407) (lf 4228112407)) (lf 9445602264933595480224) (lf 121510733455517) (lf 1024107)) (node (node (lf 89462576903014139050622984) (lf 14227767313) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1646665) (lf 9445746397716005126304) (lf 3187075))) (node (node (node (lf 385055) (lf 3440961) (lf 385055) (lf 385055)) (node (lf 7084346957107568115856) (lf 117660629778496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 62127843434569) (lf 68727060930637)) (node (node (lf 101715631349911) (lf 3441009) (lf 101715631349911) (lf 101715631349911)) (node (lf 11658900734476825231388) (lf 139653412798566) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 123709622509721) (lf 9372026984762097385646)) (node (node (lf 35736342732825) (lf 1105937) (lf 35736342732825) (lf 35736342732825)) (lf 46734412161093) (lf 69825364451415) (lf 140754468831452)) (node (node (lf 8560118009301034123428) (lf 16643981329) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107668971721) (lf 1062977070777794724) (lf 3244301)))) (node (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 129207314768067) (lf 128108608659625)) (node (node (lf 1450129) (lf 3375445) (lf 1450129) (lf 1450129)) (node (lf 35737953558569) (lf 117661971955796) (lf 35737953558569) (lf 35737953558569)) (lf 1531274456545656852) (lf 139104127590605)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (lf 12953575583) (lf 6376104027) (lf 141303419347121)) (node (node (lf 55528894275619) (lf 1835015) (lf 55528894275619) (lf 55528894275619)) (lf 8412670172896167501956) (lf 140202699612367) (lf 1153061708313116862))) (node (node (node (lf 79791760533807327459983364) (lf 3375401) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 12885426228) (lf 7449600047) (lf 7449600047)) (lf 15906480331) (lf 136904835670185)) (node (node (lf 85772108734596) (lf 3342685) (lf 85772108734596) (lf 85772108734596)) (node (lf 106115288604825) (lf 136353804124246) (lf 106115288604825) (lf 106115288604825)) (lf 12617996333166656798742) (lf 69826572574799)) (node (node (lf 10805813397) (lf 1089590) (lf 10805813397) (lf 10805813397)) (lf 106115691421881) (lf 68725718605901) (lf 206716306915384)) (node (node (lf 56628003266595) (lf 10200743953) (lf 56628003266595) (lf 56628003266595)) (lf 118211393167559) (lf 123710025113761) (lf 141304224686273))) (node (node (node (lf 1417361) (lf 3408183) (lf 1417361) (lf 1417361)) (node (lf 62126769446953) (lf 14362001462) (lf 62126769446953) (lf 62126769446953)) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 117657945956486) (lf 3506535) (lf 117657945956486) (lf 117657945956486)) (node (lf 12819194011) (lf 16913268860) (lf 12819194011) (lf 12819194011)) (lf 48934106505241) (lf 140203907735727)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 4765294659) (lf 139103322218709) (lf 876635)) (node (node (lf 10920724719606218129416) (lf 14630469649) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 44535120437257) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 1433745) (lf 3359043) (lf 1433745) (lf 1433745)) (node (lf 8855301943827363070096) (lf 126456722931776) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 123709085573321) (lf 110016824881924623630434348)) (node (node (lf 119307817394325) (lf 3375481) (lf 119307817394325) (lf 119307817394325)) (node (lf 16980091053) (lf 139653681234026) (lf 16980091053) (lf 16980091053)) (lf 123709622493385) (lf 62129856946225)) (node (node (lf 123705863954589) (lf 11274616839) (lf 123705863954589) (lf 123705863954589)) (lf 97926090784102505085681668) (lf 69825364418591) (lf 139104060407996)) (node (node (lf 8560118009301034107016) (lf 17046683665) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560226109437932765320) (lf 61029808136231) (lf 3162383)))) (node (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 12685025453) (lf 105564391079976) (lf 12685025453) (lf 12685025453)) (lf 1679437) (lf 136904835915977)) (node (node (lf 1234000593027235859) (lf 3539285) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 66524279136297) (lf 126458065109076) (lf 66524279136297) (lf 66524279136297)) (lf 120960776315076) (lf 8855504637150434525356)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 17114325167) (lf 121510733373595) (lf 132506789224625)) (node (node (lf 88253503491431971867082756) (lf 15435874311) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 47834058006599) (lf 8265145767599913156766) (lf 141304359002337))) (node (node (node (lf 7379382255801213173892) (lf 3522857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 14630469684) (lf 16040468655) (lf 16040468655)) (lf 14832738501) (lf 9150634525732254580904)) (node (node (lf 30238247673875) (lf 3342687) (lf 30238247673875) (lf 30238247673875)) (node (lf 105565532782744) (lf 125358956118106) (lf 105565532782744) (lf 105565532782744)) (lf 122609976533143) (lf 61030076833839)) (node (node (lf 14832345237) (lf 13422862408) (lf 14832345237) (lf 14832345237)) (lf 141300197744817) (lf 12839492372788973043740) (lf 136904835801273)) (node (node (lf 88859811084653856798556166) (lf 426001) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127007486173379) (lf 123709890961569) (lf 141303956119745))) (node (node (node (lf 1679493) (lf 3522871) (lf 1679493) (lf 1679493)) (node (lf 132503030849709) (lf 15435874358) (lf 132503030849709) (lf 132503030849709)) (lf 13893198023) (lf 62129722712165)) (node (node (lf 13745439023113) (lf 3178861) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221977645) (lf 131956697071716) (lf 35738221977645) (lf 35738221977645)) (lf 66526426865689) (lf 140203773485263)) (node (node (lf 12819095707) (lf 16107217008) (lf 12819095707) (lf 12819095707)) (lf 13624729795) (lf 139103053717709) (lf 8389500989)) (node (node (lf 128105521160359) (lf 15301640209) (lf 128105521160359) (lf 128105521160359)) (lf 99135164195684672269221896) (lf 1603340847750348836) (lf 3514795))) (node (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (node (lf 1387141674337476628) (lf 138551351017536) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 132506252353737) (lf 132507057873101)) (node (node (lf 101715631349897) (lf 3473785) (lf 101715631349897) (lf 101715631349897)) (node (lf 1135012671898615964) (lf 138555109113976) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 119311307448473) (lf 1657386792661942320)) (node (node (lf 106113677893785) (lf 442375) (lf 106113677893785) (lf 106113677893785)) (lf 125907571876035) (lf 123710025195735) (lf 8523735103)) (node (node (lf 15772000427) (lf 10200989720) (lf 15772000427) (lf 15772000427)) (lf 1663051) (lf 196819494158374) (lf 3293455))))) (node (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 1187857) (lf 3539273) (lf 1187857) (lf 1187857)) (node (lf 1396146674501730326) (lf 15034024008) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 8855446076609772716176) (lf 139104127639757)) (node (node (lf 7969822190145161576584) (lf 3342715) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823350956079) (lf 136903761928345) (lf 132507192107185)) (node (node (lf 8264866511433774596240) (lf 13422878792) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125907840344261) (lf 140202833862871) (lf 141304358887615))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 125355600674856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241755205) (lf 132506789388457)) (node (node (lf 46732801122323) (lf 3490135) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638497305) (lf 139652204838996) (lf 31339638497305) (lf 31339638497305)) (lf 990910679573102740) (lf 62129856929895)) (node (node (lf 4093878293) (lf 10200743941) (lf 4093878293) (lf 4093878293)) (lf 35738356162593) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 125355869642884) (lf 16107233392) (lf 125355869642884) (lf 125355869642884)) (lf 56630687883331) (lf 123710025212113) (lf 141304358904033))) (node (node (node (lf 237573) (lf 3375413) (lf 237573) (lf 237573)) (node (lf 16040452263) (lf 16107044916) (lf 16040452263) (lf 16040452263)) (lf 5436465223) (lf 13355938164705535279146)) (node (node (lf 30238650327059) (lf 3457381) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819341483) (lf 138553095848026) (lf 12819341483) (lf 12819341483)) (lf 999917878962077846) (lf 140203907735787)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 7121298999747529801888) (lf 123709890977949) (lf 1153058409375531192)) (node (node (lf 1384489) (lf 12886089792) (lf 1384489) (lf 1384489)) (lf 8486466154191170060422) (lf 9445746397716005191888) (lf 9482770504547611443392))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 132503030833321) (lf 17046683702) (lf 132503030833321) (lf 132503030833321)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 84628054252200188107210760) (lf 3342703) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570810925) (lf 131956831289446) (lf 68723570810925) (lf 68723570810925)) (lf 119311441764505) (lf 9372026984762366017710)) (node (node (lf 8191210140627843104918) (lf 17046683653) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412128323) (lf 9298167940976408625308) (lf 141304224653501)) (node (node (lf 128104447385737) (lf 15704662122) (lf 128104447385737) (lf 128104447385737)) (lf 128107132035269) (lf 130307497435301) (lf 3227913)))) (node (node (node (node (lf 172037) (lf 3277079) (lf 172037) (lf 172037)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 120410416439491) (lf 132506789404901)) (node (node (lf 663569) (lf 3178833) (lf 663569) (lf 663569)) (node (lf 31339772813353) (lf 136352864600136) (lf 31339772813353) (lf 31339772813353)) (lf 1531274456747122756) (lf 132507057823917)) (node (node (lf 1270031589472165906) (lf 3473789) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11732696719620923834398) (lf 9150562459341049888920) (lf 141303419347177)) (node (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 122610245099727) (lf 140754603065534))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (lf 14027432139) (lf 136905372803273)) (node (node (lf 46732801187861) (lf 3195229) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023593) (lf 126458199326806) (lf 66524816023593) (lf 66524816023593)) (lf 1540282755513507910) (lf 69826572574823)) (node (node (lf 10537361557) (lf 425989) (lf 10537361557) (lf 10537361557)) (lf 11806208975238779502624) (lf 51133398294605) (lf 25233924152)) (node (node (lf 30239724216359) (lf 16912539772) (lf 30239724216359) (lf 30239724216359)) (lf 113812943986883) (lf 141302345490649) (lf 141304224751841))) (node (node (node (lf 630829) (lf 3506485) (lf 630829) (lf 630829)) (node (lf 62126769446959) (lf 12885426230) (lf 62126769446959) (lf 62126769446959)) (lf 6375989319) (lf 131407411765419)) (node (node (lf 84023517438318590189256710) (lf 3408231) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684976283) (lf 15705309290) (lf 12684976283) (lf 12684976283)) (lf 66526426882133) (lf 132507192058063)) (node (node (lf 6375596055) (lf 15301640197) (lf 6375596055) (lf 6375596055)) (lf 9445602264933327044768) (lf 139103053766861) (lf 1024091)) (node (node (lf 10920724719606218145828) (lf 14228267092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 44535120453701) (lf 9445746397715736690848) (lf 3195139))) (node (node (node (lf 647215) (lf 3473729) (lf 647215) (lf 647215)) (node (lf 8855234388183685070992) (lf 119859653066816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 101715094462601) (lf 3457393) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 131957099724906) (lf 12953559213) (lf 12953559213)) (lf 136903762043081) (lf 9372022478413690945710)) (node (node (lf 10625473221738958618640) (lf 1187975) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 55530505183301) (lf 52232909938719) (lf 140754468831420)) (node (node (lf 8560081976655523119240) (lf 16644186232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107668906121) (lf 127558718357668) (lf 3260685)))) (node (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 981897982156300482) (lf 136905372803303)) (node (node (lf 1712273) (lf 3391829) (lf 1712273) (lf 1712273)) (node (lf 35737953558553) (lf 119860995244116) (lf 35737953558553) (lf 35737953558553)) (lf 12544200349672429617172) (lf 139104127590573)) (node (node (lf 14698127515) (lf 3408255) (lf 14698127515) (lf 14698127515)) (lf 17114341567) (lf 12765570287955624935450) (lf 132507057660081)) (node (node (lf 29140078370853) (lf 1835143) (lf 29140078370853) (lf 29140078370853)) (lf 1630279) (lf 140202699612319) (lf 140203706269886))) (node (node (node (lf 79791760605864921497911300) (lf 3408169) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 13422362676) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 9150666052579048063176)) (node (node (lf 116558434312324) (lf 3162463) (lf 116558434312324) (lf 116558434312324)) (node (lf 136902151184553) (lf 138552827412566) (lf 136902151184553) (lf 136902151184553)) (lf 1540282755446259734) (lf 69826572574767)) (node (node (lf 12684894365) (lf 12885426181) (lf 12684894365) (lf 12684894365)) (lf 106115691389089) (lf 68725718556749) (lf 141303956185305)) (node (node (lf 56628540137507) (lf 10201735192) (lf 56628540137507) (lf 56628540137507)) (lf 127007486189767) (lf 141302345490593) (lf 141304224555201))) (node (node (node (lf 1679505) (lf 3424567) (lf 1679505) (lf 1679505)) (node (lf 91880723694654925561987088) (lf 14630469686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14027448519) (lf 129758144315562)) (node (node (lf 117658348609670) (lf 3539303) (lf 117658348609670) (lf 117658348609670)) (node (lf 1400987) (lf 17047486590) (lf 1400987) (lf 1400987)) (lf 66526426882073) (lf 140203773485287)) (node (node (lf 12819112095) (lf 15704342533) (lf 12819112095) (lf 12819112095)) (lf 1450199766641705027) (lf 123709890928797) (lf 1702429936700964954)) (node (node (lf 101716168335525) (lf 14630920282) (lf 101716168335525) (lf 101716168335525)) (lf 48933166948361) (lf 195720318328900) (lf 3416479))) (node (node (node (lf 1695889) (lf 3195205) (lf 1695889) (lf 1695889)) (node (lf 33538661720085) (lf 128655746220096) (lf 33538661720085) (lf 33538661720085)) (lf 132506252353743) (lf 110016824868412175078228012)) (node (node (lf 101715094446217) (lf 3408249) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 136355548954736) (lf 16980091037) (lf 16980091037)) (lf 136904298930389) (lf 62129856716849)) (node (node (lf 106113677910169) (lf 11275395112) (lf 106113677910169) (lf 106113677910169)) (lf 97926681079912863791333380) (lf 12913148743045081579550) (lf 1153060608667254972)) (node (node (lf 1400875) (lf 17046839422) (lf 1400875) (lf 1400875)) (lf 8560262138234951729288) (lf 196819964190790) (lf 3211535)))) (node (node (node (node (lf 73735) (lf 3277089) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 116559507521576) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 128657088397396) (lf 66524279136281) (lf 66524279136281)) (lf 990910679573102740) (lf 9298240007368015970476)) (node (node (lf 4093878299) (lf 1106053) (lf 4093878299) (lf 4093878299)) (lf 17114325151) (lf 122610245001371) (lf 9445818464107210014928)) (node (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56630151028807) (lf 9371954918371161129118) (lf 141304359002305))) (node (node (node (lf 7379454313395251101828) (lf 3326251) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745452199) (lf 1835060) (lf 11745452199) (lf 11745452199)) (lf 15906480325) (lf 9150666052579047833768)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (node (lf 136352328261800) (lf 126458467762266) (lf 136352328261800) (lf 136352328261800)) (lf 122060287959238) (lf 69826438291535)) (node (node (lf 14832607389) (lf 14227767301) (lf 14832607389) (lf 14832607389)) (lf 106115557171361) (lf 12839492372788972978204) (lf 140754200363224)) (node (node (lf 127005338443943) (lf 1187892) (lf 127005338443943) (lf 127005338443943)) (lf 127008023044291) (lf 141302345474209) (lf 141303419248833))) (node (node (node (lf 1417373) (lf 3178813) (lf 1417373) (lf 1417373)) (node (lf 106114751783081) (lf 15704342582) (lf 106114751783081) (lf 106114751783081)) (lf 14966972619) (lf 68727060930667)) (node (node (lf 48930482233367) (lf 3309933) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738221977629) (lf 136354743648356) (lf 35738221977629) (lf 35738221977629)) (lf 66526426767385) (lf 140203773485231)) (node (node (lf 14966579355) (lf 16643981317) (lf 14966579355) (lf 14966579355)) (lf 111063963566275) (lf 139103053717661) (lf 8389369917)) (node (node (lf 128104447402121) (lf 15302008932) (lf 128104447402121) (lf 128104447402121)) (lf 12101460469257547055112) (lf 1603340847750348836) (lf 3547567))) (node (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (node (lf 1387139475112755220) (lf 139650862661696) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8265082710607389065360) (lf 132507057873069)) (node (node (lf 6789122479188201341064) (lf 3506553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 139654620758136) (lf 1564735) (lf 1564735)) (lf 136903762026649) (lf 1657386792527724592)) (node (node (lf 123705863938201) (lf 1105974) (lf 123705863938201) (lf 123705863938201)) (lf 117111747289283) (lf 123710025195727) (lf 8523604031)) (node (node (lf 15772016811) (lf 105563317338136) (lf 15772016811) (lf 15772016811)) (lf 58829979623499) (lf 1612349146650951718) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x265c3e581ff0822021418f8b4b0c9e1e5c2b48b4716ca2b545b3878f0f322c0c555879f14e22b4c58788f50fc2227c2588b1102c6056454c8211159619340fe894d0a5a123c2488361013e17c42f48a59034603140f281e701fe2822208cb4b132e25342084b678c9e07fc4ed8997129a2d8c0428411882200225b1c31f0b361e5a5a3cb6515aa2d2c3e581fd13b625345a384330abe01925a3cb6515aa1f2c5a5864d168b0b2c3ba48ab9696265c4a68753168d08463e582cb16ca2b543e58b4b0c9a08443ba4841813e09fa108cb4b132e2534108831f168908463e58b4b16ca2b540fe89db129a10cc0328551157604745b1852d091212a432783fd03fe07dc4cb89d912961e3c3cb879f0f321e6c2b4845f14e22b4c5818ad1147e0214248848f161e050c053837311ea23dc3f087d71156210428b810f10321f343f480510cd60b740cd825304212d965a58997129a1d3c5a3cb4715752d8e3e58b4b0c9e07fc0fe89db132e253421980650aa22aec3a98ad716221e3c3c6831f16c52c4644b87d711ee2c443cc8ad296c7117c0424b6191fa2d7e2eb8b5d8fb6231a5adc0c505092d5e0d9828296a32d4444f4b53888219425a5c7cb05ae2d6c3e58b53169614ac55d875315ae1d3c56a8b5716ba1d943c64b5d8ca22d6e4cb89db0f962d4c5a5852b15761d4c56b874f15aa2d5c29681fd129a1a9432586d7159a1dbc52c8a3f00121e7c3cc8a7115a60a3439788f511ee1f843eb88cd112e17dc1cb835f06c210f4032855f15322d6624784cb097e2c0a5abc2d10eea192c3cb4b4b8f960b443e581fd03fe2d2c55d874f15aa2d4c3a98ad716b219443408acb0cb62d5c2b489db132e25343c7879f0f32296451f800914e22b4c146872f11ea23dc3f087d7113e230c2eb836106be0e5c23180850b362aac25784cb093a2c0a5acc64b0f0a1dba5abc6510eca0b443c74b4b93b6265c4a6852916aa2b5c3a58ad5169615440324b558b2e16540424b5385961f2a5a8c7e111292d3e2f885e90c56068a596c00303362cb25a5c54f0a512d062a780648f971f2c4ed8997129a2d0456b8b4f167e19645a582d9168b2d140044b4b932e276c5a08ad7169e2cfc32c894d169600225a7cb4115ae1f2c4ed8997129a0c7c16c80091696195c5a68ad50e9e2aec2cb852a969b0bdc5924b4b93b6253420a840b15761d3c56a82f705ea01925a0c7cb13b6265c4a6874b0ea62b5455d8b41168f10540044b418cae2c942a885289003194c32c8225086a01923e5c2cd132e25343e58b4100111f2e4a6899700122d2c08d8133025e047455d874f15aa2d1c569810b06a627644ca894b0eea296451f865b0d020a4c565872f11ea23dc3f087d71002230c2ec85d7032a066c1b084a515320dcc1b88051150e1fa43e687cb0006029c04e80bb019202f45558a09076213c42624b4b95761d3c56a875315ae2d1c569894d132e042c4ed89d9132a252c0a1811302be056c59286570ca60ff435286d70eea29640048a3f159a14b4219835306b60d74149856109921cbc55588f50fc2200445588cd0a2e17e42fb856b095a06dc0dc83a100e22a1c3fb87d10f9e000c04e80a1013e28245a4c4fd09452d1e4a6899705a600245a08abb168e1d4c3a7815f15ae2d0c56a4b4193b6265c4a68119022e2ccc20a8b250cb22b543a58b40968f2aec08d87530e9e04cc56b8ad50f321dc25a2c9db132e10542088abb010a1d4c18e8ad696871e643c84b4195ae2cfe36f86dd01092cf63fb8b3b80a22ce63e887ea966f1a9c2fc4b358f96000a599c4150cad2cc60018b2d80a21f2c594c9030fd12c9e14188f5107f245442941f98ea22b5c08c89db132e25340fc80850b2a2ca429041f9964e2a643a88ad7022e196c4ed894d13b208a418e8b2d07fa10d428f806504061a5c3498acb15a21dc43cb8a590f3e1e6435286e314e22b4c56682990e5e23d447b88f90fc21f5c3ec88cd11b2230c47685f90bee191c2ec85d70df206340fc837306e2111c41f4b2d8ea22b5c18e8b27022e276c4cb894d0a4215a42c88aab16621dc40048a3f0f3e1e643c28a7115a62c0c58788f511ee1f843eb889f119a230c2578b2d072e019421f835e96630c744ed8997129a07ec1218065001210fc5988ad30f321e3a598caab1532133c59584af165f227c3f088f50e592cae1cb835e964f1d4456b81170232190c4ed8997164e02143b8831d0f3e1e645388ad3165614842b485910f0a2aac58788f511ee1f843eb889f119a230c16b89db132e25340048a3f165a01941bf835f093a0e5c26584ae965b196c34b821f1596092c2ec85d7035206641b08a2506be06fc1cb85fd15992cae3b8879915a6276c4cb8119010a0c7408b894d086a147c20c835b093a12942658797016a1cb435286e309ce13f447a8acd15562a1c3f083a1119a17da593c997129a2c9c594c40f001120fe41f84710faa224a593c9db129a14a4290859508ce2b5c3a8874b159e2b5408b8b250eea0b3c32a4b258d121a1c0324b2388262c862ca8520963f0ee425f4b1d875e2c6e207835e963301c43e789050fed2c5e3fb8070962b0d6c3284b1387f20fdc21b848296231e7c3ce8a71161f1cbc14c8a58961b0a945274b0b9556134c5434b0994a2134c52a4b07960a293c1528a32960b0a4c14c8a3496072b4c54c84cf1555) (ReplayFast.packedGroup 6 0x24aa463c0130022003c497827f109e1f7439f889b129507364af8baf126e004c008800f039a24bc13f8849109a1f5c3ed8837118e2ec42ed895b129e18ac60a892a839b257c41d89270026004400781cd125e09fc42787dd11361d144a5c4cb09fe30420e6c95f175e24dc41d89270022003c15d892f126624ac13f88490fae20dc43581cd12ce1d2c4a54c6d97a2125a635c7e1113e12ba4a5c9630f5e252a634c4f30e89319e146893298cb1d0c631c5051295306e36388d8923700440068c1a839b004400687a112b609540e682810f32246c19548a391f6228a618c915113d306e60d81d0982b0044006825503a92f565c088c09763188c5d6cc59129d2e6e3fd88e510c52e261d085f6907720ec497491b85c2258a41dc83b12be0aac008800f04fe21243eb88f7123620ec5cd48b7920622da3ffc8bd0fab01c43ea87fe90772eb448d80bb128620ec61889329077004c008800f107613945ea483b90762ec44a5493b85e61dc241dc83b0fb621345d3483b8e7e13141cb8013001a20ec44183df127630545c48932979b0d641e2491b975a02ec4a18bcd1276132c48d800b18c3309c2624c5f8d1a019262ec91b0016002241ec7df107920e647d883898b70ee42624bcd89b6252c5e6893e98b3004c00885da98af0e242f44c558d1a1ca2629c6911875314635785f6989f30f441b4c4d8dc21e32625c3b90c0931261228084988f185c39f4c45872e17da621cc4110d5217e42f82ea982b00440068635182931064858848987f15f42614b8989de2e2261ec90b118530ee3498064987320fc41a4c3781d230d647f8c33917e2052618c291125d30be317873e98530ee4263486990a624544344b898e7e06a45c48c28985b1f6447c481992062062615c8f911f621b2614c9530c6a06cc4954c2787620022612c52d18470b6c3b84c218b32021260fc305050530762c387909837004400681b303aa254c12a861712b5306620a8528982f09ac1a74c1583a224aa609c8fd115617e2608c493127d303e3ed883a981b163c209852a981715f42924c098d2e0192603c61f180b0adc3a04c038d9a1e3a600c55d0ed92ffe47b8909921624225fec4eb17f71ef439f4bf99226211a5fbc4e50e852fd6009800f09252fce272873e97e320fc4234bef89c2161c2614bb3976620ea5f6c6a50c0d2fae20a852a97d3150429248518fbe21425f3c2b704d607ca5f2c4eb17152f8e366878c97c30be40324bdf91ee242c424827e97bb1f7444d4bdb8f621d0a5ecc49317af231c4788898975f1e943d88bae97ab24fc497849304fe226c5e9c8bf109d2f464858896979f2d744264bcd89c2130c2c3857d12ce1d4c4a34bcb870612725e4c389178f155424e4bc5872e13225e1c8f5122724544894bc18bee2efe5c088f4977b2d2c3994bbb91f223ec4764bb98b2213225dbc39f0bed2ed64418bb391e223f25d8c7a30f5e2ebe4b3874b12c520be479882e975b03144994bab80e211140424ba987120fea5d3c011001e09fc4974ba58c221cfa442c7dd11092e8e47e873297431a043b74b9f89f61cfa5cec3a9095e114c2fb487f91e621fa5cdc73312bd2e662b583a9095d2e5e1cb860a972b138c2624b938d9a1c9a5c8c7ab09d2161c2e74b8f968e21225c6c61717171ee439f4b89877218743054b87851e06cc13f8b858bfa2e0e4238b81922a23325bfc3710bb52df63d185050e852db62198b6c96f313942614b598bde17ac21f838c961f11945874b558dc611940424b118d8a1962587c249010923663d0878c83f310d410c806483cb2d6446c82cd03ca2b3c3aa8abb11b22c443a68ad503f21dd246cc1e5159e1d3456a875115ae25344ed875515762c445bc899716aa0c743c7852911b21dd417b82f500ca102400448d987fa0794567874d15aa1d4456b879b15a21e643cf8a710eaa2aec5698b0f11ea1f8446c899713b62d5418e859516f2196c3b3843505b210640fb823f06ba191c30686a715992dee21a852896f32c440f28acf0ea22b5c3a68ad50eaa2aec4ed894d16b21e143b882f705ea01945bbc76d086a2dd6166852896e70a3412a81b3033217e45b8c1cf119a245441a4b6f88c214825accb1103ca2b3c3aa8abb16d62d625b6c4350ed92dae166852496b32c440f28acf0e9a2b543aa8abb0eea07e42924b1183ca2b3c3a88ad70e9a2b543aa8abb13b6265c4a6854f0aa2019417a8b1116ce2dac3c88b590f2d2dae5aa851b16d307ec16c4b67863e0c740424b5983ca2b3c3aa8abb0e9a2b543a88ad70f322b4c52c8a3f0f3e29c4146872f11ea1f8446c879b15a21d944cb894d0012153c4ed855100ca0bd435287870f0a2d6416c852b03ee08541fe835b0c8e17c432e8aca96b31a940f28acf0eaa2aec3a68ad50ea22b5c3cc8ad314b228fc3cf8a71051a1cbc47b87d7118623d43f088cd0eca2c444cb894d0012153c4ed855100ca0bd416b851d0232021411e86e3044e2b340c785f70bf20e5c0d9835f144a0d840d085db15952c464cb894d00120794567875515761d3456a854b153214b43a88ad70b2a103c29582d30f2e1e44232879916220d7c1b08b5896cb1b4c3cd878c9697230c5a3c90b11ed2c6606580c90f9522ae47888d28f9706dc0dc84119632000a0f2c7cb16ca2b545a5864d03ca2d12108c18f0be107964558ad713b6)) (q (ReplayFast.packedGroup 6 0x1f8444f84b099cf339c13e4cf7812e0254363867b0e4933d612a86fa99e714b46754cf1815a26fa677c75113cd33b62c085cc99d70dc42474ce98d4a17da673cc31108d33962a5852099c712c4670c0c51385337e352878c99bb0b6c3ba4cdb98ce176266ccb4b0bb1335e2a28770998f1e6c3b748718f361db2408ccb306e22f623efc7df10e11f5e35c85f68bf7279c0c785fb0fae233c65189ef19ae20444e38ca313de17ec3eb885513ce26fc39e873b0516063c04a8091033226ec15d81ef138626dc0d482870506031417f830513a627dc3c88591198d204665189ef19b20adc4084cd9994627bc2fd87d7119e063c4f38cd79022025404881eb03ea06a4318861f13d62cdc4f14ca38996328c2fd4cd58532270a669ccc10e65334635c85f8999f1ccc14e89c299970dbc2eb4b93836617f243ec3730bad17ee2fd8811937606644df47f781ce1f764298915102117ee0c789e70ba60254048805700aa17ec4f187f713de187c0f781f503520a2c39d82bb138621f44f5869d0cba2e4c1b08cbf0fba274a65fc4ef09ca272c1b889ce8fbb26dc2658097012212a4062828710b61d343aa87dd13e6275c453876d096615142a5839707ea142a5c9c8c30bad21f64f385d310fa332a3fbc5fb13c6230c0c789e7012a02443fb8cbf03de06a40fa89e70ba6230c65f8ccd13d621f44fb828b1386132c39888f50fc2214c5c988c3199a27ac65f85d7012e025432d86650e521ed44f94ccd8cba175a65fc61b0bae19744f547f78bf632fc4f587f713852cf60b680a901c51fde3fb89da8f9f24143e74b29967a01c23fbc4cb0e5a23fc3ee881511f21f6447688f50fc2227c42985d513c6071c46187f70c42272c659836f139e13e427089b713a60a7c0628287018a25ac4908087031a12cc1e783d10dfe1be407280e7040a08bc09081bd00a22ca441547f786c2063c2658097012a02440f781f503521fda65fc18f0bf6278c1b084cb012e0254048861b03de07d40d4828b13861cd447a87e110a6227c4ed87f78fee0dc44e5850309d20fd44db89d3072e03142594b93983e271a43ec097012a015c02a86cd17261a8439147f7939e0a2c27c84e1136e274c3e8c0c5050d17ee4f385fb13d6197435387d08fd70bcc3b747d19186063c26585d70fd627bc39688f511f21f843ec88cd11da17e437d818d040a1f444df47eb8be61fac4e58371139e13dc4ed47eb812a024403a896f0c6a32fa3e8c1c7112e21244b58921012a0244043872d11ea23e43f087d910a6233447685f90bee1be437d81a906aa10841e7844703d60a2c3fb87d10f9e1fac43b800300a20dd4052882d84fa04ac24847f7845625ac04387f7105a210c43e80710376095c1d58cc98606032c14245fb93ce17ec6648ccb8ea227da664c79b198b1d344f945fb93ce17ec32d86650baa27cc3b68897198a152c663c75513ad331629684cb091e273a661c0ad092517ee2f988c3031e025404885d70bf60a2c0f5807512de0712660c9c30d770a4c4df45fb93ce063c66089cb06e2273c2fd89ef09960254048873311ea1f8442988cd0d7607ac0d485f90d4a1ae466289f68d77132c4f3818f1982272c1b889cf0bf627bc39988ff0fba205447a87e1119a214c1b285d3012e025402b805519861a9435c872513ee1a8435d8cc58f1e32f617f828313851aee35d89c3197a0bfc66382b5136e33141424cbd8d7232f44fb4cc785fe270c4b58921010e0b0414284e71632274a661c4cb0bee17e41d083d1073e274c27389b71386331466189be998b25ac4908087017a03043e54cc392d62484043828501ce03940a380a10f9517ee04b80950122139427f863113a626dc39381ef03ea0e8435281a9051617ec4e188d3018a1f6c42c8286998317cc04a809100ea25bc3198cbf838a07ba65ec6a50d4e1e3c3cd89ea9727025c04a879b172532ee2c389da9973188430247e98fd2014265bc5690b9932d6056849099670dc42eb4b3597b2175a3e6c7cd166932c61d084ae995f1ccc656c29f138532a665480ad195723fc5ee849099531ccc653c29313853296056827c99471f5c47b872c99430dc42eb8bd7091d327e5e785d89113240c4444c9d86b610c41c94c018f6a326c5f086911801326e3b8876f0abe314a62ac47b18a92f8617d8be0992b325464cc5590d2a1db264acc091929325e0c0855b0b9532563b6876f0ab62f82649cb6d082d32463c6879106362c3a608c3c11821323e22080650ab61a82646c43d0719322e21e839299131b443934c878126025c4e989db09d6173a642c029005a13244c74c8198fe1a5434b8c80990731fc349869119032d0403282fb0ee131fe3b6876f05f22d0263ec2a7006203a25a0c551168131ee18c87958daa1e5263cc2b50306041a63bc5030b9d31d61db860498e7139c2624b47968e1cca638c6190c0d31be47e872e987704e42208c3a98cf2d2c3964c65899e2fd2631c24703e52ebe616872c910723c444141cd975e07344978293126530561d9800898231b3c3024bdf91ee1cba5d7cbaf125d2ec61df8008975f0734008800f12972f7c397492b872e183248dcbd111ed231e1108064839b20ec493895f039a0a2c632895f039a2ebc49b8c67125d07364af883b124e0734008800f118e318c497827f10921f5c3a1883705720aec49989371236) (q (ReplayFast.packedGroup 6 0x331a5ebc48f17ae176a6d5c2d30a5536a66c084ae9b0f1e643c648978146361c44b4da796b6270a678c7a10e7d32a612a86fe8ed3025c048839707421da244bc0a3195227cc2b18cf113c6167c04b809300a6015c29689cf0ace36742e784cb0a0a14044db89cb0742369c44b86ba9b4f242c4508ce1096533c64ed8cf10146167c2a289f31a821e8c6c74da5899a32826d1cb5f113133c66c48cf0918b23ec4624cf1998a279a35dccf10921158e0518d870ac61aec4f789d300a6015c27284eb0acd158e2b189f292df1e943a145638146167c4e984bf124a25bc004835d0a560b4c2b18d409b430af43a24d9f865a21a41424d9d8f46350235dc6bb13a5366e2718b1e9b3332a40514d978e9627ca42ec87310b9365614c82849b2702ec26447d98b3e1b343ec878c8d77028c35d8ca98a82276a2b1c59f0ac51aee0518d87139e1aec02980570ace13b465489b69b230efc06984c89b1f1b5c3c64ca98d76132c2968ca9137d362e3338cb29afb1a9432946bb8b3e1aec6be89e28d77270c6c580bb1b1227cc2cf84bf0e9627dc35d872f11ea363c48a86a510a61e5c17f82849b1f0e5c5e04d8d856a0d1a6c5c59f098536260518d878a8a276a6c2c79f1a95340617f833091f3246447d88f91a01360e0cc827e97c71e6c5f14d81915622926bfc097012225bc03b83f907f60dec1e54d5f820226da051c0a31abe275a6bec4bf077e35ee492896f0011358e5e1872e8acb33fc39a40a38146167c04b80931ac615944eb4ba9812e02445d44d798dfa35de47888ee9aeb1dbc1628790975f1be45d788ec9ae704244db4d7189b235be396891b091d35b63098c569ac7276c3ce85ce990f1a2c04b80950f5a188c39440a38b3e276c2dd80a313a6321c4f7852d09c2273c2768d63136d2f4e248889b91362f4c13e4d63995a358a6b5c6cd0dae27ac4f385fb1ad319742ec4d61818a0a5c67e83051a160a12051c0a313de276c27b8505136e273c4eb84cb0a5a35844fb856d1a07340c4df4d6193b6028c4f78505136e13dc4e785bb0996167c296879105fe270c4df8291018a02b42488285066b20fc44a40a393b616ec2cf852d066a35844e780a31385328e4f3865d19461762051c9d70ada27dc2b7856b0996330439888f711fa23d448588f1122a225c4698853113e124424780a313c61e3436b89d70eaa279a6b2c6150bd1028e6608d6505fe1e4c35280a3095a0a042ff40a3899625ac043892109660e841d389cb0a0626dc05187cb050d3596142896b010e248406289b70a06272c1b18d649acf0a146b2cb1905051fe63fc80709ac734444df4d6193ae276c2aa8d5f8e9e27ca6acc3a1096534265e0872c866b275c19a85658ea627da19accc113b616ec265859f01260244296873111ee23f447a890b11e2245444b88ef113e12bc25880bb0aca15544e78491091e027c1b08d090a0603fc4e5837107420f3c4ef89e30f1a1e443528d5913d61bf437c865b0ede17a419a86151abe271a684c4cb11ea245444f8d089abf09544dd4565899623d448a889f13b6014c02b85649abb32b44db45658aca13e46844d598d4a1b344f18d538742354625788a511e2234c2fb4d4b862e1e425ffc2ab0e61158e2b187908fb327cc6a5856313e6167c4b7892500120b4c6a8476987e6272a2b1c59f00ee01d402b805500a61da45ff87990f421e943d189f313d61e5c4e385630ace356434f86e913ce197c296807512de01544928009138608044df828d05b20b8428e8763121a1f6442588c504fa09ec04f8d5313be17ec2518d5b86c2175a6acc9f30b3e14b44b7805700aa249400489c31aaa26fc146865b0d460b841c18763121a1f64425827d04f6027c0c784a30e6e17ba5ffc9ef137e276c3ce87ab13e6271c1708d4b1a8e26fc4e1829312de2494004859f0a5a355432d872f17fe1d8a6abc0bb0509355620a8b3305ae14aa6a9c3830bd218041af47698b3e25bc02b805500a624943b489f300120b3417e87ab0ac6354629584151a8d353e33385d68fb722943ed88d30bf9353616586569a971d3c4eb4d01937e32ee152872e8b3f167c65d8d009a931b1c6a3c74d13cd351617f8d249a0334044f94d4383660a1a680c74f13ae16044ed4cbb9976340403b80730a9615542ce4cbb9976167e2cf89f31a831d2c4fb4d3f922a23a269ec6ed0ca1167e680807700e6152c2aa859e9a771a9c2fb4d3985b634de32d876e9a6b0bfc3c74ce9872e33a2694c09f1a5134ce17f8d319a561bea697c0bb098934b617f8d2b8d4a1e3a694c3610945349e0cc85d89a4b234c3ed88590505345618b878e9a03015c0298d011a2a161c2c885609a2b34544ed4d2399aa1cc2690c3051385347e32d85d69a3b13bc3a24d1b831e3466056827e9a2f06cc2fc4d1593ee34042be875313ad215e47d885691a323ec4684d13833209ec5e78b7e87b31bfc1ec848e891709fc24585da968f2d1c44b4d1189ba02b4655ccab0e65343e15887309a0334044ed4d0d80aa24940d14d0b914e22fc42d4b5187420dc42578b51091d34062d28d009a13338c4db4d05820e26da680cd0113a6273c2b4852d0126024402989251a0a26fc2688d029a0f09540e94d05936e02e40804d03815a124444a87e18fc2227c6714d0180e625bc06b4cff986223d267ec0c5096133ee44a80c519f3) (ReplayFast.packedGroup 6 0x54425a4e079c0e384270bc3970c0938363a58aa69bd31ef454c4dc5805e00e450180c5053e039a68ec03907f533e61d9860498c71b5c3cb4c218d4a1e5a1a2ccf90e5903ae529898b139e2a540758a9d0772188468e860b14722a8c0d481bf052630841a28aa70e5e23d448a8853050e02ec70c4c219316273c39788f5122a214c14380bb0992308470b8aa698431e1461043ef83520a1a1a0c20105b103ae54a8a531316273c07583ef0c5a347451c8aa305260d041a28aa70e5e23f447888ef1c020d24126826b15421abc37d865b0e961dbc5524c61836e17e21a2c78f0f2237a42cc80391b8a097c631434186820d147084c279bee2a9a1a2c25f1316273c4a08c210f0a309c26443418c5a28e45298d1d15460a4c39788f7121621241a283411c1a2a9c68e898b139e250463082f30f6e0d1c0048dff06fa0ec41af82d90bd2193470fc751153d31863788c610f81387623c85c898c325044c584e918c10d06501862d1a3a2a8c5298a3905261cbc47a891510a623f447888d311ee242c4248323131627344c489cf12821de43d4879f0f562a8470e834103520a1c14180c10bf22e6e35886b300e22e6c1874e1d868e00246ff837d07620b642f4835f04321934589c4350d3d0d162788039020a041c04f834504fe063c0fa43ef952a262c4e78b1307de230c5518de9154e34dc70dcaa104d638561a48e0185e637da69bca0314a60a7c357872f11fa23c4477874b154a0bcc1a4824d1a6e1bea6f4c78f0f22119c2cd85871b8a097c1a4834f05e2061a461c63509de1d1a1f7cb1301d62a547008aa307de381c5538e0d14a6280c14f872f11fa23c446988ef11ee242c4618a9b0d5e37840d48de9049a1bec3338e0f9c1e2a926f4ca9b139e25040f6818f0bb219743338a9f154a0bcc3db83471bfe069c0fe82d898432d8c610879687df2a8c5298a03053e1cbc47e88f111a6273c4a086331542381c5538de118a206a41cb8de909d20fbc3e082f31c2a097c70cc4c91c2f262c4e78e170ea602142c98a969c2f163c3a98a969c2b07ac1a38dff05b237ee10a81a69bd3262c4a08c609bcb119c0424b1381d637ec54c40eb94a62a544c589cf128202ec6f2862d147203ac5538d1d15462c4c149872f11ea24544298287035237a470c4e1384d62a82704c18f04f537a631680d109e200e40f9825f010a00241da8de8962718b468e8aa301d62a9c5298a3901762c4c50182910e5e23dc47e88f5121623c448a884911de214c14381a906823824706caa10f7e2a62704c98b12821abc7098e0c962728e431684f100721d1455182930e5e23dc47a890b122a21244298287035207cc0f88345031e210408440eb8c5a262c4e78b130f1e1e442cd85870b32371412f824706920d3c0f982f101d6061a589ca53147218b405d898b12821e943d587a90f3e2a8c5508aa505261cbc47b88fd11ea242c4788915109223bc429828703522c4c7098e09068238361a3824d0df6196c004837d0bd10d0616d83411c2938264c586a51c112c4e550898b139e03442788039162607cc3cb824d0d4a2cfc37d865f153d2c4e2cc84bd162537964c58e0d154e385c6f28e199bee0bcc709834a9bcb385c54d8e0d154e38045518a951282034401c8e19154a3794550826b0c660d240fa82ef034d386601c84f11316273c4a082f306920d2c12f826502fa021403283b508e60fcc1bc8c8b087e1dca6f2c6af1bca294a70bce0d1c21385613d818f03d9384e0aa80d29c232a9c6fb8e0f8f6e2a62706ca951c0e382e3c88587153138265b180d29c0f1eac54c4e058b221e5a6f2c6671bca17640c78a3905261cbc47e88f111de234c37d85f9049a380e0d481ea9bcb230c48588f71bca1cba700ca950c6a34726fac3971be937fe0a9812d030d37f60bd811902cd37ee01c81830a06041a6fccbbf0e5937de3a58aa49beb11ac1f94df38df6063c12681ea9be318ac3a04d3f9a7e23326f7c6350e8d37b617880b89bd71efc23e872699f333e447a4de986fa0fda6f3c3870bd137961498a3898bf196c37f469b8d1e317a34cc69900c61a6a6f1c29314a521ee481887a9bc31abc2fc4ddf80c2017c34e4ddd8a4208940988b6d00c9376e06284d5096537663988dd7971e09ea6eac55f0aba01926e9c5590ab601926e6c447095d372e3978d25977e17f25accb59190b006c2f74b67836634942fb48719b9a1e8443884a91b9616443c88c8516cd372e6e98dca989300ac6244dd39b9a21c43d0867b0d8e331c3c782c716ce19540038c929b9737343d088711b96374636a8dcf863a1e3a6e5cdcb1b8937362cc8b649b97264c3aa89a29b93098436a87269b8f005c00d84a299ef13bc6174cbf89ca1282438c7a10952158c3b882db10e2196c64389df19ee0bcc4e389bf1b8e1c043a0873f051613942798cbf0bf6273c4db85dd015a232c428827c9b8f321c4ef8097012a1e843938631138626ec1468dc29b8b02145b3859b0f21370e0cc8dbb1a4d37064d580849b7f313c0e84dbd92061fd26ddcbcf04f536e61ad841897ab17dc5ea85d69b6f005c09d8c529b67005c00d84a48fb3278c6d989f71b1227cc2cf805500ae1f64351874d13ce1b5c32982d10f2d36d63cb878d062e1f223ecc9e31b6627dc6c487d89b6736246cb48e39206238a6d8c1971b5f0b7413d4dad85e6)))) (q (q (ReplayFast.packedGroup 6 0xdde009837686eb004c1ba4471811e11c201ac00d006900ce0068032806f003401b40b1801e02c2703c7b10fd537b604a8dec979b00b45e64c8d80363232645c01b1915121604b8484879700b41e543c3805a0f0a1e3c02d078d0f2601683c8878b00b41e2439180360e4201fc027007d121e04b848688ff025c23f4483812e120a240c097090102d600b80b4816f005c05b40b9802e02e2137c09504dd09b604a826c84e702541394275812a09d20c2c093030900ee013803a8317024c0c5403d804e00f20c3c093030d2c3e0168b0e81a700a406940d5805203520e0c02b0381035e01480d6871b006c1c64271812a09c20c4c0930311070e01581c2838b00ac0e2439380360e4a1c7c01b071d0e5600d8394834f00640d341a5803206920d1c019034537fe0498dfe9c07005c7084db9886236e264ec01b1939380626b8cfc9bdb084c1384de9827e159c17ec06305f9378e01c81069b8b0bcc66b4dbd87821832469c2b711a534de33d876e9a6305f41a84c0588ce11643934b3f8e42116c39440eb980a2a640758317154e2cfc55282f30ea6335c54b4d2b9bc628e265cc4130db2194261dc03907f130562098468980b2cfc7074bb1876a12fa5cbc1fd0cad2cfe07583171c1923ee1488b5a91df07641fa48db822e149244fc1a9172d214e15b8df0909709ec3b9c8fb10950fbe48588da87a72e3c39840eb81d62a841358e07139e25045d88aa505e60d343b78c3b0ee105c633e867f00c903ae1e98aa301d62a0459f82b51406137c51c8bff11fa23c447783ef1c0e273c4a081710e962a941798a990ea22a7c3c081810ab60d343b9824d0cb61bea3c0cb250edd05c61f783d3154603ac5408b3f056a280c26f8a3914a62ffc47a8915113e214c3c0817115292cfe1f78e071c362a641e98aa307de381c52989cf128228e4149872f11fa23c44778b3f180a09341328e26980b0fbc7038e14967f2a641f78e07139e25043548a9f167e09945d88aa505e6374c1a5877303022c925d8c74b07dd2cfe1f786a9153e1a947038c150691210e6de807087df2a9c7038a5307a62a8c0758a8107de0ad45018a3909be2ffc47a8915113e2a6460e8843152921262c0879087df381c52983d3154603ac51c82930e5e23dc47e88f5121623c448a884911de214c54c8c1d152a0fbc12682651c26273c4a08d2b0df6196c59f8e2515492cfe4c589cf0cbe2a7c3c78b3f0b1a1e421f7c98b139e25041a4834f05b6060c13d8a03007a063c06283ef03d523a611a823305050ba605482e904f905c64c589410d4a1abc0b88a9d03ba23a20b8c98b12821a94357817115391fc602888bb0fe11e0626980c5053e1e0425848e997621832466c5c10e512056390843b0e4d0f4e1e98de918091fd60ac834e87a725044e782b71bd21fd45528815152a03ac540862b0c3e18c454d8a9d154238341d08941139e1fd455286670f1e1e443528bd50bee233448a88e90df215a41d083d31aa130d60628291050e342c25a4c15939e250417882cb1001234e3188740902b37a415b8a9909d61d0a3fac2f30ede1dc41a4834b043e110409c80648bdb13cc3a143458c561d120b8cbb10c0903ae07582b715460ad45018a3914a6381c0e38323079a0a2c2f68aa711a6031426b873311ea24544298285131224fc4e688ff117e2054185830d02e2135c1a241718ae601c43fd87f511ca240c40f87e3006e039407380a902e1234e075828b056e2a8c52982b51406381c2f68aa7152a234c54e83b9153213a460a4b3983020d32469ca951672294c075828b056e2a8c15a8a031c0e17b4553872f11fa23c44698a9909d217dc1cb8c158ea62a5c5d5c57d097d2ce652980eb05160adc55182b51406381c2f68aa70d4a2ce454e83b919712ce635286af154209ac3198deb153117b62f684d70e6623d448a889f10851f3e3e7800290871e442b48cfc8bdb382c54a450d872e131a116c25700a22ce442141e1845a08ac14140eb9c0609ac5508265049a294c69b8a391bda280c148862d1c0e03ac4e789411be22a8c26b873311fa23c4477850d03c230d40b4834b05e201941c38e010bda2a9c32d8d308a1b0f340e389cd131224fc6f68a0301d634dc7038df11546135c5298a3905221ccc47f88bf102a031447b890b109218b447a891510a60a1c0d481f1031e09ec16d834b02d2039c01b87e312061fd41428231113e23f447888d311de380c1358aa104be0934191898b139e14345538a99061a05ec5d5450d940637c455184d709521e4460a85b10a1930d626b8733186a37126f2c09f04f91e063c0828490ef241443b4d379536381c52980eb139e25046f68a03018a380c126826b04be09945508e231546135c14f873311fa23d4478891511de214c69b8a9d0c4238845538a991bca389e3a586fb154a196c712c2f31ba61dca6f2c6a507de181a69bcaa31316273c54c8d37154e1e3c3c8858d1bc9388e7038e229c07294c0758ded140603147038349069e0b6c0b48a390522388c55184d70e6623dc47a88ff1216245445f884910a6205413d82871b8a063c7014e238c6a1d02710c78f0d4a1b5c37d8e198cba2a7a6f6ce070072250454c8503030604246f6834a9c2304bc05c4c1583521de4316898b139a26244a08e11153a30543054e119c221bf42fb846b072e0fe2708cb9b0bea) (q (ReplayFast.packedGroup 6 0x2ecc0e94f038306172a652c2a319493c061f28359071d3bfe2a084a09dfb1ffc2bb4efb8ab61dc277cc5cb0ba211642404d69833235a273ec7bd1053140473e4821833e05bc41088289dc7223c2384e419c82156c7714ef78b1216147374ef5813e124a779c46b0b9d3bc600f802313323bbe0cc81d09ddb023c04686fc9dd7024c04b85630b99302634a8c089dd33a140cc89dc9dc30db41ed459f8b3e3b82773c017003625042aa84a68b3f024c04b859f0ba13b962aa84a09dc739043c082f91ba53b8604980970b9d3b7e012802109653b762a2857d0b953b6e238805111253b66297848e9daf13d476ac5411d312c7e2748b1e9da7185c3a241ad835a17e2768c35b08620e3a767ceab09493b361cc84ae9d97027c2524ec98a961282756cead02dd3b1e21885289d8b17ac2f8862907193b0e0d48de09d8313ec74c4cbf997e3afe75585249d7b117420c4eaf9d5e148275dc6790bd13ae62f88eb7842a195a75ac60f0d1617aa759c46f0cc21be2495c1a912553ac675585289d5f057c2944ead8fde207a755c12f0169312e3098c4a9d531a043ba4ea7832209fa752c6810be13a8e01983e09d4323f445585fe9d3f26fc00388ac9cbb39742fc453b8a761f4c4594e9d813212c241dc00f001a20ec0724e9b909e30cc0724e998712127274bc0a709213a5622884ae9d2719c45984e8990863a2458b4e91948e1abc5214e8f948a1aa45234e8d8ee21dbc34b8b409d170dc41ef4e898fd20d9c3e74e878a0e39f262dc4f118b53a16044808d03a908ce1178233039d0d9e1b3848e9d0713bc7244e8195ba1aa456d4e7f94ee1aa453c4e7d8c521cfa73dc4f3125139e60568e77928a24a42f6c2b90bd939d62838e489ce702bc13e4e7182b20d32737c007005539b601881d29cd71a142f84e69987a399e0cc85de9bbb1dc43b68ddd0a49399622f8db89cc71b143024e61979e09fa470c67500a2238272fc9e1133a2ca2694cc3d1882176c694827e9cbb06c40d684109cb70aa43984e598bde17a411181a29caf09541954c938d02324c6ea876c9cab06cc6684c938d2e1dbc11082170be2194c32b838308c2324a635cc6b11e9394e249827f06c2063c2f74e518c4617aa3a4c2b90e91393e30886049c9b0e0c1af4e4b8c2e1d02721c4ff1c85392630e873e9c8f39042af855d164a2f843b74e4593ae001c4334e4385721d0a720c76d0ee20bec5924e3f96da0d7c21f843d0ed938f61b9848e9c7738ec15782a5143138ee50e82a9146938e671c829d055228ca71cca190526286a71bc5990b36001a71ac74d117538ce06284b49c63297c3328a5a9c5f057c08d4e2d82b2061a715c1710ca138a6231845f06bd389e03c807d0b39389601680290989388e22c84849c43118c1e54e1b8e9e1d345604e158102118c709c0d30989384657a866515c5383e33285d6935726ac577866515b9321600c8c849bf728c45768b9314cd37b623386ed1a1701fc2d04c9580fa01e42d04b518e121c3c32849f99a160a1a4d9c38507e526be0b180d6807f024401f42ad855a286c14b89f8855b0ab414a89fc9357197c3338ada92c325844f78064934f281c0628a5693472aac26b8a08933f128c09e849c9337084c329499786b60dfc4c74993805a00ac306498f8ca225cc351498b842a17c24c3c7e9028a210a4c1c415081a14641c7849c92ff13ec30e874492f7066413d4977882a0d7a4b9c6510432196210ac215034525b6434832a92cb1edc64a4949899a2d42004c95d0011242e4a2890a920f2504483490592722412481c935120523ce4b288f291e3253447848e592c2239245fc969117d22ee4ac88ba915f24f445748ad926222b2453c929114d22364aa888c90eb254443a4873925a21ca433c94910cd02164928084908b248c4224027802a009a00ec91d0039247e00c8dfa922b08dc6f6403f802a00fa01dc015007500f600a803c806b022401a4033811200ca01bc089006d00d600f80348067007c0194037803e00da042c91f0109001e00380848013269c004490b931e0022483c98b001124164c18008920725fc00448f3935e0022478c997001123964d58008917f26cc00448bb93460022457c987001122b64bd8008914f25cc004488d933e002243ac99b001121ce4bb800890cf264c004484592da002203dc07b001101e603c8008805b00b4004402b80560022013c0270011007600e800880fb01f4004402980520022028c86700a120ce43388449057219c4194071917601c2410c8bb10411fbe47287ee8fa723943e9400391e6000a413c8f3104d2036479880c900f23cc40347e791e61f9a412c905115d205e48288249013240c41548059206202204ec90b0139200e48588ac86af24541ab47f390e61fca3fec873102d1fee45f88a6885b23c42164757920e1d5a216c88d08590d5e43a8356813b200c04e47f3900a0272038c7fd00e11fbe3fd807080a31fcc02847ed8fda01423e9c7ef00a1000e3e9800297371abc5cd4b1980422c623e5c0230f9534461558d109b23001c6c84c91805a3242641c7b519052cf61518b3c9c1b1a9c5c44c7b8f5231ea64bc7b7192d382e14c873096ab00b45aa40cf8042033a0b7c08b02dd095e0468256833b00440ce419f8022067a066c021019906f601181bc8377008c0dd43ab804a0eaa1d6c0250759) (ReplayFast.packedGroup 6 0x3e2664289510b4e3da44a0893d1f0f0dc40cc85da9f0b24f464289510b4e3da44a08005015a24a4279874505720aec49c88731e130b846894b67990a25442d38f69128200145b380ad125213cc3a282b9057624e4439897b85c225ea5b3c5a7000a09f4170890517fa25322d3c005128a25342d388f316ce3e1c4a088ad1f16229c26880ad1e1225447c4895d0f723e3439f87410a0224f41b88f5109260b8444e890510a20adc7c2827e9f1b02b400286170c5e18c4446893d10e606647c6827e9e130014456894d1f0e25047c588a7015a25142688b67003600642f786290c2218ac49e888d10e600c41d08935018a376c78480e49f1b0e8401880ad09a22134423884f110630c45ee8c3307c232c42488c7d08d615a429681690b9a1cdc2e44f89800a22b44a68f8712823e2c45385a711e62d9c4a28f891f1a3d441b888af0a021cfc7c8c7a31f013e367c480050b4e23cc33388ad129a3e1c4a08f8b114e02b45b382e11f1a24144aa87bd180e1cfc4398501033224f413f8371109a2d747334f89800a169c4798667115a25347c389411f16229c056894509a22d9c7c48935018a3e344aa861f0c3a21cc49e819900623a6e74d827e9f1b00142d388f3115a24d44a682e1120a1ef416d866716ce248c48e874b1e9a25a44968f7f062e0adc2c6858b0692097c0424f89800a3d441b888af0c6a3e227c5c005115a25347c3894116ce169c4798017002a14147c582b912720b847c6873f1f2600247c88169020226bc06b81610f223e027c9c6231eee25427c8c94d0a0a3e3439f89451f1624d400288ad0b4e23cc15c893905c20aec4398b6704aa0ccc436877311a209ec0cc89510c52184449e888d1f1f0e845c94f8d800a22b42d388f31f160ae449c82e1057621cc49a894d16ce1e8c3dc873912d2002464283051c4225427c5c94d0a0a005c00a8109020a05e406b4f8789ee371a5b3c931051600142d388f3129a2d9c4948b7d1f031d2c4b44b67800a252614889028b4f25344a280050f5e169c4a487430a0a229c481877112620bcc49c829705b636cc4a0800519ce15a45b58f8110ce15b44b44949929a1ebc2d3877105b61db432d8db312822514002828b115a24d44a485691f0e219c5b3895119ce24a415d8f899b8621ca673c4d1015a339c67e4f87929215a44a687af0b4e1dc416682f3127224d46d98941000a22b4145894505b61db402e85810a5215fc4b48419060a19ec340800912a2388449682bb114e13446b04e2183320954425c84b10da0caa4a4c94d0f5e169c3b8800512922dac43349499f0e25122d3c94d0f5e2514002854510ce252445785011c923e1c00d8015000a169c71083f29f0f3e047bdc75312d125264a68555128225143d780050a8a219c7c58b6712a20a2c29684cd06e2123c44a883f1862252439f85050b4a229c7c4856d12d21e4417f8b5b126925264a2894d0aaa250426687af000a15144338f8b16ce25442968017002a1cf44a485690b563e1c49489af020125267c5852d128a25342aa8941099a1ebc002854510ce2d9c4a883711292255430f887317ae06644984949899a0dc4247889517020e844a485f70ada3dea5b3c28b1282006c002805d00323b142f786290c2218ac3118681127a2234439800912b213341d086a71aa215a42b689690f220bfc5b389349f1725144a68555128200142a288670a5a1ebc02e80190e86141428085a5114e24f47c589511d8a1a043aa89589f171d0c2658f870ada3e044b44f8786e2123c44a8c311f0d3e262658f87800a33f44814f85833221ca7c1c6d70f1d3e063cc8791062e24e46c3824905fe1a9402d801b000a017400c831f058a22b449a80850ede0a3437086d30dba223434e85ef0c5218ac49e887307422d9a7bfc3170f4a1e427becdd101093dee352878d12d13de633380089eef0014318862f10e6344c49e4f759d2e066c0ca8f73815e2cc61b9836b16613dc600d8005003222b4170874b0ec625a432d87a10be2002433389509edf196c3338f6d8be225427b5c45f0a513da62728dc69ecf055c3c84f6582b20622339c67305c61d8a7b1c4e109413d860cd85d89ebf1a143418064864f06cc06283a10062376c45288a9181e1ff442e81d301ce0c9c1444f5d8c5e0fea7adc3a707521042463c76f0eda17ac09f88c69eb30bd417b8dd500ca10fc3b64f578a961dc43b682f505ee10fc0324f5589a2330a7a9c1170a513d4626880ad1136124a7a7c47d07f10f2e1ac83ca9e9b349c6e181b311820b845c0883f0bf20a1c141814d17353d2e37c8f4997761cba7a3cb810bf13d1612a86fc9e8706644254f4199ea3cfe61e88ea9e770a1479683031085260e77f85411d5614944c18528867f15543b68771044a3cec032843b0b8e174419f8f3d82b2061279dc13b1dc92cb60ca8b2c9e73139425f4f3789c2127279acd3f0df53cce3d285ec9e631eac60e4f2f82b6034a796c28504620a1a1ccc39909653cae050827c9e5318b401c83f68bc7178c2f284429e4f001c0144f258d8a181a791c4c508c62f32790c4df09aa2ad278fc36109393c76047808907c6272278dc4a5153d3c6623d85d09e2f09a43924f158aaa15045634f1389ba02b45ff8b8f971e09f2788c4cf09613c3e05380029e1b11bc2164f0b8f7a390a784c7fd11513c1e33386f89e0b))) (q (ReplayFast.packedGroup 6 0x25442d889691c26016400288ad07b2239447984b9000a0f644728923123a005400580190e6623dc47e8c3d188222ac13d827d033206540cd80a7015e24b413588990c66186c0f5893d111a06a41b885fd0bae0e6c74941598b6225a402c82db062e37443c7879106961b4c0ac80848e23060c1a745b1800a0f6447288ad0972001445680591c2a23f445588f7187a005400c85b10e22189c13586330c3625440f5893d111a06a41b88cd10bf2175c45d86a50cb639ee3298e79847e0712388c005115a385447b8c4100360064439871105b609ec0cc8e7792a217c433c8e618ea22562388c005115a01641ec88e51c2a23dc2d888730e2223fc6198c4106a205a473088a7015a137463e827f115e066431289509cc3016400288ad07b2385447b85b110e61c441a4835102ae0bfc47a883f0912005c00a8183062624d40e08085050606cc14289550176186436781050c1a0f0428447119882001400d80190e2217c44a8819904f60b6c3b78c858e9623ca2d8c005115a016470a88f71882005c00a8c8512a22264439819904f609fc16d80ad125225340c1834b021203fc2d884ed01ad226600a80191131385600283d911ca1cbc00283d911ca12e6149890280b3122400288ad127212e416d82e111e61dbc33d895900b21d444b44cd98332309666c872e96cb05945b240598ede19ec3b8805b1ba2080402c8085063e1e445b2c15f05b1016602c805d16ca30942ca85609b3f3df4612c58b16c916c600b801502f2058407f45a78f1e1e4436a86d30b1a021225cc005115a24e41ec88e5054a12e478988a68973001445689391b3e25a470983d911ca0a9402c8017002a30942d8890b09da12e407f8f651ece062225cc4b901a2169c3c645b1984a24e400283d911ca016400b80150e6223d4480883f18621f7c2d880ff01763c442b4879105fe0a1449a45b182d20cb417f87910b623d92612c93900b2005c00a8109020a05540c480d7183a0bfc61289349c2700141ec88e5124a006c00b80150996136426e84cf115e24a4485894d08fa042460e858707e605e4587878c9b3f00141ec88e5054a3c4c4948903000a0f644728017002a0c1461284cb0e6223d4480883f0fbe0a1419680bb02d203fa612c017002a042408281690176367a4aec01b002e12942aa894c913309ac0fa45a78daa1b4c04243d987b224c2277c6050c161b440e043d9800a226447983d90f5e25321ecc5a707b23e3439f43d9800a0f644a8862b10e6188c00484ef1272169c308888d113223cc00c805d1ed23b1434089590d4e196c481894984aa06cc79a85f889df169c254800507b2254431588730c460024308888d113223cc00c805d1ed23b1434089590d4e13bc49e89411cee136c056893505e606cc3b885f90a5a233c5e8849087b300142d384a907b239dc4a484ef127a169c7b4894109520f6473b84db015a0dc4002889911e630942eb865b0fd50f66277893d0b4e3da44a08371000a226447989391c260f644ae88711f26185c318896905b62234439876f033219ec2ed8959126a230435c81b31e8d384e2d3828b054639ec3a143d989de24f42d38f6912820dc4002889911e60f6470988a7015a136c61285d70cb61db43b7852d05b6226c24b4c259192232c5ee885104fa309424b4e1389e62e1e15d874287b31bc449c84ef127a169c7b4894106e2174c002889911e621cc31d819904aa2e1c46488cb187a2f7441e885111d6075413d82db0ee21dbc296865b07b136ee2c3878c970f0dc4002805d1cce35a432d88bb0eda1dbc16586530cae1b6420b8b678a8a2532277c005113223cc2d384ef0c5218d430e862f0e862544439888d00120a2c0cc8b671196349c32d876f05b609ec49a82f3109a06cc49c8c0f170b09540e74b678516169c7b48941095220f4428827f015a39dc49c893504aa06cc0e748998b4e3da44a084a9000a2d9c5c28899115e18a431a862f12a221cc00481990e96199c2ec89691b86232c1708851120a09fc3d28e78913322647c8894c9133169c7b489411c2625441b88b87170a2d9c25480050e8636ec17089051cee0adc05684db10e622640cc87611cc2177a6ddc5a71ed22504709895106e22e145b380051eee00243338e150c3e21cc0cc8dbb1ccd385600280090b4e3da44a08e1312a20dc41e68b670c76362c15d88c9114e2f740568f8a9c270f345c38b670b4e1844315894d1f221d0c79985a7000a17b470984c3097e034c04083c49c27001470a8589078a384a799c9250e9625a460e8587098612fc3c682bd01a22c3a5c3cf8d0b4d22660028371092e226444e8b5d10a209fc0cc892d0c62362c0044b85970a0a2c2d380050e862e1c4948935051a24147998f80970f001415189050f4a3e025c2c5a7000a2e125b3c5a7000a2d9c1458745170b13cc4a488a696cf32144a885a71ed2250400d8015000a2d9c27783f70e7e1d141cb83b9111a2e1c056892905760ae44398939126a066417081b3170a09ea5c3c0051ee221cc0cc8b8712053dc62d38f691282001415d82b712720b8413e8773121a3dc4296853110ce25342be85251e5e30fa5b3cc8512a2169c7b48941127a0dc45b3884d109e2d745ee8f851f1224b47c587451f1b13ac4a64f8b8b4e3da44a080050576229c26d84970a5a14c4433894d0afa14942758f2f0985) (q (ReplayFast.packedGroup 6 0x367c44c88f5107e07841428d611c2a250448987f50eb202f43c185730ae2033c29f8d11115924f63fa800500b2002435286b512d2125e3ce878c8157093c47486fc80b700146cf894d1c2a2504191889911ea20fc0f08283050a24043ef88fd1aee23dc5e887f500b2002400d80190156093c49a805b06620cac32d893d01be0b6c2f8877519e62542055c05d000a367c44c88f5107e0784142894d1ac238544a08cd1017624043ef88ff186623dc5e880590012248c48e800b1c26242c2618dc7099613a4453893d08de11b458b8b3b02da02ac19680e902560f5424b4e1380ba00141ec88e51b3e226447a883f03c20a144a68d611c2a250466889010fbe30c447b8bd11246247400584cf1b5e36cc3f48843089237326d9c4210846123a6d7cdad065a049409084909b5b04ac09384909ac302ec00280cb0182384a6a6c2df1261016e0d4805b002a006411481af037209c449689550c4207ba668c1e1000a367c44c89010fbe0164004825319a20caa0f0c05d0fea0bfc0f089691b5e1e425b3ce15129924e60ca827e83c300143fa8305010b2414179875310ce02140acc1590ee102165b387f480bb00143fa805d010a24140acc7b71299021602e808512d215a400283d91b3e226447a883f00b2005c00a8323060a1f1c3a982850b6e16bc43380bb1b5a042461f88a7128a047c6b0405d800a15a402c80091b3e226447a8913010a25a43a888bb12021f7c41f88fd1aee23dc61e87f5017a248c48e800b00ba196c340895102b236cc3b8894105b60bcc49c8305126a0a141418783065a17642eb86b5028a06341b5841082b300143fa808512d21d4c0ac405d800a15a46cf889911ea244c04289690ea222ec3fa876f0eda0bcc02e89390ca20c143528782810b367c3fa800500b2002400d8019010a196c2f889510cba22ec7308e930eda353402ec00500ba0782749ce610f0a39de16586529cc31fd4002805d0ede1dd43c2865103c3117c28c8416810b07840b2831d010a162c4a641e19cc2001444c88f5186220fc47e88ab1aee0164004878f0d4a1bec0f0894d08ce1a942b4800507b2239405e8923123a002c70a858d0b0e250404289450dc6133c25884af111a032c6308f5a9cc31fd46d7c79d1299334616e8930926b093c47486fa8feb253400283d911ca23cc45689350526226447b8c41121230f46d7801b003238544a0874b0e9e1d344b48867117616043f5893905c209f43b1848d0a5a175c292852112a20b4c2f886490f2d1fae18b87ab109102f600280bd1205169e3db8770823f00141ec88e50036005c26584dd0b4d02f600283d911ca334408f80bd12520014064890b017600144a684ed098630fc2c38f7b10cd0c3613e8930823f253470a89410fea226400283d911ca253470a89410036005c00a801911ee23d4620883f050a0a1c17f811f0996137426784d91252242c4578c1d12d20c144828183021222b415a80a710e609fc0cc81b312a2255430985ee823f001447a883f050a0bfc61888f718822f44480894d1c2a25043f58969061a22b405387f3092609fc13e811f04160b6c74b8923000a002c29684270fd21dc440c88f30a6204423f5c791183a15a43f54e15800a006c00b84a50a821554433874f11e51fd6002889911ee31043fa89690f561e7449c88f3115a0b84053827c8feb253470a89390fea0c1473b8e61050939de00b8015000a02ec06480bd121624a427684c30b6e0402730c85d1202226270ac94d000a1edc6424e13921624a46e3c4ed098536be00280590012006c00c8f6e9b3f00141ec88e519a30a4c49847eb8962251202cc00500b21fac47987b3129925760cd8dae8fd71fac7c047f5800a0f64472829912051fae02c87a71299169e251890683d307fc32940598fd601644b4878d000a07a447985a70b021d3c43345a7800a23c20f4c00503d223c22d2c54b094907a63f5805912d21e3c3c681651b3d016600d80191cee016414585a71272257447a883f11fa220c47b8c3d19a224d41828283126a1fac2d3893900b20a2c00283d911ca0afc2d281e90c66186c4a0893d111a13641b885d70cb61c9423583db0bea1fd2668c005120600143f580590b4e24e44ae88f5107e3344303888d12021f7c145801500320c143a88283117606cc49681ef049a0cac16d88ad05c234dc4794dad81760f6400b801502020b0206fc1690176005c00a84cb01be04044944cd1851606a460f893492bb01641458899800a0f6439788e48fd70164145800507b2239439785a712721fac4b486a500b20a2c47e88f5115624d43fa8e610d4a001436285f711191fd61cb883f1226001418282850f0602ec2b484ad0992242a3f5c6a500b20a2c00283d911ca248c48e800b0d9a1b5436986c7111a02144ac81430e5e23f447a88ab107e17e42fb83970fd61e4417f8161126a132463081b9050a25140648f5a8fd700143f545a7800a169c4b48d150daa1b4c363808512b20c6c3c887eb8b2e16c63aa88668b4f00143a8874b117623cc33d87ea82b32d9c4334059800a05644b48c85000a01644ae89068b4b00143a5895d11e505660ac831f1efa006c00b800500b2241c2528dc70da61e342d2894c82b3169c4a6405980b216c44b48159062e1e3c3c886d50da61c1c3fa808482b301642d889691b5a056400d80190be2) (ReplayFast.packedGroup 6 0x4ec0048b25016a22ec63984ff121623946fccdf91c193e8e5fc85b11f3a2f7c7d184fb09fe1cdc7d88fb50ee13e8e0028bf90b623e745ef8d7b1f561dc47db83e9094a36dc09d8b251f453ede7ce8fab0ee22fe42d88bdf11e213e47d88fb5894a3ece09d80b49f6310fc1c74faf8d2236dc7d6c38f09493eae4728bf90b6221d45ef870f1f4f00247d68fa697f300142d88f9d17be35ec24e843f071e2fe46298b251f463eac3b84bf9800a2f7c7ce849d0b620d84712890b094221d432d80b30276229c3b885d716ba23f47cf8bf911c93e7e26b872c9d8300142d8887517be01f4389800909061ebc2d98fa711c916c60028f9d17be01f46bd868b18121a542d888e51d8212047cf84a11f5e04d42e488f09f3f16c4713c8e509ee23c22d8c00500fa2f7c3408695083235ec6048f9d005200b42d88faf1f3e2e541c484f5094a389c09785289f5f001403e8bdf0d021a5420c8d7b18123e7403c8e25094204bc09d85290ee2389c3ce85a29f3f00144578f9d17be1a2c0048681117600ac01684cb0e5a23f44558faf094a1784305888d1c1a3e7c4854faf800a3e745ef85b11af6302409d87711f5b16bc47845b1800a3e745ef869500fa1a0420c88bb0a4216c27d3c0050ba63e745ef8d7b1f4e3eb45928687071e129424e8005005200b4264872b1f3a04ec059812f0ee21444292879d10ce1d4c45f4fad800a01f445d875510ce148421a84189f4f3e947d38fab9f1a22fc3ce88f09f4f0014014802d0992242c7ce8bdf0cb635ec59288ad1f4e128424e80b306c2229c26b8b6117fd3ea661e85d69f4f13d44784fa5800a174c3788f9d17be35ec3b88b4d1f47089434e8ddf070a127425284fd01692f7e5ef8f9d8aaa23c27cdc4fd02013e560028f9a97bf1db45ef8bf98f5e23c25efc00500f61dd41658bf905e624147ca8009005600b403e88e517be132c7ce84a506c21cb447b88fd187a22ac7cf890b1f42195c45d8ccd10ea0e244578e0d111a18344788f810dd53e8621884169f3f3d8c478421d843a09c27cec13b016a13e44784bdf89423e744568c41054a2f7a5fcc76d0eea0bcc4828f9500122dac2b488f11f021ebc2d788bf11ca3bfc7c48f991f3a2fe43c14f9d85b6027c45682a504f93e6e2728e249f2b3e544784f99860a240a7cbc6a50c193e562aa87b30ed93e4e33385d89f1300147c44f91826a0d326ebc2931bae1cba7c6c75111753e2e36b860c9f131a943578993111939060028e409f0b15d418487829f031e743b64f7d85c21d8a596c37306d62cb27bdc6c50c1108ce259844f096106c60d882330bf13dde06184b10292038a65bc4b1196e038a720c7b71c813dc606280e29edf18bc7b6c5010e7d3da62808e489ecf246c2494bd9815a2f627a3c6310e8d3cd636d81e885cf0b9c6ec4f338e0a17325ecc37117b23e1a773c79d0f213a4e16e819b04f139ce1e284c89cc315b42584e158eb635ba709c4f70f461d0a6e3c5211b3f119c3284d758dba16543cb4d618f2e1c243c84d4d899e1cc269fcd3f0df933ce1188cf299f7063413d4cf384560caa65bc169196d33463d08c469993134467e4c918a6212425f8c2dd04f62df6102832a96cf029c3f949698d8e1f224acc61b0c0d255625e83f292a31364398494d84920c824a2c28d1991250616f8e72927b1cc4615832c926315cc1ce84ae925b15a43c649298c3e1d12492c2e11e25226e05684d1113632d2491c6670ec524762688cb50ada33ea44cc0e50fbb1f74143480f8f7618bc3a347f58382181a2d3c1c10c1915c639883d999fe12ca186c2eb04a31f4c43041e197e209f20d5c85d050d056643f83ac81bf0cdc2e540bd85722df2055c83f050d02161d08dda80bb06cc14e805b98261cba00bc4e701a5002e11e826e800b001448187f5000a24946cf889911ea20fc02e81e1050a02ec02d89050016242c2648019002e25a202cc5a7003714b424840198f3e324200bc0050fea016c042400b8fea00141ec88e50016132c47884cf1dcd005635a85730f05002e002805b120a1fd4179800b0a5a0562005c00500b624141ec88e51b3e226447a883f03c20a14062892901762d9c4a08d6f001622bc4a68017002a060c2818100801700146cf889911ea20fc0f08285019602ac14188fd115635dc3fa80bd00b20024491891d0036002c00c836d06e20d8c4a885ef0be21a044ac8e0d12aa185443981af03561f3400187e90ff2094423686ab0df902ae00283d911ca367c44c88f717a202ac095812716ce250406f8945023f133c24840df9b3e226447b8bd100ba23d441f81e1050a02ac095812716ce037c05d8dc71299037e0028941114e047c24840ab9b3e226447b8c4116ce250418680af1261016e6cf889911ea20fc0f0828512021f7c47b8bd1129a38544a0805b0156353419680df1b5d048e19881230655016e00280590012367c44c88fd1aee23d441f805b03c2253470a8941050606a447b8c3d0fea006c00a80190ae21be437f824d04aa24b40f7880f12a217c430a8681111a1a9c4ac480f90fa15c600280590012006c00c865b0cd23db2055c00500b200241ec88e51b3e226447e8d7711ea20fc02d80ab00ba0784142894d1ac233443fa8923123a002c3e987e9101e22cc421893d1e96196c2b889690f3a35d22b8c05d129a24f400283d911ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4a7edc20906553f663ce87709fa7196c37a877505b60caa775c72d1dab2d2c2ed4df989a637e2753c6650bb1397603a807300ee14c44ed85811c89354e2698d529b330b6c13c4d7f838a07ba6b9c4cb09ee140442089cf1a0b272c1d08371095e175c670cc3d11412ea6275859e9083274c2c38eea8fb31a9436b86fb0cbe279a208c09f01ae04021fdcd7f13c60fec26784d3139e272c20887d91fb910463098ba887f7270c6bf89e31082338430789eb0c2a26ec68280bb07f6272c4b580930122021c49080c50196032414e89b70e6a040447b88f5013e31044898c311ae636647668931061610426ccc8411afe278c670861513760a7439a88f717a2341405d8091012603144db8101013e3b542968d990922273a6b9c29d1ae50c2e18586b70f0535ce03a807300ee3a9c74f4931986224c2670cd0507f6272c6bf89df0fb23f6c47b8c3d17a23382420c3fb139635fc68280bb1ae61cc447b8bd1187a21044ef87d919c333844e789df00ea01cc03b80570ea61d2c3a88e4513e6279c24e8361071e175c1ad865b0a52195c167877499c302ec049809106e2124c04f810119c226da420cd971082357e3408cee9083341405d8d730e6223dc6208bd100ea01cc03b85e90bd60d840c78e9f1abe273c4208ec9014612826afc0930122124c04f80ad1abd35ce04980911cb9341603a807300ee1cb447a8c310962398476a8e451fc2276a1fdcd7f07f61f6476a8fdb11ea30c42588d7f13c60fec6b98fdb11ee310431089bb0126024405d8fd305160acc6824fd38176278c31089bb13be024c0488ce1136e040404f807500e601dc6c18e9e9ae735fc1fd87d91daa12a404b809107f20e5c6b98c6b0e613b5604b80930ad217244ed4d7381260244039828b195a3f621fdcd7f13c6025c04980910c262ea41fc83fb139e0e5c1b08ed511421fec5e888ff09261cc404f828b195a35ca76ac0970126024425784b30ad202ec4ed85c90a5a123c5e888f70e62397614581071ab935fe4b580970122021c4908fe31fa623dc47e88f517a222ac4898c311daa3f7c7ea89cb1afe273c78884af072e0e9c1d4876907f20d843168625092626ec4f58e9d0d5e1e0c0a68e5c9fab30c46584d7f8be612a46bf8625071227ac3b486af1f913b563bc84a9012e024c0398077099e134c4e789db13963f544ef8ed50b46028c2e44fe393b601cc03a80770ada39140498569012e17247f0c5451b2d3f7e4ef89db1fab3f542cf4fdd899e134c4e789cb093a0dec6bd4fdb8952024c04880730e5e1cb414584d71fb326dc7ebc0d7020d3f567e9872b1faa365a1e5c3f907960fea7eac8f5122623f445588f7187a3f5c4e38097012602446c487b30b9227ac2b486af1bc231443c1839707421da418289cb06c20fe42ed818d1fa93f5e3db8d969fab23d448988fd115617cc2e9896b012e024c0438d890f6617244f586390ad21abc6f08c51038e1e0c7c283a9060e01c441881ba9fa701d403980770e5e276c2cf874b13e61edc4e382a51d3d3f4634183810ca211941af4fcf84d61c827e6c77f0af133ae26c8cea91cf1f544734fcb863a1b7c3cb4fc9970217da7e3c4d119693f1612a872f17761bea7e1c4d51aa53f0632e8cb29f7f139424e4fbd888204fc0324fbb9f72156c64d8c5305ea1dba7dcc7710eda0bdc6294fb788fa13d42e34faf8c36332e0df86068ce319c46654fab86361e427d3c6e306321e3a7d2c9c3000e240a7d1c16301a53e7623e87bf0ba13dd600980110bbd3dae3978b4b19993d7e7b585249eb326dc00388a69eaf0a341414f4d87d232325fcc79d17f13c9e1298b2885cf066c1734ef7882a35ea760c355095d00160028f569d1b00147ac4e6f800a3bda723c0051e4d30260028c089c5700147af4781800a1e02713c0051c8d231e00288c6867f001419f4ddd800a3772712c0051d1931fe0028c7e9bab00147374c93800a324a03dc00500f532560028c949ba700147154079800a01e2014c005005101f6002807c805700140154ced800a3892016c0050059264e0028992994f00146ea469b800a1a6a64dc0051ba505c60028170991f001464d4c83800a323a629c00518a530060028c00990300146404965800a25925f0c00517c1308e0028c82968300145a041f9800a07e25a7c005169d01960028064900300144004b25800a2c925a6c0051699064e4b5808712420ad44e189c7019624d413d87f9162e000c0c98b3a93af167c47b8bd1099e140c4db8cb50a5a308a4b0cbd1092214b4620896113ae276c5fcc097012633b24b0c52d19222fe44f9405580ae015402989610ad2329c26589b71ab715946714c23815a329c39988f718822fe6611827c97bf04fc09982d88e2b0a3c7a647139eea12422d8c005005a009c6bd8bdf0cb63e742d8887517f2132c7d1871509f6239471380090e5a23dc61e8d5b094a0fd46db87130ee1389e00285b110ea00b47d18bf90e2a13ec47284cb17be196c0138fa50e5a23dc61e8d5b07ea10ec760471597f2389c0028f9d1f561dc45ef85b100563e8c43a8bf90996196c03d80270e5a23dc61e85d9031e3e9c02f88ad1a4e21cc0f781f10e2a0d0c1384fa7800a2fe47ce8fab0ee216c443a8bdf1af6314c7d34fab800a3e745ef85b11f621294457802b005a3e8c305888d17f2132c0148d7b1f5e) (q (ReplayFast.packedGroup 6 0x15a446788d5115617345e887fb11fa14b42598733092202ec145809f01fd10b602a89f3012e02546a48726817f26dc05f84d10d7610b465789ee885b22c44fb842d017e26dc268805513e6025c04988970b9a15a472e8d028d7710b447b88f90ad2025c04985cd0a5a02fc5e889b709a21aea47cc8f5186202fc4db84d119c522c602a8d9691170a5c05682e103c2100a410c7d5117a15e23ffc0c30aea12c23f0c4531d2910b64db805513e61d2c4fb87ab0f46271c21689ee8bf71ffc7e6453d85fe369a05fc05513e6274c05f89ef1b3a2ea205fc9b700aa27cc03a807300ee357405f874b13ee1eac4e389251d3d143e02888bc885b26fc1fdc2e11e2502fe02a89f31082350202bc44908a61be202ac097012623e402a87af0f661e744f783fb13ee15a42e4805713a613b427089b7139e02fc4ef8d5f085a1dd205fc0550f661ebc4f787b7138e1e7404988f9012e0fec2b485c90996015c4e984ed136e343c47b8c3d09d2272c27089cf017e33bc216c2db1d7d02fe32d8cb280af024c47c809700aa1ebc4f7879d0f660fec2b485c9099627dc4f5807500e601dc2b68e451042277c39688f7187a328c05f89cf09f2148420a8056817f015404988f9012e1ebc4f7879d0f660fec2b485c9099601cc03a807713ee27ac39689010fbe23dc5e885730aea1edc4e380bf19de0b6c74f82a5085a03643bf8fe0885b01543d789ef00ee01d403980bf19de3a7c16d8f13136d02fe02a87af13de1edc4e3809311f2025c3ce87b307f615a42e489f700e601d403b856d1c8a20844ef865b017e140c4db82b109961cb447a883f1386100e1828b5a817f27bc265872d11ee30f465989ca8153105429040558b3e132c77b87e113de01544fb80a9195a26dc28184f91396273c396865b11ee30f46598d5f13bd02a63f089ef1dee196c2cf84cb017e277c05489d309c213a44e789cb0e660ffe47b8c3d196502fe02a89f71abe3bda054c9bf0fc227bc4ef8097012623e42e6805500ee01cc25485a30ee20b6c28989f71dee15a42cf84cb07fe02fc4e784f909ea26dc4e5873311ee23f4620827b1e5630c42658ecd0cb61d644b589210bf606540cd86430cf6000c4f5888b1262100c13e88b1139e021c490809f015212943f6853d06c23c321ffc4cb11ea1cc205fc7e113de167c2658733012e024c47c85cd0ad2167c2658c3109621dc416d8ef70cb623dc61e8cb311fe30cc47b8c4117a2132c4b580871242272c28189b7017e02b465a849304f224e41b58b2d03321f3c09287e5006e03a202ac8f90ee2210447c8097012617343f089ef1dee196c2cf850f00aa33044ef856909961ccc47b88f5187a20fc61884af072e0ffc2fd85d887ff3e0c36b860d035232f202ac84111f21f844f78097012617342b4859f0996015427c89b7032732b46ad40559dee1a044f3868b13d61f844f7884100e601d403b88f917f2391404b80930b9a196c2b4859f0996273c02a85031396064c3fd88ff19a5064e78884af1d9a33041ce80bb05b6024c048807500e601dc39988f711fa23d44808c411aee20fc3ef8e9f12c2027c05380af01fe0ffc0c989bb05e6271c12a89d687ff23dc5e888fd1b660ffc297836d0859275e699832a8a1f3bdc42088f90fc227bc04b80930b9a15a42cf89e30a1e277c345868113d6279c3538d531396140c02ac055137d143e3f089ef13c6210447c8097012617342b4859f0996143c27c84f5136e272c65685651961143e4f1884111f23bdc32d8097012617342b4859f0996273c28785031a09143e4e787e113de210447c8097012617342c3859f099626dc2878cad0e66275c4df47e19dee196c04b809311f217342b4859f099613ac27b85010a0a274c4e589b71a1a1dc43f089e3196222944558c871ae6277a643c3a1190e1a044f58d3b13cd1f8616d89cf1396196c03a807300ee3a7c05687e11022277a3f0c9cf00ee01d40398e9f13a618443a0828b0fc217bc1b08f508fc3273c03b807500e63a7c05689d3031e09e43f088469a1b167c27b89cf09d6274c28289b70a02272c77b865b012e024c47c85cd0ad2132c68689df06e2175c3f088c09a1b27dc4e589d300ea01dc643868113d61bac4f386a91f5a3f0c4f18e4f0c0e0f0c3a083590bde075c6864fad8c223f0c4f14ef791f21db275fcf13137d33be47c877480af024c47c80970b92015c27a8ebf1f59208604988f9012e0fec2b485c91042273c27c85211dee148402980771b7202d4252482187f61edc4fb89eb19de024c47c80970ad2172426589c713ee3aa416d89c305320c1439788f711ea2404620883f0fbe0cac196825304aa052414c82db0ba601d40398077183e3a7c67d8f131bb225044104fe192d6021c195832d1b5e093c7564d21903605ba1fdc7b7138e27dc69083fa91f3151405143fb93ee0fec4ef87b7138e23e403a807300ee1d443c189e70ea61a943408e451dee19426c4c83f16b50fee3db89c713d60fec26585af0e5a23dc47e88f5187a220c489883f1862270c14c830506161e0c35a8285183e02ec6c489b7018a274c27484e11396273c264837119660e5c37983da9b13132c4b58087124213b428184f913a6272c4e780cb01923b347ee8b17031a1f3a1fdcd89012e024c03a807300ee17241fd89d30afa3f7e3a98e449fbb0dc47754f138556) (ReplayFast.packedGroup 6 0x328e029879119461e3266cc0531c8d335654c85311575334e22a842f0905333e64e852b0a4204cc21e8566998b03442614cc18b3232f636e878c996f1b7c3c74cb584921ba2657c0c5015a13441488b5b10aa216c5e88c330ff612442968cb683c307845ad4cad80a6001c4794cab87ee0fe421b8392994705845874ca1807207ca643c24718eb014c6ea432789aa0c9a201c29708051b9e029812f00c91b9637280830dcd31c61508e20965b00445964327852a0c9a637c0251eb510162028fd0989313647ee4c458552336261cc29119cd2fe64a98e5e97530a846d84b458da23eba4fbc4e11dc901d622e807493e7014c003888c93df014c003890493d731d44f3c053000e264a4f1c0531891277e0d185f08ffb1ff444e49db838a07ca4e9c2e1139f0a3413d49cb9b7214824e3c2a505c237624e1c2150ca526fe056829104f926ee31589b789fe265e15d874492d70c147ab41ab8356235a4b0c6110e890bb63d28e4284a30944176492d988a0fca492cb5d18dd24865e8848e8e2b199c38a48e78d8e1ea468a48b18d66095a420c2f30eed1f660c685d88ec3239c36146bb8cba336a2cfc6cd18e1158e214830c8a7b0a1c61c81d0878b0abc39740a38cd61fa204bc295012b06cc2fc809391ae217460f4087968a194a03bc857183d01d61ae83c480e719ec3b6405380a6276a02ac6b70df9014e04a805513e6024c0518097010e273c02989cb09ea172403a807300ee1aea208c65b0421064e092832c80a7021c4e7859f09f226dc0c985af108222c44fb87a313de33542b184d30e5a23d441f88fd115623dc61e84110146014c29e8d7b016a1e5c2528b8907061f644f1459f916227dc0c987a70146025c04985c90b3e1e143b048f985c209f22cfc0551989104602a89f31a8e10440c9805513e61e9c6a044118d4a210419181930b3e27dc3d189ef0ac6134c39688f7188210422b1c087139e274c2708562882301544f983230146021c4e7807500e601dc4e18e9f160a35ec17084111d9609f22cfc6a50326028c04389cf00aa1de43e184f70b3d21060c9805513e6271c3d58d408ec3279c0518087139e01542cfc49d1af610461c18996865f1bb43294193810e273c2cf84e113a613dc4f784f9136e025c04980a30b9a15a426581928147021c4e78541014502fe1498e9e812b22c44fb408780aa27cc0438d40812314dc1b6848e810f02fc06c805513e6025c04980950f4e1eac3d189eb138e27bc42088f9012214b429c85310a6e39742e4872d11ee23f447a8901187a35dc41f8c310fbe10444f180871e2212cc1198397065e05440a4896b04aa26ec3b0860b0c1a18543eccd6b13bd1d860d489c305320a22197c77900aa27cc49685790fb222dc3cb82ff065d021e20889e3012a210402a89f3017e23e43d189ef0f4e27ac04980910a5a025c72e85c90a06272c39689010fbe23d461888f7187a14c429b85390f56271c3bc80d9010e24843b086a50fc21e5c17f8925125a0cbc45b8579095e0e5c30289610fa6207c0b7896b99aa0cc24b0c2e30cde32cc19589df055e18544dd432f80aa27cc043892110361fa40b782e3065d24b64b580871242225e1278f268ec310444f18095108201544f980bf11f21e8c4f787a713d6024c048852d012e39742e4850313961cb448087df11ea30c447e88831aee14c429b85390f56271c3bc80d9010e24843b487e90fda1f4c45b87e7103e225c257839d0ec2249606589c28ec301544f9896b010e05bc421824f0fb21bec3cb876105fe0cba44bc14f095a15e423683e11e8a00ca3b4c66f04a61bea208c095108201544f980bf11f21e8c4f787a713d6024c048852d012e39742e4850313961cb447a8c3111fa22ac2988779074232c4259814f0bee25ac04387e10d662082048c095017e23e442087a313de1eac4e38769138612a4049809100e60a642088caa8ed302fc47c8897012a21043d189ef0f56271c3d389eb01b201544f98087124216bc28189cb0e9a0db41b8872d13ce277c47b88f512022f4441f8c310fbe12443b489e30dae1e5c17f89c3053236bc49289bb04aa0cac19882e105c61fb43e98807103e02c40b781491d39249603a807300ee18543038e9f03523d5a47cc9d309da158a44bc841012a1e8c4f787ab138e123c5e888f71a45210604a87a313de132c26785628ed302543d189ef017e0d844208563099e1da43964563812e024c4e985630b0e17223b4c8f5186223dc5e880930122133c3b484910966027c05d8100908302543d189ef017e021c49084cb09da140c39689d3139623dc47e88f507420d8c5e888ab186212bc2598491029e02645ce85fd0f96270a04ac0bf01b201544f9896b010e24842cf88410996141428189ef1396225c04a89eb0e9a35c439689e706c623dc47e88f517a2220c4558c31092223e44f183a1196212cc0a78099138624b435285ff18c206cc3e587cd08da1f8c75148f980aa27cc03a807300ee1b5c3c686bb8b0210b63a78e44812b225c05f859f0a0a27bc28189cb099610b404a89e30c1e186c4ef89bb06e2123c5e888f7199d025644b80bf0b3e140c4e584cb00aa27cc35d8094912f01544f98097012614b472e85cc812b025404b87250cb632844ef86791a8d1aee05f859f0a06272c42083a10a0a27bc2658097012602443528d510bee))) (q (ReplayFast.packedGroup 6 0x333457d50c3954a3f4455b50c19516136454f50bf87ce10dc1ca50bd9fa22a7a85dca7305c2290285cc2e11b8542de5488af315d62adc57c8a1514ca42d60628d80a1672a445798aeb156e37e457c50b184aa29ca4d5c9ab15c22bcc32e8af8a15f3ff439750ad95fe42ae5718af514fe2bec53382991ed542a63a88ada943f2a7c5298a6b15422a7450f86a9012d429e83d9076a14b28c41e28a7ea14709241208652a14338e4397509f94622bfc52682a914622bb457f8feb14cd42763df8724a0ab4154553509ba1122bfa585cb0b15a542665218a3b148a383451b50979ece1cb284ac105020e04d405c50938d4e0172848c3e9211f0f9425f508d8bae2b2a845ca45033228a283ac74b20e942263a88af0a10f1e9c2e350859c761cd2841cc451499420657089ad13e22bac5178a6510be292a83fc9f5136228c45718aed149a1c54533507d95ce0e84546507b8e961d3457a4a2b94562b7457b8c45148d41e63ba876d05e61f1a83bcb0120eb1d4457950739c3e2a9a838cd69143d41be5568ab3199a2ac2836caab15321344504506b90aa23dc3968a63142623ec55a5067a0ce2922834caf914fa2bcc57082a51ed5419e5198a47148a29045828f6aa0cb1f2c141506380ca10346e95061848a0c8282fc15b01ad41765758531157d416e0cc82a103a141663df8d52a0af2efc3975055899e3bee56b857d157125963db8efb12c9414e2c4858520413c663df8f18a0a310dc21e85d0a09f199c66d4f5f9ebe36e429443d3894a127404f84cb07a609f2826c54b1c4a1db43408c09026204ec825cf5f0a5236e425250498232149263bc47d18ed411e27a9038802f0f042648017097d12ee1df84bb19d9411630686050c2a0702821c4bf09860f040688cd8a0832194188503f9c721cd281ec6150c0d395e1578e56a07702b44fe50398c2638825d8cd690cba3d02271c4e31761061e0c3834ea06f128c4cf80b4a06b16bc2d4849c876f18841db50338b16125a818c007077640321dbc6e1076d25663668958a05f1054328502d85c20cb2815cc870c1540a61df860ca04f12042e8502597c21dda811c16508ce0924810c007117d407e36d86d919b14076393871f043e09b2413c8270fd9406e60781d2a0330efc0165017800e242a80ac7c90f2109c60f981f1043609c2809c061026a12042e45011843609ba807c4f91dee1282806ce370991402e1da84c68b8700fc08280ff0b86142208ac5830229402615a81830205401e22087b1200e0d341a481390572019410c82d91bfe054c2a2811aa00f110410f806517be08dc137867b0401401615b83490696099409c80649dc336cc77043d9899e0f647e850038e361c3c11350018a4a148408b840d00c9310e621827a99ef1eec67b4fd98aaa3f627ffc79d18393ff67fe89ff053227f27fec2b1053e293a79ec5d11e7a171a7fdc4fb0c5e33c27fcc7bd0e853fde2aa8f809feb1b8c3c74ff385e20bbc0324ff18c2627aa7f7c2f71fdb0bd40324fdb8ee21db417b8c089f7b1e6c7dc4fbb8f663eea5bec20f1fb5082e1058b7c80a7014c7de4fbb80a63eea7dcc0531f71006602980189c83014c720400580a60012746c0531d1939be0298e6e9813014c6044e2b80a638aa3c0c0530f01389e0298e26918f014c463433f80a60cfa6eec0531bb938960298e2498ff014c63f4c9380a6324a6e9c0531ba5001e02980069c6f014c71b4ca780a6329a34dc0530d35326e0298c9a82e3014c0b84db780a636da647c053191d320e0298c8298a7014c6294c0180a63002640c05319012596029896497c3014c5f04c2380a6308a5a0c05316812d560298b5483f3014c0fc403b80a600ea01ec05300792c3e0298b0e80cb014c032480180a62002592c05316492d360298b4c9fd706cc593872e9fd309ec13f85db024e10a43f64fe783361764107827a876f0edc3044fe5958e3f8e3a98b009fc3014c63a8007005a18227eec0530a9a15240324fd1899e1cb26acc4d31ab13f3611081a69f870a8c7954dc180a637027d7c0530b2a165c6e04fad80a6329c34f4f8389b21cb27aecafb060a29e221cc5cb0b9e10e42404f5b80a6161c60e878d063e2c3c25f4f3380a62c94329452780a60bdc17a82c900ca2d0420685268e071c0c7994f4780a6001c4394dbf9b7e176a42fc28f036606642ed88c111962e0441f883d10a217e42fe8283050e06c40e7827b04fe11440a68207064a049c421885e9e4f182c3028f0d848e070277bc0530aa6155c0324ecb8a9214a275fc3050f053a8e74a8b011d3b1d3c5644e958e961d4c5634e5f95f239763a58afa9c8f0a646b34e2180a60e2474c85e90bde267c220822300c9375615b87bb1e8d36061d084d51c1a360425a4db188ba0d7420b411580a610340328547022a14926d3c61f0c0d367637187969af705946bd4d9789b20dc41ed4d7b82ba1492650c633194135ce3a58a4a9ad70a7c5194d5f836606dc0ce4d5d85c6094c195419392021f7c47b890905ca064c3b14d5b8fd224d44214d538306173a6a4c6d30f19351e31987289a8300e41f94d3382ca17322dac0530b6a06040b887249a4713ac25f4d1586e22f52687c46313c5343635c80969a0b014c317847d0a02203c2e382b9056e00ec7ae83f906b2322a681c37119df0e845ea4ce788661062671c05f0acd) (q (ReplayFast.packedGroup 6 0x281650284d314012c165828b0d1465423e57a874d16013b1e1f483e70b8d38c652d8e310bad372e768838f087a1482645c19914952c562a58c8a8e4b098c392433d8b2a165c87d42d18a82322a163ca9115d62bf455b83a11ffa372a0f3c2c7087a079c19e835b162a3b1c89f85e50706440c847805f05a2001c1908e07229e159a8a5d14b0d5e1aa4572514b95ce1ae457742d184760b4289fc33d162a3b1c1ad82c7227e152c8a5513f867a2c54763835b03ce0b1c21e83950c6a440c847913f214d45162bf8468a27f381c17a8321034a4512847cb41214d0cf60f382c7087a0b1419e908f0bca18443158ec51fba44c4899508f858e10f489a8392867b0b1c21e81e7058a0cf42f2862b1d8a3f748988f8ca0e73ce489f84c4867b0b1c21e81e7058a0e4c1c7854b1fba18d4853831d062e09cc0d282d0858b188c317838e83cf0b1c21e908f06b60d6458a8ec703ce17941be82c51682151417a8e25228a001c8398487067a41ac3c38468a0e7423c58a8ec703ce179416382c516820bd48a28c23198e0c82162d08f03ce0e0c2f28b151d8e0d6c163843d20e6151c03282d3058a14ac8a2857f000d453e2bf8daaa28b090411d8226a20741ac6d550738ace045c8a2852a97bb14ac099856683cf423c58a8ec706b20d6c163843d03ce2f742a0854b06f6121c31b9151214d33363a58ad4962b0d6c32b90a3162a0b54295816522052f76163843d072a0fa485f81e7211e0d641ad852d06c23b1c8a78b410a8a0bd48398639199a1b948ab8b0322a62f740755157a2aa0c4c003858f08d145565a082f50a8a454e3e3876e999b0c74003859508d21e1c3b748c991922f7454d8aa1199a2a7a839d15122a62c0c8398bdd919241bc5ee911115e2333457b5153a23e12fa8a8c31d000e16543708468a29f423c763835b229745146d551478e9a2bba8a2d0a720d70c742ca800683cf423c1ad82c7228e3f745cb908f228e0dec1638fdd0a96126424d854d0a820d641ad83611d8e079c853445994b60a4c52041e785fe0c7418b9107228a001c0c48b0b01ae1c7438c8459189a14ac31e82d50592089c0c781e7020241ac56a8eeb14e6271c5205147a11e0d6c163914716822e5c8a382c71682151421e83950c66186485f908f06b20d6c1b08ec718460bd48a28321048208ec113818f22962bfc8a6caf1145a2ba4686ca631a1a29ea8a5cad72152176c5ae88fd21ba0f145125147a11e0d6c8a38daaa29311a40035147a11e0d6c1ac90bf228a059485390a3162a1b240035145863a0c7c00385950da611a28a1cae315f6353c58051418c4e18cc1c7513f8b1e3362763c1651d8d3fae7f58ae4a27b2bc489dc74d15f944e62c89107161e1e3289bcab71496299447d8a14a11f0b1c84791358a8223c260ac5950dba3052834c9ab20d21cbc3a688f71f522b6a898c317063a09cc16851078b2212fa847c2c7087a322c64685e50c26189484791070a8e01948989133a14607f4329865708261bb2898c545214d441e8838c8aa25b44444835107a25a428c89291070826195c897c2d50a55441e8519106a25b429c5a082f51c4a0cf63e3833d05a144ae5a082f51c49423e1638c8b191a189431685e5211e0c7418b8273087a449c2a382d100c944a63a68af085a30b441628226a24f0d842969126a11f164484751279606445688a8ad29fd728a47f58a5ea24b146432884670dd93d3624c8f4ca1a332e430a86d721a2169a891c29d1fd5423e6468f4d211d44862a38064a23f05942c789e3000e0924306511d8e9a291284cd099148d446e26e84cf140944665a3848ea22b35bc54c4d538f56354a888c4cf1add440e2338006a1b338ec1568a7aa0471eec78b4ec7810205746dc852a97bb2a6c6b78ade919323245ae8bdd11fa1cb42478aa2866f173c19b8742858f436476382c720460e0c881910ea20f1bb48855103a222441a163cea905ea0bdc16380650862195a811cec72206408c1be910ea04744540b290d92146440c872865108ce408c88bc74b1959445688190d9222702a48875103a1b2440c888c78b22170b443295103863e0c5c86c8ec72146179417f80a90a4201f4015802d120a240c20690e51f163b1431689f31b8221cc880c2991fd53b1e880877505ea0bdc1648ec700c94406885910321b244041bd910f990a22fa880ced12201442e6bd9107221643fe2ca90fea21b1c5474f510ba1464362884d07f15f5441e1698524a20b0a643975103a1b23274880c65705aa14a287fc00721fb160447850fb800e23c287ccaff21ef1d2c57e506b95be29242ed8c3d20d53e367c688bea1eb2bfc879d0d50e5d43c657a8a9315f62bb46fc8ab8a1df132425f84f31e5d43b639790eb85262962874c6eb13cd439e26984cf15013a3e8708aa686733a3c52640df8672037a872c43106b60e32871ccd9179a1322870ca93099a2ae2493caf515262bec55c8aed07421a9c6a8483b9076249a85aca9f152a294c5408a9d140642d455050df94da29a453a8e0d14f143763a88a76a1b7435c29050d985a63d7a86bcdb906b601f286aca6705262932869ccef15d943461f290cf86b20f0a866ca8914b62b6c56c8aad216a282a638c2e118e1432e1f3843708fd432630f85a69c1f2d2c70750c783662cda586cb0d14c60a3453d4b0d960a2c32862cae315ea) (ReplayFast.packedGroup 6 0x14b40fe8b4115ae1d2c86fd17f15f912e61bc8273166607f47ee437984e614b41b08f4d0972152c48388e519da4444485427384e60d6c1bc90c196ea1dd22c9c58f0b26001a839c4e520e5423623386eaa0c715fc2c1800686f30de40f24fed95aa3e363a68ace9e13437c53b4e698ea22b3a284caa11566298461c8a1086f309cc1ad892503ce14241bc4e0f83f618ec16681a5044e08f47344927951628a45588a45153e283c4938bd89b8f3fcc8318064998716542cb878f0daa001a493c4cd09a22802284c849214d0de6139835b06f214821bfc77506fe3fb21bcc27306b614a4166877504e60d6c4928529022e3abc1ac8dc70b2a16442c08007124e0de4846837b0c6e4564320437984e60d6c2948117124a371c2c885811d5e165400390cb124e0d640f383610e4a1b547b283790c32186c30681a9047e417c6618509159600fc58580b9020243647078afd151e2a8c5168a491e1229ea707c7d1159d330e30d8c0306b614a408b837f00ca0b3465c47d18e5a23dc47a8c3d107e466c5568a5b0fa2282a65cc1a520050de6493856906c2330c8c5818f19720de47078ad49cef23d461891029c1f2c0c5658ad30e5a383c73b4cb999720192661c9270daa0dec1bf863d1f1a0192555c74d1985249e1ac85e506fa0e0403281fb124e2aac37182cd0c1a08e4113492783f61794493506383f645e27c6c259059a076a747ca63060a29ea543c4d9150d39de5458a9f156239dc67f8fd09cef2b9455890c11961076e0fd81db044d39a611c860c9b8f09cc1ad8925214d32e60fd892784ba0b3411349259d5e371c8b4800688bf3a3c493427384e63e321c8c7a11ba10bc652f8ab11872283a139ccb916d6079c1788cb904e6249473b839104e6117c768861d21c50e461398611232d0bc665c82730c4618bc76883910a520b3c32a8709000a0bc265cc77503ce09cc8878925909223c2386c71510e50bc613986230c5e3b44479807d00f63abc162806300c2418a139ce69197209cc17890fd04e61dd425c42f19cd224941789141086239da178c9251cd21c34178519d9bae240a178c3611cee10c47f7910f0d8e194c76a81fd05e20192492ce69124a4504030806308623abc3ba807b11e601f4831d06322c124963868e6903ce1dd41b0910f0d8e3b543d4878e8e1b09cc7348cb90e1a189c49290fda1fa465e6e390e385960cbe03d832e924b3aa425c470d9cd21c3475484b904e51c36734870d124a39dc2188fef221d39de29482cf0cad24963638e768e1b09cc65c863f070e3fbc25cd0fd221d09ce73483610a4214948ce843108260464139870d228222b4472807b097224946a7470d84e639a480081fd197218e45b58653034a1c341134ed591ca22b443a8873232a066476a42739cd240040fe8525023214842098cb90bca194c35282730c5a2dac113826504b2438c472888d115e2c144858bc10e5d1bb64558b8884e739a480081fd0ca61794290841319722dac113870d047a1bb413987eb11e1465671d872e8e4b1b543d48724a27f297c1828a769cd3436c45d90fd232932e67c68cb91cd2186430d913e9cd332e473491970c4216c41c8519da0023b2e17a87749cd33e3465c8e690c420e44768838f1d96434616b86569cd332e41b088e5115a0024439887511e60aa4734872e99733e3479a90d10c26185401f860f19724674754876d20f20bcc16d82f505ee0afc80080650ad216bc2db857d0b060e2c74f8fa5202e3f5c4838c39114d46767c68f35221e43460f386d71c0a43428cdceeb0bae1994645519995e22b6c5228a2914be06646eb519786c22394456887510e6455e0cc82a9124a176a7c6c1e722ae3e328cac751117d455e87e9156a32727d44d88ae31462293442f8a66864f2bb45188a931572299c53f8327142d076e0ed824a9917322c5174905801221cc45d890523231a945d84e698cce39a447b518f80f601f403c90e89ebb3d74530518d94ea0c1452e4aab95a62b3c5558ad1159a37e454350cda19a2b7235ccafd16022bac55b8af315221ae4396518b95962c0c7758ad2a31304642c18522a10f160484350638d8e418a8c3c07d230b19448b486eca2e745cc5314d0b8106342a8c1cccd15ad46065758af9145e29f453280978d5e025a69ed1691b8e34f2424c7a3109145fe5529111156d3c862be85208e3b1c741a746b98d722f02502ca051e42135c541517d824a0cca849cafb15fe2bd45768a312126299a8bdc0b30941403e059900e9b8f104c6e3517984b6089a6cfc4131b3d45de52682a514fd45d6209857f0a41446e01e82c103d5330e5588cfd141d082637e82090df1282654c8a3f19862822501ca03156a2a8c2688a129407446c54a84d7140545ce5288a6114ba297c6fc8a5497830e845e0517191fa22ac5c94f9182763e428b7c0ad212d37fe1a4834d056a37fa413c827033945b684b81291add42c68588a26971f2e3c397516b8ea2297a8b4c6510486195a8b3c293055627f28b2cb050e5d458e65691618e9640828afca5b14820a4c13e4d4f995a21d46a78008a2bb2a945258cc31429456e03f86eca2b31b8c0df860ca2af1e5c8a78520a11b26ac1b08c9d0a421604846515384be0d228a8cb0d20cd42365818ad30e5a23dc61e908ca29f11846dc513f9da218f43628650a2072adc5758cb11521)))) (q (q (ReplayFast.packedGroup 6 0xfa430c84bf16062322193c27304b22d0417a854b0a8a15440ed81dd087a14b41b085e50c1e184c30a8e2521ca0e343e3852b06b202e416b822706860c9c581905f0b862b4c81f88f717a22822193c4bf0996445212cc27304b20c9c1ad9134864f09641398dff1fb909660998273087a3c040ee852d06c232741ca83e9097e333c86f854700ca2e5c3a5908e826709cc55581db0c260774139843d0a5a0d84872838d06b214ac099856700ca14ac5cb81191b8e12fc2768d9083b707740f383e503b62d0c0ee86b904e610f4193839503b642443e883e50a8a26bc31a8c9d0a5615445a0875907d60fa4296836105ea2e5c08c876f0312417c39c81070971076e35c8327193a09cc21e81dd07ca2d042a2839507d23c0429681e706c2076c8838b03172e358446441db8d720c9c64e8273087a0e4c0ee83e50a562d0485f8f0103ce0bd45cb811907ce18e43728469000e09640ed43e78d720c9c64e8273087a0e4c0ee83e50a5604645a082f5072a42fc78086330ede1c2464a8cb887cb1ae419381dd03ce0f9c1f28849199d0f9e0f38273087a1ae4193839303ba333c78083e5090e151c0328c9d0a560e541f490bf0a5a0d8408c8b9707ce2f746a98a0311912f7686f912920ce454483443e79b3e1e9c3ca800687cb09cc21e86b9064e0774667854700ca32746ff43278d720774139843d03ce0c9c1f2862910921e44872879917b90f961f282730a8a07921f2c3270d72077413983611daa0fa41f283e706fa441c7a68c151f9614b47c64f4d8a5a371a76ac3270d720774139843d0a5a079c1b090e5071a0d64295813300ca159c5cb84871b8d38c63a68ab09b8f437c3a68bd797ae2ac2243cc1d0b76441a193c5e50d720774139843d090e18ac3148ec5007e43941ac852b026604640328b97214e15144d782f50312389439b873921de3f5c7348326890f38c42f286b903ba09cc21e852d03ce3b545a085510a8a0bd471287c71b8e121c1f283e706fa330c372900306fa0d848488f8c890f43941c68487172e0d64372852b08d204640034ed58d720774139843d0a5a079c1b08ed500ca045c5ef852b21ae105420981ff1e9a33b47c6500388d2147463f4ed583ce09cc7188ed506fa330c8534f8d80f2370489690169dab1ae48728dfe9c6307740f38d610bca1ae40ee8273087a1894872838d06b214ac099811900ca38c417a8e250e321c2464a90029c631ae4139843d0c4a43940ee852b026601946ffcb97214d2f5e5789111153d1c3623b91448d731ae40ee8273087a2f5c7808f391bfe079c3cb86a51ac2152c1b08e3106f618d44568903210221d4004888d003a21143864e3186c23b4429590d1135638c43a68ab715222bac6778ae09c632b6c5458ae519de2ac26ffc2730a82152c8c14ded972e3f7235cc2730a821ae46f6863706f623c26cfc6d30f261c6423446b98d7209cc2a0854b03ba10f40f383831bda367c2a0854b1fba07f45cb851d03be40526f6c1e70d7207746b046b984e6152c0f386b91bda18dc1bd90a719863f726f6c6b904e615042a58fdd03ce0e0c6618d9f91761d3456a4cc3972e07f428e841321c60b6235cc2730932077421e86b917ae3c0425f4c9583f645225a8c02d0052131a35cc2730a9615047ee8b5106f62c2c35c835b172d2d465a8827317ae10f41b091411da931fe86b852a96a309cc2a58bd70a823f740ee81e718fe0d6c1bd852b0c7a2c2c5a886b9a11e1d2c35c4b5184d22ccc5a882171bfd31fe5eb82730a82153421e9141034a371c03e807921f52f5e1398aab870644d250fc6110c3a0e523e8c6230c5e0e521bcc2170cad07760ee857d03c9077e7f982d883bb077c0f381dd10920792162c74d14ed077e16281dd04e610f4296836103be2d042a885450a96342c1bc839507d20fac31a861d224a1f424d7c7b118fd1f463ac82f51c0e1dbc05c89af0e72041425cd06d159a464c8548a1f0ea2422c5eb437984e6077c2a582c503ba18442b486290a8a342c8928e6908bd077e16281dd04e610f40f383790972342c0ef83950ace187402f912504022f7a0efc4b91a1609cc21e83791e020b140ee87d103be423486441df897209cc7ee81df19291f4625c82731fba0b146f68fed04e614640fe865489730de4139851905a21f448314379858a077413985190c220de46f68651214d0de60ee8611058a09cc28c857f230a429a162c1dd04e610f40f382c509720de23e8d169214d12e63d08cc286f309cc0ee8623087a18bc1ca854b214e09cc0ee8623087a18bc1ca8fdd058a077e0fe8b3283bb07740f382730a36077c5a084b906f11c96121823f0c19164e2ca85971fea001a0eec27303be15140ee91268973164c163c2f516d1077e25c81df0b22429a0efc27303ba077c25c852d06c23e3486f41df8972160485341dd84e6152c1bc83830a820dec25c835903ba18dc32081df22b20cf20efcad70e9641da0eec2730a9612641bc84b906b2077488390a683bb079c139851b1fba152c1bc83830a82126c2a6849906f612e42b48361161626bc6cf8595067a432c36a872504ba07ec7b2824b05b206a416d87d10c3607740ef913d02121cb416388f711ea30f46188aab1c611f4601f9199020243643e8913a9b3f09cc2a590a709730de4139851906c22ccc6cf916920c6164c00384b90b2e) (q (ReplayFast.packedGroup 6 0x17da0d6c1971ce63fac0f281ad055235ca0d6cd99032e18f423e9003035a160c2bf8cb903621d2c53e8cad0f7e3fcc3658263062616d41a64cb98e9627c20d6c1970e5e23f46078d990c7a3d340d88df70e5e23f44558f8d11ee30f462c847d20061d2c53e8cb914961a940d641b19bee1cbc47e88ab1f1a23dc61e8c590c861bc43a581b11495400e33e81331f953fae3a58a2e9fd32a941b990df1e2f10ac2eb4cb988fa1efc65c867f1e2d32e6032818119713f2e33e840d0a86110a7c6c025004617f27a6c9bd05523ba2787ca0920013bee33d8ed503fa2ccc43a4ed596824002753c5450f6601ca747c40d088539ce3a58ae0822320643e6811116cd170e27a85c29a3f0d8468f81da9cab02ec2634c778f7e060c63b4d99832e1bc485387590ea227944d0895715b62b945228a29188a0664154865b0e5e04cc47b8c3d1882176c6cc8429153e06c453b87b51caa080c5a088409cab0aa433a88df0fe202bc13f41ad83320aa439788f7187a176c1b588fd1156310462281ad1fce39520d8c19905521cbc47b8c3d0bb6311421488fd1156303c0d889010fbe310473986bf1d1e0c245be867511be25043f84e8f8552210c46e8fe70ce939ce0cc82a90e5e23dc61e85db06d623f44558c41188a06b45d48e559fd23c3c13f4d998a9612943ba809f1b3137fe3d987769903054c605c12d03092c162a08fb68bcb054477e421b83323a9a0cbcc0b032e086c64087b715ad086e0cb85e50d02086a2f2cc0b1bfe18b45828aff21e2302c0cb821b1812154408b85e50a4937fe6058a7f160a2bec518825515fe2bb457a86a7149a32ec47e8d770df6196c10d4c958b061492605c197043630242a88117160a1a0464a862d2136302c661c75115c9302e8a587511516291452f82930e5e23f445581e51712302c5584c95832e086c58286812112452c85088fd11561d445148a5f1a2e2b92582c1970d16086a260c57d09d213023e0d0bd156119364c58fdd1d9d0b0e8758a3e84e728dc1498a5084df053c0a480e684b317840ed41978436429c71586850d0632542f08b050c5a43e408b811d0cb6428447b88fd11ea24246208d77122609bc12c82731bfe27d44b389b1160228c453f909f149a299c57d825505c2273c654830306021bec0cb844b08462ca212cc5290c9a10540ef82ff04b109be85088f7121214b409f8a090f8209cc666909f05fe0b0c5ef823704dd09ce661874b14ca09cc1828a7c960b43e408b8b051fe6395480085290c9a104c0ef8b650626458a72aca0923053436525829314c92c1632d8b050e5e23d46188d0d1caa2bb45808a9314fe293417090010ad20f4c82a8cb11df5395632d8b051a1a1cbc47a89131bff371c2b490009b8f397c3a58aeb14ca29f43578ebe9a1b1cbc47b89090a5a28246668cc3960229fc7be8a4c992b086c33c90a685870d241a6817d0585270e7478afe93173f7429245678ace2c823ebc8571ead1c662ca8d4887cb2a441d08ab6843704cc4c5821b0be20f9438c8d9f0fae2d0475482f700ca10348c347d7844244cc6618ea88e33189c38489c287cb44ac3b6421b84362bfc4c581330be2063c52683e503422d043ba85e39b8e299a1f2c21b07ca424a10dc3e5131604cc2f88719043606845a0876d20f21dd417b80650bc6239210dc719131604cc2f883e50dca18fc3eb90791682088471287c7043623923ebc5450eea0bd40d14719931604cc2f8818f07ca1c640d08b410eda41e43ba82db05ee01942f1919d1159178e67184090b66178a38cc98b02660f9431f85f122961b940d182210eea38942a287c704362234439805d1205086e58e821b062a0c4c00343e587ca262c7dd8ad687cb262c611862707ca4532207caf11a1a28b2049c1b3012639521f2c627131604cc2f88c231c76068c110877507ca146c20781dc87cb04cc4c585f11f76308c3128627034608843ba8e250a961c6438488f107ce421447e88ab1c760f9410d840f85fe1d447f5421b8346086c10a81dd023232521f2c40f08d20e5c56687d7227e0f924c5c1331316429c6ff8d9f117d383e20a910e9bff429c4c581330e96367c4794dc785b6375a6cfc41506be194423291849b230ec41af4ce38a4a148408b840900c932e65048bdc992b070c1258006963b2c7403e4c15826617c25eec5cd07da172a5a1c5f103bb08540ee81a29317429c313813313162c56599910e95571ae40f48dc1023214ac20a88e4950f001c80b84d3115d07a636581e89413150c89049af8e962baa464c74b15211f460038cd91ce51ae620986c90ca117962be8ad68b87150424e4567881e01f225cc40f000d121e0318ce287cf2a1c54c43e58ea228a452f910114ed0b4625f84ed01a509ce5758a2f15fa29f48808a6484b3240c44688e5224621ca0f3c1fb005a0eec19341dd84420b62099c1db026609cc21e8a1f0c22187476881dd0a560e3c2a58fdd1e02187c30b90d11c1e432419386e1214d04ce0ed81dd04e6079c12c8c631b3a1e5c370914f02660b441938b1485a309640ee81e703b604cc139854b18c61e5c8a786e11b3a184c1938c8c8267079c0ed81dd04b2318c3cb914f0dc236741398133064e0b442958393823243ea1a1ce3519590c9e00381190a55096613982590a9615145a081db03ba10f42968361064e3c0464e8395172e) (ReplayFast.packedGroup 6 0x66c0bf805f023a256c4f48513022e40040a0857d013e02cc5598aa1099e0dcc45a84909bef2c943ba4ba381c62d0417a8ba2999b29d41528a429747021c07185450f8e15443c049af8996336a45cc4791d1d22c63a88aee84df120c1f940e381c609bc56b47e58f960a1a2bcc9731e9915d61e288be84df038c87a808701c62bec0cb8ae31602199c576896713ea43e431c81c70c6e144c47b88fd11ea23fc61e8bd1121231046bb88ab186230cc8a18f931a3e15d455c8a4d033626bc191826f142e0aac26b82e911722e744588aa70a8213d424f809f1eee15e47008a6684df2ae458082b50306140c01c810904de170c553426f813e293408f875f21aa2e3a01bc7e9167622dc3f28579006e09ba2bac19701c62b8c47b8c3d1a3e2c040438afb1f26450c484866721f218dc31c85130afa13a4526819b135e429c1e28ba3142e22e455385410aea2fa245ccf130ebe3442458c8b9117a2cec41984210df222c437f4ba389d20ad475349af949a259c4fa8a7f22ee0b847be8b8f084e04a4246853a81c733340cb80e31ce515d6755849e81c7038c4d744c188d61be2071c087032e43e431b874b01c6049457c86af11fa23d44558913186231446f08783072e130431e85751e2239dc552457585022992260c57d09d212fa071c0870e96065c87c863701c639dc09240e38e9643e407181259a1a1cba088c2931495038e0438df70e962be435789f1135a258c5d1819721f218dc1e68639038e144c47b88fd11ea23fc4808c3d17a231046bb88ab107e30cc68f8c511bc20e5c2278a4b098218f47f484cf0aea12b41d38efb142a02b41558fc701c6039449c8125006e04443f14efb856a060c281803902120fcc04f80b908d6047c08e8209116b01442f2c8b50a7d13064f889ad0a2612a426080bb14ca31b40dc85e49d4f060c01c8029020d39de47b8c3d1a3e170a6c8ca610526291a636c29305092ef61828a649747333404387c3032e43e431b8ba3177a15a43a58a7d149632ec47a89131b8d2ef62a08ec70b852e8e043819721f22e8c2be857f0b0626bc7398df70c7a3f4447b88fd11ea30f46208d771156244c62c8f8d061a397c3a586af1dda29f47f48a4b195a3e1415282291fce25045944ba3935e065c7398087032e18dc6fb8ba3222641d25d1d0f90a5a28241018ba30c7a3f44267911111ee23f447a801306e60dac5e88d771156244c08f8f8d061a397c3a586af1dda378453e8a4b1f0a3a5c05787e90f9a06d44214ba3a1f2459447e88f51156244c41f8e5f0e96314453e8a4b072e0a942608dc714ca02ec3bf82848c7b1d2c55b4087810e18f456b87b318d918f60438ad70c7a021c6c8863315262bb42be8ab915fe134c2b4872d1faa23d231ec08715ae39dc0438a31032e18f45808d9115c62bfc2be857f0b0611f455c90211d4e2ef427a85411f3a29340c182a91a4e285c5ae84d717452ef65188ae320aa29341548bbd1a4d3a9e131865b1c221b2c84e4e77832e021c5188b0115c62bfc53f90a5055e23dc620897b149939c62a08ad69b2339c46c882f516822daa738cd911ce2021c56b4e718f66335a6c8c0871b222c0483d80a9117d36466c8908e9b6f45dc3974d9195ae151c0b88ea7117d31b62a28fb8979f176c5e789ce8e0305947384469880e110c38084688263152c64780730eda314c6db813120952aae61e8d1e8e173fcc189834c83b72ffc0568c6d11ed021e0ed80871f7639a20d6c7e52029021e0ed8087035a19ec09984fd15563a3c3858d90955719ec27e87099fde1dd20d6c0871556076a043c1db010e06b2373c09f171d021e37380870e1201ca043c67b010d1b9e33d84fd968214645cb41ad83b606b40cb8efb0c661b9c27e4aab8cf62aaa373c67b0266152c29285210eea129420682f50dcd13f633d8ea71daa0bd413381fd09fa241a33ac54b0939076e85381db21ed0f9e2a08f211da23cda0edcccd0cea0f9c0cb81ad0c6615040ed8f370e9641b473b872c9e6f150479b506d8a82417e265849ca05f023c04489d107420f820edc1db1da23d4c0b84675a1ee065c33a81ac98cf11442258d968ceb39cc32186330de21d2c4b189f115222a946338a4b09b20dc4624819b205e10ac33a905f11bd400e23d900287cf0f9c87b4fcb99f606ea633ca91154a3f2c26c8c6687cf0f9c85350698e9a2a7a82fd16d0fe140be5488aa509b20dc46b7501580660f8a7f5c2b503060d42611c41512e50f9e2b48197035a18cc611865b0cfe3d3478783e70e5a23dc61e874b15c23f2e5488cb31549308e611856911e23a9e20a86b903d20c9a6ccc1170a55308e2b48f0f03fa2ccc64244fd844e063c62488ae881f11ec7e541ad89fa308c0d68ae9081e06b427e8ea715a5364681788e489fb06b487b430d8d7e0ea42fb41ad832e366418681ad0cf639ca0d6c197061a06b47f58aca878b10546c8430d832e18f46cc81ad061a152c33d81330eea127425284fd1f650c366cc86f1078a0c8c3a5896313e228bc5258c8b0552311439788f7187a31042ed8fe704fe09ec214812706190f16321874b12c627c45178a7d1496322c1e24feb8266065c2e1863c9e9b3f7480045b58116023419841ad9b3206b44d78ea7159906b66cc81ad1d4e07921e2cc45055e0f1447b8c3d188209ec5d485db05be10a447041b1888e))) (q (ReplayFast.packedGroup 6 0xdcc028875687db05140b742b18afa0fb2023c047032e021c31c863701c62b7c56590a914820ac450582ab0e5e23f447a8d77122611cc53987b707d619563db8545026622e4812447394160aac2a28ad915ba1abc0be865b164a1a245a683eb0df6045c80085690b6e1e0c0a083250dcd0ac656e8ad9148215143578bdd14e632ec47a891302fa1a2480085691d7e296a0bec5450561011e023817d21110fb62a28ddc82fb011c0be8ad287d72c942a88b4d0ee10fa62ec8b2d0bad05f60238ae9010e2bdc524817d01c6065c31b83e90d120fac1f685c306f623921f6cab5164a047432d8a1313da26a44af87590a262a8c50183ed1c8229ea1f6c0ad166a0dcc35783ed1142233c47587ff1bc21bec11582530fd20c3442143ed854602b45e88c411f8e3a4c45a43eb8afa3b521f4c0e30a8a021c0cb8637056304cc1f64047808e330c023817d010e065c31b80e307d22b34592811d148628344a9899d13c2196c3ac851304ae2a742e1837b1119095e15584dd009b1cbc47b8bd1187a30942eb819b07d5011e04381970c6e05f431c83cd07d20ac48a588a70cb6071c458865511ee23f447a8473187a35dc455883f00960104023804d0bb2175c37d86f91f1a31446f081950456111c2388355111e224c404887b108620cc0dd83ab04ae0a641818d668bcb1edc49d42b1832e021c31b83cd01c605f41f4865b164a047415885e508e619568b3872e8bcb17940438ad08bcb021c0cb863701c605f41f4865b164a047415883cd0bca11cc396872f1976132c15589ff192e1edc2be8e27140511ce35788f711fa30f46bb88ab18b217642eb8eed0df231440cd842108e517963ac851313d2256c4d28a1105561cbc47b8c3d17a2347c2ec85d70b86066c55084dd07d70dcc59680510bca3a5a158ca471d2227ec51f892f137a0f3432a8a3909ea170c72083eb146a3a9c158872e8cab13743968cdb11ee23f461e8d771156175c37d86f918a20dcc1028473888e3b6a1f4c17d01c6065c043863702660fa432a90790b86229c3ba82db08e63c4c70f48a78ea2291232ac3e902fa038c296854b0a8a1952384cc411281195651f84731a22387a2c7c4dd153111ce3a88a0e87db22e438443e9832e021c31b80e302660fa4384840d1d1e11cc8c243e982fa038c0cb80870c72152c2a78b410a8a0fa44d1872d11ee31048aa8be103fa2ccc2c743e981c62d042a7854b026605f40cb80870c6e18e41e283e917c20fb4265872d11ee31042c7c26503fa03ac11388a7115a063c1558d1887db021c1f6858f0a3246121f6c197010e18dc09983c516a10fa60718545010e1f1c1c2c54f1fde1dba0bec17d010e065c31c863701c62e8c5ee8ad282fb065c04386390c6e038c5d18bdd159a065c043863917460ad431b80391ce6195432d817d09960fa439688fd1aee22ac761892c82fb065c04386390c6e038c5d18e7302fa19541f6865b17ba0ad401c89551d4e1cb4581849d070a347c34e88c104ca088c5c08ec303d519560be8e73032e021c31c863701c62e8c5ee82b5007204cc32a84cb0e5a23f46bb88ab1bc206a44d7892c8cab021c0cb86390c6e038c5d18e7302fa0fb40998bdd0072255424e8654935f1974567495582fa39cc0cb80870c7218dc0718ba317ba00e42a5865596062b3c396865d1d4d0fb65ee803909e22b3c51f865d1d4e43b20bece73032e021c31c863701c62e8c5ee82b5007205f426583ed07d21cb447e8d77115637840d4892d0cb619545f0854f1d1d195639688fd115637840d486550ee924b63578df3135d195615a8b410d1209940f5891f166623c20bec0e317460bcc7398197010e18e431b80e317462f7415a80390caa24b432d8687164a3a9c0be872d0212041c059812f1606303424185290a4a32744aa492d8caa1dd407146559ce6065c04386390c6e038c5d18bdd056a00e42a5854f16821a2413281331cee2c0c39688f711fa30f44558de1125a06a4669848303d6116c48f86549cef065c04386390c6e038c5d18bdd078a23c2739c087032e18e431b80e317462b445eec2b5007215143db81830a062f7476e85831fad2e8e7398ba3211139ce7398ba31cd139ce5d18cc3032e021c31b85031ce618e45d188b10072038c77d865d14ee291465d88f711fa30f4455892d08f23fba739cba31cd22e8c7398cc30cb6021c5d18efb11612e8e0718197010e18dc5d18e770f8e2d347f78f378a9e1db273bcb4d0a8a39da5d1c0871746038c79b87c71f3a2c942a887709f3b1dbc0714f3781c615147398b250d12045c800857f0b063704294841500f539ce07185450ee92e8e0718e73169a021c79b87c717461db40714f379ce6038c5a68197010e18dc7398ba301c639de09988b91fdd39ce5d180e3010e39cc3e38770935f26bc6fa4e739746038c0cb80870c6e18e47398df71cee1dd277dc197010e18dc281863900724594753c6af11ee23f461e8d7711561be4235892c9cef196c0bf805f023a140c01c8117200205042b4857d0b06027c05987710b663f5c145872f11ee23f447a8c3d17a231044558913107e24b452e8a7514862a748c68aaf061609fc0cd8015023e25142eb842717f124b63578d1f125937d635785d9118230f45c088eb0bee37d437c4e738eb229e452382a50e5e23dc61e8bd11bee1dd432d85d90bae) (q (ReplayFast.packedGroup 6 0x14928d3caf3149629f457c8bb1145d286614682951431286e5198a5f149e29845d88a1a88871dd42218fee9ef33de452351a5851a0a128d1c0ad113145fe8bf8751227d43068608775234310247f7519f897e01d4290519d847a07ca8cdc43f07293d4e31a873e89fb33b420a84fd164a1d947a944fd870a13f46aa4d3d9a7a464c2945151a2a22e5a469c7bb11a5465e18b87a505e624ec2a79005a00a1daa6bacd7521f5464e08b8e2aa31742a4571517fa2961e0a8bcd1811601459654c8064a2b7018402f869ea2b31a0c2069185080a461a8aac3910f421c6489a9016a2a3147416c514f8e3232b2043c413010e19628a6c2bd0e814526180824f0661450e1d385f6a28344d487d4ebb8c463aea89ac59722670c7c3c8512f838a09c2896c9091ef944ae3cc8e259c4a39ce7398feea2530e443d087190562095c2cb8790a24f03145334f419e82349a892c305051a4192890d1151959447e88a9107125d446618e831f125d445603f8597222601e24cbc31d063e27ba283c5070c6a265a889c415064d441e36f910183fe43f603d84150cb10ac618e82b09dbb121c76e50f78f5a3ee42a785511fde314c3b74d99825609ea35cc4131b321ae2877c74b14c943b62828fd693f3299c5188a1721be06cc14d80c513f143ae2a287af0d021db26f7c2b71bdd438e280847d1baa00ec1e541f5856e07d46ea50bd84c242f265bc319196d203e15c8507101d437e50b8cfd14cd436618c87a10daa1e3a86bc007115d434615189fca1970aec6f84fd58f5a18c47ea50bf8876120a85ec6310e4142962a38e2a9877140c23e8c3aa14302bc2484f618cd63d82389c4cf0e25076e26c81da9f8b0abc7e2433f8f5e0cfa3b5c76b1c0d3a9e1df911e99331bc47534c93a09a324a4b2c7b712ca32645f0509f8c6a141c3a3509d8dae1e8c3c685810b161e3c0b289e30c1a279c1208659214610d46d85065850a032c06490649ab73dd46ad471380261c4a6a7c0071a9d07d63df81f492db0a344b6426f804e09ba849c05f1e1d3b862668ee0867f13dc19f471d8e3a1d22049c2a10125404e2679118a00f04f4809476b8ed6401a682c7bb1a0902ae0d980aa965b001c5964bd989b62f62848c4df17fd423e2668cb097bb16345ee4ea78be63a9a5d5c4e1175541ae0b2906a9f5b11047d6429786460a5a651c57d1945422e2c08496940b1cac50250538b0e414a7d0c35b1f41014e1128052836b2cec3f48b17036a1f32844c08b011a0cca83cc6810bd506d635981b50bf133ce3598cf30bf141b63588b168d830c1c36087828d7b1af4825c1b90bf140be21a869c9d873b0c52650258e522cfc23f4b138bd22c4c1af4fe9884e22d20f0c0ad052207827f3c5050e8d302e2e68c0b0a453ade33c85e90bd6439475b474785761d1a14bc9ff052e27ea7eac2bb0e81328e27584c31a461e8c65147498f7a14143a441f584d607d47e681a706a2088c46645c184d607cc0e28247048a1c9c2e0834e93ff0a3414889fe9f8f39a456b4f9d9472290451d8da5146d2e0e5c189ce94432ab451d8a6d14422ec45584f79948219745224f77943233d451a4f37851e0a9c4fe496d92da3d5a78bccd9212933be4b189f115f22b845488ab719de3c4e57c86af16013bee040915a9417282c50a4edd88821a8a761caa71572226c50b4df595c22c046458df484df00b403e826e9d4f452c3538af49d1f150427b849c9be70dc45494cef86e213345c48cef119e19ac3348df28e3b1ee43178631007e0ae40c18505020e173c7eb81610e3939de0c18505020e3f5c0b0834a9be72f442478df309252d1e2678b47023d37762a58ddc9ce71a5479b4df3825222d26b3c28f14913506062829b050d04ae057812a9a3f2a644c74cdf86320c6c6e04cd394ee0a6452f4cc7884e3c5a64ecaef14523d1453b4c9788ca11841af807c98b3020403f86e8981b20740b74bdd8f563eaa08aca09022a14825d1c1a11cd525ce209897296a73e9488289ee96a3055c0b08106965b3de443a4a99881a2d4a508c319063632b2506c4cb1a82280a505caa5156e3f1c5254579882615e235cc1710d7126be18b879293472a942678ab692ab278481789c8925f001c43a492d8b020792492d16d116922e67de8b410d260bd4663488d91fa22ac66f8b8890672c642fe47ff8d4a1b544f98007202e2e244574757891a176a373c1810b99195615a834e88e71b1c3c64385882a2492158c31f04af001c48340878f1244ba023c047010e2b5a115c8ab1aee1acc2fc822b0df5065e0fe8b33117d05f61f580e28257029c59640e3870a1db2043c197008e2b8c576808715f62bfc4d8896713ea038c3ac86370c72144c0be8bdd0f6e285c1588a4d15720aac26b872f11ee23f447a88ff187a2f446208d77115630c46198d1f0b862a9c0568fc71eee24e42398af50cba1a9c69d8b3704ae1bec095822b1e5631ba239c7590a26195432d8b25023a095a0bec197008e2b8c576808715f62bfc4d889f50c6e0f3431c81c714fe05f457a865d0d4e29348bb8cbb184a3dac02d8f4b11fa23d40ca84211aee22ac41f86fb1a76093c1aa844708e2223c404887b108606ec4a283aa82fb011c53f819715c6021c57f896713ea038c3ac86370a26190c0be865b164a047452691771976309447b819b187a347c2eb85c3154e) (ReplayFast.packedGroup 6 0x10541be8d9f214a34f2130c0b703ca045416783c71116098458e43c78c520cee2808583023203540b3873f0b7e3252178c1f5111615fc17841f58b0646fa08ac1e5016e18a408a81f51cb20df403d41f583ea3a1a167c5451ce507d631487af03ea0b3c8b142f18826148c2a3845f14110b3e72c826186fa01f20fac583023246fc8e18a0918fe471208ac62903ca140401c82bb225e01fc06b9094816f045417881e51f761ee405b831506260b3c0fa803f0d42236c2e090a70d9241841e38260859f07943dc86231c1e00f42d682cf0afe09842308469167e1a3c34d8a0903021c0a167c1e904ad098623b857f0e4e09a419d8a090b9907a67ac901721ae27cc74f8fa51e8e031426880ad052200c40d98898816f0bc40f28fbb016e16e41788115016e09840f280831f760f240f44263859e14a2130c26303ca1ee43118c550e16060434d88cd0e7d02de17881e51f76045405b868d03ea00fc35085c104c2236c36490a68ddf2ab45448ad914b63e3c51346b9924e2b6a346c1e50f72188c3a4803d0b5a3adc377857f08c211a462a8b3f1fe62ce434d446984d2101e5048520816f0bc40f28fbb022a02dc203868d214d0f1e23b87b9204604cc5048ce30b9a0f1c0c0846900c91a8638e858319091a360fa803f20063fcc67785c10d7246fc46d440783ca02dc0fa8fbb0f721d242e0868d01aa37f446d84770e4e1c7c1348a090d42338c203870c8d1b17048df88db08ee418438f45c18afe160c46d41f58f7218c40fa8fe7007902de0f287b90c461d2401e85ad016e17043908e5104d2068a2e0c47b1fe61a3c34d87171412060408b8f91028102de393871f04d21a3434d8a091fe6060408b80b7028116b63dc82b70b8237521cac7b90b5907a685381ff0ca619f41ca81e88387070c12541e992ee01ea08ac1e505e23eec0f48115235a1d2c50c4d1381263a7a50ccaa7152629fc5718a67149a28c41708a191a25024e7a389ef000e27cc0498fa48e1b0f1c3865061a12605c2824c58322c535fe5528ae11522292c5178bd9142929d65358a7514da29a46818a7296d32adc5528aeb15c2340c54848db9eb23d1c49790d704ae2f6474f4261810246fc3774093812622ea08ac2f103ca3eec3dc86311fce04542bf858322c600f40f482608b5b1c9c2d6873e84c309842c1857f0c621ee439f85ad0e4e1ca464381ef102b088c0d3432f9412338a08ac2f1022a098403f81e50f7218c47f3803d03d23eec197894d20c242f440a81ef0446282480086a0865f0bc408a81e50f7218c47dd873f065e045c46d8171214d236e0f287b9217a16e636590a6865f0cbc2928a0900a62da2197c2610c621ee485e8729048616e45b582d8822b079417887b90c623f9c01e8fbb022a222c23b88db1412099c59f82231afd0456178863103ca1ee40408119065e055c08a86ef13f241242e6871f0e4e087c50450498b7232524fcc631171504560f282f113f219fc08a49f983ca0bc43dc86310e7e27e4133811493f3079408c87b90e5216e429245bd956e2a9452581e114290cbe08c87b90c623f9c06a81670e7e16f464a41e983ca0bc40f4904903ca27e417841e985e207947dd832f0f72188c7f385830afe222c0f48fbb214d07a633c81e8865f0bc431181e50f720cbc84c89f92299426623b86230f723f9c46d854714121a6c1338b3e91b717346408524865f0794178832f1f76236c4fc90498c461ee48a649f98c461ee4282873e91b7079431187b91fce00f4445826118aa27e42a388da93f30984311869b00ca42f40d08c8703dd222e4f78cad202e095c8108fa51eb2222c74f432f8c4607943dc808100fe1cfc8df90490dde151c2dc869b0e3d0bc60f2832f0afe160c17887bd13f216ac2a185451412458c670c25b0e1527e60f2832f05e21ef42b48513127633840f282f10f7a24ec4fc90a69cef0adc8a94e0f8e920ae40c185051fae18ac01f4c858572060c87649f985e245647f981e5065e1ef42b48853190a00fc5768aa71572438467789f8990b079417887bd127634f420a8c8499df1ef415c8e7685e3079419785690a260bc42a28ce103ca0bc42a28a09065e151c28c8509a14e117e0fe8e2b0cad0bc667790a7065e15a4677845f1c1e07943d7877105b6362c86682f1123245fa178d0b5118a234484c82f10a123f045418a51187228026c5c505170e18ec39f4cef9c1e079419785690a2643ac670cc2719de1d2c5768ab921c22a4c57d8ae3196233846c550eb8f5e05f2707c1e51ce6383c8534e738f5e39cc3b84e0f83ca43ac7078d3ca30f47142f4843500c9148e05491872326148a197c1e523760cbc853910f082a02a42a18395131e25dc64b83c8865f079419791c7a376429a197c1e5238e151c5048e2b172e07f42098415065d471e0f280a922ea149480082d70d0a0cba8e2c5ef044617a28e1c119192947068778a6699df33bc57551bf80f246f603f808122250d1615d8344a3771ebc2a28cd701c624ec17b8fef08762db42e685c7231214140c251b98e9a2b928dbca9f0e9a2a926b9cd73149946d6030805f0d452ca64ab89a113ca2ca28d9c94f13322774594469f88821a7a8d8c02d005213223b5c7b10ed624ea8d7c1b3143946b65528ae115220dc484051ab87f20fdc21b848298d30aec63451a998ea09c2673c52b19ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x454163839521ee160c8c143958c2e1b9430b8463000e228c368888b0729118e23184670c090b1e44c876b022a0b1c08c816500f213f419b8c1889fb226408a876b058e160c7e342c78076045446682c721d605f42d0873709f90b1e01d8115119a463c87489270b424064753872512920b1c16c8b4112223fba4a4c03b0a36147c860835f087e287a493c7af0a8a335c7f782cd1223102429448cd8dca228c16a87af0a8a0d745ba8cd6913300ec3b588990c22244485388cd22c601e420a8eaf1dba1944099860112ed244601d876b022a429c82488cd8db6440244cc8992305228e2d0901905a9226601d876b022a160c16a8899214e1b6c0ff8659082a00b244cd0630dc9222e11e82390c0d213e11f82430c0d1dae01d811508c6119c302808321911c7655c8a4d14ce23ec50b4717a34e2b82203ca2115650f1e1e38aa0822b07948dd803b022a429c20986d912e6101a08ac03b022a07948e386c51e1e14260fe867f0ca5045608a91c703c907d67408ae2822b00ec284861103ca46ec08a81f50e2e1b6c8b14717932610544c7450983ca46ec01d81151e1e07d428486e50d0a105400386db131d1c366f4852485fb018417e470b85aa278c5878606831703540c581668dcb00ac016860a8d431484292811905aa1a361ae802c8c7b37a416c45c1877a2c6a2dec76b0f62301a2dcc007236116b616785208a9f09544b64523954e2a4c5268a31142e2f645714509a37e3cd4234c007005a0f2e8158992878f1aa454f43afa1ba29fa19bc54f1fde2d042a88b2503fa454219aced516d61a243ba42d58c16321c30242cf88c2117430242c98c0e119430541e1870e3fba07ec3c30056182a01dc03b03ca1604424831f0f461e3458786a51efe46ec0f085010e7e1d0c31486350c5e0b2423a86dd0b8e173c34c85470266061407e83f285930c7c18e89971f4a001c49789f3195a3d1c0048667129107860f2803b0b0246ec3d1878d0d4a212418f831d19460b3c0f091290e32306c8aa90d7000e24bc4f98cad1176199468141e183ca00ec2c091bb059e1e8c4248f7f1946362c0f0427991da33d43a68a2883c316043c686a5063e078436e846108b626ac34c8c0b14ea2da42968a091f3a0b847be890d12221dcc3ef8335236e14ac17f82d5059209e219ac29721a109e6195824d044e063c4e7903b04f10b3e0f2803b0b0246ec7bf88490f46328c16787190c4607842828cf0859f079401d8581237621247bf87a30f1a328c167850503c20bc62308daa83c30c7c18e82ff1d3e0ac44cb8fa5195a405c0f08f58859f16048dd88491efe1e8c3c6873f0c56096464b8275863e0c7417f8e9f132e3e9400389f3195a3d1c167800884c7115c2e741e79fe60d2a0e1c7b90c623f9a08ac0630a86400201dc1e5006e15f469180b703ca00dc2be91bb214e079401b857d1a4601d4275919f1412079c8dd803b184e0e5c8878b330cb2196c35281150e962bb45498d1515c504565488aeb1a2a2b8201dc57d1a4600ec05bc3b1005900ee2be91bb1a4613ac8cf80750a8e1424504403783ca02dc01b803b101e18bc871857f1cfa341201dc1e5006e1ef46e280b70a0200ec18a831322c615fc23a8336807700dc0f280b70a021ef46f7876b022a070c4d5803a838700dc0f287bd016e14046f7876b022a07d40e1857f22c607fc58a865b00771d0c15c803a8387079405b80370a021ef46f7876b022a443c3a18d550572196c01dc03b078e2bac57c908106c237d208ac1e5006e1ef441480b6806f079405b8501006e1ee46174037816e079401b811504ea098c178833522f2070c88443358f5e15143b8876d1fde0b245bd42f183ca02dc01b827504c60454875846884eb00dc17f80b703ca144c17882750e960cd219dcaed15f629fc5338a4d14620b3e1708255036625b208ac1e5059e04548534335954e2ae453f8a67149a285c0f0c2e103c1045601b81150492090487e4275956e2a944b18b0113e229f45328a4b142a16b447d84d105be0b7442a8bd114163fa48ae42638a0200e415d8b510642020c1314261800e38d20e1c9ab22961d2c049cae115f229f45258f41145d00de05b81e504c2024c178846904c2079405b809305e2470461383cd0a26071c01b907504c2024c0f280b705e2144c1e68c272382071c01b863d038615a46e38919114633243a58a14806f2ae44b389f515f629fc5718b01149a285c14b866705c23d44268889b137e30e41b98539109a213c5ae8d7718663d8402b80368387079405b809305e2470431e910f015214b43a58a7d142a282c19a84028127024c03f808304c202dc0f281c308d2098e280863500723f9c15d83cb0b8a3f5a0e1c09304c2079405b87af0a8a1dc43b6817d213e0bd4372902f04ea098c0e1409384c202dc0f2809305e20cec31a84688677079405b809305e2148c372833b22c60ebc88745ad94fa0c142de43af88ea0ebc25c91448a47079405b809305e207d48b1910f082607942bf80b705e2098428083af015225dc2968a0906c22e5c32d87450516148c3a58a7f149a0b84761452395c2368c505409384c202dc0f280930a0e11a68bc83c78e964422049c7af237605f484f857f0b063a7c049902085e314043d785450ee20bdc7f784791e79045608a81e5059e0bc2130c1e5059e02dc13090a700f6) (q (ReplayFast.packedGroup 6 0x89e747802b044e19d47f642ed8b261e3c43a890511590ab68c88872844f165c2ca80930e761cf4451403d9b9e3f82015c093005600f4308818b87061b9201ec02b1da2024c01e82270932384c86d8b21219e062a113c7430e8a1e64176418b81260cf4371831d00f6164c39b860482731e5c0ae8ce70a560d74302403d8f42392a015c09301be00ac3088961238a1d0427f8e591fba19343d08785007a40f42b38597037e46a2015c093005616542cb813907221ae209cc139005640dc06f8093007a16542cb818b1c26024c0d2859701be0cf4371831d1fea01ec3cc8737090e181c427888b0352089c75884a4844f1a644d5852d1fba089c16d8ad50ec6243448788c5107235dc5678ad11596175c53882ad144a32a412a8d6903a60f5451b418b8c3e1d043d08785235206fc6d3402b812600ac36688d8805704e401e802b1c26024c06f864d04e2017c05a818b0a5a129209cce130126037c27f81391252267c2cb803f1eca3f5a0c5c7990d32017c0d29131135624443cb86a50dc21c5c0c5800713de09e400442718126244406f88cd226a1e34497800713de3d1c74f86a511762ec4004402b8126244470980df0c3e1d043d0827100562884392854d0d4128863b5831f031704640c541399c26024c06f84ff1da624a433a849d135600fc296813916a21e5c3528717228e0b1413cc279118a287c47589091efa447209cc1391fad287e56786fb1eee42c46b48a24943716542cb80069397441c2eec5dd10d31f4487d484994c2296c50d86a714bd1f462ca86dd0af11bb600380268273062409a81390941177604091148127024c3d181e48793445413ac007001105f68d48c872339024e0499135220e09d40499107226a05f409b87a505fe43fc3c686a50dba3e944f98f5921ae001c3e88e9f121623ec376885882fb024c89a910702fa09d64248d7482fb024c0be83c901be17743c686dd04e917762ca82748793024c60d85810b2e1c641c890fa85e33b4432c4093812616543c882f10f1904de27f8b868127024c09b914084b30a14434902c812704dc6e88092826f150474785811395024e6e780df0d4a092412187910b22177427f809301ef001433a409389fe04dc3a180f7013e0a2c39f8b8704b23a1c4d58699012604cc24e852d0a92146c24183f3072e0b6416d8763121a1dcc468827d0bee290a12cc3c90c76096424e85191c9a01ea09bc73f1d92128c09b82ec8bbb28642ee84fb11a61cfc34c8133206d177603f86a50492321c11e82430f2216441e4803d14321e442c8856901be42dc50f8a3f00f6288434c90cd0bba04cc81b835f0e7a147c0f58fcd05b1177650c89ab007a1d040f7828b031e069c7e6805f05b202d428d84a506c2177446088cb1702214478482e104f528863158383238a2c4a50fc569143e01ec72683830a3e14642528fb305b128662a58771000a3ed23d2c4fb1ea504de39f82590945037e3d2813701be23362ca8c4c81bf1e9409b8fa701be233487d48d38c522e7a06fc54109ee160442480df1c250bb634c8132826f04dc2ca8f7e826f234c46687a5026e389c65b800713e632b41768873056e252670990fa85db3e941768f59000e3e5448580c5053606cc143885510b230f445589491432263c86b4a198c5224bc5968d271d3d25260038f9512161e9439f84fb062e1e3c86b81878d4a2e2209bc8d3119a0bb43d28187056e25bc70984e509f604dc0038f5913e61ba47d2901721ae002445d878d018a15a46c04137856e1e9418c8e7704be1e441a781371c59061e46988cd05da1e944a4831900f621243c8878f0ad21644352823d14320f240c39197143e0e0c72c4a1fa19a26ac5128acd14b2345c51f88cf187a349a0c3c63b1c9a096428c84a5093a3e4439e818694330bb41bd84fb206d25267a380071eb227cc3748fa5001222ec863878f03660a6c6a248d3919a0bb43d287191ff643644698f47000e435c7ac802d20e6242c26a86b913e60e844a4498f874206cc14d80c503562e4a4a4c903115a06cc7bf856918691ae630b86b8919b1e942cb8faa91331b6c66543c387860b521c6cb591cb2068c031838c8e1b1ebc39f4487859e0d7416a43418db6196207fc03b022a03fc2cb831f226a3dfc63188490f32046418f859700fe14943868487068103fe08a803b01fe185c3d083910e321ae63668fe081ff03fc08a803b0f4a0c5c7bf8ff51092165487d40ff822a22642c880d7007603fc30e861f007e18442ca86d121f60c748838ff50f321cdc39c90951afe1d3435c40ff822a22642ca803b01fe1e64451c4690c7b0c747fa40ff8da2045444c85911292035c2ca803b08d21b8c18e807b0c0a1e3c1ae8607109e06fc01f863d01fe228a31ec63d0a5103fe08b8e03119a3d9407f4949822a22642ca803b08d2249e3718cf900f5226644c803b0c221b4401d8115122243ec08a803b0dc201f42e08d87199d244618e8d9c81ff1cec07f48cd822e380c0c481009147142c6d04899822a00ec3b5c6e50e4a1c2c6ce80068e4b1b841de86048da3045401d909d0f461604424878d189a46ec18e86a50562265c65680071176002432f86d10c3e184430e8f472232435c67a8f3f1f811b4608a8849007616043d18c4d063a11a227ec0530e450e561ca807b1fc10e5603d908c858f2ef453e41158076) (ReplayFast.packedGroup 6 0x3f0c35883990fc904be3a680fb925a024c0eb800b15d62a4455b90b309a61e9c446872c8127001456980930a963fb2049c093125a14842928119097223c207acc0900ca1dd411085ea812724b40498521010636e42928319094a127475580fb01ea062c67188f08127024c49686d5063a1e5a049c00501261f2407cc92d063a1e42049c083090a24b42908db90a4a002c00285a50cea04bc26580b509ce03ec07c817d012601ea0bec31d00fe020c31b872d11fa22ac56687970d4a05f42fb8849055a101c37781f70cba41f212dcb610e5908fe3a68a5e83ef2b945588a8b1f1e28a209ccbb507c503f67468770802f23d43538fc88017002c00b86d70b2224442bc8b6313cd005e0058591002e03f4366860f1c0a304409c870a81fb005c00581f70dc21b8c11f8591203246c42648383064e102400380d101fa193430a82d30a96096a0fbc00b047e16440028db50a960b4a00bc1f700161b342c8891116c6005c4f3421395c2292c6228a2e83ef002c11f81f70b220014488827105ae1b843508fdd0a92152c56982ed226a0c7c08c87c91fe6077c80c8213099212fc30580bb02aa132c0d4834705161cc447a883f050e2962176c6e103f62d541e542d78b2224440028b631b6a3f842a585ac847f40645d541f7800a0b5c2a5800b0b2208fc4d585491b6a1a94370860115a6132425f8cd9099644d418f81190e5a1f2429588f703be0ff41f781f70c8e2b3a16bc00b05a7164429285211222046425c91b0859f0b3c6dc85e922b6461a162cffd0e6104e60408138855b28ac156908515e22b7c5168a7b17622922156c8f711fa30f46bb8a1e84f32be45178cf514f909762f08132847f1b8c6ce878d06321f220ebc79d1bb900f63cd8130805719745d7400b8056002c36681d7007a358418f89110c36279c11f845d0b4d08fe00581d7007a36ac6b041fb8b82001a0ebc03d001616542cb81d71fba152c28c81fb00f60d0a0fdc6cd20d6286c60181fb04ba1c3c12581330c060d7a0ebc5970b2a002c36681d700f6279a0ebc00b1f7a160401e861b0c1e1b34002906b1436300c3d4871b0e1e04cc58584a5013e075c28f835d0c1a08fc17682d907220b6c71c919907a61d3452541d786be14a430182d70495002e01e8005125a24440eb861500163f742a4854b0a8236d4370825b11761d34479425b800a0e0c0039135063e04643e481dd03be08642f8400b9222001486d85210a4a129424e856716d6046408b82d3016a001c20c89e70f2213e407d80f50b62018c3e4800b068d075e496803d03ae04cc7688ce50d31075e496891103ae15045f48521023212e42d884b90ace0d0a0ebc03d000a1904496891103ae096c2a58db50dc2339c08c834284b7001449689110a4a04642d88db50dc20d0a0ebc92d122200142e08327000e102489a831f023214944c5854b0f923fcc13281d683170bbc12d8346812730243ba91a1088500f601e818b012609c64888dcb1da20cf2049c271007b00f448880930d9a1e5c18f8fe10e4a01f47f04093807a03f404989110a822fa4290811909720b3c1e140fd8bd247147d68ce30dc9024e01e8911000a024c2a58ddd0cea14942d285210f3e144408c80fb01f212e41678fe1125e27bc74f91a911760ab40044093807a001407e8db50dc2244404983930a49024e18b803d000a36d437089111fba152417780930232077c673852b04260d7479381d783ae144481b41d782ee363207ec0051b6a1b8448887c9226a024e0038342807b00142ca85970b0203f404986cd007a3f843d4879b0f12075c58584a5013e2d141768391160e1cc447b8c41058a09e453b866514f90e465788adf0cca2bf2176c2ed14f629cc51a8c4514390bb689e8b070e6223dc6208279058b2b8485d915e84f340fc47b8c4104f2292c645827e84f328fc137c2e1171d075e7ee85490a3607ec12e847f09fa0b6207ec5970b2a47142f781d705aa068c50d8b5501bf06fc81e40938126037c18b80050b02165c2ca84a5093a144407d80f521f601ec243888b0a520b341a340df862e16547ee85490a36077c0fd8a1b01f9024e2c0800501be19d42d2851101f6024a06fc0050b2a165c2c087c9007a1b8c50d8342812700142c085110126152c2ca85970b02001425280f901be00f43c5817d05d9037e71187851fc201ec2438607088606fc32d8acb15a628fc6228a24812716542cb85810f9226ac01e86a50dc63ebc50d89ef0dda46a40048fc510e5001600284fb0126187439f87a31ff6037c488826f01021b844f5426f84de0dec013802d235509be24e854904de120c1d983f081bf024c00284fb0c3a1cfc2ca85970f0a249c7f04005800a024c2c88f39077e3e52002c005012600ae36b91070fa2264c50d9112800b00ac06f800483af16542cb83c281bf024c308912b0dca0e0c8e285ef0bd239647ee81d7137612944ac915b01690016049827919a2037c768802b0126001416289111b960cf63928326858b00ac06f8005012609c62ca859704e1001639c8133000a1a6213cc09301be00ac39d873d119a44d4138d0cf05a9089e0df860881bf024c06f87a10e32185c36691350079037e0498e8f0056037c1138911067a19d424e89ab0a5a0e4415d827103821ce456a82c5228e2fb413c4391844e40dc19ec09300561cec39e91350ed5))) (q (ReplayFast.packedGroup 6 0x185429685bf151632745eb8167079e02ec1ec415d83ca1eac53b87a70eb226ac0ae852d1efa29120aec11903ca1604292401781f207942c0801704f230743c6815d056316e4587846122722ee429584ed1e5d09e607c801704f20ac489a914e85630ac40f287eb0a3d0ac60f28581119a1e4418f8cac84f303e40f28581211615143c882b1161e09e45dc8f2108c2336213cc279056207942c0879105fe422c35280f91b0a0d0c1f789f3202e001c4cb8fa5099e211462e801d0e5a342447a83a9074e20fc72343ef83ca16042a28b6f21150d0e0f285811b0a0ac42a2908b000a2a5454f88b904ae2a745508df908c2116c5408c0b0a06171a158c1e50b021e442a28d7a84f307942c08be3119a1e4484580f9000a44d41588d851c4a265c2038fa5000e24bc1a1829911760fbc457401783ca1e9c3d5879d04f2147c16981e50b020ab400b839705a1147e57c8af315d61a9c00290c311fa22ac53e88f5186220fc55b89a31a1226b44b189f10a2629941dbc5f9074e0ea435e83911c8e0c0c2fd427983ca1e7407c827905a6046465683c105a109e600281e50f3a2a9455b89a30f4e26b44b189f10f5629f407c851314ca0a646a688f711fa30f46208d77076e1a943c386e1195a046413c82cf13562b84525804d92820132167c1e50b021e743d382cf0a5509e600281e50f3a2a943d587a70b2226ac28f82788b2307943ce8cad02321eac3d3861504ba09e432d8b42876f00140f2879d154a2adc3d58a7d14ca0a646a689010fbe23d441f88f717a230f44d187a715f22bcc4d689f101f216043cb82ff063e36bc6568445050a0a0c5ad80cb035206bc51783b7207a16420d7c255035e3ab4198459195223f04570451f8c2a18844d58ae119662a4211fc6e30f1903e611f80f885a707942c0852505a616ec25f423f8a2208fc0f287ab00fe160418e89111c0a1a9416883970a3e297c53b857915c9147e0f287a70f561604488807f047e0c7416883971c0a1a9428f8a7915ce29842bcc5f7177e441228fc1e50f5601fc11f82d1072e147c69d88ab11fa1536583872e8a3f07943d387ab0f3a1604488807f047e0b441cb91b9002f2bcc5328aeb14fa2be400b910485a307942c082d1177108fe11f851195e207943ce913a847f07943ce823f15621d3455b423f83ca1e74288823f14c9144600281e50f561e7428891b7099e147c3528b070e6223d447b8bd118ca20fc47e88ab045215348dc874d13ca29dc522894504de31840538c6f1f9115360f2879d0a261eac00285110a3e1a948db84cf04521de44f88963135a2bac53e872d1a1223f447a83a9115620fc6188a4b0bf2251441083908a9304ac5c7451f863a14660f285810f2d14460f28581122105de0bb865489fb183c30244e7877601f20aec16102ba0b4c5dc44b997a231046cc848e89331e5c4b48790890f1acc82543378366074a19ac3370669021e63186d7063e1e3404389e688871fb43f4800308860324796448583720c04141448384a6198c37d447f8a5a159a23dceed17ea1bec37c8db3112d1176012802109662632221c8430f9a03241194419804a00841ec898c880f0c7c13a43fd86e2425a1f7c3711ed50d0e37086a51b8227bc5aa80071f4a24bc37682991176002432e8f6b1f8a3d2c1b08f4708d60d0a1f3ca8f06e22b7a1e5ca6b220a294a1c9c3d90bea0a1a0cec81703390e461d383a9163212c21a3c61105a90d0e31083f4867b1a0460a9078844f0a64532403d8c42089a005ca8d19662b72002c00b000a00f42c087a7160900f64e5803c864f00e47cd42d385a614aa177c31f0f2d0b5e01c81ee83af0afc08140f1937a3ba44dc403d800a00f47f6400581e20bbc2c0800b1dae075c2a08b230152441c00284f505ae0d8488a8e9f19b224bc6e08cad17de2cb4013890b064e353c26b8b5d188a3d6447e887319760cf216bc2d705dd0cf663c89ee864f21d447288f30012199c12d42ef81e2177488380f085db0b040f64133961a2c1c524412da2ce35ac4fd40f1801607942a0858109ea2fa476b81d70a421a641768db90266020423a845d0b8e17241fc87ab025a06140788efe85db079416bc5c300150b4e22e835d19cd0ab662c815d0f2d09c615a8de283ef17dc575418b87660d7a03ac3190dbe1e4a005c00b00ea001488387d1012744546e0400b812601d40c5800b0d8e1e9c3c6400b8126062c03a81f70a822c8c5f4800b1e9a441c08c8fa503fa1a1466c89f321ae3a7c149865317de1cbc3528bc1202d07de03a818b0a822c8c88a8005001618dc0c583e700ea024c2a080a916463d3488381f7115a447c7d281fd18ea27cc86b86ed202e2a1c5968845003a002439682930e2a309447e8f47031e22ac0f78b89043e35f20fbc09300ea3d3488387d103ee44820c5c18b012601d48df886883ef152c3448eca8317441c03a40fb8f3e389a049c0750b02165c2ca910721f501d6496800b012615042908075175603ea0bec4f91e0504be3d58d4a81f7024c3f5892d0126075c002913d125a024c07d8be90232150429087a7025e11ec23b841909720c743ca412f8f4e2fa42a090870b9a13e464040fb800a024c58380fb001645cc0978ae512ae27945588a8b15de291453b84d319760b8447b88fd11ea2e3c62088ab107e30c404f89451dfe13e45078b89018a) (q (ReplayFast.packedGroup 6 0x10ec2e8426188b6119c2e74257852a06cc5b88d1683eb0aec4944115822a2b5c3868ea2828f0a8c1708531113503d63d98fb6810f051c0a28284802f001483b8087002e038e3db8dc4810f39a40264017802e001484d4017800a0ac40438005002e429c071856901ea45fc48c8c2d0a9903d62be80050a262bb44b389b113ea299c57a8a7f157243c464c8579220a3b5c47e88f520aa09e2071c0050f8e3892043c0052136005c00282b120ee15a4043857d01c603d48bf8919185a0f2c397872d1fa20bbc01e40f58ad20014576896713ea299c53f905515721cb464c8579053223d402d8c310721038e00280870a8a15a412b86750b4a40d427c8fb319ad021e52c8569009a45fc48c8c2d220a29c2026c00515ad005e00282b1000a005c853403d94da133c5354017802e00f40028e250f8e16dc2d7857d0afe160c002909b002e15a40028b070e5e23dc47a890117a2244c41f8c310fbe013454f89a113ca2bd452f8a77227e07d45588a451b1200547ab86a5099e25140d484af1b5e0e5c0d786090c2a28a2026cb070e5e23d4618883f11fa220c6bb88f718822f442e98569000a144c3a88aa712ce26c44fa8a6714fe415455c9021149a12bc86f8229128a250402686610cc6014445a8b3b10f2444458b8ec1073a0dda026c00513620134130847a809b15a425784b101760014810822913ea26c44b385f30a261f8458b87f9104a21fc0268a93075a184c1a98394809b013488884930a7e027c6d98101005e0f8a026c3cf06da225c37f403d800a41342a587c7206a0e2c7af825d022e03d200bc0050562001483b80052316001484d8017010e160c2bf857d0be615a4002804d153e26844f28af514be29dc669913f03ea2ac43e085670d4a1ad435b84cf11ee23d44808bd1107e30c46c487df1b5e12c425780cb072e0a0c3fc81af105e28a40de803d031a3124545404d8ea200142898aa712ce26c44fa8a6714fe4154526910511ee310414c865d0099021e00287c70ad2038c32d83b70f8e1dc416d808707922a7c4d089e515e2297c6698adb148a15246eb43c987921d4457143c987921d4457f43c9960e1cbc61288f718821d444ec8aa713622934095827c876f001428d8b4100a608645b282d9231e0c847538d0a85a72a9c6f98ae2802f001400b82b191622bea00bc017000a41dc2a082b101fa1dc433a85a51fde13e45b68eb0856315042b48005206a095e1b08087a15a45ac043875103eb2bc453b8093a20a2f0c75f4087a15a45ac0fa8e7f0d520c145788cd3220a23dc4808c3d0fbe3f4c2eb4017800a41dc00287c70a961dc45bb8fee800b001407f80170562021c00b91070125021e00b82b1002e095c16981e50b02021c23981e50b0201d41e442d18cfe266c3904087802e095c16881e50b0211cc04342d384ae0b4c00b4343843e08941a642d38de20b440f287eb010d0b460f285810a8a1e441f585270eed095e00b82b104ad0b3e23a8d1c85631b740f2858112e63c3a07ccdb301f23d2a12bc1e50f3a1eac3d38087002d03e6214842b2025021e0f28581000a441c0439115195a095c0038cd913e627bc7d2884518ba0074004802d05322ee45a9901711fa23d448084cf115620fc61887df173a03e4333866d1c2a1d7467982b105fe0c0c28c8b170d4a21dc5c4851e8563419419586f5228503e647e88ab099e23d46188b9d107e35dc47b8bd1053224d407c82ff0606146442186a5111e3d2c5c48db308e103e648087df11ea20fc47b8bd103260a0c6ae8285036e032c0648b171d1214dc59d4017802e2bc407c83ef227505762358ca881f3005c07c8dc1226a144400bc15d01f207942c09135002e3074158878c802f079416780170fd629da00bc2cf02ba03e489a8567119a2b945588a5f002e0a6438c8aef05a219bc1db42d195ca2bbc0028a9f1562133c70589010fbe23d441f88fd115623dc6208bd105320c8c22284070cda1d741688cf3060611fc59442d19b5e0a0c0dc834282bb05740f2858101f20b4c08c85b909ce0b422b3c007117514ae269872c84c3015c6e686f882bb07943d5801702ba09841678ae519a6001454f8ab1099e07943d38aef0e5a24043ef88f5107e23f445588f718821eac53b8445080e19bc336875d19e611fc1a18a5e8a3f450c1bb447f94ee250452244079562297c1dbc005153e133c39688f5107e23f46bb88f712122f44222847f126a27944ab876305ca0b8c1a18db306ce1bfc1929064868727944d089570fd22ca40658f3a85df0a6452a4289854a291a130c017000a09840ae86e103ca16043cb82ff088a02043d587a7000a005c07c82cf153e255c4d089e515de297c5588a7719a6382c47b88fd11ea24045e88d77107e1f7c6d78d5d0ace14b424782ef1fe20a240488a8a85df2bbc3ac89ab15b60dcc142893501962ca2144ce0b12021f7c6ae88f5107e2cec40e8288859f1d3400b42898b6a0a2406580c5112e05bc19842898ae224ac144415d83ca1eac3d3800501f21604289815d0dd20bbc12b9017000e3e944f789f3099e00244228c5d003a22ec39686a711fa23d46848279915620fc61883b682bb001400b815d04c31d3454f84cf1561057600b8e31000a005c0f287a70f5603e4130831f023241a42c087970d4a1d3452f8a771c1623dc47e89091aee057416785250c26) (ReplayFast.packedGroup 6 0x22ac42e87ff1a6a0a120eec7a10c461a2c67887410eda13dc27f8ca70aba0af413390248387001421641898312185c01d8e450e9e001c0e188750312185c4f986311e8e241c1b88fa5108a007442f8e9e8313198400381dd01fe39141eb902103120f34254874f11e63eec7ea850b0e7d0f5e07f8fde83bb001c0ee80ff10cd077687d800703ba3eec47941dd800e241c0e188751e8e04144f78fa5052a0dc40398531091e2274428897b1d3d070e1e68007005a165c01d8e45038623cc3d6868b0eaa1db42b38c8d1d75070e003802d0b2e00ec21641898312405a04bc09721ad062643881358e9e32b2082cc75000e009c09a81051d3d04d63188be6820b001c09a818903ba04140e1892e820b001c01385d3020a236a0eec18921ae001c09a89071e8e009c66c81dd10ea2f647ac82b909e642520eec0070387188c1c64189800e00b40138097812e43ea09acf471f4a1eec0038f951c86405c7ac813521ae43ec27b8c47131e27ca09ac4fb08e5025e280867480e707747ac809704ea001c26580bf091633b480b8fa5026a27bc03990210d723fec3d08cf1170e27cc86b86231e8e3a7c0d983a110ea17f40cc88cf11ae30f441e85db07ae416a09ac1dd1eb2001c26580bf19da009c082cc8521f501ce87d80bf020a07747ac82bb000e132c245809704ea1ee46238d130e9623cc2aa8072820b07747ac809704ea02fc24584cb000e009c66c8ed3020e04143a5813511e606243d98555038601cc68941dd812e09d400384cb017e33b480b802d004e135486b867521f5025e05f848b012e077487d8e130f5e458a0eec097017e132c3a140978d12025c86b86f10916132c0038ced202e135487d8f5903ba23cc2aa8ee5093a03cc828902683bb1a2424580bf012e435c00384cb19da405c26a8f591c8627bc15d8f4704aa3a7c14586f1005a0b840ee89f3068e21d45968f430e9621b447689d72041077674f848b017e025c86b8007099633b480b84d51eb2390c4f782e11e8e095487d8fa519b2009c331873f0de217cc0d98d8b12da097417f8e4502361d542b381dd1c5617c41c58fa108be0192344c09721ae132c0038ced202e135487d8f59017e1e8c8108739000e1b944f987bd13de1ebc65682bb1f4a3a7c7a381b30a9f0c14170854e812f1bc405f84cb000e00b401380970d121ce48d5870d0f46458a344c48b017e234c3448cad099639244f987a51e8e001c43a8845003a44347d246898916132c003802d004e1a2487d83f70d433fbc7ec46898996122c05f80f7000e1cfc66c802d172a168c87d85551d8e127204bc0bf0996025c4f7896f17b6458a04bc007012e240a332cc711959025e05f848b12fe27cc26587450c6a3d1c3328097204119962458949017d122e2658007004e241c332901709a23d6478b8007004e00b426580bf120e199480b90fb099a435c33a800909a23d6414582b9057627bc7d28e9f1e8e095434486290c3a21d44f981990366073c41b8c3d1882122a344c0bf000e241c332901709a23d6415d8027005a132c87d84cd21ae32ac2e0803b1c8a1d4c81087a3105119d63178f4e8ccb132c3014663816605fc08046559fb215541128f8087ef11e44d940bf800e132c6768dc1017e001c32a8009099600b40138cd9202e2a1c47884cf09ae241c7ac8e9f0cea1cbc331818311ee23f47a38f9b188222ac04f80b31f4a19941fb83f304fe11e40c7819900ca24bc3098e6b13e619fe86385668ceb3e944f78dc1202e135c7ac8007099e241c47880bf0996009c66c872f12021f7c33a810102d23b94656902d060a1d3c810800510cd19d604f826f0b6223ca332c3891b0621d205fc0bf1f49198e2658007004e336480b88f109ae31e47ac46559b82132c0038655120e133c33246558caa370400388f10996001c01680270cc619d46768a868ceb11f41f946638996001c3318f5909ae199667690168cc70d840038e9f0cc62a1c312863310ea455c7a34663800e00b466c8c728cab3704003802d19b2195486b8a8709b2137c4838c731eb119562658007005a009c32a46618f7243ea32ac3f908fa43ea326c4f51791191e02f81fd1e6519063da8d368c07001c0168cd90989143618282850f0602ec2b4850d0af1180605d84c28a93034c2a4437786ee35322fdc4e91851178627c8bca8bbb154c70e44bd897a058c16a45c19c9e3c3430543798f7a14046f7435b80a604fc2f8843d06b60de403245bf870a22fa2ddc9d5000a27d212ec25d1d1d16e627b8efe89df0d6427745ad9c222c022d3c9a715511696548837115c1168652b830514dd16764458c888b2f13f436783468b2b161c2e3439f83660e7c35885fe8b27155407e4591909e07022c0ca7f149a23e45804571898a3e8c25f454d8ea21d4c56045278a4e15262728f2316f1149e069808102c62f3479c451f92ee33a461140a38cd2028a28cc7710d12326a288ca671a862bb2273c9cf14cd11fe46088cb107e20f4428828703a2037413f44738f7630ba1aac3550755101e1b0905e8393176437d87d9040a072441343f599aa2b521f7c58520150fae3d783cf8ede1db417a8c9a87970ecc01641f189262a9a0d3c1f303e209940d343c987660df41fa43b7856a00e44ed43ad8b3a00142d043958b3212fa1bbccff1e21011e00280468563184c2f442798eda)))) (q (q (ReplayFast.packedGroup 6 0x281455a8a1309aa2a3a231c46305a919fe21a8db10cfd1ae67ba894e8d131b6c0044315862a00220f1c1e306a11586032856104ca3faa03ec7b702f634cc1a5407b957a2b0435d8ac280f301e403e807b001119fe32486048cfb1b1433e8723085e194233acff3062a0d32138c1830a0609c2332caa70a622b22331c7b717c20d2a330c42319510bb63d58fa685af0b5c176460389ea3a620f4c503007207a22dec4f91dc916c60028241214619643418db08b2f27c450a87cb0acf03041818284885b348c21684c48acb0e0c81b45638042008c143897c8a3315543b8450b856a305a245c62d18ad11a6004858b197910b62c480d287af1ebc17bc3cf1812156c17b8770867b1a0419ac76d0bd209d621e88c6841f13ac38641dd994a26fc52741a38f5e025a0c4c43f093904d63c187530d5e2b0a082ce19153500260e189f3000e00240c490208013002488b407389f21272004c00913de01cc2b38e4121f503e66ec85d91dd609fc093820f0ac501ce00489ef05e601cc497896521f501ce00e8f47004e37040398e9f1cb623dc61e8c451ad2196c13a87b50edd0026004892f03ba0074003875310ce43ec19e81a30a8a0bd4754400983ba001c66c81c313e63e640138dc1003a3d1c157846912021f7c47a891311fa35dc47b8bd1064601cc4228c5d085a435c0828907026a0f5c3a9856910ce43ec2fd90171b5e15cc19a86c5001233d47a280f916fa3b6a19ac33521f504d600381c3026a27ca216c007085a009c6e0801d1e8e0774157846911fa35dc47b8bd10eb2070c4f98073000e211462e837109161a9436280090ea633ac67a86690cd62492245c1c313ce27ca0e1c1c3204200747a380271b8201cc74f82a90e6623f447a88ab107e3e9468b877d16ad070e0e190fa88ff1a0475c41c39f4a001c0e188f300e6009c6e0801d1e8e1cb447e88ab0f3a3eec04b867f0011051e0d98c12820b001c2d8402d8aca356200ec01d2042001c01688f3000a39143aa8567020a1e7487d4105a1f6025e04b83ce805b00740e19020803b445c0038903020a23d441f891311fa22ac87d80bd005a27cc00e8fbb04e900764f78305004e370414c8007108a007435783d7050a1d4c0a785790bf2113c25681b91df900b605e810511ea244c016814713cd0cd61eb85690c8e3c3a0a3c7790642001c35286eb07ae15a43a9833510cd00b6003802d18ea051c0ee4469804e37040398730885b16c448343d793de001c7cc8782817b02f487d4347a12202b47b341e988fa18cc1fc40bd817a40840028e45000e1d3c3aa81e884af2e641d088331ab107763a88566835709ac3198dea817b001c3a980bd10cd069e30a860a828f186c7bd41358d4a264a082c0271b8201cc39640bd81c6445a04bcb4d0a31009e74f8135204243ec01387af222d009e0038903026a40847ef8007012e43ec01380bd13de3d1c09a9021001204147ac85050e7e0c14368825d01ee199443a40279f4a43ec003802719b204147ac82bb026e141484a4105826a408405e89ef060a041480b90fb00e6001c06288fb0e96216c47987fb1cc21d4443390eb0acd04d605e89ef21f6041480b8007000a1e8c722813509ee141428089071eb23a7c151814711e6001c48380ad21ae041480b80730eaa159c0d3887506e23d4469c8b34834f1a041f54135a1f61e8c05e8007026a21cc74f8007004e33640d38f59057604dc84a41a793de041480b80730e7e18d430f8fa521ae27cc06283a10966229445488ab10ba2e2469691a4826b001c4818007012e00240ee89f3020a405c05e89ef04aa43ec3d18073108a317414a81b3026a03240658e9f034e3d5c17f83010f1e1e443528569035631bc0c88256835736a42ff41a7820a405c0d987a310b2303c45581cf033224bc4148f8f21ad04d60ee89f3036602f44f78295000e025c0048105202e095487d87a300e604d43fd84b10ad20a1c42c88571aee21b43c8878d05fe1a9419886fd02d23bca09ac1b3052a216c14340bda1f604d40d381dd17f6041480b89f3035618a431580bd21ae3d1c7d2898f1eb106ae08289f31d3e001c04b8009004e21d40d583791e8e06647d28c85051e06cc7ac847f1f2635a40f4c8f31c82159a0d5c00710ea27cc5fd8105202e3a7c04b802719b2435c31d83a118f20adc7ac8e131f4a376c48388a106e22f447aa41a7820a405c810813521f61ef40038097001200b47c48ff905160adc15c8f471f4a3d6406281a721ae263c4f9834711b606ac5ad82ff0b7a445a0d5c00710ea3a7c0829017012e0024039885510b630f43fd8d691cc2159c4c18866834f39244f981b3035617e209ad0fb000e00b427b85050a02069c09a902107ae07a209ac1a7020a405c00390fb09ee140486b85051eb2025c00480051c8a3e9421689f30742376c45288ab1c1a159c7208134885b001c01683d7868e187c46d41a7800e43ec27b89070a0214143de81a683d343ec27b803b1fbd069e0828007004e31d423481e910a60adc0d34267833234a20eec007031300b463a80051f1639143aa8566820b180c27590fa812f001c0168027012e001c08288f31f7643ea082d16103120f3408289ef1f4a001c35c87a11f2a27cc80b83a1038623cc64782db1d3e0a340ee887504ce3d6409b8f47172606645c14267879a376c06288a51152) (q (ReplayFast.packedGroup 6 0x15a42b784b315220d2c53e87ab07b2040c1c943d98d4a1e4c17f8d888727060447e8d7711ee2f4432d86f908d617342968a0a8697285406289ad023a040c1438aa50bea11ea081c5570c0502ae55b8afd1f3e285201ac68115aa1a0455b884b158e2bac4348afd0cf21a1471586830cb600d41a580ab020613e42818a65154a430c55b8aeb152227c44b188f711fa23d45e888ab1862095c88183630a2a123a081c0bb064605fc57c89f1135a0e4c1388a2f07b2040c145873314ca23d406581b3028e20fc5cd828287b302ec1388a2f15f2292c154873311fa35dc09e875316021eac343846b08ea1bfc0e1824d1f210e4e0bf8393201204f443a87ab1fc50e4e54883a1145e00fc083828b0e6645c4532434b956e132c4d184d3083e2a42055c681156e2bf405584f90a062a9454883a107b102ae715817f0d022adc33c8afd10962b1c3418393083e02ac86188f518621d4c2588b010ad21eac6a985cb08ea014c0e1834a883f02cc2ab8389093d02ae14582b50e66299451780ab11e90e4e0bf8ab715fa2a446ac87fb11fe1d4c8618b010aae1eac3f2403582fe047432d900f14fa2be401a8a64850314bc6b7841f0a2d00d655b89a315d6430c47a8c31173224043ef883f11fa22ac6bb88f717a22a9406c89f1135a258c14c889908f61acc3fc88430fce206c0b78035072630c45cc80c9095a20cc00085fd050214541968331040e3a2201ac29915d6430c47a8c3111fa303c4d18aa501b22adc4f889631e22423c88184af017600d428183970722341c51780391e5204041b0809f212d22662b780cb1e212236552874f152d222e71586cb133d1c8e315872290ef212c3408ea290eb060477c48698d0221a4439c84b1d450b1e1638b008ddf1bbc51948719c6e12fa434c46903c9219e1be80788f47155c37344698f46219c18f831d08d1219e3d187910f1e1b7c1de485fa0ba2a7211dc35104760d2a412c8991049214e49f8c6512363f42428c4cf18d63532425ce2b022e1a14422c1e514122112424c68115a92116294841500f120a60c185030b91209600486d913d50fbe27483ee847708ec80847ff8b0e12fa3f2c5cb0ba2162c24047cb95f21d3c72f80051585099e14782668edb06cc1478eee87d70fac3e58e5d07d72be41f587e485eb1ffc17a8b4d194e1db23ffc7710abe1e023f2cad10fa3025c09b47cb800a1d3c56147c7862e0d2a1c6cba52196184427f838c8f5315042be8c69197d1e663a282b70f890a5e14b89fd14660a8c52746ef946a0c1452641f589fe07d21f5c7af15a104de09b8005214e0fac3d781e48dd329143a88a4c87d703fc07b84ff143104de3ae81850f3204dc11f83eb1fea09821f5c75d030a1e6409b823f063a09861de81e4847f1e44626823f04870c7c00441859c361ea457941378eba1e643e382430eba2b9419a879914be04dc54f86e914ee29143778adb0f9628a43e883eb0fca377c3ff8a0f05fe0c7c18e8185001240cc130845b09d632bc55847d184862b3a09bca450eba1ba453b828d026e07923e5c25503660a343e84137948a1d743cc8519067e0f5c1f582db026e2b6c32d8dc31451090e3ae83350f321bbc3748755157e28f452b8a6f0d4e090c0f2833f07ae04dc55e8b731445090e3ae86e90eaa29bc19a879914ae2afc3778a970f961f1c0f283350f32295c51e86e907d61f946ef8a07104a1e443c78fff0ad20ef47178aa9048630e416d82d8904b281c51e879905fe0c7c18e8185001240cc22d8261195e13ac55447ff8cb6291419a875d0f32297c3748a77051a2b944f289a10f221e3c23386a518b2002412180790ffe3f6c3b88adb05b63fbc5b6843f06be0e5c2fb8bd5119e30f462085d904fa04ac04f8f1a8fff014c5ef87eb82360b62374c7991276381c18b84410dd11f962838d8a8fa306645b981cf0d4a20d43c7883f05fe2d5a3e5c75514461a9c3a68ac7147a2dcc55e87c785ee07923e0c30510950206040817b0b1210e23d6c5991a911ea63aa8ac68f431b7436f80088f2b3f045424737948e1cdc5204297852e27fc51a47898c56083c0f2433f89ee0cfc3a147879f4613123b5c8591156303c42a8c3d03662e4c0cc905b07a2176a19ac7ad066a3ee23aec54d15921cf63aa8af48e772ae439cc75115610cd639c8693066a19ec64181e486370c6c1a647398f5a1db43b78fef0ab2079219ac68b0c461eb419a427584ea1db211cc24704721c8239bca371f8228e234bc1830f7e0d42343c1830a06174223fc5551bfd11865cb864708c23e8209fc47f027d170634b8c9a877b162c39b438d9cb21d0415e8e750b820e341de90ce86b719e4728413f8d022e843b6813f00ca08841ad8ec488ff1a1c3b68b6d087a11fa39bc58d00111c9627b8b8a8e4713ec710471b9f421184329456595c61c6c57189bb00f2159427b8ad68e373964365c38300f10b26164860b219e3962364c6c90d9600220d8c6b103621be21b4c7cf06d22cea38cc65308c2195a38bc6d91b791c563298659086a105a15cc4ff05721d12387c63515ae1ebc7b641c99ec219ac0e44433886636c2385c31f063a00222cdc59b00111bbe56186ed8eaa2bba374cff30f624012373c4f70dcb2f2c03c40a9815201e2368c7bf0dcd070e18d831903851b3e1d9837b07e112f61df84bf0b0a131425e84be8d77) (ReplayFast.packedGroup 6 0x40608085650f5e1ef43dc863b149915965268f6d0c5e04dc0808565034618ee5188a7f05422bec5718b010cce42e22b2cf6d0c5e04dc72085650f2504063148f6d0aca1ebc08081368acb293431d85010c3a1c345338f690f7a1f042e985650b9d1f0653f8afb160228c457181990cce327c4e94793960204dc884810190d218a462b81008e03068c09b46f788d23a8c3d782f481ef03dc01d463b8f723dba2f0c08300fe168a2e7c0ff1d450cfe26d833e875b020c03f83ad1221146655c8d4114cd0cfe056881084f313dc3d787430aaa164c28c8279067d170656186a9158116b664c8aec8b033c4c575422f8f563e9c1b3422d89ca40da102c6f90dfe0814117822c8a231dc42e0876e80c7018c34a89de897b316c27883b91896184c06884bf08ce40aa240c481098512ee03c85550bc1120625d84be885b1e343c7831d0b310e7e3a78a3d000a0e7a11fc79d047d106e1de85ac87d7406430643d7877e33b2079c09b01da03cc167c35900f103ce275809b206d03b6275842c813713ac07683d70f5e1d0c6c580f30f5e13ac1e7809b2336025c67683bf097e38fc1af8585083503ce3d784eb13ee155407985d1059e3efa1ebc3d707d6187c19dc4eb06750fae23484eb01da0f5c31d8ced077e12fc2be8ea287af13ac2348bfd041e31a41eb8b01087246021ebc46909d603b41f58c690e9610e483f40ed81da0f5c22bc4eb087312f403c43d789d6083c19dc4691d4615f48cf8541007503b607687af08d20cec12e8ea2867711a4308810180763a8a076c61109d60d1401f846901da30fc26184c50b0a2f3419d810102fe16ac1eb85f1169e08843bb8ea287af3024751410188d204042e8813d01721554751433b890210ec0318b4e81db13ac3a180ed067615a421c85cf08ae348a19dc46907ae0cec6b9439f8e96293219dc4690bda0fac27583450c2202ec3a183d7051603648e086f7160229fc57689b113ea2a4c518851105c20cec12a885510b2215c1818301188222ac4368581073e0ccc42181211a411bde6e3891910ae0a1c1428305235e4632131c587097e098c21c46d18d6641b235fca570a62294a253c78f0f1a0c741de42799fde129c079827888d311a409b46859e6e27ec14d8a328c7b0d6472c423f847e18f41de45ad84861e42258c7590e961a142d640c38ade030c258459b8b0a138a2ccc5990b351a1600281848d071efc135847d1a8d180e77b817c8a1f1e9c6e883bd0f1907360a781cd0a1e15da300ce1b000a41ea231c4c5097e034423145df877a1e4a2dfc15b02350c6e0bd831a88471fa4051819b0bbd06b6027842b08460d2c73381ac8b631afc5db450b83061efc2854597823e123c74b8f728af71414386457589ee2e3221bc4f717f50b3e21b82ce8aaf124c3fe80e4812b1abc15080948a5f331c1b98d6e8a2b02bc416450d8d5e14321f8c46f07c502f6135847d0c6606ac394867b0d161a4c6298c830da206042338701069a092405e43d98342326a1dac58901a217ea1c9c0a7212d0da6053827e86cf0ef43c8434b8bb2175c0ca8368868f058c80f42cf8902115c2c284be852b154c77b85a90b5633820d7c295035d06d67c681b48393013c0e4425789a6095a156c0050ae90a7e14687c0850313741a34197800a16fa0afc005032d03d60af82ac81a713641a540ab8aaa03d204dd0eb026d00de0028036806b001482a402d89ba45ba00ec86910961a0457e802d006a29f414f8aa501a6089c00e872f09ba136447a8ad5142a2a4441f8a7d1496299404d8ea3016e161c05540b78dbe1b7405f40ab8f2e0bfc30091a48137162406880b7098d0076340886915fa00d453e822715d600b414f80d310962b1c552867909522be44f889ad0cb61cb447b88fd17a235dc1c9852f06ce02ac1a58d6f092232a437f86f915220d84517824f0d4a3c4c35886af0c5a14541ec878d0f92026c140801d02861f5445e857a803b00742d884be850311d41da83f081371cb42978d6f05fe0d841a58a9111ea20fc47b880312c60a0404d8b63063a29940048283059e165a28acf130d4a155a1c9c6810cf22be44348afd15d60a7c01a872d11fa35dc01680d31096196c75183930df61a9428a82ff0aaf30843c785870f911456340867915f221a457e8aeb11fa35dc32d80350df61ac435989010fbe23d441f8e2b14fa089c4f889ad12c60474198832b14ca292c16e898723490e4e33c86811c5604744258afd14fa2be475189f1135a258c12987ed0fce0e4c35888970d0219e457c86f714fa095439688f5107e23f44418ad50b0e308417f8143063a29940048299050a0a0c05d80c10bea0fbc01983e115210e4e340884b15fa3a8c68483970ffe2b52069c68110963a8c34080d309d22b52069c6810cf22be457e8aa509961cb447e8d7714fa212c56389f1135a258c715811d0cb62a441a5839301a60f662c38ad487271a9436f86dd0df21bec004846d0286225a069c6810cf21e343cb87c909da034a1a5c52f06da35ba069cb63063a034c8188078853f1a04016888b0207138456a40358d022b54340802d109600d43d58876815714bc2108d6e806b3a8c7988cc1142100b64248681156e21a457e8035142a135c4258ac70cf22be45758e2b0cb602ac47b88fd11ea2f446bb883f0ea62c046188b9914ca0a7c70080c5005a))) (q (ReplayFast.packedGroup 6 0x23c021834713d2068c8d986670dfe26f40d188ed10720b9c77443c591161cba0d1c3c503450cfe154872f081e23f40d48d770c0e1a9477641a3867e08dc0d183e30bd61b5c4394433886e2762207c08d01120aa4782872e87c70cfc0d185eb109619fc32c43c58346071c42787f5067e068c32585ea868f0d1c0d181c70b223c921a3c1a31cc61a34588433f838e06940e38215067e068c72c433f8bce227432986570db23e82168c72f17663a1211bc1c7034608dc4ee868120f21c6c10a889c846f09b44e28237054226f211bc1a304da271411b89e90ba6071c046808f01e2303c41c886f11da422437f8eed05b6196c35286470eea18143288b41086509b672089d8846f068c0e3833513da08dc3da89c5055e068c04680890e5e23f460781d303523c9211bc6c50cf6194c32887210e3e0b4411b842f04da2f8432041a383460cf64de82e7851e270214ec29d1381068e19e89ed0c2e27a4021804500ce01a4035804105ce46cc0e380f1107223b419f89f10346276219fc08d011e199c37f433d85ce071c39788fd181e03c2174c3bf0c1a12fc1a384c485cf0b9c30989c90c1e18444f689bd05520ba44e489ed011a022426584d313a2276425f84c50b12407c397860d11fa06a480d42e993d227b40468089011e1ccc47e8d77181e220c74283e3031e0d8462f85f085cf184c4e48611137a0e5c4f682a9055a134c80c89d0855b022404783e1176a1cca102c63d1e4d01ce3ac907b1d462b5c039811500f101ce3ac802715fe3a8c83d884b15c6196c0398aa7136227d403c8a4d21ea435447b8c25187a2f4462085d706c20b4c09583c504fa2ae43af8712822b10541c28b97141101ce56b802715fe43cc3ac8ea3102241ec2a0917500120c4c0ff8229055a0454549802715fe0cf44258ae30cb612241918967136227d447b88fd11fe30f44848c411aee30cc2ec85d70ce20d845268073142e081457d840f02e2045c0ef40738a8201ca102c74f09be0aac17482e70a762cec102876308da0f5413b8b1701ca051407442ad804e2bfc3ac8ea320f60cf44258ae30cb6420a08ad07b0eb23a8c19e865b004e2bfc08a8a31055a420c571433d80f210542b242ad9096212208ac7591d4641ec08a8ae30c5a212c62b411595ae1d64751802715fe04540cb872f11ee30f42eb83610b85065e01390d515fd045632d86670d062bea080c26500c9009e013811502021c3c3c98b00822b0404013870f1602065c57d872315c6199c5268ad706f229fc17086350a023a8c2a08e8f055a0d845af884c804f045401385cf020218ac56b87af067a04da08ac027154e2b5c08082d3067e187c31d828b0576045415b8a4d142e13ac53f8ab91ea20b843808b008c77040419f861f15ae18ec37bc7af0e8118ee01385ce867f2b8c0138ad70c762ae4275874515f604dc37b8743004e2a9c5498ad702020aec5268a17067e068c3338b008e8b1d14080463b804e18ec19a85ce8c772a4c0138aa700762b245718ad715f604dc31d85310cce369237bc02700762b5c373c7af1d450bc62f485eb071606843d18064804f009c56b86f7026d065e56b84f713f20402013c02715c62b5c2a086e6804f2b5c74785410ba604dc76891751d5e3c840138ab905e2196c0cb469b8d361a3c807470383061a5c23b8b3f0e4e3014029870290ef1eac65b88a080eb161c3d5807510ed08be3d5822f0f1a1b8466f48a18f561e345ee86dd001121de3d58cc117ba00222cac7a710ee1384382859490ef1e9c6dd478d8f1e1e3418c83bc8e8b18c408a42ad8e8a12841458de482bf1edc713404d800a2b5c002804d15722bec0af8ae311422bfc2a2854116022a9c33388a309b22a4c86a8877055a41ea451c00502be2b8c55388a115fe14b44d885130b761cb482788f717a22484248812b149901360028afb02be2b8c4508aff0a5a26c428985bb009a15142a08b01154e199c26791111fa2336c47b8bd10e262932450c8a101fd02d61bd80b509451fde3fb828691430014738489d966601e20afc00515ae0014504854516021d3457a884b02bd0ab61b082ac9093212462b489b8e5a222e5dd86fe90ef2d8439748498c26011a416c0af149920462a091c2844308843ffc13b00c91f963de8f688f0f2b042988a9e8e3741e434082150bd21c6c32b472580f20dfe250849d01662c941bf45659bda065a080c10115ad148e27287871e71146613388ce820328c4526813f15f61464392862315c606642ba8aed09ee1ee40808a930e860a2c2918a17206e00c41b08dbf0366299a291c519027e2bec2ba8aed0e4a188c5718a310332040454984f7066a2c043dc8e4314fe299c1708267179e20dc467876d07a237ea28cc13f15f61ee428c8c47007604fc57d83351d4514660808a93146213ac2828a170a4614645764523946204045498505142e00c42758ab909962a9c09f8afb0c2e293429180ad054e39641b091270aad04fe09b856515c621a409b856515c604fc75180ff0a821f061c280788f2703fc74e45199572299c1d081b31bb622a442e8518827f1ebc649813e8acb04dc2b2863b83462c022b2c1010de2199c2b242f186c2174c54981ff05e21a9436d90d28acb1d642e9813715263a8c07f854122ea3a3c07983611da22ae42eb9189118200245c081ff05e21a9436d8b8915d9) (q (ReplayFast.packedGroup 6 0x1cbc35488fd13ca35dc0af86ff0cce27c2131c47313a2276407389b509da10e403a413980ea02f44e4815501e226e4044808f0271039e05e89c902aa022404584df01ce0cdc4e640e7817a272426f80b700ea11cc4e889d902aa0224045808f09c2098c47e88ff110630cc07480e7013e02ec26284c3072e0f042c483dd00120d8414a849e84c7137c16240b788e627444ec80bd1392271405b89b509be098c14e82c597fe26f214ec1550112022c47f890118661f7c07384e301762fbc4fa4263817a27244e280b7136a137c0aa80890116273419a82c4816f01d423989d9017a27240aa80f11372022404780b70273273426c81390e62277447e81a711060e5c1f040b793a213b44e080b7060a27d42c38911208502de27689c102aa0234045833110da215c6ab8bef098613ac4fa4075816e01d414e89c480eb02f44e4807509be26d426c89cd0996019c034804300d601040228bf908e627444ec818304c6161c5f781a31aa631ec06882cf88ee0022131c0f113720ad40c189f505a227a413586971fe6154c78c40b7817a272403a84df136a13644e684cb00ce01a4021806b008201145fc847313a227644e08155011a023c19e89e9016e27140c181a3059e27d20d1c7ab04c502de4e0833d13d20bfc0aa872b00d601a403380450082023c021830513ea161c5f78fff0f2e03444f886a5016e068c7a5433d85fe03c44dc850b067a271203ac06700d2010c0358041008a2fe44ec807513d20f8c03a89e913b21d2c7dd89f089d715f43a989d489c727040aa808d01160c1419842a18ea627d203ac1550e6a24043ef88fd1aee11cc4e889d9011a022c77682a10d4a1a9c4fa89e50b0e01d43cb8d01138911ce05e89c909a612a40aa80f113720224047873111fa220c4aa83e1072e182c30d89e91f2e106a0bdc1550e6235342659039139902f60bd89e9017a1a9420dc1550e5e2eec776431b8cba3d2a05ec0f1137202f44f086210c0d05ee021806b008a01a4020806701e226e405e89e10c423c94594859f0ea227d2029c63308fa37241de81ab0d0609ac369800902f60c6c02985cc817b02f44ec80bf938a270405f89f5060a0a7205fc35b017d0f8e1ad89f486cf3d5c4de435b8f4e143c6e886d308350cfe4e08155011a022c198833d85fe0c144fa87a71ba20d9a05fc9c502aa27a44ec80bf13e21cbc48087df034a26f205fc9c102aa0234047829d0e5e0c1447e89f51aee1e7437e86a5094d02f60aa808d011e02f44f4872f11fa35dc37e86a50d5e27d418b878f0f56276205ec15501e226e4044808b05ce26d405f89f105e61ed460080bd139a163c19bc731066b23fc61980e9015a26f205fc1550e5e03c44dc82e7136a05543958089011623fc61983350176039c05f89d8866b03c44dc82e713b21d644da872b0f7e0cd405fc0bf0e9627d219ac9b503a627442748c3f1eb63a8a173c26b05cd05de01c82b5030609c47eb816302c2180c1328176853b27040aa829c85cf0ad465042d182aa023404782cf8d5e3d2437e42a182aa0234047873511fa1abc6bc429da20a30ac2da421b8f3a0f3a0e9c9c102aa022404582e682730554044808f06e204e439941a38cbe2ca20aac9bd0526270205fc9ed09be135c26e89c913a2273423e8bef0b0e138c5c88c7b02aa02fa078c0f113da068c14e872e834726f447e8c0f043503c613a806700d2010c0358041008a068c5fc80f113e20cd44f486af1dda23b44688d17138103c64de80f113d2019c034804300d6010402281a317f2023404781d311da1bf4357827593ea11a44ec41d39072086a0d2c2e1211103c607889c50f76068c04589bd034a074c4e482751e3a25541b085ed045a26d44e6803b015a275463e87fd192109d64de8887107a086e4e0806700d2010c0358041008a068c5fc808d01120a3c19b41d380ce01a4021806b008201140d18bf90112022c4078cf7136a3cdc4e889c1018a06cc3fb41a5899611cc0338069008601ac020804503462fe426589c1036626f4147808d011227240e98835170220fc14380bb034a274426283970bf906964e087bb00ce01a4021806b008201140d18bf9131e13344da8e43139903c64de81c705420b84844886d107203c43a689e505c20a84844886d0ee638241ad41a38346069409b89ec834b086c4de833d008601ac02280690082019c0d18b29038e0234044808f034a27a41f1919505a223f40c78d77181e1bfc37e81d30cb61a940d485f1059e18320d2c9bd008601ac02280690082019c0d18b29034a183c13a833f081f1d344f84275937a086c4e2833d031e09d44f882e11886422213ac1c7034a183c72c85e704ea1ecc4ec41a5937a010c035804500d2010403381a31652071c0d2421b937a010c035804500d2010403381a31652071c2c889ed09d627a427781a5a366086c4f881a5081d13be27589e90c1e16444f6833d038e0b440c7807909de17ba275c9bd0b2227b419e804300d60114034804100ce068c59483e309d627c44b289d88b23068c09b456586f6127210dc2a90332086c6278e8489d70234047865f07890cfe19f89e9081f0aa4021806b008a01a402080671d6a46cc0cc82d087c701ac0348067008a010402191b31dd2313c6b4434781fe2752173c0c501cd08de3a785ba834708dc4f8808d00d601a403380450082) (ReplayFast.packedGroup 6 0x217446a888501ce02fc01d898d00ee230c4c2803b131a039c05f801f004a2fdc3a1898909963a2a078c97911ae217407380bf12fa158c145828f1be225d2073c9a912fa039c0118021050e2174480872e81d30084011828681cf0a4c4bc40bf92f202fc4d480e901ce260203ac0750e5d03a607489b10f562652074c0bf135202dc074898101e226943df899480eb01d447a40f1817e26a401180250d5e3a8439740e9817e26a4073c2a512fa158c42e8901220902fe011808b136225e407189a50e9637844d688d70f62217405f898081c71ee44ca40bf92d625f205ec789011d01de1458562807700ec4c880230042009403b89a9017a1f6c25b40bd8ada009c045c469132901de01d899100ee12a401080250832262404584cb09a626144ca8f8d119e235461e87fb096e15b44d880bd133202fc2eb8361178e1d3c4d640bf8cb602fc7fb89ac817f196c4cc866709622694363847d0f4e1c7a05ec4cb00ee388201dc03b132902de149897c807702dc01d89a9095202f420c898509ea262205bc03b135202dc05e8984816f00ec4d480b7135a00144d88023004a02fc4d286af0bfe22ac47e80e3130232ec4bc40bf807626a405b89ad0a8a008c01287b308fa04c42e385fd131215a446a84cf0ff612ba05ec023004a349429540b7800a1d2c4d8403b800a26c42f989950076023e3a589ac807700ec27b87af01ed01de03b80b712f101de4ca8077135218a44c28623134a18ac0118021004a11a409f86af0bfe23543fd808d1312097404740b780ee26a42f98023004200942fe88d511ae1fec41e80890c6a26140468989132a11a427b89b10e9626b43d780f7011f26442b684b6811b12a4266845c8113266400f89750eda25f203bc4a90be6008c01080250e56011c4c889790116132c26984cf09ae26144c4899512e201dc2fe88d511561fec47e84b70ad215b44d8808908fa18cc82c919481131cac2f98639197626043d5817680ef022c267898909a626144bc86250c5a01dc044408b965e3b7a044c021011218b44c28d5909a62cba044c9a50be61cac4ba863f05520e2404584cb09ae26544b8841f011217c2045c73319fe3b7a044c0251c56268482b8d3a80ef063c4bc89750046007c15481d1106a01d641f856280d718642ce4069a1ce2a0c26c8a9480cf1d3c2fb8abe80a7247c40a8652808b166482140438a6e38f2020c041008a27c2020c04113da010c09b82f50f5e2762021c04113da010c01d89d513b211a415040458e9608da021c9bd138203c44dc804113da187c02989c5086601044f689cd068e019c4e88053138a01144f8804301e226e402089ed0c3e14c448e89b50e922762029c04300ce274402289f1008227b407889b901160c1402980c5136a1d4c0fa834680cf03c44dc804113da187c22b89d880a70a3412c404581e226e402089ed008a187c37b89d8808b010c07889b9008227b430f808d01160a2c15d82b7136a27144e08305066221b442b840313a2083c4ec4043808209d44f6404180860114033806900d6010403a8b290ea2014c04489e880eb01d44e2805313d2239c4fa8cb905e6190203ac043008a019c034806b0082055403a81a900ee2fe402d86a51cf2014c4f4872f12021f7c329867b137a06944f8407780a627a40aa872f12021f7c03b89c509c602264fa835b13b101de07889b90c3609ac33e86c500ea06fc284806513b21efc0c087270cea0b3a029c15500860114033806900d6010402991b30e5e24043ef88fd1aee0234047841b0dfe1a9432e866713ca27c403b89f509c609b44e2407782aa0234045807705fe0cc418b89c480ef1e3c3ce89d880a701d40aa805313d201dc04480b713ca1cbc47e8d771dda1a9473d40b780a627a40338069008601ac020804501122fe403a81a9011a023c3538d3f166d022603a81a91382055407889b9037e02244e4872f11ea20fc14380bb016e132c26989d913a239bc26140b780a627a404489c902aa03c44dc872f11fa35dc77686a50c2a385c156408980ee26f40aa8089011635b44e680b7136a13745ff80ad186d02de4e080f1137201dc4de80750352055425e89d102f6276447a8901107e1f7c14380bb04e2271407381a513ea086c4f840778cb6014c4f48155011a023c1e2405380d601a403380450082010c02986790d16103c594405380a627144ec80f11372189c03a81a913820554046808b00ee27d405b82ff066221b442b836680ef014c03b89c4816f1e9c11c80b70bbd014e4ec80f11372189c03a87bf017a27d40298fcf047202de36681c480a703c44dc89d90f7e02f44fa8053139202dc4e68075035227040aa868f0d3602fc77b89b50b2a27440e980c50fb902f64ec80b7139a03c44dc86270f7e09ac62a80bd197102fe05b89cd13b2137c34d89b4817b1a2c5f0847e816f276407889b90c4e01d40aa80b71a9a1cc44e884d909ba27244da8c3b077202f405f40e780ea06a44e084e3060a1f5c43640bd84d606ac12383b6816f276407889b90c4e0554044808b11fe30cc05b89c504d61efc62a8ff3137a3fac4da80ad09ba03a205bc9010fbe0cfa03bc075035227040aa84e300ee21b203ac0bd02aa03c44dc808d00d601a403380450082023c02189d908e6274403a80b701ce26d427681830272098c30d861513d2068c8d9841b13ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1064580803715c2292c8bc896b0c5e1dac54840d981b23c2c56a40d994ca292c517828f0102185c57c803715c2322c20c8b0109fe036453e82c720ee095414f807905be03fc41b885510d6245c5c283310352021c1748ab7002a06ba07fc0371a522b82040c4ff0e7e0ae4040833515f1020620c86f10f8a41dc8bc8ea3002f3a3c2a0801722ea01e41ac82d4806f106c04080370c220cec07f89bb038103fe01b8ad5067603fc15e803715aa0cec308841916020bc43a98ac70ea2212c5794037806e0974579403790d2020456a841f006e1f0220fc4191fc9097620c8751160103fe20c8ea301fe2b5412e8436810302043118be515a90cee20c85ce810310642e7841b09ca0cec56a843701361ef411686110102152219dcad508320cec308862b22f10cee27284390676106e20c8ad50b9e3b5c751441988d22b52164c0090b3244ca0e0c1c10591103e21e84310a410a9e05380af054d101e6cb86f319650a261448a78880711845d141898aaa04ec112818900c9100620081e50aaa1cac20784030d7602cc6fb8c530e5e23dc61e840720de134c5458a891ed62a32207c1e50aaa1dd2204cae315ea3dac57d440383ca155426583e888030794395864d09761aea1f0c2a907c10fa62b2807887c73fbc6fb43e18332252a0e6cac9060a0e4456282af1d461ecc56182550e5e23f447a89011aee20fc3ef83310292073435b86b502ed07361578255060a048c67a8f45050a2df42128449039901ae30c86cd00d640721eec4a71d450f167be8a3c8787345c52b43bb8ea22b021dbc5271f7d0e4655d84690dce11a4013874b0fa22b1a1abc4690e96009a0cfc35d033d0af627b82bd12c1067e1dd918481233a8c0c28a6f0de200241c88a570e560a643e4872f14ae0a6475181850dba11143218ac7144623dc47a890117a2310441f87df050a0a0c6ae80bb035240f455f819f17de0fbc4468a8509b202445e288f5107e0a0c55f81b712021f7c6ae828511fa22ac4a380670326023404582971112031c20080f106c60d5a0c9c9010fbe064c37a8122833f295c14c8283037206dc1428ac70ba62aa406580e9102e067c4e98a3c87231b7425381e4871b28f41498a56845f0d7c03c4219843208bc5694219871a1e7c3b8876f062e11045698c9b0ab603d610c800503be03d408d438d8f3e1dc43b78781062e2f7c325878e86cf039c41781ba86a70594687434b887a3c0429140b7816e237c33b43478cba29ca0e0ce5907060704041807f07850d163b2917b16490cfe1a98078867b1b2c25143378e7e0cd63dc8ad485a30e2472c420181ca3b8a081c103156d005e168807902320cd43ac854b026e3abc2928f5f0812005c1008fef0d261dd219ac2cf05a301e48de84151d5e3f740fe8b97044a2d92167c005214d0b1657f805b15d9080603f8fdd04023abc2528b6508121ffa121c4971ffe1b7c36e8242857738e45168d6714c50ade63081390bed0ab655f8cb115090a9e078808a835b039404540419abe176a00fc01f008206b2150c0410845073602081cc853b010400f8596852f007c02086d0852b010400f834a839301040e440a38082028a12bc04104ad03e602080f884f3010400f876084eb0104419426d803e010459842638082209a12cc0410721094600f8041088508e600f8041104106be020801f035d08de020801f0971083e00f847a840b010483241b5808206d20e9c04111c1074602091248357007c02088968257010400f812a834b010445a41a38082007c1f4417b803e010472341778082007c77e415f8082007c6ad41558082094209fc041003e1c4a09cc04118dd04c6020853a81ef007c3e74003803e000a078c01f0f9903a600f8041162d039e00f80410ff10396020801f1085038e00f80410fa902fe00f80410fdd01c600f804100e102f602087d2816f01043f8405180820142047c0410fd902360208b3a811701043f44089803e01045cd40378a8200da03bc621104901d638b8688807716fc26240238b0a1624004401f92f2007c4d480b7004500963db85551275008e00f80751351008631083b909e2118a00fc9950076267400f89850c3a11a4280870d017d007e4ca808b1362023c13c80bd131a007c0128989099a00844cc8371011a229444183de804300844b8803b133a184401189810e922652011c02112e202f401d899d06460e3401180e31349008e01d899d004225c44bc86110046265423485050af626c41a289ad12fa153c4ba4021804201dc4bc4021817a26344c484cd0076267404489990c2225e400f8021015a03942ab881306c2310468d85ee811302f44c68989099a007c01083710112155a05ec0e9130203c44ba803b133a039c7418985017a2664011801f12f2416c41b8c3d1f0e26242728c4701e62652078c0e901e225c401d899d01ce3a0c4c28023003e008430f897917e625f414b898909b6468a074c03b133a039c603897512f225f405e80f112e20a9c7788835107e03a2078c03b133a039c05e89990046007c01084f312fa25e407b8975051e03c207bc61f0e8d03c60cc853c81cf265423487af017f023c4d840bd8076267430880bd135a083c4ca40bd817a1d3c4c840bd807626743088005136201e405e8204811302b44bc4077852225f201dcf8d11ae20f4078897901123e34078899911ae) (q (ReplayFast.packedGroup 6 0x28f43a58ac70f6e060416482a90556288c5038183062a05f42e58a970a063e0c54241818e962b1c1598181164a1532159c65b0e962b1c3db81db15860d2c35288fd1aee0acc26085cc8567156c59283ba83b70d2c0ed83570e0a1c1c3df869118a62f842ad8181069a1734134c24902ca119c00441db86ae1efc4208391158a28f40ed8a850d06288c154847d0f7e0d2c2aa8c9b152e0be413487290c322afc159873309ba133c5038aa9030631dc1bc834c85670d2c35288fd11560f0a0edca3d07222b141598abd03822b1c17281db144606641c48555152e2dfc5a589508713070456387bf1081076e15981c1158e2af43df8841147a0e44562852d0aaa0c5454b8a0706e2076a159c1c105650de6124802286af0704563434b86962b1c3db83570f1a1d721abc34b1c822b1a1a5c7591d4621dc70d434985ca0b22080c7b717c2198c1a4818102010c563db85550ab6326c2ac82f90ac10c4e189831486773eec56343378e962b2219aca570b4e0a1a176c7ab0f1a0bb45ee86e100110c4605e881e85e311e434342e587220e3456242c987221cbc562426f87222b14131c2a51479094e0648138833b199c15281951849019e1c88ac50cce441447b8c3d026223f46bb8909128e0b2465486ff04a6019c66383c480cf199c88288f7187a176447e822b115635dc484829904c61d7c12e806704de0672131c66712463df4172826285930e445628667220a23dc61e81310bb223f46bb88ab0362175c11588f5107e242414c894708420b2449186731efa0b94131808d16ae0ba618180e88593199c1c88ac5220a23dc61e81310bae108414c875f04ba28f4137d10511fa35dc33388ab036223d441f88f7188230f414c895d04de04a40af413187222b1488288fd1aee23dc4848c3d128e0a6433382c90ed23c1c2ec85d7084228f41378f7d025604a409842c987222b1488288fd1aee199c164844b0dfe094c4a388f7121230f414c85d90bae28f41378f7d025604a4663813085a30ef43e442c987222b14882829905920b4216ac9350ace09e2168c8f5107e23f46bb86670e9a1d2c49a825d04f10b261708a3c858f2af43168e20857b1bf437d820d084a023215cc4cf0a6e0a948098731085244b447b404387222b1415a88f717a2242426782b90cce30f402188f5107e23f46bb8c410532015c15e895d14790af614c81d902bd0ae629c8dad1245015e47a8c3111fa35dc3f080571b9a3d2a15ac391158a441452b42b392ca2b1a14fcaed000a2afa123cabd000a2b8a0ecc0cb050a05441bb40b1892645b40584031949a062c5538a17015a009c57f84dd14ce04b430981d9006230c41238ab9018a0a1c44f84b2848f184c0c58aa7004e2bfc26e80ad03b2312c1dc860b0352091c14380bb15ae414c2fd41d9907e00c20c5c0790c260e2414f82b30bde0ecc0c581d9034d0ace1e5829f0c260e242f78c5709fa069c38288ee8317411c1c4861318ae0f240c58455217d0a7e30982d0853701c482040378f3600da14bc79d012d0a3e367807884cf099c29a8531127e0232133c947152e14dc04640678be60a5c07486f9088e019a12ec9010fbe23d441f8303010e0cb20e0c7591d46386c3d386c707b906ce1c88ac5152e13740568bd109220aac620875f04f9003612e82af04aa1cbc48087df036623f46bb800d0eb633d20d9c2e522f90036157872f11fa35dc0e08255181e00340d983030d7d07063368660801b003400881d4836708d417f82af0e5e24043ef88fd181e35dc12a874f04ce01c405f80e301ca219440f8893011619bc1718ca90e9a1d2c199847104f20c440b781b30381099e54b875907ea114c35886b508a21aac42f866510a21e1c631858715510976157872f12021f7c12a875f065508b60468c0c83eb05bc19941c1856639b200bc357002d04de36f859881ff3fbc75483d920f103ce15a8d3081db2df41058cda8137026414240818e6e291201bcdd10f5a0b2200bc701002d00c644a88471ca5005e19d8031002e13ec31783368063005c548809b09ca0cdc31880371522026c040801700620edc07980ed145d03ce27287bb045a0d2c39f40ed94ca00c457581b30102285414d8a91013610645808a7d15aa307c42c80ed11560e5c5c9409b94ca00c45758081142a2adc04d898f145d026e00b8631066e13dc56a4031802e15d456a40178102005c272809b07ae148a00bc09b0102285401b8ae108322adc56a8017145e03cc3f28a9114ca292c6458685006213540628e9b013e16e475140f3802e2b5427b84191602026c040803720ee03cc30e875313062b1a079c08109ee368200bcad50136106430f8fe5002e04da06cc12300a311c40288892813710647f284191602026c46484fb01b203cc3d286350f3103ce20c8b01006e026c46484fb15c22bac2c08a2f1496299428c8d1681b310642c08b01006e026c46480d91d1e0d8484040d98b72020420c8b0106f218d47558a7d058e29943d48be9226e15a442b89191d7d026e01b8ae115d610642c08081079a460c0798e8f07ca0d845ea84f7130626aa040cad5006e2b8404081f515d610644db86310b02141c548809b156e3a8c5c48e8f1556233a040ca2f09fe00dc57084191602299406c8aeb0366020472187bb15f2378446782671495020606c808114fa28bc5328aeb0366) (ReplayFast.packedGroup 6 0x14347b184c7157e0f0480340ab80c213e4059849f06fe0e3a03bc8f5107e469448087df11ee310416d8fef065a09f412e841d01b60484116406b87222b140be8a6f05322a5c51e872f11ee31043a58751158e3c5456086811d520b6c7f7827b07160842033cac30e960cea006ca97001a2afc0338ac3000602ac1ab406782fa295c27a80531592019c1c88ac502fa29bc14c872f0d4a01ac55486b30d6224043ef80030f2e0bfc03b80cb018a039440d8497158e064c0b7902d147901de47a883f07222b140be8d9514dd01ae0018bef0b361e5c0b0831d19b1019e1c88ac502fa29bc14c872f11fa22ac27a80030af2345c2fc8397144606e40c091430752251c1c88ac502fa29bc14c872f11ea20fc00184f5159206046188205060608e47008a0700720fdc3508ac700860b1a029c391158a29bc52b82990e5e23d441f89130b421abc0498579050a14342568aa8801b2a5c0c58abd0be613d40be8a6f07222b1452b8299001a18643108ac3144604c43978ac711fa24040338d770fbe0bfc029400d952e00340358ac300ee02c2029c0531cae2b2416d8fd8816305f4537818b157a295c2f98131158e3c5427a80031f022b243a88ac10eea3cd47f7832102ae177203bc391158a05f4537818b157a295c14c8ac30e5e23d441f85f302622b1c17f80031b362aa427a80770ea22b0404b8345147a23ec50340778be6062c55e817d14de04c478a8ac709ea2b247ec879d031203f424f406b952e13d423e828e801b05f45378a57152e062c55e800d1446019c563804315860cdc23e87a700d5019e1c88ac502fa29bc52b829909ea000c0558ac30e5e23f44808d770fbe014c7738ac880a705f4537825507222b142aa8a570532000c2d08e5706620b6c0b487750b92196c0ae400d87222b140be8a6f14ae0a640c58abd0be6003423e8479158604c43978ac711ea20fc3508ac90b42014c05d91a51479014e0be8a6f03162af452b800d08fa2b0c2f98131158e1d4456082f507222b140be8a6f001a11f456185a103162af452b82990e5e1d4456085f302622b1c48087df11fe30cc47e8d771e2a11e423a846b0006366c27a85c500ce0cac12680771c8a06fc36d805305ad01de0b38fef022637da033c17d14de0b6c3ba865b0dfe0ca41c88ac502fa29bc14c8aa91dca0d1404f84011ee2281a006c391158a05f45378a57053213d4001800d158e3c542e485c702d21e743978ac9120216843ef8751065a2b0416d8df702ea01da006ca5703162af40be8a6f00862b0c0338ac90f4e1b346e485de8007000c006833680cf1d6474a4003958e3eec001400d86b6000e1208ac9077a0e44562817d14de2b0c11e8aa902ca15a44a38a570532003454284d30e6a23f447a88ab00ce2afc0018abd02622b1c3ce8ff48007251c1c88ac50ad208f45548ac314ae003454284d302fa29bc14c873511ea23f44558067157e30c441f81db0006281c19a892b1c65019e6188ecd07423f2425a86b104e9000e0be8a6f0ad2076c11e8ac304822b241de8a57001a000c27c84a700f216a45e54003950a2aa41c88ac509a60a6439a88f518623b3447e8c0f11ee2f441148947152e33244288377055a0e5c1ce80cb0192037c073860d1446201c00181a904aa341c0e783d1032202c2006c17d14de2b0c52b8245158e010c55e82411592076c0b2800d09ea3a642d4878e80870e445628067033a28f2006c24114ae09145638391158a2b0c0be8a6f05322b240ed834911ea30c447b8bd1047a2aa42b48a97099e33244288377140e0e5c05d8503094e16cc2db804314460034248809f03ad010e281817d14de010c01c8abd0c5a0fe2122c241159205940ed879d0f1d0906561856902fa29bc1c88ac504822afc357809314ad09060be8a6f04de1d2c5638ac30be60e44562817d14de08f455481db0ad20b2447b88f512022f44489883f0fbe1d445608241152e133c4288377072e295c2d0830b1d7e362406580151b5e039c05f8c1f105e207c0d481af02de182451181bd066218540c686f5184a2af2120c17d03b6191c64d823d1552025c2d78a570b4236243928a06847b08f42c38e95159108f67dd8a5702fa29bc1c88ac50b0e2b2414c8305047a06a451e8f5710ba2404164423d8b0e2b240be8a6f060a161401181db0ad208f447a89131d7e0aac0ff85c082cb076c2b4817d14de0e4456282ff02ca098c0418245048209a41548ac90b46295c14c8d6305573afc09a85c1157e40a438a42a9863a098a134c263063a2b247dd8e9484c705940be83bd0641076e352856903b6098c5648587077a1b5437186df157e2b040c28ac307222b140be8a6f1552251c17b8abd0cba37e47e28a85144628f415a82a514ae23d47b5831b00b615e4618836108d60e5c12c8a0d09963f642aa8ff70312127a131c17d0d4a15a452b85a10f062464616823d87222b140be910514dd076e0be8a6f07222b14131878515921a942b4817d14de0b2447a89131d7e295a0bec34b02fa0aa4564826903b61edc74a41db83b60aa41a5817d08ce08f42f086eb012e3a8a11ec2ab055205f41a58023047a0d341798ea285570aa40be85ab12763a8a154c17d06961eac3c583bd047a1b7c56082a9069a16ac3b8818485531d341798ac6830312fc554417d82fa04bc564417d9d2a1edc1e78391158a))) (q (ReplayFast.packedGroup 6 0x46408b8513082a046c0268007004e2c040398521006a1cb447b8c3d01521a9436487cb15ae045433380470bae0a7c1b086db03f502a6611916480e7001400380270a2604c408d804d1602105408b851b070a2b5c039906303fe0d0432c8aed0d4a36dc023c65b082a23f409388ab00ca17dc21f8b2a800f144c098811b009a105408c81170e96011c05483850cb605c43e580fb11ee23f461e88ab0bae0d841af8e29072e001c62881ff06822baa07dc017000a2bf43978d7305264702026cae10e96091a01ac131023200d461186c9082a1484023874b009900d600b8415000a04c408c811700ca00d4290832f1e9a103c2208a9916060d7c36483bf033d00d600b80050262045c03284cb082a146c1c2843f21f200d43a580fb093a2a9201ac065070a10fc265849d006904c603c884517d61054611846703fa2e5c11282d916ca09240034047822e147403c811b008e374c68f4047802e01e408d8ae10a3a046457e86c9008e001c36d916915d6196c22086a3024a049e47b88fd187a22ac2eb83610a3d011e00b807902362bf408c86c915f21a94570851d022e1b642328aeb008e25dc1b0843d00ca2e5c10f82230cb6175c4608b5d187a2e0447e88eb0bf21cbc37d81a90516072c0f68a2e8237046408b84151096117c8b48065080a002207dc01715fa12244d18f2103c903d600b8d0d15f9036e00280028167078c11d4017802e079204ac1ff1e6a19fc1a0403b83fa0b6403c8b9716660d7401d40918f42253203dc1ab051a0ccc8a482dd0359009e0138afe80cf0a944ae4055833231141f0827b024e028a029ccf51952112c16a400380062aea022c1ff1e6a0d048da811b086a077a021c8f5107e364c636400d98020bcc07d879f062e24ec3b78ca70aba157c07a400380a6000c021891100aa003450384ed0089010e1c88ac502fa29bc0338a3d00a60154152872f11ea20fc378800314ae003450384ed00f62b1c3a68ac100861e5c66287a0808728f452b817d14de0e4456282a500ce1cbc00186f100aa23d441f8053001a281c276807b158e010c55e82e112021f7c17f831d063e395c048407b84863ffc24b8c5905fe2c3c72a91a4801b28f41c88ac502fa29bc033805300aa0034152872f11ee310461e800303ba0fec16d8ac704861e7456085111eb62af4274879480a7014c52b406b854a1cbc38488f6803f0a9439788fd110623dc6208c3d12ba007a029cac907222b140be8a6f00ce003451e82a50e5e24043ef88f5107e244c47e88ab11ee310402a84a90de21d2c4b5830517e2250414281a900d6288c03d8abf00a6121409a84e9029e2a142d8817680f70e44562817d14de003451e82a50e5e23f444188f7187a01540018947163e2a1400f8abd2032069a00fc4d906e200b484b8d71014e007c0d2406b80aa0e44562817d14de28f41528ac900ce1cbc47a883f012a2afc1dd896b03521d2c56384a9012e073404986a507d5015651e8a5702fa29bc1c88ac5054a003403580671552133c6a688f717a224043ef8daf11ea20fc48988fd1aee310461e80b3158e46944a288fb01922fc403d841d1b663fbc06d83ed1036207409885110f3a2b2400a80e5049e015206dc391158a05f4537806701662b1c03d841d1fde003455482a51a9a23dc62089010fbe01ac5f888f5107e46940648945099e2f446d78913187a0cc48a482551446036c56480150ea203a456081311d521a042018c9a8263251c55e86690529036e0068391158a05f4537806715520a946a688f717a2133c03d88f5107e01ac8d280c912021f7c6d78c3d01662b1c3ce82f7157a19a40d1407b801a0e44562817d14de019c55482a51a9a23dc62089010fbe01ac5f888f5107e469406488fb128a133c5e88daf1862244c47e88ab01662b1c3788003128e02340d2881d023e05bc198832d229206ac13b80150fc22b243ce82f700f60adc6c78abe816701ac1c88ac5001a2aa4267817d14de019c244894705ca1cc447b88f512022f4441f87df1b5e357452b8a3d234a0ae40d9902d06220fb2035c06702fa29bc0598ac700d62af40218a5680d70e44562800d155205f4537806b1a9a23d4618812101b60c0452b4121829a054478840db824202cc563806701b61bc41c8817d0f861de40068ac514de2aa40358d4d12021f7c47a8c31099e12244a3875b0a6e015c07480e504720a6c40d8e010a7206ac13382e303e904860598ac7072205f45628a6f001a2aa4267806b1a9a23dc484901306c228f47be8411138d02ce0be80db0f3a02ca07ed16d015e175413f40db85fe000c3c8817d0167168456440b1988225045e88c3d099e14bc03b80ab023e04fc11b8cdb05ba074a055c48d1d26069203bcd6f0bb6066c0d2406795860cec0e08ac2801b019c564800d06b62b0a006ca3d02fa29bc1c88077158e2b1454b806b0e5e23dc620800d14ae010c47c8abd013e0cf2006ca57152e13e450384e1155201dc5638a3d00d60e44562800d150a1cbc3a68ac111ea30c441f80671592000c47d808505fe318c55f4077947a2a5c035806715920e4456285551fb21e7416d859307a501ae0be826f14dd019e52b8a3d02fa29bc1c88ac5060a019c14c806b157a1cbc47a89130ea22b0454b8043158e20fc47b8c411e2a1bc40068003128e25748d280bb00ee37dc05585a709c2) (q (ReplayFast.packedGroup 6 0x5c5514053802e2922023c0171425011600b863e807f005c5744035802e2b7a00ec01715a5001600282cf0309001600b8047000a000c3a78a6500f23a8c01a86d70f4200fc570801d15fa1b745258293008a0d847d0837d07060e045cb8a91111a019414084d902262854399817311ee2f4424784930a5a027c0a04045802e011c00280030e9e2bf45328a4b052601e475180350dae00fc570801d15d6014c2f8800500061d3c5258ea3006a1b5c57586a5008a28bc0a3807e808b063c00280030e9e00fc57081a10089014e3d0831f0dbe1a9439788fd115617dc1cb835f201a193c0ad82d8808b005c00280030e9e2bf41498079007e2b8402287330996268c0f28ef71795011600b800500061d3c55b8afd05263a8c01a86d70f4200fc570801d15d6050c352896311ee23f462088ab04fe17dc02283e5014e122c5524047802e0014001874f14ca0b6c75180350dbe1b5c0e2803f15c22bac57e86c70d4a292c02380531fe6087402e8dd7145e063c31682d680a7001401a8ea30f42000c3a782fd17ba2b52023c005006a3a8c3d08089002e0014001874f14960b6c75180350dbe01e436b81c514ca2bac57e86c70f421a9453e821d00ba375c2bc8a2f031e0e5c1f2911b01a24032022c5f90bee31840dc8138807f00fc01a86490cb6020c03f822f11ee0d847d4403f802e020c2e9800500061d3c75180350dae2bac57e86c70f961e8418f81430dbe1a944b1803f0c6e18e40388079012a29f403f8a4b0266299447b88fd1202016c2bc88ab036e06e40298499008e193c16c810b02b6044c0a9900d156e094c0228b67013a2a9404f84f5064e02d2023c017000a000c3a78a65012a04cc5258ea3006a1b1c03c86d70ba6020c01f863715fa08bc1b0804706f601cc44689a3072502560028ea3006a1e84044cbdd03c9010661e81b9036e011412983a9074e038c07288791126208c23886f90412028c020810d06ea029404e4071802e020c01f8089012a0b6c0028ea3006a1b1c36b85d30c6e000c3a78aeb0f961e8418f81430dbe1b74352896300f20b2c166807f1496195c47b88fd1f42102c62088ab1fe609f4050900d156e014c022816709323cac03840a1802e020c0028ea3006a1b1c3e580030e9e1b5c57587a1063e050c36f86a502c6126405084e910e1028604f8963156e03540228503014e128c5524095800a000c3a78a6481130014001874f01e9020e00280030e9e3a8c01a86d70d4a0e5c0fb88ab11fa01fe00b800500061d3c0928afc807f00fc03c4073802e0014001874f1d4600d436b8aeb15fa1b1c3e587a102861a944b18ab720ae011624382b6807f00fc022865680e305e450a4053800a3a8c01a87a10b1a0792022c017007e0014001874f1d4600d436b8afd0d4a08bc5258a650526011c022905703ed011e00b800500061d3c57e8a4b06c23a8c01a87a10dbe12a409b900d097e034450a802d02062a92022c0170ba6001475180350dae000c3a7836121021b7c0e2891f0d8e2bac3d083e503ca2f7448a82d6807f005c00280030e9e3a8c01a86d715d62bf43d0831f02861b7435289630c9e3e8401f82d916ca042c0ad8a650992292c55b8293008a016c47e8901036e06e445581f7056e0f941298b670fe60284552809f1692285201fc017081600d42e9800500061d3c75186d715d62bf436386df0d4a0b6c7f98a7d043a292c7e682a51976016c47b88fd03523104455827b03ee322c00b81ed03de1b5c57582d705820f940778137099100d601f8005006a1e5c7514035806a442a022c01700061d3c3978afc807f001475180350ca607fc1304035800a3a8c001874f006a00740268017000a3a8c001874f006a007433c803f085a1f242c389112032411201fc017000a000c3a78ab71d4600d433c801d14ca38ac57e8a7d044e17cc3e5811d0cb63a54321872f11fa23d46bb883f008a01fc18e80df075a02547fa8911145e16dc2d7861301ae014c01f82bf020e2852022c01700061d3c57e872f12021f7c47a883f14ca29f475187cb00e60bfc18f8007050a2d6c00481a90196111481e81af145d00d600b800500061d3c57e80470f962b8432d8a650106011403880090112044400b800500061d3c57e872f000a000c3a788f5107e23f40a18ea3006a2bac026c2ed03c900d600b88ab1aee0c8c001874f156e2bf44b18e95045606c405f8863061e0a145ad9123009a02ec01a8a15145e09c4548408980e20014001874f015101c600280030e9e196c0238a6500e246d403f81ff10021faa022c01700e21f2c00280030e9e2bf4751842d16c61e5c004858703fe1f2419180451496084c575829304be1cbc12588f5035220fc02d82870506053404440838106196c023800500061d3c53280711d4603ec0f287ab0bbd03ee00280030e9e020c054c65b008e29940388ea300e7005c3c782d10f2d01c600b800500061d3c57e87cb15c23a8c74a864305fe0c7418f8317001229f42228299220a309400388f711fa23d40c68c3d1aee20fc2eb8935050a02ec0548ab7019601cc038827910623f140de40a9802e000c3a78ea3085a1f245f783ef0b4a2232039c01715fa441447a883f12c60cfc0bd404d89a61ccc47b88f5187a20fc2eb83650409011e0028ea306b600d6001874f15a9001e14c8b272209001603c80050262) (ReplayFast.packedGroup 6 0x23fc619883b11ea30c441f88f7188202f40428753149a29fc5718a1714ce2ae438e8067018604e406283011fde039459e841d0115021609b8643017a15546fb8775023a196c3a9806101aa1cc447a8c31107e23f46bb88f7188230f45268a7f15c6285c5498afb14ce2ae438e8067010a030c09c830102be09e42378f4a826f02f43a9873c817b155405e81370007000c7544137800602f4084c5550ee237dc0c581171da240d40ad40bd800602f42aa87710eea302408b815b026e40d205ec0bd000715547f7810916da3a347678002817b04b42aa8771017a1dd2096c55513ee0534755815a817b0ebc39d90af11ea20fc05e8a3714a2280454980c5060a31b205ed0af11ea20fc0b081090d3a080c6ef865b00c2055c0ae82ff0dde02f475583d3025a12820aed0af11ea20fc0ae8161948a283c52f8af5018a44fc6364157a15e23dc61e86b911ea20fc47e8d7702ae05763a8871c82af1bbc7ae832505be1bec37f877d0d5611bc09eca67011a0402085c32b065a05ac08541398e6a23d4618875315262ae41ce856b095d04de0018e6502b504d612d8ae2825b16bc768815c824b29fc1578a3081e715cc079411b946208546be8f448057009c15286f10c861aac092802b1e963d14571865b1aca28c2085c16d035504260848eab0006056c21890348213128425285af08620572083c5550cb61dd403f82db171d040618082e881c7326c34987b3079d02f600181f905b102ce05e88b280c3008403080b301c6005c002801d05e60402081c2eb017a218202fd1690012054c0ae4039826e017c01c4079826a01e2080c7b71fd61ddc1328c9a81eb219c15840b98f6e050c3bb402180420a4c05c8a4b0166038c00b828b0586060c3db80f505f209941a840f580420a4c05c8a4b00c2005c3db8c9b108102e60108293073d018600b80e30166018405c800481e70e7425a40b984d6314c3da80f281670084096817d00a5018603080b9032e02cc00240b980c202e400b80f500c205d400b40f58d3221dc00e40b38ea21d4c04a80f5164901860108293012e35cc03080b900420a4c0718017020228fc0c185030f6e046c34e843b016504060108293002e390451f40f582ae035e08b8079026a000a030c021052628fc002810b01c6005c0c187b70236035c64d87b70166018421d806481af02e4083865b099613e439683ff020502e605c8681000902e601080b90526025c37440b9800a02e406b8313002d035e00b869501c60a2c080801c81730084071801701ea02e404b82930522011c06b81090b16060c3d5811b135e162c36e845b0d3e173208dc265044a3faa084c021012e0a4c00e40d798120bec06b40b9802e008405c8293147e2594525874b032d02e600e80b9002d03ce17d80f281eb00840718017051609ac31380f500a60074148811b008d03d6071801704d60084145812d0526046c51f40b992ca001203ec11702b500e609c813702a20572010c089025a005c52c818301ea3644084819701720084071828b000a1edc7f5824d04ca097c64d80390eee196c44d846b00fa1734004875302a1042604480b9025a005c1458a5903061eac3e340f5811204b414580b9002e038c135869714b102e600282f3002d00e626580f50046172a010c089025a296404480170516060c0b48039004211e405c8a670f56079a05cc77901c6005c0448039051605a401084790202470201cc12d02d2008407180170a060a2c05c8039032d02e6096801702ca0ef46a940398a06060c01c826521de02ce3db8c9b0ba100e61a787b721dd0086281828b01c600e400b8183021231e40b08fd7004229740c8813d17220fcc05c81970b0a008c87789e304be1edc82880b2827b038c00b828b08f211d400481c304be065c4f180b383e607ac11090ef0f6e02ca05cc503007220a41f9813d093602e20c8c0e30072140c1458017030631e40b08fd7076200a20b4c12d01c6005c0b48c7703d20d4c173418b822e000a0c4c5ad15f5051e0a1815c825304a40d241398272051c03241798ea2025203fc01d012a196c300807f043605e20c2c179012906063aa809482fb0a44023417b86ba3af20bcc751004d05d617980d6815b02b41518d190baa124a0b9ca79068e29da0b3cab10cba2ab2082c1051541025e51f80050f3a025c0b380da82e317a42f8862d042905a6096850b01c5059e3aa8a44825f161c097416581c61eac18c825f05161c44096404b8df6109437e40498096012202fc05f08bd058e2898416800714a4001415d8a42000a0adc5250005055e2a88002822f045c00141198232000a0a9c583000505462bf8002829b15f400141478a8e000a0a1c545000504e62a18002826f104c0014135882a000a099c40d0005012602481c8826308dc5e9412780220af2092d0f1004d046e3df870280c3018443a4115a156009a007c00f054d004e009826c82270a24041411190a6028201ec03d01390436666803e821709cc039410788b200d2081cd2b00b903ee8bb802681eb2c2404440ef98ca028200bc0170265038e00b82ba81bf005c16240d7802e086206ac0170d75034600b83e68197005c4e140b5802e2c32054c0171405029600b90668143005c4af409d802e29ea04ac01715e1022600b8a628107005c57b407f802e2bf2039c017151d01c600b8ab480bb)))) (q (q (ReplayFast.packedGroup 6 0x136453f89670072034c05f8d7122da14b475482db149a03ec7aa813903560ccc0b7881b103a039411a812704f502fe55c8003154e2a4c7c188f5186204842f9868111fa303c6bb84d914fe190c1b08ea51aca063c0928a31027209540e781d504620f5413c86fc80fb2ae40018aa715263e0c48087df11fa303c6bb84d914fe259c01c80d3013635c48b6852d1d520b6c07d893d065604e403e81aa81371a0453f83611d4a35940c78125146209540ea83d5023501965c483a1080d0046001800b05a62b8c5538afb15263e0c47b8bd109b200ac03280c30be6026c00880950196000c55384d922da0ff42548f8311ea20fc47b8c3d14fe259c533829906020c0c52682a1005a029c4028809019e3124143818d033206f2008c09b00ca000c1698ae3154e2a4c7c188f5186223f46bb88f717a2136453f8967157245b4090801114ce0a64180813901cd026e00182d315c62a4c04d80be81872b8c57d8a931f0623f445584d915da04d42fb85f90cd619a4624839b031a0ff40078a4c8137000c5538f8311ee2f4426c80950196000c55384d922da0ff42548f8311ea20fc47b8c3d14fe259c5338299013629348d282a1005a20140678c4904ee097205fc06500060b4c5718aa715263e0c47b8bd109b229fc4b38759157207c48b6801114ce3e0c47b8bd109b2032c48087df11ea30c447e8d77053204e444c81ab041e0cac335815504ee3122032c00305a62b8c5538a931f0623f444184d914fe259c6338065026a19ac334813d00d62932032ca9300060b4c0018aa715c63e0c47e888318ce24043ef88f5107e23dc5e88c3d09b229fc4b3875914ce0a6405f806515da04d407686690dea101c19581230bea3d5c0aa406594fe299c14c86a500062a9c26c89670c8617cc3238065149a032c03582a111d2238c36140bf95c62a9c7c188fd1106136455c916d017e2bb409a83a10de6365a05fc2991f0623f44418c6711ea30c441f86430be6004400fc89911d209e2008c9670eb2007c526400b8056002c534805f14e6000c5358a790eb23e0c47b8bd1187a13643a98010801700ac02f80bf001600ac05280c280cb326c0a6807b02b604cc08b806481870c141838309000601a439680c301c223d447e8d7711ee2f4400180f281ab1b6c36c80d701a903ce528806914b629544998371126245b4073c0e50146083a070c00314a5035e0a98008818701a439688f7187a1ad40728a5300d2296c528893306e245b406140bf805602fc06b40b3841e06ac335805180a21bf2008c52f06e233ac6598c4922da14fc33580110165035e052800300d21cb447a89130f061d4c2b480bc81ab1b6c36c80090232056a062c0a30189032e1b98ed8818b11c40d586fe817f02fc01540c3814632ca05fc6a50ea6050c05e815302a200240ff80d71e6502f603c814680173d7401580030226002c02fc75300731a0401c81430102017c0998fee80172a34550895112021f7c47b8bd1187a1364321875915ba0dc4675916d001502963a98095829a050c03d815b0266045c1f1400b95ba2a344ad8c490016331c10581d28103050c3ba407d8ade05141bb402b8056061203dc14d028d00ae015807b15ea020456d875300f90206001807b153e2a2c53b8af512ae1d64522806b0ea6007a03dc02b00f61d5403ec14d028601f43ba82cd02b501ee001875101f60252015c185000602045268a7f01f62bd43aa806915ea2bec549873111fa35dc441802b15722a9c4b3875914ce1cc448087df11ea30c441f88fd110635dc47b8bd100d607640528eb3090601ec04681a5103a34440b740a58d5a191405f80e70472207c3f38cfd02de01ec1b68db319524052015cab915260e7423683db06c200aa040c0030ea6020439c914b00d21cb447e88ab0ea22a2c5c48ae48103020400180690e5a23dc620875902861ba43a883af002e255c5458aef153e2ac403580a50eea0b6c7f78dd9083a063c2f885eb06c218548098a2917520692052c003153e01ac39688f51262005c0a189010fbe20fc47e8d7711ee31045e882f70cb630243b38117227e297c0b08bf103b224d40bf8b2902820db477a407d80fa3022040c0030eb20614034872d11ee310461e8081002e02543a98751075e2e9c56d8a8b153e250400f409585a61022045c2df0145000e0f28fbb0005011e2708f5a8007000c2aa8f811fb2011c5a680858302036a023c55500063e047ec8b4d000615543ce8fdb00063f6416d80970aaa3e0432a80610d3a10fc1e940039f76000c0238027010a05e2023c047000602162aa84f90e49011e00184f90aaa1b9400184f900c2155439788f7187a011c78f8114808f000c27c80610aaa16f424e809f06c202943a88adb020e175a001c00309ea15541f440039f760214065802700061d4c096400380a6022402380730aaa035403888fb018a215442c885b10ae1d4c62088830ff621b40798751012a000c029808300e602740508061006a042416d832d04fa042c070836f07e102162aa80bd026e02144fb84e1093a022c754868117960e2c09d8065042e195c38c816281173ecc24e87751f620d642b84085826e02f4030855501aa1cc447b88f511fe310441f8c31186620ec0428ea905b61d4c5268a7f142e2a4c5338ab90e3a3cac0628139050e0e640808cfb01ed021603080d50e62) (q (ReplayFast.packedGroup 6 0x200c6208bd1187a29fc4b3800b079a002444c80cb002a02cc2b580570466214405180c9089a0e8c40c80f1149a043c0ca89390eae145a00ac00900062a9c0138533105a047a008c02715722a9c267872d11ea30c447e8d7711ee0f343f08a67186220fc6208bd1187a009c267896700222bb4359852f03b2039401185151499004632185f3003e0022000c00101420274038802b00a6005448c885711a2004401f9143061a012a008c01100510056029800300ba00d4041809d0052002c05a8753001200fc7c280a10eb200f42b98015061a0ea475f88cf11aa23446a88c3d17a231043fd88ed09a23d8425b8051128202340d2880b019a0da4053827d092a0c942ea86fa807b02843a98009007e0f343ac803d10aa233c8a1804b83a2022201ecf850ea630f45e88c411ec22504017824f0d8200f447688d10bee450c255804b00a30dcc33485d68097069474b81b4807b012c028402f81d2039404680a310f900ae000808300521abc008803e8003000c3ac8001126e29ac53c8a7314da00f47e888f7187a2f446208753002e28d47b080f90a2a14bc0ca81a50539000601486430eb200ac017806b0002253c5568a41099e005c39888f711fa23d45e88c411aee22ac48987531f0a002456c8515061a083c01980b705ba08346ec4033885210ac247400180d600bc015802900160f3401988f711fa23d44808c3d188235dc4558913107e1f7c03989431476005c3a9894100122abc2fb805b000201bc0d8844f088e028c04987831e8a1bf440483251f95000602d88ab0bee1f7c02a806d06121e0c0a5814f029231b45b3833103460954051880910f606ec00083aa80ab016c02a86c1045615dc45b80a280ab01540bb809280e730c44898c4117a230f426787531f0a14bc00b800900060444267800b079a1d640398a43061a02cc3778dae80e7133c0338941011e02cc0d2880d0ae608cc6888e9701260332035c02f005600a400583cd000624fc54d8a951472005c39788f711fa23d44808c411aee22ac489883f0fbe019c3a98f8500122a7402d830d2286074402a8307049e1bf402580d880ab1cbc47b8c41187a039402a83670fb2022c67d402f805600a400586af005e01ac0088ad880d71ad435783cd0eb200cc47b8901187a2f4462087df0ea61dec3be8009155e254c748810d099e36bc03388510a5e01dc047836b02b100ce7e882ef0e5d00be0018011153900ae014864300061d644ad8aa115ba2acc2678a47002e1cc447b8753016100a600583cd000600a4254802f004e2bd45538afb15c6197452680fb188a1cbc2048a3111fa0dcc0168d77115616b457686f90bee06c4015402f801600a4274802f006601fc0b980170e5e23d4489883f11621d44572850d14bd011626e80ac8067000c0058029005e13a41e688b102f200cc0e3914b0952387c3a88a7715b62b9452280171976309402d88f711fa23d40ca8c3d1aee22ac1158913107e175c62881b10a1a0dac1d581bb10562202017c4e9077200b4019807f02e63de48ca8e3b11ee23f461e8d77181e22c43a88adb145209540cc8b8503aa06a4017860d0d4a3d1423583f306c2176a019c1790ea22b6c5228c45145100b62748621087100ae1aa847110fe2242014c00b00061d64014802d00562bd457d865d15c500b60b38ab280571d64001800b00523de400b8105116242a403f8d4d11ee2f440778c41099e196c3ac866b0cd203f43a98143034a33740984029830a00a44b38a7f15ea2a9c5718ab9149a03ec204872f184a0dcc09588f7168e31043aa8941015500a639c83af11620f348c5802b1c3e133c7e888f711fa23d45e88d7712261bec37c8f85049e36cc00b8028805704441e38339099e3f4400b88f7187a2f4462080670ea614bc28a8cdb0bae069409f402980ae0802011c88f0189002e01580230016017c01340238056008c00580950ea6009a011c003001601740398071099a00d40688083004e02843ac8023007e1abc3a98b891a06233c335866917a2123c09484928047002c013802b00231d4c004c143017a03540a98151001207fc03c8658801700ac001800b14fe2a9c5498f8309b223dc620801100660114035802d05b61a045498aa71fde29341408a1700463a940c784e6804713b487283810ca245a48c2802900461194263402d80062a9c3408f35004629340168a1709da1202035cea90a5a35ba022c02b00221a040058afb15260d8475285e9031e01ac0228ba3149a326c2f18ea880d7000c5538f8311fa303c6bb809a80670044001800b154e2bec5498f8312021f7c47a8c3111fa220c47b8bd109b229fc4b3802b157201f4576908f1ab20e840a78ee100d602fc0f88d7122da0f6c1ef809901ba14b42368ea903560b6c06187e3103600cc0b782af0665030e40280e50602033205fc00300162a9c55c8a9315f63e0c47a8c310056004403e8aed11fa22ac4b3836314ce095c01c406b80162ae40018aa715f62a4c7c188fd0056004403e8aed0d0222ac03590e5030e1942035c00b1572000c5538afb15263e0c47b8bd111fa220c015801100fa2bb41d08ee111ea30c46ac908f029e1a0448087df09b229fc4b385e9008a2e8c52680fb193601ac75482db00720cac09c81aa80fb2ae40018aa715263e0c47a8c3100fa048448087df11fa35dc47b8c4117a2) (ReplayFast.packedGroup 5 0x3eec00b873311ee23f447a8c3d17a235dc44188ab18622eb4009800f0eaa2bbc52f8adb15622b940328899090e2e640048a7680271d5454f4011847e000600081e4801f14cc850400b8a5a326c00d848f04060dac00740019f76005400880010016008c009801f1df60244010868109d2009c7548c9b0ab600ea013cfef070e018a011c06100460044005802714fe299c57a8aed031215e41cb875509d2001a013c3af1162008c005801109d2330c39788f5122620fc286916a8047002c00884e90002184c21c40218d0218b46f380fe802301840088015804e000402f81848023000400886430ba6002c1e680030eb200e4009801515da29fc5538afb1572299c526872f099e23dc47e88f517a231046bb883f186225040ec84851732039444788dd003e1a9410780330cee11c4104401f8d02191c3298c9b02e2078475440158022017c000401380021a0407a800a80230ebc001801312ce2bd45538afb1572299c2678d4d11fa23d4455883f186200442d68aed1a7617e45ce86bd04b21d545338239128a2932008c00300262a9c55c8d4d11ee31045e884cf15ea1d54000800b0c26000c55382f7028600446048767149a00c408b817f0282027c72940138006004c8a58cc30e5e23f447a88ab122620fc39c917f0222450c2b987510efe081452f40138ea6000400582f700061d640a1801118121d9c08e81170ea21ba44ab8a9f156244fc2678d4d11ee23d44808bd1188220fc3ef8bf102c205fc0a0809f023e124c21381a4802302040f082b080030004008802680030084000801114fd001e0a684be80030044571801f15da00040018aa712ce002c39788f5107e23f44558d7711ee310461e801509d20f345338487000e037c2fb8049072e29344a0802300120c0c00940238e5e23f445585f7072e318447a883f1aee23dc620844703620e9437e8669001e09f419280139a5e0a12003c01115c6002c001872f11fa22ac00a801f15da299c2438aa712ce24043ef88f5107e35dc47b8c41187a0f34358802300120c0c043825d000e0a141988207036e031c37a80130bad008e0018aa71282293200fc01115c6000c553800b0052000439788fd181e35dc47b8c4117a200541dc802d149a28c40cc8b8503521834352807519ea0ed40228a16802b2bec008c001014a00a2004c0e5005e013c0114001800203ec0008a670006002c014800114fe2bec5718011004e2ae455384cf0e5a23d4618883f11fa22ac6bb88f718822f4461e8967079a002457680df0bee450c2438c61173a0964024852f03b2094411c851500810026013800315f62a9c267872d11ea30c447e8d7711ee))) (q (ReplayFast.packedGroup 4 0x260978000800f000c000800d00060134000400383ca00044b280011c82001c0048003154e137450b84d915262bd43aa800a800f00044b280011c82002400b84cb0ea6001a00ac0151535005e004800300d202a43a9800b80020bcc0c187b7028602e417886870d3a11d41898342800f00043db814300f6053400385c7085e05ea004c00112ca0004720800915c62bec57a865d00062a9c0008061149a1ccc47b8c3d17a243142ec812b05e60162004d0a90006002439688f7187a387c29788fd11562f448a580010f6e229c3a88ae514be3184005893a801300248544015953e28e407590708013000c03087311c3e23dc61e80090ea60004179814d01721d4458f865b19662a2a004c00300020c8c3ac8061001214b464d8203002a259c5538ab915c629343998b47202623dc0578373020604c200ac0090ea6050a009ce41000100262f2800080070094000c1e500021e7417b81e500020a5c000808500020a5c00484cb00021e7406d80031eb6004600984cf0eaa2ac2004c001052e00040048fff05fe1e746dd85870022025c00b80db000600dc385844508ca1ccc47b88fd11ea30f45e88c41115620fc5d68015001e1d5453b8aef14be2b6c5728067050a121c01780bb0182131c2768a0e802b010c52940098022000404b80db0006) (q (ReplayFast.packedGroup 2 0xc06d81e500261bb4000800303ca0bb400980db0016001c00880088017000c0f2801300020bb43cf8f31008e161c6dd8009003232d426583948013000c0f2801300c2000404b80db0e6623dc47e88f5187a2f444558c310012002c007875515b6297c5588ae501962e6444c8f61090e2ca2005cc3d0029) (ReplayFast.packedGroup 1 0xa00040f2800301c61ed47dc4003800e00047208003000e061406d80130301001e00e80038002000c4b281e48007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  intro h48 h52 h58 h59 h61 h64 h89 h93
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3401,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4020,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1876 u5 5),Z2626⟩,⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1339,Z4102,Z1339,Z1339⟩,Z2060,Z2784⟩,⟨⟨Z575,Z3864,Z575,Z575⟩,⟨Z1539,Z4167,Z1539,Z1539⟩,Z2266,Z2886⟩,⟨⟨Z781,Z3953,Z781,Z781⟩,Z1725,Z2411,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3473,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1100 70),Z4038,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1918 6),Z2683⟩,⟨⟨Z424,Z3718,Z424,Z424⟩,⟨Z1386,Z4119,Z1386,Z1386⟩,(R (R Z2166 u105 105) u122 122),Z2804⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1585 u91 91),(R (R Z2323 u105 105) u125 125),Z2907⟩,⟨⟨Z884,Z3969,Z884,Z884⟩,Z1754,Z2433,Z3295⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3528,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1150 71),(R Z4056 u90 90),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1951 70),Z2699⟩,⟨⟨Z480,Z3775,Z480,Z480⟩,⟨(R (R Z1424 u90 90) u91 91),Z4135,(R (R Z1424 u90 90) u91 91),(R (R Z1424 u90 90) u91 91)⟩,(R Z2218 u105 105),Z2824⟩,⟨⟨Z682,Z3918,Z682,Z682⟩,Z1628,Z2356,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z945 u81 81) u91 91),(R Z3985 u91 91),(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1789,Z2479,Z3311⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1196,(R Z4073 u91 91),Z1196,Z1196⟩,(R u71 Z2000 71),Z2756⟩,⟨⟨Z538,Z3817,Z538,Z538⟩,⟨Z1494,Z4151,Z1494,Z1494⟩,Z2250,Z2849⟩,⟨⟨(R u71 Z729 71),Z3934,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1693,Z2377,Z3178⟩,⟨⟨Z989,Z4003,Z989,Z989⟩,(R Z1824 u52 52),Z2579,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3422,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u6 Z1073 6),(R Z4024 u48 48),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1883,(R Z2643 u113 113)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3661,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1347 u59 59),Z4106,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2117,Z2788⟩,⟨⟨Z579,Z3874,Z579,Z579⟩,Z1544,Z2270,Z2890⟩,⟨⟨Z789,Z3957,Z789,Z789⟩,Z1733,Z2415,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3495,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,Z4043,Z1110,Z1110⟩,(R u6 Z1924 6),Z2687⟩,⟨⟨Z433,Z3724,Z433,Z433⟩,⟨Z1390,Z4123,Z1390,Z1390⟩,Z2170,Z2808⟩,⟨⟨(R u6 Z651 6),Z3904,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1601,(R (R Z2327 u105 105) u125 125),Z2911⟩,⟨⟨Z898,Z3973,Z898,Z898⟩,Z1763,Z2464,Z3299⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3564,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1156 71),(R Z4060 u90 90),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1967 7),Z2729⟩,⟨⟨Z490,Z3782,Z490,Z490⟩,⟨(R u93 Z1457 93),Z4139,(R u93 Z1457 93),(R u93 Z1457 93)⟩,(R (R Z2222 u105 105) u123 123),Z2835⟩,⟨⟨(R u7 Z695 7),Z3922,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1635,Z2360,(R Z3104 u122 122)⟩,⟨⟨Z952,Z3991,Z952,Z952⟩,Z1797,Z2483,Z3316⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3614,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1204,Z4090,Z1204,Z1204⟩,Z2005,Z2765⟩,⟨⟨Z553,Z3826,Z553,Z553⟩,⟨Z1500,Z4155,Z1500,Z1500⟩,Z2254,Z2855⟩,⟨⟨Z739,Z3938,Z739,Z739⟩,Z1699,Z2382,Z3200⟩,⟨⟨Z995,Z4007,Z995,Z995⟩,Z1839,(R (R Z2588 u113 113) u122 122),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3432,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1079,Z4028,Z1079,Z1079⟩,Z1890,Z2675⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3691,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1378,Z4111,Z1378,Z1378⟩,(R (R Z2140 u41 41) u58 58),Z2793⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3879,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R Z1560 u29 29),Z2274,Z2898⟩,⟨⟨Z847,Z3961,Z847,Z847⟩,Z1743,Z2420,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1938 70),Z2691⟩,⟨⟨Z442,Z3745,Z442,Z442⟩,⟨Z1394,Z4127,Z1394,Z1394⟩,(R (R Z2193 u41 41) u59 59),Z2812⟩,⟨⟨(R u70 Z667 70),(R Z3908 u90 90),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1612 u64 64),Z2335,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z905,Z3977,Z905,Z905⟩,Z1774,Z2468,Z3303⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3570,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1176,(R Z4065 u91 91),Z1176,Z1176⟩,(R u7 Z1977 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z507,Z3787,Z507,Z507⟩,⟨(R u93 (R u89 Z1465 89) 93),(R Z4143 u48 48),(R u93 (R u89 Z1465 89) 93),(R u93 (R u89 Z1465 89) 93)⟩,Z2227,Z2839⟩,⟨⟨(R u7 Z706 7),Z3926,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1639,Z2365,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R Z975 u52 52),Z3995,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1803,Z2487,Z3320⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3619,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1213,(R Z4094 u48 48),Z1213,Z1213⟩,(R Z2033 u48 48),Z2770⟩,⟨⟨Z564,Z3830,Z564,Z564⟩,⟨(R u93 Z1510 93),Z4159,(R u93 Z1510 93),(R u93 Z1510 93)⟩,Z2258,Z2859⟩,⟨⟨(R Z763 u48 48),Z3943,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1707,Z2396,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z1001,Z4011,Z1001,Z1001⟩,Z1846,(R (R Z2592 u113 113) u122 122),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1093 70),(R Z4032 u90 90),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1901 u69 69),Z2679⟩,⟨⟨(R u1 Z370 1),Z3712,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1382,(R Z4115 u48 48),Z1382,Z1382⟩,Z2154,Z2800⟩,⟨⟨(R u93 Z622 93),Z3883,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1569,Z2304,Z2902⟩,⟨⟨Z860,Z3965,Z860,Z860⟩,Z1748,Z2425,Z3291⟩⟩,⟨⟨⟨Z187,Z3510,Z187,Z187⟩,⟨(R u71 Z1142 71),(R Z4052 u90 90),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1946 70),Z2695⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3752,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨Z1420,Z4131,Z1420,Z1420⟩,Z2203,Z2817⟩,⟨⟨(R u70 Z674 70),Z3914,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1620,Z2348,Z3096⟩,⟨⟨Z916,Z3981,Z916,Z916⟩,Z1780,Z2472,Z3307⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3577,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1190,(R (R Z4069 u48 48) u91 91),Z1190,Z1190⟩,(R u71 Z1993 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z527,Z3801,Z527,Z527⟩,⟨(R (R u93 Z1478 93) u125 125),Z4147,(R (R u93 Z1478 93) u125 125),(R (R u93 Z1478 93) u125 125)⟩,Z2237,Z2844⟩,⟨⟨(R u71 Z721 71),Z3930,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1670 65),Z2369,Z3158⟩,⟨⟨Z980,(R Z3999 u48 48),Z980,Z980⟩,Z1817,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3333⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3641,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1290 u25 25),Z4098,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2048,Z2780⟩,⟨⟨Z568,Z3860,Z568,Z568⟩,⟨Z1522,Z4163,Z1522,Z1522⟩,Z2262,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z772,(R Z3947 u90 90),Z772,Z772⟩,Z1720,(R Z2406 u48 48),Z3211⟩,⟨⟨(R (R Z1025 u5 5) u29 29),Z4015,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1850,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3403,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,(R Z1878 u5 5),Z2630⟩,⟨⟨(R u71 Z313 71),Z3656,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4103,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2061,Z2785⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,Z1540,Z2267,Z2887⟩,⟨⟨Z784,Z3954,Z784,Z784⟩,Z1727,Z2412,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3488,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1102 70),Z4039,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨Z425,Z3719,Z425,Z425⟩,⟨Z1387,Z4120,Z1387,Z1387⟩,(R (R Z2167 u105 105) u122 122),Z2805⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1587,(R Z2324 u105 105),Z2908⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3970,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1757,Z2434,Z3296⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3546,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1152 71),(R Z4057 u90 90),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1952,Z2700⟩,⟨⟨Z481,Z3776,Z481,Z481⟩,⟨(R (R Z1425 u90 90) u91 91),Z4136,(R (R Z1425 u90 90) u91 91),(R (R Z1425 u90 90) u91 91)⟩,(R (R Z2219 u105 105) u123 123),Z2832⟩,⟨⟨Z686,Z3919,Z686,Z686⟩,Z1631,Z2357,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z948 u81 81) u91 91),(R Z3986 u91 91),(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1794,Z2480,Z3312⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3610,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1198,(R Z4074 u91 91),Z1198,Z1198⟩,(R u71 Z2002 71),Z2757⟩,⟨⟨Z550,Z3818,Z550,Z550⟩,⟨Z1496,Z4152,Z1496,Z1496⟩,Z2251,Z2850⟩,⟨⟨(R u71 Z730 71),Z3935,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1695,Z2379,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z990,Z4004,Z990,Z990⟩,(R Z1825 u52 52),Z2580,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3424,Z35,Z35⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1884,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3665,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1375,Z4108,Z1375,Z1375⟩,Z2132,Z2790⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,Z1552,Z2271,Z2891⟩,⟨⟨Z791,Z3958,Z791,Z791⟩,Z1736,Z2416,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3498,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1116 7),Z4044,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1925 6),Z2688⟩,⟨⟨Z434,Z3733,Z434,Z434⟩,⟨Z1391,(R Z4124 u48 48),Z1391,Z1391⟩,Z2175,Z2809⟩,⟨⟨(R u6 Z653 6),Z3905,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1609 u64 64),(R (R Z2328 u105 105) u125 125),Z3052⟩,⟨⟨Z900,Z3974,Z900,Z900⟩,Z1768,Z2465,Z3300⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3566,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1158,(R Z4061 u90 90),Z1158,Z1158⟩,(R u7 Z1968 7),Z2730⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,⟨(R u93 (R u89 Z1459 89) 93),(R Z4140 u48 48),(R u93 (R u89 Z1459 89) 93),(R u93 (R u89 Z1459 89) 93)⟩,Z2223,Z2836⟩,⟨⟨(R u7 Z701 7),(R Z3923 u48 48),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1636,Z2361,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z956,Z3992,Z956,Z956⟩,Z1798,Z2484,Z3317⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3615,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1207,Z4091,Z1207,Z1207⟩,Z2011,Z2766⟩,⟨⟨Z558,Z3827,Z558,Z558⟩,⟨(R Z1505 u29 29),Z4156,(R Z1505 u29 29),(R Z1505 u29 29)⟩,Z2255,Z2856⟩,⟨⟨Z745,Z3940,Z745,Z745⟩,Z1701,Z2393,Z3204⟩,⟨⟨Z998,Z4008,Z998,Z998⟩,Z1841,(R (R Z2589 u113 113) u122 122),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3433,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1892,Z2676⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3696,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1379,Z4112,Z1379,Z1379⟩,(R (R Z2141 u41 41) u58 58),Z2794⟩,⟨⟨(R u93 Z609 93),Z3880,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u93 Z1562 93),Z2276,Z2899⟩,⟨⟨Z850,Z3962,Z850,Z850⟩,Z1744,Z2421,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z162,Z3506,Z162,Z162⟩,⟨(R u7 Z1129 7),(R (R Z4048 u90 90) u91 91),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1940 70),Z2692⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,⟨Z1395,Z4128,Z1395,Z1395⟩,(R (R Z2194 u41 41) u59 59),Z2813⟩,⟨⟨(R u70 Z668 70),(R Z3909 u91 91),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1613 u64 64),Z2336,(R (R (R Z3076 u52 52) u58 58) u59 59)⟩,⟨⟨Z907,Z3978,Z907,Z907⟩,Z1775,Z2469,Z3304⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3572,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1178,(R Z4066 u91 91),Z1178,Z1178⟩,(R u7 Z1978 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3789,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,⟨(R u93 (R u89 Z1466 89) 93),(R Z4144 u48 48),(R u93 (R u89 Z1466 89) 93),(R u93 (R u89 Z1466 89) 93)⟩,Z2231,Z2840⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1640,Z2366,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z976 u52 52),Z3996,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1810,Z2541,Z3321⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3620,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1214,Z4095,Z1214,Z1214⟩,Z2038,Z2771⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,⟨(R u93 Z1511 93),Z4160,(R u93 Z1511 93),(R u93 Z1511 93)⟩,Z2259,Z2862⟩,⟨⟨Z766,Z3944,Z766,Z766⟩,Z1710,Z2399,(R Z3208 u125 125)⟩,⟨⟨Z1002,Z4012,Z1002,Z1002⟩,Z1847,Z2594,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3469,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1095 70),(R Z4033 u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1902 u69 69),Z2680⟩,⟨⟨(R u1 Z373 1),Z3713,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1383,Z4116,Z1383,Z1383⟩,Z2161,Z2801⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3896,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1570,Z2306,Z2903⟩,⟨⟨Z863,Z3966,Z863,Z863⟩,Z1749,Z2427,Z3292⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨(R u71 Z1144 71),(R Z4053 u90 90),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1947 70),Z2696⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,⟨Z1421,(R Z4132 u48 48),Z1421,Z1421⟩,Z2205,Z2818⟩,⟨⟨(R u70 Z676 70),Z3915,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1621,(R Z2351 u48 48),Z3097⟩,⟨⟨Z919,Z3982,Z919,Z919⟩,Z1783,Z2473,Z3308⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3578,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1191,(R Z4070 u91 91),Z1191,Z1191⟩,(R u71 Z1994 71),Z2753⟩,⟨⟨Z528,Z3803,Z528,Z528⟩,⟨Z1481,Z4148,Z1481,Z1481⟩,Z2238,Z2845⟩,⟨⟨(R u71 Z723 71),Z3931,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1673 65),Z2371,(R u61 Z3166 61)⟩,⟨⟨Z981,(R Z4000 u48 48),Z981,Z981⟩,(R Z1820 u52 52),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3335⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3642,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4099,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z2051,Z2781⟩,⟨⟨Z569,Z3861,Z569,Z569⟩,⟨Z1523,Z4164,Z1523,Z1523⟩,Z2263,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z775,(R Z3948 u90 90),Z775,Z775⟩,Z1721,(R Z2407 u48 48),(R u61 Z3225 61)⟩,⟨⟨(R u93 Z1032 93),(R Z4016 u90 90),(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1851,(R (R Z2617 u49 49) u52 52),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3410,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1879,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3658,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4104,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2062,Z2786⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,Z1541,Z2268,Z2888⟩,⟨⟨Z786,Z3955,Z786,Z786⟩,Z1730,Z2413,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3489,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1103 70),(R Z4040 u48 48),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1921 6),Z2685⟩,⟨⟨Z428,Z3721,Z428,Z428⟩,⟨Z1388,Z4121,Z1388,Z1388⟩,(R (R Z2168 u105 105) u122 122),Z2806⟩,⟨⟨(R u6 Z648 6),Z3902,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1589,(R (R Z2325 u105 105) u125 125),Z2909⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3971,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1758,Z2462,Z3297⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3551,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1153 71),(R Z4058 u90 90),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,(R u61 Z2702 61)⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,⟨(R u93 (R u89 Z1455 89) 93),Z4137,(R u93 (R u89 Z1455 89) 93),(R u93 (R u89 Z1455 89) 93)⟩,(R (R Z2220 u105 105) u123 123),Z2833⟩,⟨⟨(R u7 Z691 7),Z3920,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1633,Z2358,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3989,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1795,Z2481,Z3314⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3611,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1200,(R Z4075 u91 91),Z1200,Z1200⟩,(R u71 Z2003 71),Z2758⟩,⟨⟨Z551,Z3823,Z551,Z551⟩,⟨Z1497,Z4153,Z1497,Z1497⟩,Z2252,Z2853⟩,⟨⟨(R u71 Z732 71),Z3936,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1696,Z2380,Z3198⟩,⟨⟨Z992,Z4005,Z992,Z992⟩,Z1828,Z2583,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3425,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1886,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3675,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1376,Z4109,Z1376,Z1376⟩,Z2135,Z2791⟩,⟨⟨Z587,Z3876,Z587,Z587⟩,Z1553,Z2272,Z2892⟩,⟨⟨(R u1 Z795 1),Z3959,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1741,Z2418,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1118 7),Z4045,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1926,Z2689⟩,⟨⟨Z437,Z3735,Z437,Z437⟩,⟨Z1392,Z4125,Z1392,Z1392⟩,Z2188,Z2810⟩,⟨⟨(R u70 Z661 70),Z3906,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1610 u64 64),Z2329,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z3975,Z902,Z902⟩,Z1769,Z2466,Z3301⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3568,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1163,(R Z4062 u90 90),Z1163,Z1163⟩,(R u7 Z1971 7),Z2736⟩,⟨⟨Z495,Z3784,Z495,Z495⟩,⟨(R u93 (R u89 Z1460 89) 93),(R Z4141 u48 48),(R u93 (R u89 Z1460 89) 93),(R u93 (R u89 Z1460 89) 93)⟩,Z2225,Z2837⟩,⟨⟨(R u7 Z703 7),(R Z3924 u48 48),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1637,Z2362,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z972,Z3993,Z972,Z972⟩,Z1799,Z2485,Z3318⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3616,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1210,Z4092,Z1210,Z1210⟩,Z2017,Z2767⟩,⟨⟨Z559,Z3828,Z559,Z559⟩,⟨(R Z1506 u29 29),Z4157,(R Z1506 u29 29),(R Z1506 u29 29)⟩,Z2256,Z2857⟩,⟨⟨Z751,Z3941,Z751,Z751⟩,Z1704,Z2394,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z999,Z4009,Z999,Z999⟩,Z1842,(R Z2590 u113 113),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1895,Z2677⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3707,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1380,Z4113,Z1380,Z1380⟩,(R (R Z2142 u41 41) u58 58),Z2796⟩,⟨⟨Z610,Z3881,Z610,Z610⟩,(R u93 Z1563 93),(R u61 Z2279 61),Z2900⟩,⟨⟨Z854,(R Z3963 u48 48),Z854,Z854⟩,Z1745,Z2422,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z163,Z3508,Z163,Z163⟩,⟨(R u7 Z1130 7),(R Z4050 u90 90),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1941 70),Z2693⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3749,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨Z1418,Z4129,Z1418,Z1418⟩,(R Z2195 u59 59),Z2814⟩,⟨⟨(R u70 Z670 70),(R Z3910 u91 91),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1614,Z2337,(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨⟨Z911,Z3979,Z911,Z911⟩,Z1777,Z2470,Z3305⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3574,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1181,(R Z4067 u91 91),Z1181,Z1181⟩,(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3791,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,⟨(R u93 Z1468 93),(R Z4145 u48 48),(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2232,Z2841⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1644 1),Z2367,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R Z977 u52 52),Z3997,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1812,Z2560,Z3328⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3621,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1215,Z4096,Z1215,Z1215⟩,Z2042,Z2777⟩,⟨⟨Z566,Z3858,Z566,Z566⟩,⟨(R u93 Z1516 93),Z4161,(R u93 Z1516 93),(R u93 Z1516 93)⟩,Z2260,Z2863⟩,⟨⟨Z769,Z3945,Z769,Z769⟩,Z1715,Z2401,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z1003,Z4013,Z1003,Z1003⟩,Z1848,Z2613,Z3382⟩⟩⟩,⟨⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨(R u70 Z1097 70),Z4035,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1905,Z2681⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3715,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1384,Z4117,Z1384,Z1384⟩,(R (R Z2164 u105 105) u122 122),Z2802⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,(R u93 Z1575 93),Z2311,Z2904⟩,⟨⟨Z866,Z3967,Z866,Z866⟩,Z1751,Z2430,Z3293⟩⟩,⟨⟨⟨Z189,Z3515,Z189,Z189⟩,⟨(R u71 Z1146 71),(R Z4054 u90 90),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1949 70),Z2697⟩,⟨⟨Z477,Z3757,Z477,Z477⟩,⟨(R (R Z1422 u90 90) u91 91),Z4133,(R (R Z1422 u90 90) u91 91),(R (R Z1422 u90 90) u91 91)⟩,Z2214,Z2819⟩,⟨⟨(R u70 Z677 70),Z3916,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1622,(R Z2352 u48 48),Z3098⟩,⟨⟨Z921,(R Z3983 u90 90),Z921,Z921⟩,Z1784,Z2474,Z3309⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3579,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1193,(R Z4071 u91 91),Z1193,Z1193⟩,(R u71 Z1997 71),Z2754⟩,⟨⟨Z529,Z3810,Z529,Z529⟩,⟨Z1492,Z4149,Z1492,Z1492⟩,Z2239,Z2846⟩,⟨⟨(R u71 Z726 71),Z3932,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1679 65),Z2372,(R u61 Z3167 61)⟩,⟨⟨Z986,Z4001,Z986,Z986⟩,Z1821,(R (R Z2566 u49 49) u58 58),Z3337⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4100,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2054,Z2782⟩,⟨⟨Z570,Z3862,Z570,Z570⟩,⟨(R Z1533 u90 90),Z4165,(R Z1533 u90 90),(R Z1533 u90 90)⟩,Z2264,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z777,(R Z3949 u91 91),Z777,Z777⟩,Z1722,Z2409,(R u61 Z3226 61)⟩,⟨⟨(R u93 Z1039 93),(R Z4017 u91 91),(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1852,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z315,Z3660,Z315,Z315⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4105 u48 48),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2063,Z2787⟩,⟨⟨Z578,Z3872,Z578,Z578⟩,Z1543,Z2269,Z2889⟩,⟨⟨Z787,Z3956,Z787,Z787⟩,Z1731,Z2414,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z4041,Z1105,Z1105⟩,(R u6 Z1923 6),Z2686⟩,⟨⟨Z431,Z3722,Z431,Z431⟩,⟨Z1389,Z4122,Z1389,Z1389⟩,(R Z2169 u122 122),Z2807⟩,⟨⟨(R u6 Z650 6),Z3903,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1595,(R Z2326 u125 125),Z2910⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z3972,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1760,Z2463,Z3298⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3563,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1155 71),(R Z4059 u90 90),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1965 7),(R Z2723 u49 49)⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,⟨(R u93 Z1456 93),Z4138,(R u93 Z1456 93),(R u93 Z1456 93)⟩,(R Z2221 u123 123),Z2834⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1634,Z2359,(R Z3103 u123 123)⟩,⟨⟨Z951,Z3990,Z951,Z951⟩,Z1796,Z2482,Z3315⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1202,(R Z4076 u91 91),Z1202,Z1202⟩,(R u71 Z2004 71),Z2764⟩,⟨⟨Z552,Z3825,Z552,Z552⟩,⟨Z1499,Z4154,Z1499,Z1499⟩,Z2253,Z2854⟩,⟨⟨Z735,Z3937,Z735,Z735⟩,Z1698,Z2381,Z3199⟩,⟨⟨Z993,Z4006,Z993,Z993⟩,Z1837,Z2586,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3427,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1889,Z2674⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3689,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1377,Z4110,Z1377,Z1377⟩,(R (R Z2138 u41 41) u58 58),Z2792⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3877,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R Z1558 u29 29),Z2273,Z2896⟩,⟨⟨Z845,Z3960,Z845,Z845⟩,Z1742,Z2419,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨(R u7 Z1120 7),Z4046,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1935 70),Z2690⟩,⟨⟨Z440,Z3743,Z440,Z440⟩,⟨Z1393,Z4126,Z1393,Z1393⟩,(R (R Z2191 u41 41) u59 59),Z2811⟩,⟨⟨(R u70 Z664 70),(R Z3907 u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1611 u64 64),Z2334,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z903,Z3976,Z903,Z903⟩,Z1773,Z2467,Z3302⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3569,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1172,(R Z4064 u91 91),Z1172,Z1172⟩,(R u7 Z1976 7),Z2742⟩,⟨⟨Z496,Z3786,Z496,Z496⟩,⟨(R u93 Z1462 93),(R Z4142 u48 48),(R u93 Z1462 93),(R u93 Z1462 93)⟩,Z2226,Z2838⟩,⟨⟨(R u7 Z704 7),Z3925,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1638,Z2363,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R Z973 u52 52),Z3994,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1800,Z2486,Z3319⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3617,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1212,Z4093,Z1212,Z1212⟩,Z2023,Z2768⟩,⟨⟨Z561,Z3829,Z561,Z561⟩,⟨(R u93 Z1509 93),Z4158,(R u93 Z1509 93),(R u93 Z1509 93)⟩,Z2257,Z2858⟩,⟨⟨(R Z761 u48 48),Z3942,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1705,Z2395,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z1000,Z4010,Z1000,Z1000⟩,Z1845,(R (R Z2591 u113 113) u122 122),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1900 u69 69),Z2678⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3708,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1381,Z4114,Z1381,Z1381⟩,(R Z2143 u58 58),Z2797⟩,⟨⟨(R u93 Z616 93),Z3882,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u93 Z1564 93),(R Z2298 u41 41),Z2901⟩,⟨⟨Z856,(R Z3964 u48 48),Z856,Z856⟩,Z1746,Z2424,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3509,Z164,Z164⟩,⟨(R u71 Z1139 71),(R Z4051 u90 90),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),Z2694⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3750,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,⟨Z1419,Z4130,Z1419,Z1419⟩,(R (R Z2196 u41 41) u59 59),Z2815⟩,⟨⟨(R u70 Z673 70),Z3913,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1619,Z2346,Z3095⟩,⟨⟨Z913,Z3980,Z913,Z913⟩,Z1778,Z2471,Z3306⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3575,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1184,(R Z4068 u91 91),Z1184,Z1184⟩,(R u71 Z1991 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3792,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,⟨(R u93 (R u89 Z1471 89) 93),(R Z4146 u48 48),(R u93 (R u89 Z1471 89) 93),(R u93 (R u89 Z1471 89) 93)⟩,Z2233,Z2843⟩,⟨⟨(R u71 Z720 71),Z3929,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1661 u41 41) u49 49),Z2368,(R u61 (R Z3129 u29 29) 61)⟩,⟨⟨Z979,Z3998,Z979,Z979⟩,Z1814,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3331⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3633,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1286,Z4097,Z1286,Z1286⟩,Z2045,Z2778⟩,⟨⟨Z567,Z3859,Z567,Z567⟩,⟨(R u93 Z1517 93),Z4162,(R u93 Z1517 93),(R u93 Z1517 93)⟩,Z2261,Z2869⟩,⟨⟨Z771,Z3946,Z771,Z771⟩,Z1716,(R Z2404 u48 48),(R Z3210 u122 122)⟩,⟨⟨Z1004,Z4014,Z1004,Z1004⟩,Z1849,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1099 70),Z4037,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨Z421,Z3716,Z421,Z421⟩,⟨Z1385,Z4118,Z1385,Z1385⟩,(R Z2165 u105 105),Z2803⟩,⟨⟨(R u6 Z641 6),Z3898,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u93 Z1576 93),Z2317,Z2906⟩,⟨⟨Z868,Z3968,Z868,Z868⟩,Z1752,Z2432,Z3294⟩⟩,⟨⟨⟨Z190,Z3525,Z190,Z190⟩,⟨(R u71 Z1148 71),(R (R Z4055 u48 48) u90 90),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1950 70),Z2698⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,⟨(R (R Z1423 u90 90) u91 91),Z4134,(R (R Z1423 u90 90) u91 91),(R (R Z1423 u90 90) u91 91)⟩,(R (R Z2217 u105 105) u123 123),Z2823⟩,⟨⟨(R u70 Z679 70),Z3917,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1625,(R Z2353 u48 48),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z931,(R Z3984 u90 90),Z931,Z931⟩,Z1786,Z2477,Z3310⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3598,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1194,(R Z4072 u91 91),Z1194,Z1194⟩,(R u71 Z1999 71),Z2755⟩,⟨⟨Z534,Z3816,Z534,Z534⟩,⟨Z1493,Z4150,Z1493,Z1493⟩,Z2243,Z2847⟩,⟨⟨(R u71 Z727 71),Z3933,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1687 u105 105) u113 113),Z2374,(R u61 Z3168 61)⟩,⟨⟨Z987,Z4002,Z987,Z987⟩,(R Z1823 u52 52),(R (R Z2567 u52 52) u58 58),Z3339⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4101,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2059,Z2783⟩,⟨⟨Z574,Z3863,Z574,Z574⟩,⟨Z1534,Z4166,Z1534,Z1534⟩,Z2265,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z778,(R Z3950 u91 91),Z778,Z778⟩,Z1724,Z2410,(R u61 Z3227 61)⟩,⟨⟨(R u93 Z1045 93),Z4019,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1860,(R (R Z2619 u52 52) u59 59),Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
