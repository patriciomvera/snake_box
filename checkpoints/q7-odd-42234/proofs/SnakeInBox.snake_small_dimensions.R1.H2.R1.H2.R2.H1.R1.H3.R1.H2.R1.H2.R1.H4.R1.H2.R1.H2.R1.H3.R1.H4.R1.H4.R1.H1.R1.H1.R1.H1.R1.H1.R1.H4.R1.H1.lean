import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2439571 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3359063) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 127008023109831) (lf 57731139051561)) (node (node (lf 5570256915) (lf 12080685108) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 14027448519) (lf 1957999)) (node (node (lf 50031738724379) (lf 128653061865496) (lf 50031738724379) (lf 50031738724379)) (lf 101716973658265) (lf 123709622493337) (lf 8389615675)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 1008928926440472734) (lf 3326223))) (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 128107668906181) (lf 136905372803241)) (node (node (lf 7822122132367603810436) (lf 16643981317) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608782356) (lf 132505178579145) (lf 131407411994831)) (node (node (lf 1946378261) (lf 11275321384) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 122610379350171) (lf 8523735103)) (node (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 869298094524989600) (lf 1013431976446263456) (lf 3227941))) (node (node (node (lf 6198790635083801870468) (lf 3342701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218155) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 118208171548823) (lf 15033491552) (lf 118208171548823) (lf 118208171548823)) (lf 104465954168998) (lf 52232775721031) (lf 132506789224625)) (node (node (lf 14832345237) (lf 14228570166) (lf 14832345237) (lf 14832345237)) (lf 106115557187741) (lf 121510733455565) (lf 8389599297)) (node (node (lf 56628540153895) (lf 128658162139236) (lf 56628540153895) (lf 56628540153895)) (lf 11953832472922519257092) (lf 13134568224772871192612) (lf 3424565))) (node (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 14027432139) (lf 139104396091627)) (node (node (lf 101715631349911) (lf 14630920282) (lf 101715631349911) (lf 101715631349911)) (lf 35737953542169) (lf 66526963769431) (lf 2072805)) (node (node (lf 12819095703) (lf 128655343566906) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 52232909938719) (lf 3482023)) (node (node (lf 8486322024707362447494) (lf 138555109113976) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56629748359235) (lf 127558852591782) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 1646665) (lf 136904835916005)) (node (node (lf 84672462880915) (lf 13422862408) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 14966972619) (lf 61030076833871)) (node (node (lf 10404368998033204142098) (lf 98967321215016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 136904298930329) (lf 8255266907)) (node (node (lf 2886000675) (lf 13422805064) (lf 2886000675) (lf 2886000675)) (lf 106115691421857) (lf 123710025212065) (lf 3211543))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (lf 1417261) (lf 7969930299079227113608) (lf 9150666052579048063144)) (node (node (lf 30238247673875) (lf 1032197) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 8855378520966094717072) (lf 1080995317913600174)) (node (node (lf 4093911069) (lf 14228553780) (lf 4093911069) (lf 4093911069)) (lf 103366643761306) (lf 122060556427418) (lf 8523849849)) (node (node (lf 95119098552483) (lf 14362329174) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 6778806339) (lf 3457321))) (node (node (node (lf 9887797121271134814212) (lf 3359091) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 118209782210711) (lf 16107233392) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 12617969311018801217558) (lf 1085498367919390896)) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 139103053766813) (lf 8121098337)) (node (node (lf 96218610196643) (lf 15301853284) (lf 96218610196643) (lf 96218610196643)) (lf 125907840311491) (lf 15906676901) (lf 3359031))) (node (node (node (lf 401425) (lf 3375485) (lf 401425) (lf 401425)) (lf 12819226795) (lf 14027432133) (lf 139104127639757)) (node (node (lf 101715094446217) (lf 16912449553) (lf 101715094446217) (lf 101715094446217)) (lf 66524279119897) (lf 66526963769417) (lf 1876149)) (node (node (lf 1318945) (lf 12483280954) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 69825364418591) (lf 3178761)) (node (lf 89464347826477860678582308) (lf 56630687883331) (lf 66527500755045) (lf 3359043)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 48933166948361) (lf 132506789404841)) (node (node (lf 10182728842672787832836) (lf 14630821978) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691421747) (lf 16040845519) (lf 69826438291535)) (node (node (lf 120409073885339) (lf 14228455464) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 1794139) (lf 8389501021)) (node (node (lf 11208532131) (lf 15302557796) (lf 11208532131) (lf 11208532131)) (lf 106115557171361) (lf 123709890961617) (lf 3162395))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (lf 4094042157) (lf 8560262142083443753096) (lf 61030211084331)) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 5839151123) (lf 132507192107241)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 68725718605901) (lf 8523817073)) (node (node (lf 8412526037914533249156) (lf 125359358771296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97322144410151951708749891) (lf 6913024035) (lf 3244331))) (node (node (node (lf 918828892453732484) (lf 3506547) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 1053955576194228418) (lf 59930565189709)) (node (node (lf 1253401) (lf 16912539772) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 122609976533143) (lf 811091)) (node (node (lf 6375858207) (lf 138550679928886) (lf 6375858207) (lf 6375858207)) (lf 9298010295745849426076) (lf 139103322218701) (lf 3187075)) (node (node (lf 127005338443943) (lf 15436071014) (lf 127005338443943) (lf 127005338443943)) (lf 125908377247941) (lf 61029808136231) (lf 3506487))) (node (node (node (lf 1450129) (lf 3473789) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 15906480325) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 98966247473176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 119311441764505) (lf 8121032793)) (node (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 123710025195735) (lf 3244301)) (node (lf 128105521160359) (lf 118210990497987) (lf 66527500755017) (lf 3342661)))) (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 99135754527527676485877768) (lf 136905372803301)) (node (node (lf 99516339658901) (lf 15435874309) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 123709085573321) (lf 132507192090831)) (node (node (lf 120409073868947) (lf 128654135607336) (lf 120409073868947) (lf 120409073868947)) (lf 94905178115550791936065562) (lf 104576584825608357357961290) (lf 16980484317)) (node (node (lf 1351717) (lf 16644735096) (lf 1351717) (lf 1351717)) (lf 869299194305118384) (lf 1013431976714764496) (lf 3359011))) (node (node (node (lf 1122313) (lf 3359083) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 58829979639883) (lf 109412288176132714901618730)) (node (node (lf 87421443301523) (lf 1736711) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579666835849238) (lf 14832804037) (lf 132507192074417)) (node (node (lf 10805813397) (lf 12080627764) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 123709890978005) (lf 8523751489)) (node (node (lf 30239321546787) (lf 136354475212896) (lf 30239321546787) (lf 30239321546787)) (lf 111063963566275) (lf 59930162274341) (lf 3244337))) (node (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 5436448837) (lf 68726792429613)) (node (node (lf 84628054252200188107210760) (lf 12080783412) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772715033) (lf 999917878962077846) (lf 2072825)) (node (node (lf 14966595743) (lf 117660227125306) (lf 14966595743) (lf 14966595743)) (lf 69823350956091) (lf 1826911) (lf 3293443)) (node (node (lf 127005875298467) (lf 15704506474) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172895966150788) (lf 131407143297191) (lf 3391803))) (node (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (lf 91882494649641645491191824) (lf 6375989323) (lf 9298240007368016167084)) (node (node (lf 7969822190145161560200) (lf 14228324376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 136903762043081) (lf 136904768684216)) (node (node (lf 123708011454617) (lf 12885934144) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 123710025162911) (lf 3162383)) (node (lf 128104984289417) (lf 127008023060679) (lf 62129454227529) (lf 3408201))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408215) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 7896134315035445444742) (lf 66527500509225)) (node (node (lf 10134659219) (lf 12214902838) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 14966989007) (lf 62129856929895)) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 119311307448473) (lf 8523833451)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 35738356260913) (lf 1004422578034032798) (lf 3178773))) (node (node (node (lf 1220741) (lf 3424613) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 7822230220957683957892) (lf 16644087928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363446580124630417428) (lf 132506252353741) (lf 131407411994799)) (node (node (lf 4093878299) (lf 100067638165556) (lf 4093878299) (lf 4093878299)) (lf 104466222637226) (lf 122610245001371) (lf 8523604031)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 1013430876934635680) (lf 3227943))) (node (node (node (lf 7379382255801213173892) (lf 3211631) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 118209782161559) (lf 15301927012) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168982) (lf 52232641470487) (lf 1085498367919587536)) (node (node (lf 14832607389) (lf 117659958689846) (lf 14832607389) (lf 14832607389)) (lf 139101174472891) (lf 139103053766869) (lf 8389533793)) (node (node (lf 56628540137507) (lf 131956697071716) (lf 56628540137507) (lf 56628540137507)) (lf 112713432342723) (lf 13134568226422339960868) (lf 3473717))) (node (node (node (lf 927837191354318982) (lf 3539321) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 13758980293) (lf 132507057873101)) (node (node (lf 119307817394327) (lf 15033573472) (lf 119307817394327) (lf 119307817394327)) (lf 66524816023605) (lf 66526426882121) (lf 2072789)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 69825364451407) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 16644030584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47834058006599) (lf 1071984270166769830) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 48933166964805) (lf 128108608659657)) (node (node (lf 1220629) (lf 1736709) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 16040714443) (lf 61030076833839)) (node (node (lf 102815008792731) (lf 100066832859176) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 136903761928345) (lf 8255266875)) (node (node (lf 3422871587) (lf 14363033686) (lf 3422871587) (lf 3422871587)) (lf 106115691389105) (lf 123710025179345) (lf 3227927))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (lf 3288703019) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 47830433718291) (lf 1089662) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 8855446076609906966672) (lf 1080995317645164718)) (node (node (lf 4093878293) (lf 123157382692916) (lf 4093878293) (lf 4093878293)) (lf 104466155389082) (lf 120960977551514) (lf 8523849841)) (node (node (lf 99517145063587) (lf 136354072559706) (lf 99517145063587) (lf 99517145063587)) (lf 6644342851) (lf 6778806307) (lf 3522857))) (node (node (node (lf 1417373) (lf 3391859) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 129207314800843) (lf 1941613)) (node (node (lf 6715326495144419672198) (lf 16643981319) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 12617996333166656798742) (lf 1085498367650955440)) (node (node (lf 4228112411) (lf 128655075131446) (lf 4228112411) (lf 4228112411)) (lf 139101174472877) (lf 123709890928845) (lf 8120967233)) (node (node (lf 100616656707747) (lf 128658296356966) (lf 100616656707747) (lf 100616656707747)) (lf 117111747322053) (lf 15369543845) (lf 3408183))) (node (node (node (lf 663569) (lf 3391869) (lf 663569) (lf 663569)) (lf 16040452267) (lf 14832771277) (lf 139104127639725)) (node (node (lf 119307280490633) (lf 16912621692) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 66526426767385) (lf 1745077)) (node (node (lf 87046201075363972919820304) (lf 14228652096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 96111964126363120197550110) (lf 105784551419033653416149022) (lf 3211529)) (node (lf 89464347826474012186542088) (lf 56630687948871) (lf 57731273498697) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 99135754527527676485877828) (lf 136904835915977)) (node (node (lf 86321931657363) (lf 15033475168) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 102815008776339) (lf 123156577386536) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115755) (lf 51133398278171) (lf 8389500989)) (node (node (lf 11476967587) (lf 15436775526) (lf 11476967587) (lf 11476967587)) (lf 106115557105825) (lf 123709890961569) (lf 3244315))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 1663051) (lf 109412288176133265261609034)) (node (node (lf 47832446984211) (lf 12483354682) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947558) (lf 6107586627) (lf 132507192107217)) (node (node (lf 10537361557) (lf 131953475846196) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 68725718605853) (lf 8523817057)) (node (node (lf 8412526040113556504708) (lf 126458870415456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 7181459523) (lf 3309867))) (node (node (node (lf 385055) (lf 3539315) (lf 385055) (lf 385055)) (lf 3288719399) (lf 1679437) (lf 59930565189677)) (node (node (lf 13745439023113) (lf 1032199) (lf 13745439023113) (lf 13745439023113)) (lf 66524279136309) (lf 122060287959238) (lf 811059)) (node (node (lf 10805829787) (lf 12214845494) (lf 10805829787) (lf 10805829787)) (lf 9298023808193998979228) (lf 139103322218653) (lf 3195139)) (node (node (lf 127005875314855) (lf 131957099724906) (lf 127005875314855) (lf 127005875314855)) (lf 7822338331541218279556) (lf 13208364209916567371846) (lf 3522871))) (node (node (node (lf 1712273) (lf 3359103) (lf 1712273) (lf 1712273)) (lf 8781505959783715651750) (lf 15906611405) (lf 139104396091597)) (node (node (lf 7969822190145161576596) (lf 100065759117336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 123709622509769) (lf 1693419987324829752)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 123710025195727) (lf 3260685)) (node (lf 128104447402121) (lf 127007083520195) (lf 66527500754985) (lf 3211591)))) (node (node (node (node (lf 172037) (lf 3342687) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 128106595147973) (lf 132506789388489)) (node (node (lf 117108525703317) (lf 15436128358) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 132505178595529) (lf 132507192090799)) (node (node (lf 837756402579759250) (lf 131952670539816) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559979) (lf 104576584825608357357961242) (lf 16980484285)) (node (node (lf 29139809902627) (lf 16913170556) (lf 29139809902627) (lf 29139809902627)) (lf 869299194305118368) (lf 8302034753247350751392) (lf 3391779))) (node (node (node (lf 40134926082057) (lf 3391851) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 58829979607107) (lf 131407546245323)) (node (node (lf 100615582834835) (lf 1736839) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579116744491030) (lf 121510330671253) (lf 132507191877809)) (node (node (lf 12684894365) (lf 102266795671606) (lf 12684894365) (lf 12684894365)) (lf 95509714830349899919622172) (lf 123709890977997) (lf 8523620417)) (node (node (lf 56627600613411) (lf 138553498501216) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 13134568226422340206660) (lf 3309873))) (node (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 6241755205) (lf 110016382146554406048989228)) (node (node (lf 84628054252200188107194376) (lf 12215001142) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136297) (lf 122060220711062) (lf 2040037)) (node (node (lf 10671579287) (lf 119859250413626) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 69825498701911) (lf 3326211)) (node (node (lf 127005875364007) (lf 136355548954736) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172896167501956) (lf 130857454854342) (lf 3440955))) (node (node (node (lf 5570207763) (lf 3473791) (lf 5570207763) (lf 5570207763)) (lf 97318524526761) (lf 7449731143) (lf 8855504637150434525356)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 119311441666201) (lf 8523849851)) (node (node (lf 7084274890716363292816) (lf 14228717640) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864796144299262110) (lf 122610245099727) (lf 3211535)) (node (lf 6789194545579406164104) (lf 118211393151171) (lf 62129454227497) (lf 3457353))))) (node (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 8486430125394151096454) (lf 108807751488355205487591464)) (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 16040730831) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 138548666662936) (lf 50031738707987) (lf 50031738707987)) (lf 106115288604825) (lf 136904298930377) (lf 8523833435)) (node (node (lf 2885984291) (lf 136352864600136) (lf 2885984291) (lf 2885984291)) (lf 106115691421881) (lf 1843297) (lf 3195157))) (node (node (node (lf 1351813) (lf 3457381) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 128107668971721) (lf 136904835670185)) (node (node (lf 7822230220957885309060) (lf 16912449541) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464594523139899412) (lf 132506252353737) (lf 1080995317913796814)) (node (node (lf 6241361947) (lf 102266661453876) (lf 6241361947) (lf 6241361947)) (lf 104466222637210) (lf 122060556427466) (lf 69826438225983)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 4765294659) (lf 6913040483) (lf 3375401))) (node (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 118208171532435) (lf 15436144742) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 12617996333166656897094) (lf 1085498367919587504)) (node (node (lf 8117414157133615939732) (lf 123157516910646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 121510733455517) (lf 8389533761)) (node (node (lf 56628540203047) (lf 136354743648356) (lf 56628540203047) (lf 56628540203047)) (lf 117111478853827) (lf 15638241477) (lf 3506485))) (node (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (lf 16040468655) (lf 14832738507) (lf 132507057873069)) (node (node (lf 101715094462601) (lf 16643981329) (lf 101715094462601) (lf 101715094462601)) (lf 31339638497305) (lf 48934106505241) (lf 2072757)) (node (node (lf 14966841503) (lf 136351925076026) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 69825364451359) (lf 3547567)) (node (node (lf 1384489) (lf 16912466044) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 130857387475110) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 40136939708425) (lf 136905372803303)) (node (node (lf 29138736029715) (lf 1736837) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 14966972615) (lf 69826438324303)) (node (node (lf 120407194837147) (lf 102265856147496) (lf 120407194837147) (lf 120407194837147)) (lf 9150418326558640242840) (lf 8265118743802991411352) (lf 8255135803)) (node (node (lf 6644129827) (lf 14631469146) (lf 6644129827) (lf 6644129827)) (lf 106115691389089) (lf 123710025179297) (lf 3490073))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (lf 3020251173) (lf 8560262138234951729288) (lf 9150634525732254580904)) (node (node (lf 30238650343447) (lf 10201653272) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 6107619411) (lf 1076488969238724782)) (node (node (lf 6241361941) (lf 125356405981236) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 122060489179290) (lf 8523849825)) (node (node (lf 99517413531813) (lf 138553095848026) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 7181492323) (lf 3162411))) (node (node (node (lf 1679517) (lf 3424627) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 129207314768067) (lf 62129722712165)) (node (node (lf 7895918115861830975622) (lf 16644104312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558581) (lf 12617996332616565440534) (lf 1085497268139327664)) (node (node (lf 6375596059) (lf 131953610063926) (lf 6375596059) (lf 6375596059)) (lf 139101174472861) (lf 139103322218709) (lf 7584096321)) (node (node (lf 127004935774371) (lf 136354877866086) (lf 127004935774371) (lf 127004935774371)) (lf 125907840344261) (lf 1062977070777794724) (lf 3424567))) (node (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 15906513101) (lf 139104396091621)) (node (node (lf 101715631349897) (lf 1032209) (lf 101715631349897) (lf 101715631349897)) (lf 94300641436780481776779288) (lf 123709622509781) (lf 1135043460841767092)) (node (node (lf 106113677910169) (lf 123158187999296) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 105785658228184424664121374) (lf 3178765)) (node (lf 89464347826477860678565896) (lf 98530627489893313900199942) (lf 57731273498665) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 99135754491495030974873608) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 15301640197) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 120407194820755) (lf 125355600674856) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665770) (lf 52232909905995) (lf 8389369917)) (node (node (lf 11476983971) (lf 15705210986) (lf 11476983971) (lf 11476983971)) (lf 106115288670369) (lf 123709890896033) (lf 3277083))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 58829979623499) (lf 109412288176133265261609002)) (node (node (lf 47832447049751) (lf 12886007872) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947542) (lf 6107586579) (lf 132507192107185)) (node (node (lf 12684861595) (lf 136351522422836) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 12839366271999406604316) (lf 8523817025)) (node (node (lf 8412526040113757855876) (lf 128657893703776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624713411) (lf 1876069) (lf 3178801))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 5167996997) (lf 68726792478797)) (node (node (lf 48929945329673) (lf 1106046) (lf 48929945329673) (lf 48929945329673)) (lf 35737953558569) (lf 122060287959190) (lf 679987)) (node (node (lf 10805829783) (lf 105565599039546) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 9298154428528259072156) (lf 3219847)) (node (node (lf 100617059360931) (lf 136355146301546) (lf 100617059360931) (lf 100617059360931)) (lf 8412634141899923931268) (lf 13208364209916567371814) (lf 3211577))) (node (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 8707854109071898132676) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 136904298930391) (lf 16712016089)) (node (node (lf 123705863938201) (lf 136352327729216) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 123710025195679) (lf 3293453)) (node (lf 128104984289445) (lf 118211393167559) (lf 57731273269289) (lf 3342663)))) (node (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 119310502125705) (lf 132506789388457)) (node (node (lf 117110136316053) (lf 15704563818) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 981871590655615122) (lf 136350717116456) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559963) (lf 104576584816600607743361050) (lf 139104060407996)) (node (node (lf 55528894275619) (lf 1736830) (lf 55528894275619) (lf 55528894275619)) (lf 869299194305052832) (lf 1013431976714764448) (lf 3522851))) (node (node (node (lf 79790579942186610048679940) (lf 3441003) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11611234469) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 118207768879251) (lf 14362402902) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 990910679573102740) (lf 132507057856721)) (node (node (lf 14832378013) (lf 105565330604086) (lf 14832378013) (lf 14832378013)) (lf 106115557187765) (lf 139103322218715) (lf 8389599345)) (node (node (lf 30239724216359) (lf 15033417824) (lf 30239724216359) (lf 30239724216359)) (lf 55530236715075) (lf 13134568226422340206628) (lf 3375413))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 7315497029) (lf 110016824881924623630434348)) (node (node (lf 88520954929301) (lf 1736721) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136281) (lf 1777753) (lf 2040021)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 34638576148527) (lf 52232909938767) (lf 3350935)) (node (node (lf 6715398561535624495238) (lf 138554572243056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 130857454854310) (lf 3522875))) (node (node (node (lf 1812127763) (lf 10201636888) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 32437673631771) (lf 125354526933016) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703145) (lf 136903762043033) (lf 8389615723)) (node (node (lf 8264866511433774596240) (lf 117661166649416) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 864796144030826654) (lf 122610245099679) (lf 3244303)) (node (lf 8560118009301034123428) (lf 127007486173379) (lf 66527500738633) (lf 3490121))))) (node (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 8486466157489704943750) (lf 132506789404901)) (node (node (lf 10403111059) (lf 12885991488) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 13893198023) (lf 69826438324327)) (node (node (lf 10404224882845128286226) (lf 10201579544) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184553) (lf 123709622395033) (lf 8523833403)) (node (node (lf 6644080675) (lf 138551887888456) (lf 6644080675) (lf 6644080675)) (lf 106115691421873) (lf 123710025212113) (lf 3227925))) (node (node (node (lf 1613957) (lf 3506533) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 8560262142083443769540) (lf 9150666052579048063176)) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (lf 11363464596172608667668) (lf 8265082710607389065360) (lf 1080995317913796782)) (node (node (lf 2214830101) (lf 105565196386356) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 999920078253801626) (lf 14093884496544365527102)) (node (node (lf 88255274378863047984037892) (lf 138552827412566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 7181475939) (lf 3408169))) (node (node (node (lf 630813) (lf 3482023) (lf 630813) (lf 630813)) (lf 12684992677) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 118209782145171) (lf 15704580202) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 12617996333166656897046) (lf 8892402629997261095088)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 139103053766861) (lf 8389402689)) (node (node (lf 88858040197222780681601030) (lf 138553766936676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 117111747289283) (lf 128108474179749) (lf 3522869))) (node (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 11745452199) (lf 15906480331) (lf 130307900350637)) (node (node (lf 101715631349909) (lf 16644186232) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119913) (lf 66526426882073) (lf 1876181)) (node (node (lf 8191210140627843104918) (lf 138550948364346) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672815) (lf 69825364418639) (lf 3383707)) (node (lf 22542605918217) (lf 56630687899719) (lf 1908841) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (lf 10994520702001000833058) (lf 48933166964745) (lf 132506789404873)) (node (node (lf 29139004497941) (lf 14362386518) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 16040714439) (lf 69826438324271)) (node (node (lf 102814874558611) (lf 109962437656616) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405299277976) (lf 9150562459341049888920) (lf 2072701)) (node (node (lf 87650737709102135901454371) (lf 15034122336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691323553) (lf 123710025113761) (lf 3522841))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (lf 7315234859) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 47830836387863) (lf 12080701492) (lf 47830836387863) (lf 47830836387863)) (lf 34638441930775) (lf 5839151171) (lf 1974385)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 35738222026805) (lf 1810525) (lf 8523849793)) (node (node (lf 8412490009117514285188) (lf 14630764634) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644392003) (lf 6913024067) (lf 3195179))) (node (node (node (lf 1679533) (lf 3473779) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 981897982156300482) (lf 68726792478821)) (node (node (lf 7896026205551422750854) (lf 16912449543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813353) (lf 122610110881943) (lf 1007667)) (node (node (lf 4228112407) (lf 136351656640566) (lf 4228112407) (lf 4228112407)) (lf 7084401006900703232156) (lf 123709890928797) (lf 3162371)) (node (node (lf 100617059377319) (lf 138553901154406) (lf 100617059377319) (lf 100617059377319)) (lf 125908377215173) (lf 1892455) (lf 3473719))) (node (node (node (lf 1319057) (lf 3441021) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 14832738501) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 1187966) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719541) (lf 119311441764553) (lf 2039929)) (node (node (lf 123705863954585) (lf 125357211287616) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405487) (lf 105785658228184424395685918) (lf 3195149)) (node (lf 128104447402149) (lf 113812943986883) (lf 62129454243913) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3277151) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 99135754527523827993837576) (lf 128108608430249)) (node (node (lf 117108257235091) (lf 15301910628) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 101553901350691461298487312) (lf 132507192090855)) (node (node (lf 120409073901723) (lf 126455112319016) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665754) (lf 52232909905947) (lf 14020088513050138345532)) (node (node (lf 93469629776035) (lf 16107864176) (lf 93469629776035) (lf 93469629776035)) (lf 7121298999747529801888) (lf 123709622460577) (lf 3178785))) (node (node (node (lf 1630343) (lf 3178857) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 50033081278531) (lf 109412288167125515646877738)) (node (node (lf 84023517438318590189256710) (lf 13422878792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437233557518980268054) (lf 14564368581) (lf 132507192074449)) (node (node (lf 14832345243) (lf 138550545711156) (lf 14832345243) (lf 14832345243)) (lf 68723570810925) (lf 12839492374438441746460) (lf 8523751521)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 59930162520101) (lf 3211569))) (node (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 7315497035) (lf 68726792429645)) (node (node (lf 84628054252196339615170568) (lf 10201735192) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023607) (lf 118761685827734) (lf 1666398938913718322)) (node (node (lf 12819112095) (lf 14228602938) (lf 12819112095) (lf 12819112095)) (lf 35738356244535) (lf 9298167940976408625308) (lf 3227907)) (node (node (lf 127005338427555) (lf 138554169589866) (lf 127005338427555) (lf 127005338427555)) (lf 8412670170696942895236) (lf 13208337187768711561254) (lf 3359035))) (node (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (lf 26941189365801) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 7969822190145161576584) (lf 109961363914776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 123709622509721) (lf 16712016057)) (node (node (lf 123708011454621) (lf 138551351017536) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309487) (lf 123710025162959) (lf 3326221)) (node (lf 128105521160357) (lf 127007486189767) (lf 66528037642341) (lf 3375433)))) (node (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 6641530511650192507012) (lf 16107217008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608782372) (lf 123709085556937) (lf 132507192058031)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 122610379350219) (lf 8523735135)) (node (node (lf 29140078370853) (lf 123159664394326) (lf 29140078370853) (lf 29140078370853)) (lf 869299194036617376) (lf 1013431976714698912) (lf 3178789))) (node (node (node (lf 110512261243017) (lf 3457387) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 100615985504407) (lf 14630838362) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 1761367) (lf 132507057856689)) (node (node (lf 12684861589) (lf 109963377180726) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 123709890977949) (lf 8389599329)) (node (node (lf 56628003282983) (lf 126459138850916) (lf 56628003282983) (lf 56628003282983)) (lf 55530505183301) (lf 13134550210374361710628) (lf 3391797))) (node (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 7315628109) (lf 132507057873125)) (node (node (lf 88520954929289) (lf 1736849) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542185) (lf 53332287348809) (lf 2039989)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (lf 34638576148511) (lf 69825364451415) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 16107159664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655337027) (lf 1071984270166769830) (lf 3178813))) (node (node (node (lf 5570224147) (lf 12080021509) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 32437539397651) (lf 126454038577176) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184565) (lf 123709622493385) (lf 8389615707)) (node (node (lf 8265006124671624773776) (lf 123158724870216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 860289795624386718) (lf 1008928926708908190) (lf 3260687)) (node (lf 8560081976655523119240) (lf 127008023044291) (lf 66527500738601) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2439571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfc19680b111be22343128b250df22934282803916420364195878d168220740fe87d116712d1e58f8b458c4a142c37c4b43810a04cc0514b41832606ca59fc195064529361488205040606640db829f149a0ada59ec0b111f12cee01c803f11f202c416e80d8964b223459286df11f200fc1028203032206cc123823d06452ce60db82b6966f070c2d885d4966b088c1914b2b96562c7a599c4a50d992cc60c881b2965b06dc0fd4b2b964e262a58fcb1f13312c860a9813102f9059e0b8811702cd2c6e58d85d281c72cb41788a6d1642266446f88bb0582072c4468b2b0db62cc44cb8621051a1be41cc80e30dbe04ec19f817d03661414021820496632c844cc8b2f933a1b645944b2d85e229b40aa8b2b85e226741cf839b051a265c1a18b298e56266a593c62509f21be2592c4dd09ca25ec591c6250df12c861788b1f9406267258ec4ad13192c6e36884c8963312943654a038e621ca44cb899b051a0d0c1cc467986560c8c09a8a028cdf19c433746778cee013c33c4b1791be2234399871d1622263a58ac1d305812c4e14c8361062d285e50b829e962315442a98050869f0134027834e961f11b425342d585aa0a641ab82b2961b212c36b4a138b5a284a533c03514cd2c2e149829112752c260d18b0715c5272e2d285a713951de64328778960f290414f4b05876a1142581c5d3112a16ea569c6d715a61312580c293053d208e42e882295ff13bc4fa4afd8b5a1a1c56e47d38fce1f4a57dc3e715f313142e988059062201257bc1cd0bb92bd63268af095e72b5415a4af18b4e16f2577c2b5142a0aca3bec77d00a92b0e009811915852bb60ca8226956b169455a4aeb8d561902574c76503d91a0e3418ae78b5a174a564c3dd15912b960618a8c95c7068c5134ae1834616fa56fc64b0b752b760e085d495b721e456cc85d0f9920be43c885d105d2b5e06182f301ed2b56403881d0fa12b4e401886d10952b460d182a6959f0bac30186f2959b02c42634acb865a0a7a564c6810ba52b1e50c85bc93d71b5c4f586f2958b07642f04ac388a214b2560c6870ba527b64f68822957f0f9c2eb4abd8d0e175255dc3bf0b752ae62578750956f193c38b4ab58382175a3a9c8670ea51dbe3b78054956702c415b4ab185220ad24ffc08f0541239e47386e311bd1db63b6804891d7156439348e791d6239c36e88de8ea31d444ff48ef87ce1312475c8eb0e5223ba557c209041a146c28c8101020a10ec21a89fa955b0ed423183d8955716942d389cd0d2e275253ac4a314e92aa60e9820294870d345214aa78d3e075c2ee4aa585e20b02551c1770aa61672439c40110e52a8623980510aa619f2544c1710b2e2a2254fc46f07b12a7634f86ca953700ec06d4a99952e260c3008916952f17ac2f6890e952b05540b0839c940b15245024839891611fc36547678e2e21a43b38839109218cc28a86d695270c140bc80f69523141c2d04a8f87ee176a546c4f109ad2a2e2bb859895131b2c543c69f1445292e0bc8a4a950b027428080f295071b3413286c29473072410047fb908e1fea439c69d0bb51a1640f86850ece21cc39348998f4a200643a8800912b20ac40f47e3913228e444a436b80aa0dac3bf88450fc52a061f385d294ff0bf4525478190361d7602a875d0f0129f619a831694f70ecc2024a7985220a8a3d5c119065519be33780508ecb1d943d54a7787f2135a51cc01f003a28e253ac66f0d9929663398a5894e727b43e04a718b4a174a537c5a50bad29b61b682c294d7074c2ee4a6987f2176a533c26d00c529962b1868d0e4d298e3ef833a94c321b43df4a5f8be21bca52dc57109a928c64548a311142296c4454a5d894a188c14686ca904321b44104a5b8e521b8c4524a598cea014252bc9f90f491ea640e878c8ebf1d7c42d479190ca1e423b0c7610f51295636b87bd10ea2122529c34306492946146839e90d721b44354a4f83a60b12526c9f90f791ff63fe81ea94970a341d04a49889a14b2523c5390a511f1e3b287c6948b0c1c146820294870d2c0284a41904a1f0a51fc87510e528f6415885694770f942e94a398b4a16fa51bc8a114631b7444547a390aa1e8a3ebc7670fad28be1fc8a308ffb28bc3d447638ec61ff223ec3eb098a11f42e94a3587f21782519c5ad0dad1576256855d07d61312518c4ef09ad28be3b08a2d90be1bca515c6f3142f285c3df4a2985260cd414f482b90ea20aa513c5a50b790946128820e9437123c50d4a2584461922511c69d00c5288634b8648943f169c3278632943b21d441c4a1b84e2018a31cc5a70c7128664108a1790da216250ac0b501662842509c2b30baa1f3e3e78831908e20c2508c1c3038a27c64f88002941f042c1924a0d864a05942944a0b823214a2412c7611049282605882b4940f07041594a058a8e0142501c6430c92092c23380508ef709b40cb476f8ef61d5602487550edd280634185d493ff1d3c00149fd889a191a4fdc00300921d3c432876c93f321d43e449f78ece0f9c41585d28cd319ac334805093eb0fe426949f38e561cc44dd86d9137127c602a875310ce1dea4f7c77b00a927b63af886e93d7212443a8856933f0ed4320497f85c624f2274c97f133e13a44be497f89c2138c4bf49e985ae24f4171892285af0b4c16b892693cf26644c584e1131d) (q (ReplayFast.packedGroup 6 0x214e466801690a3235400b484f918e005a426c8b7002d21264578016908b22b400b481d918a005a40cc8c3002d204645980168fcb22fc00b405980b2005a02bc057002d00de01b8016806b00d400b40318062005a02dc05b002d00ce019801680931f9402440038fca000a3acc8190eb1015642280548eb721143ad475790aa1d5a3d0c8550f411e2e42a878a8f0f21543c347af90ce1eba3c2c8670f091eb643287ac8f3721743cd480d90da2c320c7c86d031d202e436880c8fb321b43ec479990ea1e621d8c87507611dce43a87728fcf21d440547778fce1dda3eec7e70fb91e3e3f3878e900f207440847e9903a201a36bc8530dad1e7642886d68f37213436b479990921b5a3bfc84f0dad0ec63f483b0831f1e6c0c747778f3a063a3b9c799031d01563bf805480931ddc02447718ee201223adc7730091000e3ad80028eb31d6400147578eae000a3b3c6fd0ecd1d3e3858aae892f1694581402b805628521f6c02d14210f0600e874e84f317b457140b7805602da0b5c06904f1019e033816a8123006c04841a7803a069a0e3c02d038d00be01783ec807b007c1e04019803200f2035c06b092d12ae37e8a1e847b08f45a0407380e62c3a254c03714f5009e0138a9e880f00dc2034403806e100a202c03708090f5e01383d6808b00c402244a780e6129a147c0730955027e03984a88047008c04f40a180460282051c023014501c6038828e82f71cdc4f9406f80de05ea020c0310081010e018804284a308ac128417d80de05f250dc0371435032e01980ca819b00cc06641e1806a07820eec03503b9033e01980ce87a7009c1e940a5804602920dac025036905fe037817e83c700d40f141df806a077a1ecc02707b10f5601383d487b7009c1ed41b3804a06ca0d7c025035d06c601281b0960b008c5a14aad88c62c12543c02715591d3e2d285af0b62000c0d3874f10ca1e7a519c1430aae288e027835291bf00fc07b485b8896149228ac44b0c8d038e07188bb11be0dbc1b880630a2a288c1468a870c221b2c24085da8f9b05e42d146a18b3e16640bc850e8a2b038c1b68941133a22ec46f836f06e2018c1aa899314460a3435082cb060e0c141c682fd070a266447c89290e521ccc148899b131e127428a885d0f9a216c15a80b1131615dc2cf85a10aa613745a886f28a2b1ca44cd8b250e66263c46f888d10f2145452c86610aa626542cf870311d5145643c883d0e52266c5928733131e0a4416588bb11be2c5c36686c90e3a179c311861d03ee2d2c29e897b132209344ca898d09d6081c38186f30c721c9c42c8515109721b44258a32964b1a0434386c90cc22652350ca23051a264c071899d1176237c1b7837100c62234350898f093a2c94593899916622d44394899b068629641d086cd0d921c740bc86230c3a286c248853d0b2623e44bd8991131a134c27585a513160f9c2af84ad15f11a86399872d0d412d4646f888d0bce17a4526866f13212cc646f888d0d021a1c3648b4913292c9e1a0817707412c9614683070db6188437c8a4d0dbe14242828043040a080c1248b30963f05cc1d04a898922120c3654a4d8d8a12143664a23933a265c398872b0d43266436c899a8bf3112c35086408bef0b4450440e38bee0a344cb8b1f133217dc146899701c6179c18386d90df21b6c4cd89910e8617e44c7850512f517de2fb8b27132117de52680e30bce22ec46f8a89133217f42fb897b132e288c4ce4a89949a038c2f388bb11be0c1c59286d90df20e7c4bd899b0bf226744cb872d1512263a5a3c72d131d29364c98a4d164f1b6c4cc899d0e521b844cd4a4d968e25ec07189910bd226641838b2714992d1e07185f10bd62664423c6db132120fe423883e968b0fe42798426967300fc07c4b25860e2c9c36d8a4d968a2c944c547c190ba1f0241dc86d1075280e098839a8f1b057c19240e381c6250446f888d0f1a25ec5268999133a280c39887290e660b2c18282fd132e266c4c788f912520a341a18b3909d60a441ce871d0de605dc0b886e10a7a16242c98859168e0c944c8898d023a21b44ca8705010e212c2d384d50dae2d3e256898a969b128c2cf4b4b8d361a640314b498cc619940284b478cd21c745888b3384360c8a3bcc77900a92b9e1f38ae6965f023c19c82a08eeb012440c87749643157c25684c4949b1e3407189411176237c44683071642262c36c899b166626745978997051a0e641cf832d067a24a4396898f02f223e402180b105a229322cbc5970d992cee362846d0d952cce36c899b0c422cae595899696430c1c3c688bb11be223436d8b2f132e188414686f907320e7c27a84fd0dbe0cfc590804306562d041024b2b8e562672511c7290e66266c4c78343073a129458c8171153a288a3c6c78d060e26644ce88df111a2cac4cb828d0c461ca4399899b131e2ccc59cc34314b205dc1ce4b2d8b4a2642595c78d060e266458fc73113391fbe399898e8ea71d4c00147ed90aa1fba3c6c78d0db62c7a3e4c32d01160a823dfc8670fd91e363c68b1f0c4a1be436c85051336263c1468743132d1e36071894116562d1c47c80b107320e7c196833d02d224a414882d1164a266427386f310b2215c430886d10ea20743df87c90f1a0a7c15b8b3b03322cb2592c0e3128223e41cc833d12520b44148839f02d2) (ReplayFast.packedGroup 6 0x2ea61488ba88e1b1c344064005800a2eca5c6c00517192eae0028baa968300145a04b03800a2c0a45ac0051169231600288c480b3001402c48b3800a22ca02bc00500ad00ce002803280b7001402d4035800a00d2457c005115d00de002803690fb001443e466f800a19ba588c005162119e60028678969300145a44aa1800a2a8252cc00514b1290e0028a42940b00145024051800a0142334c0050cd1303e23883d4981b04d408d413982720e72605c6970bbd30260df82550ba930166028016980f067414a82a2980b1cc44224c0385e20b1a600c6210df12f463518bd097ff056c0664bfd8d66167a5fdc61114d52fe620284da97ef0ce404782a697e712b45f94bf5877a16a42df4bf38abe131a5f8c49d0d851da63b4801897df1494248864097db0bcc0618a6c97d709b40ef4be983be0b225f3c1710b35062e0c58183053d212e37e884a97cb08841954be389ee13525f0c27106f92d5e297859c833f067c5ab4bdf8ace0f8c2624bdd8c3e2f225edc61f0df122ae0ee85e4820f01dc083488d86d202b415a47e186761d6c3f0400591560012004c7d310c61bca003c6e310a900160048007000a22344274bd98e62005a446c6e311192ea62d28ad2915722ac0048007000a2ea45ebc72910912ea60048007000a1b7442a4af58a122ea22fdc5fb15e92f560e8828104e52f4e0e78373058d2f461108642979f05940af8326979b176c2f0869f03b92f2e2d485ab0ea12e860d18ba097931cac00b40d781ae0a8a341c3e70d052f1e3308640978b175c0578a7a978712242954af1834a2bc25e0c04d009619f25dfc61f08612ef6252842e97770ecc2034bb9894a168a5c5c325047e0caa12bc2570312083a57ac5a717162bd25dbc5bd02b31b4c14f406f82b201ba22ac45500792ed65c585ba91c7238c006800b10992ece294852d028611940284bb18b560a544064baf82b6032a12dc2b504b60ada1efc4af07be13225d6c08d052e0a82500c5ad14012eae006800f00652ea60bc80f8974f1a5c2ee4ba5895a1e62545c49d15152e8e27584e513492e861518a4116c92e7e25185a2973b05e417980f89737020c0114b9985161b22404c9a7170e24123c7c185045a08420c3c187034d036606c878f10112e5e36e8846972b06240f44b0d82f20bcc5864b9382f216723c0c41b07660f522b5c7810ad52e461db848708052e3e2ce85a30906027a57ac1a315e92e362bc857716052e2e412877e9713068c0f54b8782f213dc56b4b8583da07ac129816a8c9b19342dd4b8389e627d25c0c5d30da213125bfc5b1037617525bec3b508c60f525bdc3e708252de61ef8b788fdb1fb401e4b79895e13125bbc48708a12dce5b9852496eb27542d389c496e7057c2954b7183b617925b7c1d505810216099808500452db63058a6893ff0a4c19989fe96d70d941b189ee96d305642c04b678cb2219a50ac2991429236623084a690232364005800f001a20425b2c5a50bda16fa29ac5350eb620525b1c00d10912d8603a84b1098d2d7e32c884696bb0a2c3664b5b8d0e27325acc6dd11711f1637389c481af1f143d480d696af066c4fd4b5590621dfa5a9c60f14d12d462d585a90ea508960ca822486af25e41ab895296971e6440f85bc968720942de4a7789f629da5a0c1d908022c0a12ac25504ba07a21d5c3ab10192cc627c8430964f08643214b2582b20e72581c00f001600d24f9c1a30b4a09e43498b028d1f169c34789f28b87068c2e14b1789122ab2587c6970bb50cc6173829306612c3606180f2961312d43ab4b038b7e27bc22e875495c719740248840831f08340c74abd8c062602278c4f1156b030c26a4aaf8b662a7e259880c94f706fc0dd89f086630cc40cf829e94a712d4259810313e1287e3ed880f0e9e0c5250ac3610569284624084a693e716f44f786510ea9256e1b283630edd238608289fa808b2384007800b001a0112484c29310192356383870d135d23462d2880c865f0cbc16d82e712450cbe48482d312150b7e19782de919b1c1c382895a91930a6415948c78906123421748c5844619e2461c0b109952306175803b03d922fe4e485ff124122f60ac817c917709ac1378196916f075c2f248b584462d2432148b396921902458c061091219244368224915f00dc01984d6915b123420348a78b5a2af21acc35906c224f244ec89d1147276432789c8913f057c08d489d93b2225c4e4489b9396193c2dd48978b4e16ea449c9c91242274455a895291231c0437d8968911f058c0664889879610a2443c3c5085101b60b180ce808701b40214885818e0b0a441c23b0c85138642684e110b92206026811a90fb00dc01a85e48cff1904436867e90eb068c51442df85260b7c0d1829e90db1904120864890cf068451348658bda2c2200bc89f002d2176447887490ab22344364853910e219a428c88310c9213e453885c909b224c42a48499146214a422c8ab10a1207644e884e903322244264811910221223f2c87d108908f644d881c80cb225c40c4063910a2042022c8910fc900c61b68a52804300840184025804a08f2021c02100890106010804080530084021401980ca00a400c400f801e018a006c00d00c5002e0058062802f232400b4875917a005a436c8bb002d219e45a801690cb22c400b485d91a2005a42ac8c1002d))) (q (ReplayFast.packedGroup 6 0x14f4018836d022e0e641ce82f302f933d646b8aad0a552ece5d989750e5e278a63ec1ab18f92a462528a9099e706b415548e182022382678c4ef18bd33be01481fa99db0a040fd4ceb87fe00da674cb030bc1339e1ff85e499cb0db41924ce183a60bc43088ce099c7290c38e4ce194c630aa66fc73d13bd3376005800f1089336e248816504e2003266cc69d0d3e2eaa66bc6cb0d8609140384cd58f421dc2669c3ff0802002c01b4cd1801e002c006885c999f12042014c9f8aea327a666c30502f203ca608c30707320e6c143813d00a12bee3088c1086931a1c2d68afa868f0d241a38050999714a42928111088a0142599c345166501be2d1806f0b3133262a78b4894ab0b7c2d28a54998f0104214421f843e0032662c341067e0142661c4350edd33061b682c0997f1a6434d800a997b32f448a85f3137d32f62f485ff122d2f164e385ff123d239e4738bc495ff239c57f400591ce00125a0c8e7168122d647388b4918b239c46248b391ce22ca006c8e70019002e473800a801f239c007466f91ce19ba588c8e7162119e647386789693239c5a44aa191ce2a8252cc8e714b1290e4738a42940b239c502404191ce0102014c8e70051286e4738a1a80a3239c028466991ce19a265dc5e9034a289c11c829e9973239c53d800b001e003401b85de996f16942f485ba996b239c2a2854100a130962d38c249967091c0d94b6391ce003c5b142b7905627e465186d3056d32c64a281c11365315e2ce85a108d6027a531c8e7058a178462b85dc8f1b04dc632447b88f61cf439f89b688f726e43a189da870705943c64231859e07042f685a5034616fc40f8829105627e43b287c7187a175c15982b7181207a414f82a308f6053c118838302561de45314caf91ce152c2a78050995b15cc655c9e50e6e26ea654c73912ed329e65389e50dfe26ba653c6fb0e0a26b2031c8e7001a002c007806297872f0c4f04ca592aa1cd44b24ca3838217d42eb4c01860e3002402c8050995328624383b7089d112600a8449044d327e473844500a214fc0868528946b185c51a4c6582b631925b3c62316cd0b7616e8922993b05e42d041078a3a14640a681069937325449c4c998c461b3264bc5a713d53256645893519271ca4647893699230a2c1d04c8f8dc624a2646c8e70e322e645884c8b8dbe1b7449440c5818a015a644c1610111236623f88d895e70d8414c8af2990f0d8414c82ba990b1bdc1cf4c8391ce163c0bb8b490d9132060e78aa498ff081c31a4c7d839a080263dc4f509a531e640688770e4d31de1f38687092d18ee473844d088a044408c80510c76016263ac2f5058131ce47385050e5e1cac49389330c3e2f6c58c8309060e0a1402088c7102131c6473861f094a14145ed859906120c1c0208bbf085e0ecc013438d871a1682637c61f0a0a109a636c9250532248a635c46508a131a64ae81a31219319e025855698cb021c08d4bab91ce002c5d54c63950e14b4292813708de155a630c8e7044219e262fc3f509a53176473800d001e002c4274c5b880e3166216842f08d20f6262bc1611435315601f820496cf00fc1014b0384de29ea578c0c909a929ee4738b02913718bc44d46a78ca62bc2099c8e702660142352c6a500c21a9a016c02d14f52bee2f88afa90cf17b44334aaf8e122aba458c4911161230630188c0958316b456046838bda2d9a2f7c5ef0d05305634f8c1496271c1c5894bd385e22f4a22ac3a708a908961338224986f121c61b4baf810e2eba629c8e7001a002c007823c98a3239c006800b001e214a547ca8f189d2ffe0438bfe989f239c005800f001a21f2626c91d03a62732533c8e714cd2c0e0068b02989723e4371890498930d844644c478026046a11ac235046207a2520c2cf0346170c5208b00988b088c3214c4383960b02281c01101450c061808503013a2ce25dbc82114c22eda620c291056d060e2d581830b79295e15b8a5703d517de14885f68047004c0114c3f819a2e0261ec5a50ba930ee0da8196987308141018191036530de1db8404986b2b544614c33895a157c4774c31829e131a617c08b1037029c078456d8eba206c2b64c2d815e15a42634c2b85e22c52614c44d0a49309e08c8328984b193c2de4afb89c62bea611c1190a5530861678864983f0a4c1728864983b20343e58a08983703e407b8083019d30662df86d305452eee2178bbb08612fae14686c4978b0d343344b8d927625a457e896097030b145f582c28ef7088c323463b8c7609243bd867896db20ac4008b45098a132c34886d1095e12c45e24b45905620045c04b0989ca2bea57fc4730286014246dc4b31611178e252860f11b60fe42798b4516da30645c68aff07b22a1c23885e3183621442bc859b02aa136260dc69d0aee124a2f1c69f0bc609843634aff945e2bfc0b1857710a21a7c5a94c1996da236c30783f909e612945a28b8d08de009c2a78a2f15fe01440b1857710a209fc54e4b6d91b6183c1fc84f3094a2e342178b6d10e6178434f88510af2136406080c5008207340104b8d802a176c26985e10d3e2e3260bc4a509fe166260ac611182707442ee4abb8cae2aea428c8db001a002c007885098230a343664bc3976625dc39a89e497671ca43a089788cb70124420865a91af2f0c29447e591ae0034007800b0fc9) (q (ReplayFast.packedGroup 6 0x169c4b04d2f856e347636e8bc297af2d143de458b8b161b225c0c061155a14925bdc3b30805209e04380cc8e931ca468e4385904e20943b1885f0de626144d28b7b13990b5e4eb8687139d0ade54383851a5e0b5c1c28a870b3610f45eb82b70e922e046998d34915718544554d3586220eec2f383d70c26189436f8a010e8632b42b9872b0016005a5c0cbd70e922a1c2cd8b811a67003c2b9874297032a1c1eb86130c4a14ac08c86f700662e0223fc84f1792211215bc38505ae2f5c1888a870b3634b41dd85e70c3e188430683d707b6010c007804f0a5614942bd857309221b24038838f06da1b7c23f8d07160a32b40778b47056d2f5e543859b0e9234944bfccdd0016235e62e889b8e522d8a3a4ca870a4917be4278bd710890b5e1c28a8704e209b41b7826306ee14ac292831d0e3a17ba166c2d7129e0b344ba42d785ae25fa2f7cd2d09d20eec2f385ef0e922f0c30986251a691d2630f860f0c46235a2f7c5e70d92350c2f28d3313b2277c69d89a913a2262440f882b0bdd0e16543859b1a5a0e146a3837b113634dc44084211a8214942488d490db205ee3a4817b13b61ccc4db474993be26f43a489e29a931b241c3871c9a8f2a1c2cd889b1a6e22042928d458ae6349430f87429103003c005888107b134f6692800f001631ce66e8bd718b90e1669684e9150e10f402e827104da098c2958d37084631cc69e86c90db20e126a0c71d0712168a1c2c5e50c521b9438e8cb3070a07ea69ec05d150e14ac1a78c72988f311c383870312c1311e4b4870b13b10d3e38e86e5069e04d462383d898e70174543852b1a6e149413883bb0bce34f46a083731a2a184c3128cb10e861b7c4cd891b8e56246c6394d438ae21d0a6a0ca870a56017469b83bb0bce2f0c3098d408fbb29f43ee86d69a8318946998cb08c9b271c4eb864d13b9345668a8cdf99be278c69fc72b13b534f613882631a5a1b2269dc89d13c934de1eb83db00262202696c41f08d20f6a68dc26304e20d1c654c4690d9113a620d83b307ad10f621e8d39001a34b427485c71a6d13a6696843d09d234e400686e306de098c13880151a7634f43a2c745195227923a2cd1b0e8934f630f86c908d20f5269dcd2d09d21b8c21e8d39001a0dbc5e14d2d887a34e4006826914ce34b42e3819699bf1ca466f4d3982ca05742944d2d9a4e13a436e8d2c996332c41b98a009a5b13a402e826d04d2065c008826319ea046c09a813100961b8c37581b503ee0e845e146ab82ee0142305c26304e21b22274c43d002a13a469685c71a6e003408b81650a4e2ab4222822307a6190c305861b0d5534de1368d31843a065a696c4e9087a00541dd85e707b22a1c1eb804f0ef614940b2800d14ce08741b783771a5a34c4312861f1a6a1b9461d4d35940234ce68d8ca99952277268dc72b1a3534c60b2800d06de2f0c697c52b063a1c72696c21d0c26185c0cb81b50dca2f0a500c92113ca27444ec89df12a622740e0881f105628024e5c6fd139513a62e284e89a57224438389669a4f09c4690c2690c8513a600a83d9150e01342744cb193ca1d164bc874513bd290644889cb9396279246bc6c90c5113a6274859b82ca057429344e98022348221ec43d196213a4210841f00be004446b811b02621b8c36e8d250b361cfa274c5c51481137e2748985134a137c4dc4a4180be10f400a801107aa013408d88d693a726a44e88abf1311246644e89190e5a26c24e1c29314f9246e4e989631386277448d894d0c9e0cd45204cb18b8a349a655ccb112251d0e3a18caa9a53108420d84d29a4f10f402f8a87002200541ec804d1a43046c295489b950e14aa21ecd210dba10f215bc989124227644f289c9135227444a9890707ce226c0e080b105b20adc40f4919938216fc44d89310346246221ecd210dc610f4692c5730e7d272e37d870313ad11fe1c586c8887b272c69088d70222149421e848b08fe01443718b9917852d6e5ad89d49a43272c00a8d210c3e18641eb4d218b8a34825e1cbb3178534864e5801507b22a1c1eb804f08d2183c31180610a5614941908573092234840cb81b51a471b9439fc73f1a3f347c4f0873313751cfe4de89e30e7e2792690c1e106da346268bcd171a3f1ca439689b89a3b275444d89c49a3301c43644d17937a1cfc4f149cb9a2e1b744e54cad938e233c47489cf123e254449b8231852208c24e5cd170db6345c00a83d9150e0f5c02784690836184c3128cad1a3127064e589c10b5a26fa656c5730a560c8468e81b50dca1d0c65689dc9a3b018468e47438e86277c39689b69a3b065c0f0836d0db23474655ccab13b9347668d874382f61d0c4de4d1b93be1cbc4b946fd8df61bf44ec4d178b8a345a68cc77b0d4a124a68bc01511ae346421e852308fe0f5421085991a2e1b8c23d455b934a156c4dc4d199a2e1b8c292857308f5345e54385250a5615cc18e871d08f534564ee89e50e622782689c99d132e1cc44cc4d1185220aca23dc47b13ba27843a489ba9a1f1b8c2e283d89a1b0b2c16982c510a1342e1f682b29a13014422288b29a0f056c04380ce9a0b013402783509a070d741af89ee9a0320ec4164a5f85d2297a0dfc1bf0d16175267fc5790aee33760068cdc99fb11a423785a299f70a0467cc373073d33de1468611040505f6502834b0a92) (ReplayFast.packedGroup 6 0xdec3718a870a560f64026889f0022057c63284d70b0201845f4417f805a1b8c1eb41698a4a1b8c543402d8bce25cc39f831d0842107c3078623138215c40bf8559188e0eec4fb8bc30b4605a40bc802d1142232c4728965138a275448e89e1139a26943a4864f0d0e207c24b8a3f105628741f483eb0e4e2dfc31a8b6b06261d4c2588bb4805b27043948967138e229446788e9139e275c48f89a7120a1a1c17584e70de6216442f885710c220844188a3f10022db43d485bf187a1c9c1f483eb03ce0d940168b6101b527de4f189a91a762484412885f1786168c0bc890705d6139c379431d92e61cfc2b885730aea05fc2ac8c4700da0eec2f383d5009a11a418e8aad0c22270461f8bc3051a1b24340882f0e521d244c289cd134a27dc40f482f930e273c4d389b7150220bc39348fb91f6138c47b4c3f9a86337434082830d912ab62b985750c5a2f0c53e800d1a7929f634f82850d910c762b98aad0aea29f4316852b18ca0c745e98bc294fb14ac632831d03b60b224dbc96706c225424b9c5450e7e05fc496496182fe1cfa496c421083e16622cdc95d12c229f42d385be8a8b2df41ea846f0a49147e0d1893686f7150c013431d8016046a0bfc539004d01b62e2806d09720dec28f831d0b360ecc1da817f00da11bc1ed8d2d0c3e184c352854500961b642ab874506de003c44dc5730925151650280510a7e1d0a28fc17f0db601b4237817f0846147c1ec44238c32187c1ea417f8b8a05fa190c26904c6093218ec3b50c8e349c4cf83210a5a05942a2417f80da05fc18e853d02f50c760bf8d14861f251c169892c82ff01b4342889b076a0dec036831d140a05fc15bc21b0c8d05fe18e837b00da28141a285490a7a11bc1ed86230c1e108c2108d2d11360ecc1da80150b3605fc1b78b99001e1b9424881b10a5a0c84658417f8c1625cc1be801500260de40bf86e501460adc1878c3e863b01b423783db0c1e0dec44d83b5076634b431183bb0bce26dc631852d0a7e045c190831d00a227f44e08cb103322f0c1b68d2f138a278c4ea891d139a253c2df889515f934be5c6899c9963093430586b90926003a4dbc89b1a5a05946928d37001d226e03686851135166e0b2859a92e725cc1be816102ca13624b9c37909a615ec0068d409163269c49b89510bee241244dc06d0e9b1714013473982c22eaa1bdc5c506f51cde3a68737136e1ce44b647378e6e1cec4b9474d937a277c3a689788c9b14fc028451f8a8614e43a1451580be193221ec0b111e90dee036837b087a059428f8d350a2a267c2a2c491001d14561bd806d087a147c69a81650a8a32d42a1853908de0f543a181650a2a187c69e4545804e0054458800e887b01b421e889b0a72150c2a287428a2b086428a800c8a8b150c29c861f0e7d10f623783db16fa0f542a2852d002610f2520cd2706fd0dee03684b906f525fe4bf89bb0e7625da4bfc72f0e5a25b2342c5430a721cfa326c06106fd166e02f815d155a14b21bdc06d150e34b401380130b36193429686d902ca14f45028685001e0dec2488b9902f51a1629e827104c61b240bd464d80da11bc1ed80271a5a0eec4bf81650c9a3514007464d8ab229041aa85e71a6e187c3128613196227045ee89dd0c9a1a144e74bdd8e56265a4bfc06d11372a1c01380130a5a166e09b843d82ba046a036c5c51a8e1b8c6a38d390b36226c69f8d2f00da10f44bf83c5108a213c5ee8d3c92ff2df44bf489b9a8e34e42cd806d087a30a4505852500b2016c5be86e318ba211439580170c3e226a6a3c59b00da2a1c4bfc647064214aa2cdc5c50b35216e42d800a8b3701b421e859b0dc634fc21e806d0b3634e436e8d470a4a112c4bf4d479a7e10f4036859b1a721b7469e4d3f9a4e01b269bc26304e21b2468a488193c634fc4f0459b950e166c69a888111621492440ca87110214aa69ac2710c812dee5058b7b0a4934be0058489184501b62e2806c9a3b2e640284d1b93ae25444e78afd123d2e36394899a921b257c5c6890c99eb186c68a4c698d52313a46bc4e312f50af64b2893505260c5a15bc0f1057a03e2036c43d056e34e40368cf502321b8c5bd852518d20dbc36e873f0ae6235c66e4c69856e2f5e3718d1c97031a1c3934b7b955a0ed402d406d856e1b8c15b806d0dba345253ecc6912490e162768d3480db0adc36e82b71a72351c1bf806104e209b45c08d3704c6162c2b88d2f0d92107c2348b7b07aa004c036858f092a156452083550776179c3168a7d01160e141d0832d1a3635245eb8d4d938a27544f08985134a273463bc64f18ed2f5e394896713ae254449b89a7139e261c14c82d30d0e138c1f38bd7054135264f18d4b1a910e1616582fd060a352456d87290e9226144818ba307092b6e4eb8951126e269c4e789050d0e17dc56d87269a97254c169893894fb34e41bf826314820d541dd8ccd0dd6326c67a8b0b01f6046c09a83a10596352453e89511896269c4f08987141213940044d49935226244f18d3b09c60e125bdcb7b0bc9351e69b8d2f056e34e41b986dd1a8e15cc4bf4d47856e34dc60b8b7d0a4929f6394874912ca24d440f82930fae29f26a1c9c913ca26a44c488a313a20f9c24b4d379a6e0ada6a0c57b001e002c4574d378dba1cfa69ac4d509a62eac06383fb006d2dee20d8b7a9a67)))) (q (q (ReplayFast.packedGroup 6 0x4c036852b16e6227c60681310e7e0f5c5e1442392822acc47c43d78ae60e74142800e83e307c4139406580ca1b8c38e834307ad107e20f89e312ea1cec4dc441f883e1cd4399896c883f26f43a5897887af26641e3c99d06931cd44b5431f925207de0d1891080cb00641da802d0a5604445b9801500da345439f8bc31a7a0a140328a7d08d2163c662839c80cb0c7c39f8571002a34f468a8bc3050a0eec2f381f71a5a1b2434080650786350c5c68d4c80cb345469e8bc3050a0194036823d998a0c8a0fbc31f002a34f468a8bc3050a01b41e283c70c5a0144662823d03ee0e6218fc0150b8e0f24028823d978634f466281d483eb02c462041ef867e075610989b08327266c4c5897b18ee264a0c0c21303de0932050c1a312390196109826b19520142016cb7313ce1aac007401980321b64016852508c6108c3a1892d0b8a2df2016c02700321b640508b1716e6308c188802d00da0eec2f380650302064c3a287430d4a15cc006821d064633142e281f50c5610841e58cfd072609cc0ea8cad17ba28020fac281083d064e0c98018835f32b40d78895123106be39689b51956229c4d940658bce207442788450e561cb400b884d0c32187c306857100ca206411e8c7710b9028600c80a10327186430f86dd07ad060636e874c814301b40138181035e171400c86dd150d006603680270032064c0fa80a108c62a1c3718cc5178507d603680270032064c37080a11786118c6624193966a1c740c98a0b0bdd064e59a81f518462dcc0c941f58a460c920d7cc2308fd06063bd852305550286295831f0c8d0066013802d0b8a214c0fa8545162e2dcc00c871d068a0d0c37183d71a5a188c0da80a100c2124468c4019804e151458b852b02222dcc2ac81f5035e214c0c085c5005a01b41dd85e70e7e2f0c2b98571001a08741428323067e014423486c90d022c0c61d81e50c46350c6a68729114a233c4e789a7130e24dc4eb834909c62b9c1f384b1095e20cc41887530ec6217c3b5841714be00622a2c5c50a8a149449684631a1e1cfa20fc1c904e507d601388530b8a06bc03686290c4e1a9420f8d150e3a0d141a186e3155a1cdc5438a030ae614ac006831f039209cc0fa819690a7009c5bd8b1718462dcc4248059108a34f439a871d0686214a241c48309221b22556c5250a52118c088805089d3045c19541af8b8a06bc30783d70dc6171401381af0c1e15145be8b73005a18441eb8c2309d20f5402781b51a4a246a4b8c2cf007602c452b44e980b21b8c69e41af835e1b8c68a41af8b8a009c016806d07b20f5c54384e9009e185c6118b730a4a06d40d7891b0ae6124468a85e5167e0d0c39b491b9236075c006492f842e065a45dc8ed11a6272449089390462254a3a6c6090c260f5a0f7c1ef04e5147e28f891e872b016402d805718d10aae111832a805b1bac01641af980a21220c9c0591a7900b63a6802d084217141eb402d8dbe171401683d70c1e24ba016c6e5005a1cfa050c00d123622ec13086c8805b17141ec804f004e1b941eb806d125e188c01681af03260c8c19e8bc2805b009c036802d0dca308c2e283d9125e0f5c6968971009a2f0c5dc833d02f224b419180a10ae60aac1ca86c904d61ab24b8c77b0bdd24be3728d14923734c4006402d8b8a2a1a013c02d0db2009a48bc60d0e85009e01686dd004d24360ed82c0804f171401683d70c3e1d0c497802d0b8a0f5c30986250c3e10841ec804d150e34b4013806d0776179c5758aad121a24b42d1817912e2267448b8d2b0ab21a9448d89b715b525c617a897095d700b42e283d70c3e1d124b8c2c318ca14aa497c6df0059245e35589e715d50b7e4df891712e20b7c497402d8b8a00b216ac1c105a92fbe05f8baa97d315c42924bc981622852593c6c1073d23ee47d8ba309ce25f2585c00d00162152570ca7b17560b1a556c5711a51021e043803286af0d5c4b4455b8ab6278a501c5751406149a08ac5750a5204540a986b70b3d280e0a9859e93ef0a1c1ce49e788962fba4d8c27d0499268e10f819692e700cc01a8c0292c30bc400581cf17a60a0405d8cee9227112c2b98524921b15d45f348ff93462b3447f490b9332262c27388f891e70c6418b825904210d3e380834e916f04d45014749927e23bc4a44139827e04e20f3cc4f116e21f2041c083006500b60f3802d0dc6344a355c64104d6191a2cdc2d305d223ca24bc00b18ba00345e48cdc883712e401341e79a2a00b60f3837b005a1b8c1ec8a87009a14942958b730c8232fc44f435b92aa0d6c49d41e792c22f0c0f38b7316fa108439f831382e22ee20f3c02d06262f0c0168641088a2a1c5be84b7083e079c39f434f866a0c62189c69b197e1a640068c7283cf2ee45cc86aa82ff087c3214115821a04540288b2700ad05a64d389cf11de261a0afcb0b18d900b603683bb0bce00b41bd81690ab205fc210841f0c1e188c37183d9150e01342958c6501f6057c0f385a30e3a0d3c1c986e5065a0e4436482c30d0226746478999188e0cbc189882d10ee2434393831d86c22502189c82114c21f642cd8b011626251c0d1890a83cf00b41bd816902fe108437183d9150e14ac026860f1382188c20d806d0776179c0f3899d0626279c3728999065e1bcc42c88210e6632544d88ae112250c4e63284d683cf) (q (ReplayFast.packedGroup 6 0x16362c68179198d1afe26e890b02f22e7a212c973171a0d2421281310ae21b941bd85e70e3a1afc35e8a5902ee168c1d0839d09ba0b2c3798857147e1d0c40e862d150a143a40ec6230a0e0c323a1c3550aea15cc2ac836d06e6311c1e48c5300160034393868710391096249866119c504c63998131131d0e2650e881e82632e344b983490a5214943148389026230dc38e834314860d3463284a309b61a821c4c6290a5203ec37285e70c46129421287430b3205e40b8867309ba13cc38e8827065a0d0c1c8838905860cbc37988590fb2255c58989408c5319d41a5871c82631af40988a588353012c5a481a90c51238e00788e2950f33141b7839c937b0bf40d681fa92e71ccc5c6853d131d22161788c43110a25ca32ec5bf08ba19724dac5390ae213b45f48c3709a5216e66289bc9093124c14682fd068e0e62249c4a31369093610d8c2703522122098c5c50b3e04c4294411b8926003434d817e822b012c0278539148e30a408a811b197e216c10cc2150c8506a60d4821904992a161828a7d82f20e82436c44d10d928160b88a7e8ef711143bd4a038e8e32240054a01889a124c2a1806c93fb24d419a8c1e87d71a441f585d293ef0dbc1b8864c93e72d2468e49e78d360a141b78c83073926f61928323022226f24dac663003226d23a1c05102ee1d0a4dec21b00a126d633184450a7611d2013c5e707762b7c01349b382f22a424d8c3430e39267e25284f30b3125fe3f8803c92db14e460b492f8d2227ca48cc1a31849245e1f88036917b23e4275897a9177128c028489f8782203244ac0bb006521762d785d290a724a41698940882f1d743ff8416909b1b9c4cc421789d6138c48289a7133615c429c821688b30cd4149831488330b9c17588f0882f105c20c845900d50aee4b2891d13aa27344a7829915fa07041b088350fa60acc15d82cb05b2029c4818179150a2662419ccc519c9201619f824106451dce2e2873e8ed728f45734763930e0f9c4d3474d86f20ddc006437b8dc20dea3a5c5290a4a044422080508e8f04645058b8b064a14b465a85c5028611942ab4005971600123a1c5c508491ae619f8b3f125d00160028324884b167c212859c8c9b002c5b146299852213a2e3c00d001e002c66884e31031171629d864c8a9313dc64e45439a4e1a6c63044b9801e2eac5fc449388961a6432044218dce26720d7c36f035d107e3bc87b502d50dee373874684ff1a1c57c419b83360a540dd877284f7111c0074231809e319a10bc4f717250756123835283031ca449b417d893a2e620a9c52d0232085c109803707f601b2032c9cd1582275200cc02700ca0064237827f0a72150c48b406d801e045c2964065804e0064237874b0a7a150c2e283db0c1e05ea013c1d5004e12e400c846f06f61d0a013c4b90b8a2a1c00c846f07b2009c0ea852d0a7a1524502801300da05f408d815300ca18a420f8a4313ed019625c85c5150e006423783d9004e075429680130a9205f408d815300ba017c29e8a0500da06044cf89fd0d7208fc03241819a5a1ab45cc841e82fb12e42e28a87003211bc1ec802703aa14b45028d2d0f0201b41a282b7022e05f431486a50926003c13d818082fb12e42e2801908de07545028345062214f438783db00da0eec31186e5064608ec20f817d193608c43f788bb13a108c646588e5139a247411889c483ab075425c801908de17141ed83d9002610846968a87004e318c296853f0e99075625c801908de17141ed874b0c4a0dec1ec8d2d150e1e04013806d18c614b429f811700a20adc3528493001e1d142e381d48e9b046c0a985a08e9712e43a3cd2f13310d661ac83568e8714f41da4737922207044a044b989720062342c5a515010f5e01b803309b109fe304861307b5009e00c846f004e09fc1bd806d076a14f429f85890e8a01442e283d9079209f464243b58db21d0a1bdc6190c3e0f6a13fc6dd004d064e662832681c32b9c1f38804804f00641bd853d02f600641bd853d0a9228140c98027076611bc03683b50e6e09fc20f86e101c210841ed40e194860e741cc88bd01c2135a1dac01906f614f4502846f00da107c521828b073a120c5b442318462253a1bdc73f1a2a00642378589004e15d40c9806d0b8a2f0c1eb83470dd9064e342801880cb0e7420f4027803201b401380650b8a0dea032c46f00ca0f6467a83d280cb14845c58cb4803300641da80650db2064c29247378af615f400743c98ae615d400741d5879200540d8862b078607520c9c19300ca1b7439b899c8e7705e448347378dba189e59489968b8f0cf417f825f8646097c1cc43c98b8e0f240eaccc503aa01420c9c19300ca187c30c8019076a004c36e83db009a227c29541af850a0e720c9c0650db2064c0d7852392fe27944de874712f106be291899d00ca188430c8019002a148c36f8d2d076a2dcc01683110326183403683bb0bce189c2bd800f050a1bdc3648b03058206ba313c3110b0201840ef8b4718ea32b2291c6dd00c9064e03286d900320ed42ba8573001e1aac2b880650c1a187c30c83bb0bce148c36e81930bdf26742a2c4631335064e2c782850d921a046a1899103262652291c6190dba34b437a85a288c71cbc4b5406580320ed42928019076a004c03284630a562dcc606871c88c734540328019076a) (ReplayFast.packedGroup 6 0x9c150890701161404666402b826a006408d85730aea337414186231312278c2b889a909c615641bd89c913a216942f38bc306de00ac37982cb073e0e640bc833d120e0ba449c402b86de26244e889a907ce22a4476885f10ae20c44008b4513a62de42658681036e029c1398c030442254c4ec8689005504d639f8bc3003224841bd862d13ca046c4e489e313a2179c2b885730aea12944d48cdd026a267427f85390dd62ee449c817905ce09e4483882509ce28b209ac2850c96228c34d86c882370064098873f03e2006408d896913ca224409a837b1392278c29c896d13121bac49c80270882241a013c293066a14e44e885a511a622a447685e705d213ac3798859104229844068027157632ec5d689ff14520a843b6819d01161d4425e84af09da26a208dc01913ca04d41bd89c913c627442f3873f0352282c08d86fd114627640f8852912da14943168989136a0a344d484e30dd624e410b8cc50572128c23381790d92241c340876b14bd085e3758939131226a42718433022e27442d28a85120e297c42c885f104220ec41885bd0c6e274c0cc8207036e0c8c0cb836f04f621120f8c019133906a639f80190a72267208dca0b023630a466288450cc61dea09ac019178604c6371899c8237282c614884504462cd4194815d02222d2408d4019803204c408ac6e31331037e0b28b2480cb09a4192401986f604c44e289cd0b4a179c39f8bc313c21bec08a81a90ab215c42b98575134a19341278285042e18b44c283e7133200644ea8d4d00ca193c34383bd105a20c4410883b10f6309431a8727033208b40c28355026a25941b0894f05e225840e78bd3073e07ec06f888e826b232c4508311067a083c49a87b30eb212c414b877e803314e44c285750ae619341428571134a1564249869b058a0d1c49a824d12062e8c00c8b49026a14ac31e823f03e20e7a11fc35506e60aea00cc5390032162c25e813f0c8608fc684424d858a14e41428742842f15d42b9864d065a1bec4e68623094a247410b89d50c9e09344b2842508ea05e448189990dd6307c49a4475977213fc4cc44258a7226621a4c2930f31093634382850b4a179c19f8cc5067a27dc2e2893504f2207c4158a1d114e18cc31a81b70866081c13986b1003211d210bc623123a12942ba85730c9a0a1419684930d360b14662834713e61b244b289350a7e192c1498bb910ca141c1728902835304c44f086fb0e7e0dec4e289cd0bce085c12689d50c9e1a1c0d442ef943a18ca0d4c1a913310ae619f8cc50b8a2d32126c1310e7e2f0c08a84251331085e4b68998822b2f0c39f837b026227144e685e7049a04542ac85710ae615d44d2864d050a0ae43168985150a0f9c01489031746085c4ea868701c2029c0588bd3129d085e2ba85730c9a0a1454289030ae226942ac8217058a24d41d0839d05e20d5415dc94f186a17da15cc5750ae619341428571134a14e44f089cd0bce188c25284ff123a168c0bc8903058a275432782b912ca27f415d82ef06e60e6215cc9cd0d0e27843278903123a1bec2d285e705721bac49a8279103e0c8c50e8c7e858b0a1434d8c82822b1cfc126813113c21bec5e1837b138a27342f3896d0c5a04544ea864f0d0e06a64c28539138a27342d28525136a10cc4d286331a022b9a08ac28d0a72124c0d48529058a05dc5a4811500a10b1614683a1073a167c178815d0d7a290215cc35506da253c16c8afd038202c441a87d305710abe1098322849b04c44cc4217851a124c4248a7f140a299c0bb89bd00a106a60d48c291996199412641a98a7e17145a48a01049904c609886e302621ca41bd85e70e7e2f0c4e789c7069218b44c3821703521afc2ac85710ae615d44d38c5d07ce0b144e589d705ae2b9c0708b451062029c42b887b17a61bcc39382af12a10b162ba857318ba15c44d38559130e085c14685390bce124c34d8347190624dc16289050e87140418285a3073e1af469342c587ce297c1628857073e33ec4fc83550bee254235fc1a917861ca439f813106f6271c1a48987042e14e44e785e7084a275c16b86eb126e26d44d38ae71062217c52f8905088314045c944258926291c6628347026a0d445a4811483532f0c394873f02620dec4e38349130e085c316828d139e16942f38a85120a06a42ac85710ae615d44d38c5d07ce0b141d0839906de0dcc1388d2b105e320c16b42c585960bc4379895110ae200446141a98e522f0c39f837b0262271c1a4862d051a2a144828987042e273c2d285e703520b5c375893714be217c4188a81136a269a0d4c729051a2a1448289c70692261c10b89cf0b4a14e447488cf114a179c4da89a707ce06a469589670dd624dc1748a5f0526216442f8857101a20c44fc8801095e174c1f58a6f0e421c7c0db8aef0996254405382f1058906a61468a0b0352332a1a4c9cf0b4a14e447488cf114a179c311896d094a13fc48f85590ae2168c4d38179120a0bac27386f310b2215c4108b6d004e0f742c641318e66263c5c6813112e60dec2f386e50ae215cc2ba834919361094196834314861c6c251801908ea110435f87430c5a2c2c146860b0d922c0c552815f103a05e41c880290b3607ec0cc8a170de520761468b9f073e0c1428747438ae21afc196837b0bce188c4c8891112ae0c7c1738a2b1601))) (q (ReplayFast.packedGroup 6 0x2ee2ee848f0bc1009e43386ef1916009c358857105fd009e36d86df0db2219c05d857109ea31ec26a81f90bde054c62f8c71004e2eac1b7827a82a715c426a81f9152230dc29d85c5198a054c191836d06de25bc25c8179090216820fcc11702c2001205dc6df0db2219c2f781f9083e15cc2ba80bb108a1dea352c3e7175102ee36d86df0db21dec2cb80bb1039107e2f788670db61b6420f8c710ef509ee66280050e8e216c191811702221a9433b827a883f17bc0fc86db0dbe219c37e8043105e107c40e485b892e216a417c6d90ef51bf607185ee83f3219c1b682f514da0b0441781f90ae615d457041f985ea0db443386fd03f205e42838027113733141cd482f84ce0984195839f02f22ffa0fcc2f506da219c36d86df000a1bf4582842302f2142441781f901f11bf60028bff058517be36c85ee8d73188437e4497809e14ec665447f8db21d1209cc505145a108c09c427b804a014435c81ef08fe09ec24b435397820d4c191426397c2098c1be44998b5a18d213dc49907de09ec44d4b0b8aea2bba54cc49d0ae61b2c145838f0b8a167a447ca99111e260240ec94112520a444c5899312f620744c8441f883e15d453f45978c42165c37e8028911f223c4df474b849206ca315c5c50e95098e13186ca84fb09f454341f98c5607e41cf4a7f861205e453f4aff82ee051257cc5c519952bbe54181170e8e0aac02b4a8380ba017c5414aeb84de1922343c68713252b6e01b803309b5119602f805d022e015c036822708ca064a141c2831573073c101406580ca0ca2038c6cd0d8609940384aad81922eaa4b7c4d309aa30dc556428f885e10b4234828e85ab25bc4a382d512292ace3cf81a6956314b46358528955b2ebc2964a97848e06d2548c4d3186e14921a9c24b06a521765c5822687d30fa442e4a83889a01b253fc5091835297e380870713c9296e102820104c2078a520c2850cbe1a6c3624a2d860e2c8a358c9930d62255a4aac9550e5e259a358c6d90d6127de2828bb88d6327dc43385730aea0a6c35885ee908b02ec30f8505094a300409cc041177502ee21181790612142450f86210086306c07c80f701762eac051828506e604e2358c99b142e211c4ce872b132e0a142da86b1148216d44ce872b132e00a451688449483108c0bc83090a1218841cf804306e6306a516c6210b2f0c1c2cb8c008d630a1430f850516321be4600869b05ea1ac2515c61f094a2a0a039c6cb00e61b1250fc3090a162f6a433c6d910cd285e005800f142d2066005800f001a206250bc00d10a9281641f877e94071b8439f49f785fe2662497c5ed125d1a3e5d589f68d0b17ac342430b8c4a142c18540b5856a02d40598d0a8d1b1a343474a018e12287a40ec5eb103927f608c8a0293ef29ec686478d8dca323a2c6c58f0b19107e3c6842280d301a420f425f86de097a24bc00f092d18ee31e863a837f16b40df45b189d6297a0cdc5b103350d3e149834e93871c044e149f385e233ea4e9c5e90de526f627b8b0c936b1294637497383b62d021acc31106b10b3614d82cc91f71bbc47d444980c211224b8c24b15fd25261828c5491ff23fc4a442ff8db20bfa4b0c6cd149a129a492c2a106921ef2484cb3d13150bfe36d82fe8e7712c455c46fd8a120c2a181c50906061be2185c30b0df10bfe17f899a8847142418486f885ff2cac43384231326264439d82f518e20bfc183830902be25ec54b881d0dfa262a211c95710ce108c37c85090a0a00a427a873b0dbe165c4c98991108b2a5c4bd898b108a26722cbc28d040608140c88cb303660e84124859691eb2c14077488f8bea2452433c7431335108e00c86d9084521265aa8a808847006436e84228ef72cac4cd44239336108c595461984da078a211c0190dba264c00c86dd133a006436e899b00321b745a3872f12d6006430c89910032187c37e89570c42187c2f384230dbe1dec4bd898b108b0f9c3b5888b11ba22e4488892911f20b9443a87c30f7a20c45b6871f0d09108e310861f0f1a25ec4c585a507ce24444a0873711f20a6465182d90f9e108a417c77b0f19209e3f4879c903b24444a0873712520c7c4b888f88f1b187c3108043061205e428480f70b42306c0b08b268ef70bd430f8621008605e428480f701f2167405d853f01451dae27288f88e87263c396899c8e7725ac397899c8d63255c4ca894113222444494864f0d61032e00980ca863b0c744ab46fd89ea296c2698c370df91a1e4ca868713391c2e16789348dfb14943c6852c8df7055c0b080f68d7f0a1c1cb46bd88ca14b222cc70108b11ac614c833518410d2638583488b170b9c43a44938ca6219a23ac1770b3d1096182839e805b113401641f1817a00ca00cc1f1026200640f8811506f71cc437189968577249417488f48573086c613424d84ce06540f142438232016a11fc7071211085e123824303f507c600c8d148393072467641a9804a07ea09ac2d31561009e29d849f0b31006600c8131004e1cfa08dc2f106da0b1a015c07b0121009e00c81350c4626244f2811b06f627244f185e70ae215cc2ba89a919ba138c4ce802b112225a45e181a90de60b2c37589391a96009c39d8cfa835315cc2ba8cdd0c4626244e8857113520f9c271855910b2215c530880111de132c36a80a70dd62f4c49c8d4b066a) (q (ReplayFast.packedGroup 6 0x2f4c1408a5b04060aa453380e6817313641f883d6806b0c2c3728083007e0c1407a8095152602e423d8305007e0a3424d8203129210bc0c883ef006905ce3728083007e2a4c0b980dd118d05ce041838702da00fc18280f5012a2a4c2c081ab122e00fc041838702da2a4c0b941ab83560724006417389ae160204cc305013205cc59c408381061b9431286231a29037631280b98c4611ea041c0b90b1e00fc041805f018205b4374830101ba005462d40dd8106163c182816d167200fc05c80bf14b60584154839a8107163c1828083167205e436f8d22810702e42c78305007e027404a809901ba08040418347085a0fbc1f88bab019e0a0455c4201802a06ac3748a39001a08041fa8c58868f020c1e1834700a20a1c1cb40b98b1e0c1401f86170bb202e45d583f70aae10bc04a848514d629a406740b98c2e0c1401f8c7d0b1e02e40b0816d00ae2ce41f98099085e10b423483470d7e01422ecc1d10502080a2c7c5070a16348a1cbc58f04060e5c15f81e28b1f018402e82810406299c1cb4557860a00fc59c842f085a05cc234834719e60142100c033019e06ac0e582008a47004c067450d8d3a345225cc2e9052e02341514497890a12442d04487817a33ac2f241dd89aa03040ee442586aa05e42124481841e18da23fc66511061b12232c16d0849114630385da83bb002c25c4195832a077221ec9490322078a20fc94d05a624ca09dc399073e33141a3824b02760d4220ec2ff13060f6e2fe89be8573185c15c43c98bd207fc10281b70596175451e89d281cf0e74073839885ab0b544ae43b594ce01cc3c085e4872b271c5b2891e871f271c53889ce83eb269c482893712a20ba40fa42cd859a27a449a42dd8b360b74478438b8dd602121c3c30511bd0d4e4eb85a7138d0a263258644835b0a240d68204864300a40ff42ff8bd217c44c042f993aa271432789e085bf17f42ff890e857307442ef427b92b210f449d426596fa1922130c2df12bd07be3518c1283ab074c17c8a63162901b63518648800b01b4002857510cd01b60138005105e1834118806d02a72a9c006406d83aa009c417860d000a08c40fc81530b020ffc03981ef00da21520a9c23104c200340a942618d3e0a1454e8b3b0487163c543423b88de0f6a113c23b044d0756002802708fe183436c823103aa2a9c130800c83ab009c002847f0c1a08c436c82430d2e2c3c130807303aa32e2121c027000a11fc12186d904c315d429142438c1a1b7c11886d900e6090c3bd800b00db01b43d542438c1a08c4039800f0d3e01b405d86db06a61b12118c48d0922176a0f7c58119a607e20f3c85d0655075635182210c921eac226803682a715d41e4800b0ef502ee13282610bb901b6133826b0bb90016002802700da20bc306869d093a054c36586c3048a02ea0d8c9a91272254c2fb890682cf100463d4157884614142178a2d008102ee2e2852480db0014013806d0c1a055c05d8015154e003408b8ab08177009c002806d02ae183405d877b0d6218ac29d85ef198a0a2c0d8800f06e22a540b341b18c1a017410980730645055e34b8af9013f086c332864280db01b400a80050db2027c01386df0db62ac408b800d1236055c30a86f7036a091c12f874482af00545588117001a075c10e891b0db61b7c36c848700e609ec132832302ae091c21181b5060e080c37c841d0051055e00a848108a21494296853f022e0752036c0050db2027c013806d0c1219dc30a86df017606c41ca847f0c56013c0f7833f18d2045c41980bb072a185430486df03621b6433b852d0a520edc2e282ff04260c84193406d813e001436c8027090e1b7c05d80370d620edc29d85c500da017403986db0cee11fc0f78cc5182206c204fc005004e027c0f386130db208c457c86f518ae055c006891b04922f420f3c0270db2027c0f3823195de107a0f3c07306e21d1204fc02703ce184c30480050db2125c57c809f04620ae412186a3142d0ae650582b9001625c45e8424390fa113433f423195f2012c36f86d900ba2a0c585805713fa055c05285090b41079e00286d9004e125c57c81e716160dc423f41e780e61d1c0f3877b0cce113400786a30cfd02ee08c82311415001601383b50c1a00141218011002a2a9c232805f0d3a21cc05d8a8f0bb607340ec8195199e010c1be80cf0dbe1b2c1c7838b070e1be419488f50a1913a62ec86c6890301345114243804e0ed430684650d3a054c2ed852d07fa090a232c3b50db20014013860d00e60dc429142318d7a2b0a039c1f914ce286c2ee4005876a1b643a380270c1a001434e80bb02a6176c1fe848100b62cfc2918cc50d8611cc2924005804e183427480050db21d1c013860d0d521dec358823108ca07e400783f3050a1a7c03944e9804e18342748005954e003408b800489d31b643a380270c1a1aa43bd86b109d20edc036852d0d3e04442ee855704c211cc23586c68ef700d401b85e08d631494294811703f20edc01b46a98e8e079c34b8b4910fa044452444e98db208c4013860d0bc2176c34f8b03044e045c36f8a33064d12e6007800d15b507560ea891a83cf1d1c5778bd1001e003401b81e6890f17842ed826f0d51107e46286a30019079e67481e685ff1aa4455427b8bba075c0ca84e9197107e62f08b030bb5054e24584870bb5) (ReplayFast.packedGroup 6 0x18e3528c4712d20a642f98969119a14f4489871d14860d2c222850d0d56018a2f9c6d912ca19842f989628c9b13b42ce4017851a12943118a5d0d9a1984336867514b22a8423a81770922037c1ce8271002d17ce39889688533255436c8ca4829b05340a882bc83930a643ab87530efa340c0e445c58a9632bc2c4827c879313dc55a42d98036193216ac5a50791034e16c80d2851f12fc2e2400d8b5a0032130c70304c106b600a81ac823317cc16a410f8b5a0a3a02bc10f00ad044e0898056818f031c02b40938126015a04bc09700ad028e08c80568027004c051411d80260472008c0110239033600880cc819f004406746a982ee2e3a2e2c8ff0e92131c47780b111ed14362e2850c8d4b297c448896687370aac66d8a24827b11cc1cd8399027a091402846a38bfe325a34dc4ad0d491a3e36e80268cff070416785ed1711199e081876e8c9b146c28c8121074e27ea31bc29103462d2a312c22f0bbd18563a581b3009e2582304c6d91395078613681e08bef073451a45ef8872330a2f2c2930f39164e2c985ae8aa31544521418f8376063a2f0c9a9095a26ba18ec31d133917662a686c8885324e44e4896912f224844e888d50851172e02f805d0d59022604480568b8f25a4149893884c30d845c0400b82be1f0400582608b6711cc1248b490cde19f2274c47312e213a22d7c5af1621163e49087290b1e247a2d7c34b1921163e37189108b030a1467c457f82f2141c2d1455781620b645798acc8133074c30885dd133a1b8c04c454d8d321a6c0a9450d993e2dca245c6430916191a285c16502a513f61788a6c89f30ddc5f244e9864a201409b805089c30d0c19144bb8b5e2a7a250c3f3078b0f1421341d782a6075c10f86a304e512162bc8be6868f0ffc269857709ae0d1c269447b91f6269448184e5130911a658885a283f308c40fc4465917a266221ec1631835019e1b8815280b3184414681fc80af015c02c405b8f2e019a02cc05b00b2054a215c6970cc61b1c230864087af198c25186c2875f04c468a86970c2217740988d1517861cfc34b861117d62d24332828d16761b2c24e81d102a60ebc2ed43c3998a0dc41ce43af875e28841128cc506e2283a1d7cc9f19410bf60e98611174d0b6e18484fd0df108be34f869d02a502661178c2b01322f0a117c099045e09c404c850d02a508be1ba8bc2831b1bfc3ed880f10de0c5c18a85190e2e06341d78457045e238216acafd0f9e011213fc30514a100362af827e80172b643cd85a505a9001e1eb864d001a003c0058729000d08e62ff891884070a8c14f812b04721f820a9c00b001e00340a98007800e213a0a9c46519b9011616d81c1189100de1b682c8804313fc5de401787ae193400b88e30e66337200bc01719a2003c006800b004213b442a4021802e0f0c668401799ba0f5c3268153001e0034005802114f610ac40c803718a6005c2f883e7051a011410182cb05fa0bc418286f3102221443f2885f10ae02c441889f9100204d458d872509950116215881907ae193401b8c530be2054c007800d001600640228c330fd2218437987290d1e1e34427403787ae1934006800f001600dc53d85e10c222f62215c00d001e002c01b802114f6005c14684a50c4607fc217842b0d9a13fc2e5843c802f003c006800b002e0f5c398864c88cb0f5c394864c887b11c41ec442d8c22302a214c29314a90f0e00783c287df11c4027807087cb188452243d78dba285a1e6c5050799054e50b86dd02a50f3630f8bbc8787002c00688ae870f026c0ba80f086b7127c4444153801a002c0078153002e19343988cdc82a70034007800b10aa193426e800d001e002c01b8bab02a6135c1ad415382a6193426e800f001a002c00c838709c215fc1eb438789ba0034007800b006e00841c38397115e171a1cbc4a508510e1e26e800d001e002c1c387e509ce22bc6684387870e1374006800f001600845d5854d0976317407881790e8231421c3c3870b8e160c4964387801a003c005803717562a320a9c64d001a003c00580371756054c40c85c709d6215454687e482a71374006800f001600dc010842f094a054a1adc00d001e002c01b80210b8e1384252860f085d0d66261872686af12bc2d9880c82a7238c66e87330c99050e05384d4817b050c2aa4033818202f40a98032868f13440b181f8861713e41fc861309a608c40fc816309ad0c0653b8b5301823362154c8790e4d0a3e21c86890c6508062828a2c83ab17fc3798a19184907261058314835b0ecc5e641ab963a262a0b9c35706b20d6a07ac8a313c902ee05d8a9c81cf254c4e881c1188103761f083e513e1034e148881f105227e43b287c7188207ac06982a281730e94017409d91b61df204cc61503a902561128aea806b00fc18285d9051a33dc4a48a7b02da00d412383a0806b00fc01a828d060a33dc4a481cd012a05b402884650742058409f80ee812b013402784a103660f3433784e9085500d637280350a0e142c39f4083860a00fc21e8202806b020c182803f01ea2a4c04c8387012a05b43728173006a06ac05c80e701ba039c01a8083070e05b401f830501ea027430b86e90bb2003c62c40dd81ba2eec216828f08d206b402840e7810600fc3728a9301ba020c1c3803f060a03d404a803502da06ac01b83f3001e))))) (q (q (q (ReplayFast.packedGroup 6 0x7f42e486c4841305e417d827e819f08941498701066a298458082a501160fcc23989e30e1e1cfc5d982cb06ee1f64410829b062208244a78b13059e0b440908077123a240c1468179073e145406782fb82c20bb466640cf920605e4146839f14fa2714045800714ce09c45b382fb0b4e169406789d5139a33342168611094e016427b8403002a1d2a17dc90316ce26144e2808b0036266428080910f0e0bec2f385bd15761af217dc1fd0d8a1d2c4b88015181e12f2067c9c50b4e16944ea89cd085a184425380590066092c06781b284130a4c3808225066a298458082a501160fcc23989c513c61c3c39f8bb3059621ac4108209123a0b9448181790b0203bc05f8007093a166c17d85e70a5e309438b89d50c9615345cc83d881df03bc07985070085166e1128a6105260cd4152808b0e1e1cfc5d9870116020fcc23989c50412247417289030596127410a828b05f60f66657899885f705e42d182ed8a02266210ac17908b629f2104c22505261c0419a8a6116020a9404583f308e6278c387873f0b0a2ecc00d82cb06ee1f64435882105360c4414682ed1206023c4cc82150992127452686cb0c960f6434c8aab0e2e17041aa89d5101a0bec22c89c30412144c29a44c9851a04741cf83d902e21f9400380290505085614689e31042179c0b98611184a26ac4e689d5144e1694325880d0b7e12b41dd89a509da1ab425e854d195e1b24321849d042a001a176c22517660fcc0f282ad05261c0419a8a6116020a94045847307021c3c39f87d901a2106c17683550faa270c3c2812100ee0242239c70f0e7e2ecc165829b05ce0ba4394858f1a96241c14689bd083605e453e811d08b605cc30e86110bc2272446889d088b7127452686cb151225c45fe442985ce163c1698945127a1afc2cd441b851a0a621f9c22519bd0fbe112870f0d5e34521ecc3991a0a04ea1e6c9cd06f22754406865f0b4a27121bcc9ab06f226921d9c8cb114227c20e4c83b0fb21c0446588a11356253c4e68aaf0206041447081c90caa043a1d5c61d17d50e0e11288a111960ddc3ec84591386082c080866686f32734256884a830f08dc66a8186844b220c36e8743172e118c112802714c20a6c2da872b132e1834211881903ef23e40fb82e512210896397896b044a1d0a0fbc1f7145108961c1870105260c4436d89910e560de44cb860d101a169c4ca8697161e089432483d719410e0e5cb89930e5e1c04149872b0b4a20344b583798356298419a82930536265c3a184f518020c7c4888b01054a0b3c172808b128226f447c437791ba0ddc36e88e486ef1ca447641878b6e061a181c3a907550bee22e845b0e2d066e106819a85530a140bc8a7d073e25c43054263809e012c2aa4247950e054a0dac6db140502960528013112a0b0a0d6c88312420b9c4f141758c0e00620b9c611003104de19988f281db14bc25e40e98eb61dc43ca8757074e041a072c90d17de0b0a06dc1290256036a05ec247027e014205dc3e70f862984418825d099102560b883c28113184c282800b094a287c36d815700821ac41f9843108360c4a038c32306f20ddc0a9406f8a0a10c421783b31111002e30f84a500e20fbc03886dd00de141430f86f9094a002c4fb859901da05bc0ba88c7079a054c1d98a2b0cde0f62005c0710dba141430f86f900de0bec18184a50db21b6c20d81ad0766009c1e68ca7017a039407684d70b42002c030849719ad01c636e806f0a0a187c37c84a50db226d45df80ed0b46168424686db02e6022405d8cd702a61a5c2ba855500962f0403840898c3e129428286f900de2efc07685a302e61b6c4da85a1091a039407486dd05f60c0c36c8027194e328405e8555009604dc03881b51782002c1f885790112054c13182ab012a268a005c5590356160c02e838319ae10a4340800a82e7013c2398070801705cc00582a880df129430f850500820f3421883b300de222636d86dd07b102be05780ab13e1220e36e899c81b303645f9487d95aa282242ec3af13a1216e42d80650a5214ac244815290b7045c50644f181861ab42788bd310ab15dc0a947fd85d613ac01d87fc90a30f9c27288c28e7309c439c484f895a3072422c821123115862568561015e131a1e2c3f1078920762bb8cf08d5b15e4578446f891e1ab212ec5d704ba174a037c04d094611bc03748198402165a3f2c28d0fc920466578c168fcb129464c47e1973232ba3e7ccaf08811eae25684e313d51e762f6829103460a7c3e187bd106227e43a2cadd0e42281a35dc1710d76128c1e143db8aee15e40a940f58e8a1c3c07a42ff85fe0f6a3cbc6c5149a1ab23c0c28b195d1dee1178bf1094d1dbe2bb8579094f08bc0a9846b850a1b120fcc4d709a603040fc440188d6129a019c3ff080200ca3a4c22f0d8d03d617c872901e91d1e2838bb88e8b1b744ca864f1321056e36e899a823b0dcc1ba8152810f021c0ad8010810f021c0ad811c8e4b13b420084d28def1a4451d42258d2e2e9c23f82248deb18445f546e98a0212f200bc71b002d1afe0bc827e8d7b19643b846ab92ae1b8c35546b1894a02ec1178a8e8d57259c4b4834b0e52259233ac1d318560bc4531466d85ea1be22f9cae9105115760bb8c64899313941f384ad0ff2200c264855d015e105a1a5c6dd12ad0a660bc82f3073d) (q (ReplayFast.packedGroup 6 0xfbc00389df044a278c06783770fb221ac4108701062e0d3c1aa8207030a096411686bf120e2eb44ce80a102e203ac08487e514ba1b9c27f864b045e272438b89d10a5e32dc0c3c3bb097904260b883550d7e241c146801d0332262401484eb040a07fc178895306be00844d484ed021204960db88d30bfa1bcc42f8857106227e462080a7024a27440e681d119a6135a092c0dd14dd03ae0f288d3003a20842f381730c3a188c30889af139204944c440a194c20a8435f8907133a2eb4045828d03ca234c00e886b10420e7c1ce82f112a602844d780ff131203ac2f3861d0c222724092c9d1078212ec55d89fa81d703fc14689e3033203ac01089a881ff1f944b8809c81d713b407587e512e22ee2075c28d120e278c4c4802909d607fc075852f12e21c5c5f5868101fe042637389c881ff278c2da82d510ba03d2075c98909da167425e86e719fe0eec4e4826f0bfa099444e40a1851a278c0b98539013a00844d485710c99027627f8bb88043241c05884e703ca234c00e8199131200a40ff81b718821f443e987e910c60f7c37987510bfa2aca00cc3ef000e277c11287d914c21c0419a870f05262ecc39f828d00320a844ff8121120e109418b401987de001c4ef822517660a34387873f13c61f6414d82cb05d2352c483841b06aa04744e18215020205cc4d74007844a2ecc067801d03320fbc11287d90e1e0a6c18880070e52276c39f817900322474146830504fe29f41aa8d0508b2270c0c2822d004227140d3861d0f3e08540fe894914ce059404e80a1020a26ac4cc8539088102860bc827f051a0c1430e81fd042a299c0b281470f22081453e870f0412042409f80eb0a2216743738554813b232c08f80ff020219bc3a889ab0b9a0e8c1e985391a7100863ec822507de276c0bc891d04fe0d544e180fb060a0a3453e80cf033221ac38083350e1e0a6c18885b5013a008408f812502020d4438b89ab04960be4050821503fa1b14176811d14ce1ce434b8ccd02ca18645238502813b1f641aa8459040e270c11280cf03320fbc4ed828d0e020a4c0408105101a26ac2d38aab0142275454c864303fa299c125850c8043033c3ec822507de276c0bc891d04fe0d5422c822d030a270c465837710d61c0419a82930622008404e814702ca05d438b852f088226620bac657030d02760bc891d04fe09b4182828d1196299c1bf8215189a0afc05081f3078203dc5c3880d0a0206aa010c225123a0c14067819907de276c14688cb06ee21ac4108701066a0a4c5b381fd00b226142f380a1139a26ac1e08103013a2aec0c387168033089406787290041001e112870f1a2a08943878d1f0e5205d411287291206067c00c870f05360c4448e81c9129e0b4400341c985e21322003c729044a240c5308335052626645d68b2f1196067c00c8585019e00741bb87d910d61c044a78b1306c211640c2822d03921c5c00387710a6a1e843ab8513034e16a4406400790d60cd4380829306ee08940678019033e1ca45308903165e2eb44cc87d9129e2c4c1b08459030a08b40e4871701f62474146819905360c4429889ab03a61e4c3d88109028e014c0a6888d000e1e3c56c88790e4e098434089cd1632074419041d3919600743d08757034e16a44068a47095e15c44d241c9923a0a3446581990c962fac3f2802903fe2c0c0a381870cae1f120c3c01d0eb61dc40c387950eae20342598108833f1ca42f380cf003a08941bb87d910d6208438083350526232c05089ab02ea247430e86230c2227144c289cd034a067425d85a5101a2aec46d88e10f621dc44798533156d05d611280cf004326640d187c48033033c112886b0e020cd423b80210e52006438b819f135602860ba8173014227120cfc2251196033c00e83770fb21c0419a82930a6614c404e8317069e08b44ad409d8a6214cc11288cb019e0ddc38082930a26041404e891d0c3a18444e289cd034a227a04ec8cb003a068c0cf89c50c0e12ec4e64019893a00843948225119611dc02f8711003226ac04e81010392195c42689c4813b033c00e837710161f64380833505260c5c1a7872306ca0d8c0c2809d0a35072606782370c960894465801d07de0ddc4ad838313aa196c2a681a30d920a3448e40198c9605d400c85f901e90086394822513320894481849d00be033c0cc83770fb229844358701066a0a4c0e9894f16260d8416880fb08b206141168021054a271443a891d051a20e436686cb0c961a64117871713aa14bc29381c88043240c2ac8573091a15dc54489ab134a0a34256891d0082155c010847a83a712740cc81d3123a068c4e282a50ae612442bb89ab0d862694256823107990a9624e83cf149a173414583d1195e11d402841d3893a0a341788205151207f4365802903a61a6440e896d06f22752067c22514c21c0419a870f05260a6c1888b01054a0b2c04583f317661cfc23989e3019e0bec48182d105ca253c4cc891d051a18742648a4d151212741e7c6710cde32bc23a42fb819e08941498701066a298458082a501160fcc23989e30e1e1cfc5d982cb02f20bec48e80ef059e253c2c080bf000e266424e8501173a3274021848d079e186c21342fb8e1e089439f8bb302f2033c1498701066a298458082a501160fcc23989e305960a3430e827f042a08240038a6704e2) (ReplayFast.packedGroup 6 0x264c5ee86970c1a0f5c2ed80c90bb902b62ca86dd1106118c07585950db2220c36e8627132224442f6806f0e6e173c44582630dbe002c4948027063e25ec14882cf0aae23e419c83370076034c33f8a570f4a02b441583e5187903ae36c815b0dba1d0a064c19519421922052c72d02b5021e2568827098d01be36e800509e21bf436c86df191624445cb831f010e07844b582f506da3304536890d110606dc0ec80a700de262c4338157008625ec07586010682029457a88f90ed60b9401d8bf3113207aa037c15b0192285c0378742810f1b640ad81410dfa001404382668aa71d0c0ad4509869625921d9c88313c501e621d8435076501d603c80748a0b0a5c1e0405580aa205a20bc3650ed2105a281c4eb1535039617980e489f31acc35a867314b2290c2a98177073a167c13881650922054a224cb4d19c505ce14681728153285444680a905bd10fe0b085ff03462b1a0e9cc8d0e3a11d452c41858442086c0e98153087e11240c244f18ad626ac4d784f10dc62632033c36f00cd13c639489ac8913195c18344778a0213c222ac6970d8d0f3e1108152858717c457341278b4a29bc12e812681570a5c055808d01ad0aae1de85ba84c71b744a04187830e0a9a12dc08b097908ee384879b079d0806445840283e313cc1fc860f158a0d1c06384d683c311dc2ca41df8522096a0cbc7c7145105be1828b1e82cf12946468bb882c70a3454241418dba04e62318882804f1424013804306122bd40bc80f70282058c0b3813910a901d603a82b4828303e42ce85a104c6050445d40bf82de02fc07b41678a12108c0bc830901ee059c0cb86fb02c60e7c3608c9c832f0c240bc845514fd059e2848179061203dc57a805f093a29fc64e85a30912123411d81410772140c44a413982f2030c1428a7d073e2a5c09f81e104d2065c00981f080df15dc0b3400b8c3e1294005820118e204e402085770af201bc59841578402141433682670c26021a09cc61f094a02246388157091a04e2037c06f02a611c4515408785ea0db407582c305820d0404382ab09f2077a133c2f506da03ac16182c1067e0d04043832b04ce2bb22cac6d902b5022610080888227044c192419584ce0652217c7af06f1061e045818680071b4c14a82970b7e000c4bf43f787ee126c217456d879601422b5c6dd1319155e2d28555859e1e7204ac6c9093a128c04a815281d70bd4536836d01d63392093c3770f46071a02dc12700b511562c08152801b0f9c00641e38fe211520aac1550585005602f805d080a00540f145458eca204a29ac20d0841149e3c38320828b026c0a24513934e13b44dd450d93aa24c4169894a89f7028c295432f865e2474385894e89930f041bb44a7965a264a23bc72f11050ece1c182fa841333141cc40cf819e0eca074c209019e03a205dc0cf041202ea057c209019e02ba239c0cf041217ba1b5c209019e0daa16cc209019e0b6206ec209019e03720c6c209019e0632101c0cf0405110e10480cf0ad902d606780b4885b082439d4427819e2b8a034c20900d1109606782090ad5105e0678209082d108610480cf11c1106e1048bca8807082446d43f3819e08245b643ef819e082434643ed84122d421f2c0cf041224ba1efc209019e2daa1ecc0cf0412256a1e9c2090eb1000e104800287a308243a943cf819e082450043cd8412033c52943c184121d5a1c1c2090ea10de610480cf13dd0dde10480cf0ef90d9606782090ef10d8e10480cf0eb9015610480cf00a90d76067875a86a3033c3ba4049819e0122190c0cf0ee10c1e067875485f7033c3b642ed8412033c3a742df819e0fb2005c6b9143e002a16ac5f515010afe16f8abd12290aa6612899a854b188c213423782f213ec11b8bb8818305b406080f284db1ccc4a94237894a327415483da846305e43a340ff894a2974117817101fe08b606f85a0844b0fe4279842e84132d6446588b911a61ca437188ce83e7235c4c541d38446086c089810b0886014208ac6d9022907363118bea8013165c00441c98db21b742a28882834f12745448598833f152c5cf4191851a064200bc0170fc906461828b66830b015c02841758aee317a0b9c61d14e905862ff86f2824b152c1e584bc82130ff40a940eb916e021a067c0cf0dc62372067c37711d1028639588828043279416b838e803305c42ca85d880130c1c146862107ca1b7c10281910c29001e0038a61044a278c00489210b160082004c225003200245d94019844a345a004c3ef000e277c1468019044a278c06783770fb21c04149829b00120b2c1748d4b120e106c08e8355042a11644e18173030a08b44d7810501d500260038009004310844e44009800e0cd4380882110d6033c0cc822513c60fbc4ef8a6105260a840848989014201dc045828d00320ddc0d2819d0bfa03ac010890702f20c1435f821503fa0d54533811d036e05844a980f305661374004402185261c041bb8225019e001c1f789df0032067453083350542028403b81a501d62084435819913c604244c485fd051a0794469801d01a213ac014899d0de608140ff885705e206dc4fc895318820acc01080ad06ba26a40ba84ed024a1c5c0b8857916ad042604587e514ba192c38b852f133a1b9c27f89c9097a0c4c1dd822f196e2742050ca61066a0a4c150808b0032))) (q (ReplayFast.packedGroup 6 0x10f42ce40838322188c146826f01061a7401a449b8c460a34030849b0e92020a0b6c16d045d17863398a59148605ba173c2e709e9176e03383248bb314f4292458982a608bc5b8453f8a7614fc02842838fca00a414187968b0f05c411744918e3a2c442c48587191a0a2c248811d0739173626e87cd0845172637381c88b3f0a1413786c8899f3314251836d19820b241c88b9f099e167a2e0c28504d61b222dbc1170ae614a22dac49d0ae2167a168c1ab04ce0cbc168861d051a065452680670d7d16ce1b383648ac70d5435f446385a206521dbc4d309b613dc053819505a20ad2186c3b716ed0be63ed887905f105060a081c885f30c5c18a8103020218c410582fb0e4e158c1b240d381a60b3a12cc1770a9e0e742ce835511d5050637386e305f1032623181ff03ee0c340a04059851a032402c406f84b201ba2cdc70f0159089e1b683231982097c1cc8b3f044d10061a186f515f61c7434e84008aeb15d42ad81528b2f0b940ca431986320c5408083d88a6b1c0c3938c7910ee12cc3ec83170a6a0c522cac4030641163e2d68689147504fe16e86bf065d03ce18283a1027e03ca2c1c293124915f60ba81528af72f5c4b543c987b60f220c6c6d30319003e622800e8a5715dc39245118a22160a008c5110021113e288844e89e314ac27845258a4a13c2294c52909e1028e05184f0888f111c27845418a8213c2086c10d09e1044608884f0822f045c27845478a8e13c22bac57d09e115ce2ba84f08ae315cc278456b8ae213c229fc53f09e114f629e84f08a7714ec27845398a7213c2225c44b09e1156e2bd84f0889b11342784445888a13c2074c01b01d10036256800c809b013435441f583ea088a281c4fb11250bae175850288530b8c21440af946202ba2a9c6030ff900d630b8034870b0f6c1c244ef86e63202072c11d01c90fde30783f6878b185c33a438789de0f121adc4eb159d04f64b8813c821f1c2408742f789fe0d6a13ec501070d013e027827c83e307c42f140c385ee030a0bac4f302e90bfe20482fe8a5b29642d942bb85761422187c30f02b5148642981c88a1f352c1d9450d978a088a27dc8bf076513d62c782f489bf08bc5fd40c38186293a264c52d09e1131e493874108f724dc11182e312ed00160028b5a88cb001428642cd800a0b32197c005065d118e002855a819f0014067442f800a2dd20a6c00502990ebe00283ae8847001423d43e5800a119217cc00505f10e6e00286a086fb001444042bd800a0af20bdc00502f50d2e002890a8653001468f430d800a137a185c00517850c260028aaa85eb001448e42db800a26e2167c00512e90ade00289d4855300141864267800a253a131c0050dd9088e00289e083ff00144c241f7800a26920f0c0050a1d072600289988357001449a4195800a240a0c2c0051399056e00289c482af001431640eb877632da064c1ff060a00a2056c0050e7d0296273890481431eb41c1878f17e900b600289a5130a24d434d89c4804f0f043dc400b8016272a007c643030a1902005cca70d4a003c08b80270146088c00586490cf2311431d844b00ce1d341be400b800a1a94005800e804f1a940078117004e001439f8d150c56153404f4027800a1a9400781110a4200b45a48d14801f1a9401380a11492113400740a1800a009c22687730a55009e00286a5004e0ca410d877310b5009e00286a5004e2f0c0028cc5088a1cfc512853b09f5009e00286a5004e112c31f832b00ce2f0a013c52d000a1a94013839b0ee613ea013c21b0652092c323400f90da124410d82b704960c9c5e78271001d002e08b854d1a29002668a80058dbe165436e888317ba03ac36d86dd0db2056c0e480270c1a108c47c800b0012244401d892905ca00141a580070f4e264418f81f70c0207ac3e181b7104a2e9c15489948013002c20481c9004e183421180290db60022013c68f0dde0ecc36c80a5032a02b40d585950e1e13d40e4800b08121b7405089970db63004013888f019102860508594819323e4002834b0b2a24a400387a7066a0a4c0e484f100160e040ab89970db630042538991122207dc18f803b05ca1ef40f588650f3206ec5af82010191065605686d9191606540d5c6dd132506562788883032a157c2568005069616540038803001610240e483e71866137426680a70dba1dac0bc830901ee1b6c02185970c4d065636e898a80171b744bd86db0dba072441786d90016154a0abc00506961bbc38383b282830f9c2568ad282730b3c1488c41111a077c0dc84c8815b1b744c7406f885e083a002c1390db6001436e8993122226442f686d902b6220c09c8005015a01bc13186dd132a264c4888afd0dbe20b4422892882731b7437e40d38e5e0eca002c6dd000902260ce8078800b165409c806f01120c2c4bd80e3122220bc30682db11f200ec13186df12520b3c14886d902b61abc1c080ad132a001427886090db62e5c07a85a70c020c7c31b89191052034c3b287c703720a7c100833701931ee45c240898192050436c80890aa50506037826301c61b7c4948291000a06ac48880ad132a18244cb85fb108d032636f897b00de098c00281ab01c6244405689950c1224a436d89910b4e180431b80f50b2902b636d88830b2a1b7405680e308c502b607585950dba220c002806f015a) (q (ReplayFast.packedGroup 6 0xc3c29e8a590e360444032821b0a510bfe17f8114863714f42b582d10a52267c61b82b909b613dc5d7430f8a7a16da17fc6e3078d0b8e49f85fd128d0ae62b584d2822f0b8c3358116843715c40a9417f87f20ae41ed8b82822f14f416882e30ad614a409f844d068a086c08b815301460c8c138817e85c72c442b582d10a521114088805085b715cc0a942d382a6045c29440638e0e018a132c66904c9086610c805085a315ac2ec42cd852a141209bc293080610843d881370641015602a856e858304ac14f42ab85fe0aaa158c44509e2013602681170a990a6e171857a84db1b3c36a851c8447111c21442058ace081210ac0050d0a06120dac38b097904960bc8501033d021627f833d198a0214092413386da05e414c8501173a067c1458133106505be1188781053105b632785a70766207c42b85bd04721bcc0cc892109c6139c1468989120e188c4a440ed8e12169c1d9829b12d2171c19a83490b062ed43d5886901160eec4c4871709fe03b20aec151186105362f386110c6e0bd20a3c35d102904fe225852481bb0db40ec82c105920bcc066408383f607f43118028809b044419488b50145004e1be8083002614e42904013827e0b3416982cb065e05bc525817901061afc2858223035603746628509000e20b440187f90a2a01343f281ff0b0a143c00981f70d5e034413681e5028e1bd45f583ab030a179c18783e714de1694342825d05621bdc002832907aa053426e859d039215cc25e817f012d053620b85690995051e09f82cd05a60b2c197816f149605e404186bf0a16088c0d580dd198a142400388770a2a002c1aa850f0d0209c439381530ab2057429440dd8a7634142da8066810704fc04180c9822a088a041c13f01061424064859b05a604fc026816f065e0b341658a4b0d7e0b4418d8067091610ba064c13f01061424166832f02de0b4c14682cb01920614308859b0d7e085403340c9827e020c28482cd009a0b4c06482d10369032609f826d00261bfc0418509059a0cbc0b7804d05a6143c38782cb01921f9405640c983ee06ac148855f019200b40bc8a4b09ba07240cf8cc4810704fc00981f7059a0cbc026826d03560b4c37f850f0abe12b40038803105a21dc1b0872d0e4e0b6c3408a5d0dea2fac1d581ff030a179c18783e70b4a175c15884cc8027020c19782cd05a60a34136813f03560a44026816f0596143c0a681150016088c0b6818506fa292c35f832d06aa004c18780150d92128c24e8cc50a12001c3e58053065215ac20283b680a707fc2f585a503561424003882d0dee1f2c1aa84bf052228dc06880c107c61f6c3cd814700a61a4c06e4147896612fc0688401028e34840a9440185be0ddc643878b016d0f8e0d58509000e20b437b87cb146e0af422c8103040e03743228693089e0ddc1d1878b05be02dc64340c1896a04143ee401589ee1afc525828d0a9a1a6439c857906e2030426c85491a0a02f400a86b703f9004e27b86bf02f205b4146861d07561b9c52082150a9a1ce41ed80c109b203cc009840486fb04fc08a80ac86531134320424d8cb206942de416d851a18441058b0f0856284422a414d85960b34197816f009a0b4c041814d02da082c20080ac82db0b34197816f009a0b4c0a686f502da0b2c166832f02de0134169814d04161844041828d12c20e841be8d048417184414686bf17d6085411787390af22f8a0a6c50f08ca1c0c09f82cd028212fc13681ab052205bc0c280050b5a093428483e30e1e001c19a83290e5a21dc0bc84f704c215642ce852f0e2e1d9c4388869107e1f5c3198635029a11e41058424883f142c35f43e3827e0f8a126c13f049a0f8e1be8222849b143c19782cd05a60a34026816f0e1e0ca40bc86bf09ee019c1b784970129020e19782cd05a60134041816e835309340d4426984d215442bf849f14850df6371852085bb112c03342d3827e045400440dd966e17542e981c501b90a1e27b81dc82272f44622864108961134222806702a6331408942818c222932132c2650c8100d601a805f093509a6542871d050e2c42132c44500a107761ed81dc8107020c0e6413f84da0b4c49c813f083d060629e871c827f0cbc13682d3127205bc16682cb051a04fc53e8180827f09b41698939027e0606399892a827f09b4169893902de0b3409f81790a160602026c2cd065e05bc0268191015a0b34197816f009a064416585f1051a05ec35f8a7d0bde14840fcc97102f214040cf87cf0b46014433e8cc502ca1acc04d837f097a09a4132403383f200cc26a420587c6132a039c61110e601ca0c8c28d0bc105ee01f862318720924102416f84da0b7423181aa80db054c10f806c809b05bc19782cd001205ec2f78179009a1404290416f865e00fc0c885f1059a0b2c0bd850708d20df407bc1790cd2239c0b7871915460a041ed80f688d305e433b85ef0cf611b4234404d962211a4026846d00a117c637385208bdf0a1c1258a84883f1cc420f443d889610a62b8852484db099c0c8895304ce0b74165826d059a0cbc1468a7d0e662512137c4450a4909b6133892305ba0b34137894d04da251421481790a1e142c21e45e38e52099a285ca43069a0d0c52c855109461454305850b089109b61368266887b1ca44a8426f84ce1cc44a94191883e1cc428740f781ee) (ReplayFast.packedGroup 6 0x29844fc84f706020a8c50a8043185d00c615680130e0a1abc17f8063002e0aa44ca803106861e3412f8291111623e406184a5026213741a5817507b6054c0e989f50b9504c620482ff06861a8c0988b4f01f605d42ed410d94c221640b04031855a057c00b804100261c1435780630b4e255c18e88f90232213c06189931316129430782248037005c488899105fe006c018834312820bcc1134031932a006c00b803105ce24a2018c06305fe05e401884dd12820bcc2c085af046216741ed81f281c70bcc11b40318b4e17fc17f817902c221644108a611252068c2df85bd1282255c17982930b5e0d7200dc0171222265447c80630062264400b826900821abc03182ff070217fc061801b09ba0d2c0f8888b1252255c18f89930526038c25a84b3021a207c414819b0eca1f1c100833105461ee406a8b84821b0a4c20485a70b7e16f41dd8651072e00f41ee87eb15820e0c41a820d03761dda071c9570526264c2d3870504de1e64416881f158216fc1ee83bb072d006e20485ff02c221644108a610036326c2ff816110b2208400f8a610b4e068c2df85bd12ae194414989ff155e1fb419040c38bfe005c13483e502c221644108a61003624a42ff816110b2208400f885f0ec229842d382ff0702068c07185bf12f627fc1df80c28063265447c894113220eac17f8343002e09a4357810d094a00c41a281af0b8205dc52c4031881217fc17f803101f6058442c882114c2006c64d813182c221644058a611042169c2ff82ff06860c441c0870f034616f432586510e3a080c297826d000504362ff8311002e09a41f2816110b22084530801b1252038e2ff816110b2208400f885f0ec229842d382ff07021c3c0d185bf12f616f42a988c1077e0ef4129816b04060b343dc40c386a200ec3dd8b8480c71b8c0618114802f1b8409882ff01c6005a01fc2ff0686086c0c0401782aa0f1c0e682ff002e07ec372801300c6108c08a803f1342250c4ac897d0bfa1bcc42b89f9142a1b8c484403f821a157c256803f188e0f1c17f81cd002e018c0aa81fb08460454146815f03c218440c88ad304ca0f740db85df0c4a1a0427c817118f22bec1aa84a314860e720c8c15f00260644699895c832309ec2d38947032223f213dc94b03222402132c15f002612b42118087101a0b8c13d41e19382209c147410d807e311c1e38155039a07ec17f8017022a0a3403186e50a7a1b8c009815f0d5607841328611182a069c0a98573021907ee0fd82fe85c71f2c42c8c4905c61bca132c1f313821074379885910ae203451f89f9128228541b0868706b1038e37180e2807f055417f83c70dca004c37183cf0cc2045403181cd002e00fc20e86f3003a099407bc0f71362127434c8c8c84cb2d3c42c815f04dd007617f86610a7a0604314801d069a15341324155822a0bfc1e380630dc6055418681cd002e0c3c17f828d05e2045c00b80630a7a13bc0a9849d0ae20e6a186cce105fd073608a86e30fdd05561e382ff05e20a340e6854d06ea05541cf41cd87de198417f828d0d92073446c8bc683f705e420f816283230d8419740cb867a0722043c7050abe021a031c6e50dc21b8c4ce81150fde0f1c06586e300c5032e17f817903220c1427b85af173e338a031c99d06360c3417f82f100c60f1c00b80cb022a10744e0802907ca0a3449480e3132226544c9838b12ae274c149885910be208453088311582229c1ee81b709a607ec2c981990b7e0d74513431b80c60f1c17f80170196045420e83e50636004c379885910ae208451f89f90fc61c1400980e3132a0c744a0899311f2255c0af8aaf0566299405440cb878e0bfc00b8063051a0fbc18d80cb13390fbe17f8661051a0bc427781170a9a082e0a9849d0d91045e0b88375073d032e17f8115083a19841f280130de6216441087e3094e045c2a686c90c82128c24e844f186e338c065859109ad045e1f282ff022a004c379885713f2217c4188859022e198402f81710af203dc224815f0d561544406839d09660d544bd8941132623e446486f70151018e37180630392030e4c787331339018e37183c704160bfc1468611002e030c00983cf03920f944ce888b1252038c4c8899511f20c744bd89410522018c4ab85a70bfa1bcc42c88571042298451f89f90d4e27fc4468a151892029c0db8059033216fc1f785bd0e4e192c1ae855915f6164426a420b85fe0644182820a87c7019c1ce410d85fe05c429e85290892043452c40c385e2030c0148aa8879f0bfc34b86610de90f1e19e8114832704440c943b789fe10c21d5c2ff06da13821c5c8f905d224a2169c575027e0b4a1becc370a490d1626e834b07ca1ab42be430d85fe13bc1ed4269883213d207bc2ff00ce2ccc2708b11068900fe17f86e309ba07cc1a5803f04d20c1407b42d18a7a0b442b582b90b3211841864345868a0f3a08bc705022e018a0d6c1ad05d2241c0bc89f307910dee1ae85bc803b007417f435d8c9616e4565871c868b0bfc1a183710e3a0c940858668803b15cc00e852919c60434334433d8dc60dec4ce432f90fa2b32194ca050c69077e1e8878906f202dc0ef426f894e1c344ab41a18be616f200fc5a70ca606842de401d8a8e09ba00dc01f0036007460c887e861f07cc4ca89911326262c4bd85e9001909b621d826c8437)))) (q (q (ReplayFast.packedGroup 6 0x58442c8821087e16fc22e80da80e7002c271816110ae200451f885f0ec2157c25687ab16c22f7c1f683df10861c9c12a8694806713fc091402b802e03dc0568009061600ac394893902520a3401985fd131213fc07f4033825202644a982910c222764097898900fe1bcc26e84e309d626a4483817904fe00cc2bc807280ff002c4c4809912a60a4430889d90b4e22a442c88571042298440689f90d4e22746128abb060606640ce8059036e0acc620835500fe1afc1e08181120d04be00585a7025a086c4d48539174a05b2094c9d9124213ec00e891909ba20a441281230f8e217c4c4858b06b6138c4b489071352049429580a5998a041a015c0170616002405680f7126e27941a989d7005633844a88291014a17f43788987025a086c01a89a70a7224140588086814b005c004830b19c2279449b80ad01ee04a4325812f0de602944c384eb120a058c0bc827f0bde07e2052c01701ee04b401a80a5134d04be00b800b126e2544148861110b2215c410880d13f216f40cc812f00b206dc0e881f5188213b41ed8142825f005c096821b134e12b429c4129802e2544148828d0c2216145f587e50d9a0a04340822f0d3e261c35d8967136e04a437984dd09c613ac4d381dd120904a6005801710b2215c4068a3f13f21c9c50a8559014e130c4d3851309a900ae00b89e5126e0c2c00480ad01ee247c28f850d005616f421f881f105213744fc87c70246261c02184e309d6269c482852b170e05e409281dd12a20a145438a7912ce022c40d8a148247183c2528201044e32bc12582450d9608bc0b8822c8057005c005891f114a192c3288653044e261c02180db0de60d6c26e84e3120a269c0bc81250a562e1c0ee8951050a2a1c1488967136e055401587cb189228540dc80a7022a03c4201808b06420a8c19987c105f1036e00b88a507021abc2c2885910be215c4308a610ec21ea4094812f046e2544091853901b6082c2758904846f0a441608a78844b0f6c26940c589da03120fac01712a207d42b182b283df192c08980f48327044c169866316920dbc1108192835f005c452838105220b344a887b917da241401d88c104662e120bfc599088216741ff84a302ee0f545cd84bc81b7005c29c820b046e2414568803b01b5031630883470d2e2c3c0f78af719a60f6c06284d4828f184432580f50d2e2faa096c61109fe129425085f7044a05fa083c179035e0a1a03bc9e707b5011e005804708ba117c22b85bf18321b442d585a9020e14743c98077078104a600b88a5025a051a091c00b002e21843d488591016298411b82a70546048c09486d50a360bac2af8808846f005c045808f120a14045ce42278c1e08042528b5d195d04be00b800b13ba2984410842706a20c842d387bb0b7e2e141dd8039025e261c5fa803b059a080c0158798825f183c25283b6825b04b409782a6828f051c29b4225945e0314117421b813a161c52e420d893a05dc068420b85e605e428085810b6a02fc0a942018c1e13fc1188313008208bc1fb8b1900d70a140a94035878a01ac01a41138d2e044a0fdc017015907ce311817a83e3002c1508a730e2d07861468a5d05e2045c04181cf16060f6c62f41d580d61f920bdc36d0fca297414682f1154a04f408b81a7160501ae146830502f5012602482fb0ffe0e0c03583bd07c2104a0e9c99d039b005c5c6404d82222d24026419b8ad6267a0c8c1790b020f220c6c72913a10606597832082eb13cc252899f0b460b141ed4167851a0bc408b80830a9a073c1054131866a21d41b087c1031904562b584d481ef005c13140df8ad62e0a068c34107c5032e4e387291391030e34b860f094a2c641eb847f050a014429f817708ea16d416d4063802e0c2a01fc28d05e2045c26f40318e5224e200ec01713ca272449089d90346075200dcc931271002e00580178dc21b9437180cb002e244408a80311322006c4ce82ff022a018c07b86ab003a198400b8c9b0346222c01f855116220a2c00c83a1073a0d5469380c3128214541bf82a9050e037c06889b3169e04340f98160821b0a4c42c885714c227e458082a3066601d40488783083608fa061c2ff16220a2c2a8866100320e74061849106ea16442a681d2807f03dc355829303460454330871d007e0cb426e810d053d03de17f866101ed030e17f84910b42127408e403f8cc20bfc38e8ce309462e7c2cc8171058a0e4c2418152803f00641ce401b8392005c488801b0062007c4c84031802e0b9c3c6401f932a018c018816110b217fc01f86ab0a7a005c2d38929063e0a4c00f40318a7a0bfc26e82d1069608c40f9401f904229841bd85be8037267400b89111322006c15680130e0a0bfc031803102f2007c1888343035e326c0618b4f132a0a440d185ff05fe0e0438785a7111618dc3cc86510f7a080a061c2ff02f213dc14383db093a125c0e9401f80362654156815f00c60bfc018817901a217fc00987050d5e005c1c085a71252068c44589570232264c06184dd0262010c4bd815500561e9c3e58c49142a06e4053820101e21ee40458a790f86209400f85bf08222e12015c1a30b4e2084530801f0b7e2c0415183bf0666149c0154155901a1e643e587bd142a30bc151413185fe05e411884a50c1e059c58884f916b9030e0d1870502c21a8c42c8857169e) (q (ReplayFast.packedGroup 6 0x142015c0450a7232bc114802a808b305c5dc856b02ee00ac1148337054e022c2b684bc8057002c17d80790f5a1202008c00b09c6139c4c4890702f208c40928539195e3314256828b074218dc17989528007005c0138cbd01ee24dc4e7891f0a3e27942d2800906161cd439880030022259c0158045105a21644e98055130e01cc4a88cad0816328a02ac175195e152c332828b00da006600c83c30a99011600b84ed12ce247c4e788a51042298413c8b650c961174101829112a21ab42a68c4500da0e140ab846a8057005c4e785a5123e269c01587cb105a21644e9805d12a20a443a2402b802e269c4e787310022259c39a891f114a2084530827916ca117410186d5052225441b6805d13a6217c42b883110020154015871f02d1004600b862f123e00443e58859008a274c4a884dd00ba269c356854d00e601ee0ba8cc900d901ce00b8043130e2e1c038c5b1120901b625287e102e9017600b84e309ce261c4828047936608c40b78caf023a199414584828023005c452882114c209e45b283311602117419984268007005c00589e50e621cd418580090a3e247c01389cf126e32f407b82d7008e259c02e84ed000620b442c88770042346c61e83dd17da06dc2698041120a0f6c2bb85c506b60a14267898704b20bdc028821300e1000e00b800b008e0174276896713ae279416b891f139e229465e882114c220ec13c8b650926192c32883bb04060a4414a895106da2fb43568041120a01b442f835b130e000c252881d072e0e8c1d381530c72093c2cf85c1041e0b243d984d1018e0d4460b8811023e14e419f8011064d01b600b89d7139e09e43288b65114a1d844188021074a06bc001405d802e259c4eb89e505ae247c4e78cbd134e01b441688590042346c4e9876306da139c02e406d802e259c452882114c209e43288203052225441b680551062217c4e984e309ce261c02ec16f120901562d282d507d2000a023c01713ae279416b89cf0b4a247c4528cbd052604644a8805509da011c3d3882d10b230240108b7f13a60f7457282b9008224141ad8987072e0eec1ca8ba1103e20a406a83490f8e07b420183310f7205aa023c2930b4a2084530823f04f22d942498b0105460ea4328833300f6011a02ac0170016275c4f289cf0232254416b88a5134e0154416885910ee00844e9876309ce1304482872706aa05ba02ac00b052616944108a6106ae08fc13c8493160212c43288333008f0c840c783c08057005c4d3829112a20eec452840909fe05bc0018041120a0e8c1d2839709ce2c8420388ad0a7204fa013c0170196005c0568017005603dc004830b0d2e009c17e8611051a1bd452e83af0d962d243328729018a12740bb80d1130e26dc4d385fd09c61bcc42b89f91162058c0fc86be804f005c01580090d2e0c2c07b8033057e010c0238729127224844c4805512d2027c657805d135214ac01384eb00da241a013c01709da068c39488a906160e0400486af02c2216442f882114c21d845fa80730b5605641968337020e009c483407382c221645308821034610fc2df8713030d017600b80090d2e1ca44b4809f195e068c454830b07021abc271816110b2217c4108a610ec22fd402e86d30b56056415183370e26022c01385c3120e0eec374405d802e002c271816110b2202c53088210e5225a40d180090d2e0c2c21f85bf1576192c38887130cb207bc320829f054e12b42198295052e147409080e880ab005c39488a906160e0400486af0c5e001c42c816106b613742718907135205e456b852b12a60a1c127805d0da216ac02a85390ad6110202ac017001626a42958009061604940d188750f8620945fa84dd0f8221bc3de87e70fae001c3d3833511521a5c2c280550b861c5c1dd84110a5e07ac25e81b70136339c22788b280ab002c38886590cae10844e1851b0a3a0d7c23c805480bb002c0d188750f8620945fa87bd0fae001c3d38335052616f42df87990cb210440f58b8503721ed43d68383010223ca023c017005603dc49b851f002e143448f80090616279435786970066261c02180730a5613b402e8967013e32bc0c9804706b62414036c1250149011e42c885f10422984405876117ea011c2de85c30da60eec12d82a2808f005c4b38381114a06bc023820280bb005c276852b0d2e0a4c03f84eb120a05e40928ad7050e254402e828501221f2c5308b0105460cb4045839d01e20ed453384bd19ce121c29c844f00d90246295828700ba13b434b8c49142a06dc0538ce7022a03c413e844f012e2d2410f864480ff005c18884ed07021abc452816110b2217c4108a610ec22fd4198807f0da216ac013890502f22b5c4a889b70219009e01d84b9004e2e12039c017130e0e0434b862f134e138c0b0885910be215c4108a610ec220045fa807312ce027c65780990da60564151832d011602440898b4902222bfa048c0170256138c3688bdf0b5622942af8bf316c2106c3c187df01220cec4608277015d0266271816110ae200442f876110b2208421f85bf00fe192c119811303da10345904073802e261c4d384e302c2215c400885f0ec2216453083810d5e22942e7829306620a8c04580730a7201fc3688099120a14040bc812508822e7425e80f10ae6036e29183d48133138c5ef8553118230b4129806880ff) (ReplayFast.packedGroup 6 0x3d452e87e503aa01ac340890707760f2c2e9889d0cfa207c4148229049228743e381e1021e12ac4a9802f086a0a443f98b2f060d01e627685e911521abc2c288211076001c51386a712d206640ce806d120e01fc4c48a5d03c21a044a984ab052210d403c407f801617a44108a27033a20ec08786a710d62aec27585b100f2217c14b829d0ff60124299871680f329844258b2f0b2901d627684ef044901ae2528a5d15920a92010c02700021ca44e885e913b224e407a89c1000603dc4d4816d105627e4400802100d621644e9807189ce138c48381d5131101ae07b8539135227442f489d9127203d44e085851042001c65b8a2712d20eec0cc819d0056262416183e709c60aac2c7868b14de06dc035806d82c60494662406b93520a344838083015e0bc426581b102a2110a015c01701ee13fc2528a5d0fca075415284bd091e2f0401184068043002c2f4816d1002287441581e5095a043c3cc80ed05220a544a9836d0d7e241c273856113a6049c42c83dd07ce20844c484ff00f1000600b8003004e03dc49b89cf13ca00241858021005613b400e8987000220b441a883114c21f4c42f85b1120a11dc0b186bf12a20cb41aa8291026a0a84053808b1999000600b80f7004e00ac00e805d139e16942f480010d26097461e83dd038a01a44a8405d8a7215ac1be80728003005c07b802b003a261c01389cf0bd2169437b862f0e6224dc0f2806d0fb201ac43c8ad90ebe01742d88c3d120a000423b8163024a1afc4a8832d198a0d5409a896702922c4a036c017001613b42d288a50f9621642d8890508ee058c09286bf12a20cb46628355052204d44b382b3014e070c666808b05421ef43eb806d0f3101ae00b800b01ee00ac00e8987004e273c2f485a50dee18bc3988937114a29843ec806b00ba1f4c43185b1120a11dc0b1812512a20cb46628291053e259c406819d00db0f34589406b8bd2079461e81b700d6000202ec01714c2208407b802b003a261c01389cf0bd2169437b84ed0c5e1cc449b81e50d021c840368a6f036e000401289510522223409a8905014e058c3e48ccc804b03dc00e828d05e211dc0348083186e06640128289144d0006005837700ba1e8c00084bb0522071a036c01707ba17440348d1112a101a627684d307b60b144f9405d802e002c53088210b4a17a4452836306ee2104166880d1976100c0ce865d144d00ae00b8027139e16942f488a501ee269c015805d13a6217c42b883113f220041c783eb14de2c8438f8721036e14e426584c5014e1b5425780b512a2300c21e811c8043005c1858009004e273c2f489e5126e000c07b82d713ae008441688311042217c43d89d309ba01744d3806d00d2093c03889870b62241423b86bf12a20d5414881c5142501c652e846f00f101b600b85390ad6305c2208071130d01a600b800b10761f6441089e505ae273c2d28069130e16c4482847702c6049435f8951065a33141aa829112ce1c9c18b8517101901a600b800b13ae279416b89cf0b4a102452e87e500f2172c2478b030c9601ac65b810f0c660d8c0f1405d802e139c271890503aa261a010c01713ae009c4f282d7061600244e785a50bd224dc452800301ee008461e83dd005612fc276807300ea01b402e887910ee208c3af80690d4e274c2b28079130e16c420589050b7611dc0b181250d7e19444a8832d198a0d54148853512cd01e625287e5054a192c075406d89da093c112405d8bd230f40db806b07ba13b403a806d0f96216402e4075802e17a42c78987094a1f94152864b077632dc1c4810e80bb005c25f85e9187a1694452836306ee1fd401789870b620f84482847702c6049435f8951065a33141aa8b3705be259c20180750b0500be00584090fca0174017864b103e10ec177407389da0ae2036c017107612fc61e81b700d601a4087858f0c961f944c3406b8016005c2b2872706aa0da4552895080d3005c00588210d4e29842d288a506c60ddc1bc87f500ba261c1f082cd101a100c603818303161944095830680bb10243f280b915bd00ae00b83dd004e273c2d285e901ee269c3b184ff094a1f940ea82a50c9624141dd84e70b7628644e9401d82ea33243f2401189fe2974189854c8007005c01380f7197a000c008802b00120c2c39489d11242169400e87a7105a21644e984dd00ba26a4034807b008626242d88907170e254c281840f0cfd01a6340854d15ba1ab44a9405d89c6139c4c48907094a26cc1188caf0cca2e64340854d15ba05940b78952803b005c00587291242068c4e8830b00122084530880b000e09e43418b6512d2192c38887130cae007414f8ad10daa0a4414a829712a603a416c8bf70ab2241c4d980430265007629c801d0b6e055c018c54d0d861b1424e806a805700c4001401d8a7216dc60b809d0ae20b140a94011802e000c0138cbd01ee270407a803100120c2c39487410e7a2764490801d0472068c40f8829104a20ac4fc87650f8e217c2c58969002226a402e8bed0056241c1ad898880bb2744604895301ce0a440e08a0715ba053c14f81e9046a1a24034402b801625a44e8882b1812287426e88a901c6241c5fb84b900560a7c151879901aa07ac0dd805d066e2e1420187b880bb14e40cd402b8d5a20740a9828506da0a540158453198a2a1c0bb8045855e))) (q (q (ReplayFast.packedGroup 6 0x207c41489f910021d943e38a290a1216dc0618267052203b415184af0962022c0668195084602c41028138819b14040bc812501e2036c25e40c38a7216dc1b6820b01ba065401d81eb036e0b245ff832b09e220cc0f384a308ce170205ec00103f6005c0fb80f70a7206ac146861119c2086c13380b50a1216dc117877b16761b2c039849d0482019c5ea8152816b0a44308828d0192001c1b087cb05660ad450481b7014e065402c8501024a2a1405e8ccc814700040fd801703ee000c15b814101ee14e40d5815b0192061400280a305ea068c13c881f105220ac50e87c7042a2b0457e80e3145207fc1ee8267040e142404e8c170b1a0f2c662812a8147000c0008005030a07ec00b81f7056e03dc29c81ab02b628dc011850900da065401e8267052202c405184af005607fc211821501c220d439185670fa602d2015c01701ee14e404e8c170fca00ac0bb8571079601440338804814700040c281f7085e05040fd815b018a03441dd802b03fd00f607b806d0a7216dc146801706da0bc41cc803d02360334041403d8b6e073c0e5815303ce088c0514023851a00040c281f7056e07ec0d5815b019203dc00387cb105a085445381ff036e13fc1188623034e06540978bc904cd005e07b80df0041000e07b81fb0a7200040d5815b0192000c011843d03ee142400387a7100600e40c28697018607fc01e801705ea068c43a87c3104a16f42e18bf50da216ac1dd80cf0a02049422084bd0ae6026c0a98b490431033e0ff81f7032a108c01d8bdf185a07ac0f680ab04a6033a00bc697000203240d580070f9607ec07b828d0c22338437a847f04ce2f2400b403d81861a5c21e815b0192192c0a386430c820bd41038b9110ea1ef43eb8459069e0d8407d82670a5215cc2c44039800203240d58509000e20b44018335052607dc0fd815b01ee169401e886505ea0a34008803903fe19941f386850bae1c7c0db812f04ce214400bc195150a005c35f403d8002056c2d280c903561424003882d03ee0fac3d382930e560e0451b864b0cae00e417a81a310ea30243e187bd104a1f5c0528b65095e12c409a80fd0f7e0f4401e81bb157d03f606481ab0a120cd41ef837901fa032a09ac8750f7a1f5c0d186570cb2001c3d3805d07b20bec3db8459085a05ac5ca40398002056c2d280c90356001c41681f707d6200c3fc87cb052607ec51b80f7051a00440ff83e70d0a175c34087210e3e06dc3648495025e099c50a8851016a029c0ca83bd0a022a4c01c8414825f0a34178811d0532020c1638399022e03360668cb282570db41914129968602e2093c697051a184437a86cb041a2d22011c5390045007e657828b067e007a091c00103ee12b40ad85a503f603dc036828d0fca065421181ff161200b4340826706da01fa08ac4ff182e129404e8313046222b40bb854d00820bdc68e40df81ee13b429c856b01be0ae40bf8114800713b429c856b00061674294855d09a904864428266823f13f42778aac8233208c55d85bd0b760c840ce83bd08060b34057400b80160ca200bc01703f1044e00583188183002c06040538016014a00ac01700290446005814c821b005c23d40ff802e131a016c00b005903d6005884e81db002c31b40eb80161792074c00b18f1039e00b813a81c7002c24c40d180162122004c0170011032e00582bc818b002c5da40b980161dfa057c00b0f3502b600586d6814b002c3cc409980162b4a04bc00b0a350246005851880f3002c393407780160c52039c0170cf901c60058634809b002c319401980161c5a001c019009a019c2ad800280bb19642444001802e000406540278fca33240084023809a006416e84f0804314e427680730ad616742cc8441182e05dc24e84a9080a008c25e40198032013466283248003005c00080ac8033150433182b08007112c2644001802e002400b830b0002000c01380f7051a008403c80911272006429c8011131201744d484e313a6216442f8007106225a434285b7009a1a0403b40198016024449c88a900f216942f480210c5e000c146800101ee00643e5885913a6137403889a9003a26242d8890708ee058c0bc81250d7e01b44a9815f065a0d544b481350566029c0e18ccd01e6022c02882a104521f0c3de88250fae1e6455d84b3026d006645485a50bd20a344108a61000e25a40368907012e26a4276801d005e26242d88abb09d6217c42b87fb0132093400c4099920e2cbc5fb82910332059c4a94019801616943578585064200645d8880d052e0b3402483bd07c210dc1d8409789ce025c4e9401994c2208400c40978016215c400885f106216942f4828d03ca12b42738799176211f42b0829112a6049c17883e7022e26242a68a5c81231ca4000408185e2047410b839880ff1b2404a84a3044208f203cc001004e063203bc52909e2320c2b88445048d00be2768b490a9e05dc1a080770b390066201819d180e16fc04583bb0a8612f404a854b0031008601380f7004200bc29c856b00e6305c1be402f81ee0084276802700021ca44e885e913b224e445480f51382000c14680790f9620b442c802f131216c4483847702c605e409286bf00da254c196835512d2171c09a82b3014e070c66680f3011601442c181f10452100c2988533064100be00b80f709da12fc4ec89391152) (ReplayFast.packedGroup 6 0x2edc3d340418c961c4403f864104ea10cc0f68545012100de21181ff02b6068c0fb80c902820adc21789190252207c414829510021d945bc80ce806b1a5c04f8caf006a2d243318177106616742d1810b093a144201ac36d00fe003c41983250726067a016c36d02f20494179889a8047000400f81f7095a157c0fd81ab02b6032451b80f7000e1f2c0118267179228540ca80a70166049401782f5006600b40218131083609f4298853300a208a417d402f800203240d580070f962f240ca81fb01ee00d405a4023800203240d5800710061e9c0fd815b01ee00fc17a8033034600b4021842f061216ac2d480cf0a0205e40928b9d05e6026c05f8581169201440be8152803f07ec00081ab02b6032407b84ed0a56008c284806700520bd401981a303fe00dc1338291003e050415b842f123220a43e3829f065a041c0ca82a900760e6413a81a0803f13b42958067005e007c5e883db008900de03386ad045e054c1428b7103b609cc1ff8037043a031a014c0f70a56019c2768ce100da00a402284d5195e2ebc5c540298c220a341ed80611539008e07b81fb0a5613b425f80010356056c0648a370526001c19a87a70f96004417a8033034621d40ff87c30f7a20943eb8c2517ea0adc011826706c228546248b1300ee01f40dc81bd02060f441e987890f6602dc108803b045607b2011c6ad023a16240a983ff12e60a1416481d7018d004600080c90356001c3e580f703f613b43088ce1025a099c50a8c49014e06dc26a805907b61dbc553874a801700041d9800900060e040fd81ab02b6032451b80f7030a16940088141056e001400582f50346246440f8829147e20ac50e88010fce1f1c4538ac115fa06fc5bf810f01c6013451481b707ba099c103843b0a120db401181f70abe12b410a8079025207fc1b582cd02de05740a587b1032a025c128871503420354153402386da13b426983db0b8a133c191400b80020ecc0088005056e05040ad81850b4a002400181fb035603dc01481f70abe12b40058509009201b41338195161207fc27f81f2801700040fb84ad0abe001415b814102b606142d281ab146e0a4c01180eb001614bc40382ec805300041d98011000a0adc0a0815b030a1694004800303f606ac0648a3701ee13b4020850900da065402a8267052200a42978caf0a9e08a402e81ff00ca20f4437810f01c6013400c843506720bec3d6825714260da42d940658f822cbc08c405d851a12943f286230a5a20141aa8067142615dc0db838d03f900a607b81fb09da2a2c03381fb01ee13b40368053005200040d5805504ce0a4414682b702b6032402283db00c2168c02e806b100a01cc23881b500c901ae07b8cc5072211c40d481b506550186251824280bb13b4036804507b6168c2e0859f06460a341968391010606645838c24808b2a2c2ce859902ee05c42518153198a011202ac07506da047c1fd888480a701b4276828d14ba188c4cf81a707b6019c1358323010a0caa024c2910b4a04a4074800b017206940ce836900de20fc087404181ee07ec276800102b616940d580c9000e0cd44168877008201ac00a83bb0a5e225c4f680188083000406481ab000e20b456083dd114e06dc43b87cb052612fc0ad85a503f628dc0ff858f07c200e4133836100ba2cdc13080c10aca077a01cc0f709da0a3423b82f10052134c04183db0aee0dcc5b78081036500564cf84a514ba188c2ac83db070e09841388120802300040ad81850b4a0ecc004800301921cac0fd81ab01ee004417a801503ee12b401685090092099c1b68041007213a400f40418192169417a81f7095a00b42848585008604cc02040498b4a155c38980ec808307dc0ff83e7095a157c0d185a5019228dc0ca842300762c241f98099017602ac348881f0fee0a545fb86831576012201cc4ff094a02741898231182e05dc0208511091a2d244438114805b0a4c43a87c70159005627680150a1200bc02a8157006205c42bc8371003e167200ac4ed05ea056c0c285a501920a4c19a855510ca099c32586ad0a9a00c403d8156802300040c283b30012000c0fd80c901ee0a3400a81f70abe00e403681231692153c0bb834100220e8421182f1005a178a01cc003000207dc256855f0c5e056c2d281fb0356032451b80f70a120a4c003833501d60294057882d100e207c43487bd0fb60fac51481a5033a00e42978caf0032025c04886650cae04040828421075a1f9408982fb04ba02840ff4039800203240d58509000e200c0fb800303f603dc008803903fe12742e68c32802b002414681fb01ee13b400a802f00a6019c03f854d0d76007c242405380c21a6404a4015800203dc0fd8009003a07fc14681850766000c0d5815b019228dc28483350116099c02e8195024a0c1454286bf0146005428a897100a5017600387cb189207142d2882d0dee0a4c44680a906f212cc1de80a5018a1ef4597805c8147000428480c90356001c3e58267142a029c19a80f703f60074276828d030a056c0bc8125060a110435f80f3002a15dc5a480528117000406481ab000e20b407b81fb09da0a340ad81850b4a11dc03482f10d5a0f742a685d7036e020c0128199032e20a2001c1fb000206ac0ad80c9146e03dc29c800302820adc217801703ee028c05e82f50066068c48c81ff0086)) (q (ReplayFast.packedGroup 5 0x3dc28084970b4625c4364401583f600641d980630b9206ac00082cb002606440ca82e505ea061406480f702b6015400a82bb03fe001c2f5882d002e0adc56088a707ba06dc01c40178002004c16581910356065417282f501ee00540ff818502b617ac2d280c900aa0aec003882d0dee0cd41498017051a045c51b854d00d20f7412e8a7114de1c840db8025103e1f5c05280cb08b206241e640198032006a00ac4ed094a00743f2801503c20a94238824900e5006600082cb03f60064009819105d206b400fc7291895006614d80fe802b0fc41fa811d1109004601f817905e61604008805f01c90046303822f02a61774228849d03b20ff436188950cde024c07740018002267400080110391000e30e828d022e000a008c1cd00031b9c00040038cbe00c2000c00300020ecc0fd81ab02b6032407b86af002a173c031801903ca338400882670a120a44093802900da0adc21780bd03ee065425680b101ea02e4043872106d20d9c41f84e50956181421c8365106d00460008ce104ce00bc00881f680330bd4019860103fd005600185e700020ecc0fd81ab02b6032451b80f7030a16942f585ed03fe0bd40318a5d0fca0754340864b032a00541338291003e142401382b70056172c010852f195e08a400c8339004607dc2af84ad01ea02bc1b48367101e11cc0484023995e201440e8066803300640f8886f10e2023404787c1107e0a7c04484aa80430a3425284ff00a616640d38510803f06ac14887e50c96297434080c9000e0cd41b087cb10ee01e4504855903ee305c010801d0a5e1d9c15b401583f61f943258a5d0d020a34000815b0b4a06ac06480f705e2002c08b85090a9a0a4c0038335056e21dc00a852f0a7204f43b3835500f1005600080c9035603dc0fd800b0a12001c43b8a5d05e20a3408b854d056e13fc00a81a7001f2c0c097400b89fe05ea001c06300020ecc0fd85850356056c07b83810012000c005801f03ee12b40118509001e099c01a82f50066010c01d8179024a00dc662804b0516013c1ce83c300ce08bc24e80950d96192c5a4842f022100ee0ff81a3052207dc256855f146e0654211803b01620cbc055808701b2035c1b4841b00b500de6578179024a3314028827d1a0e051201ac2910a1212b40ad80c9028e049c03682b7085e065407a812901721c841b481a5033a20fc038806f087212aa007c00107660024001800b0046142400f81f7095a157c0fd81ab02b6032407b803f06da0bd401981a303fe00b40ca803b006e1a5c33c8035118a088425b8041001e2d24331863d1066015c08581090771003e0d1807f001e09d419281ed065a) (ReplayFast.packedGroup 4 0x600040e4400383a6000637580090002000c086801b01a5000e0fd80030002004c01f84f5000a10642cb81aa800b0004009800303f600fc165801102f203dc2c080330a02049402180f9017e026c117815300a212741458b990b4625c453e40038002004c16581fb003606ac002819505ca0b8417a82cf051a001c00181730c3a0a0c33780e702ee047422d83a0800f07ec00d81ab000200140ca82e1059e0b9417a801503ee06141d980c90026056c2d2800b03fe108c2f5800f056e0854006882d007a001c15d400f82b600041658013051a045c0fb81ab0192153400780070a120db400c866300fd003e1f385eb01ee00040098803105a30cc5378539036e10f4097400b81ee06ac000819505c20b3c17282f5051a07dc51b80c900260b2c0138a5d0fca13fc311800b056e0aec1498335001e069c2978539027a12b42af83550475003e00082cb00260a3408b800e800b018c002801b0b9100160fd8179002e005400d81f7076606ac064800100260b2c07b815b0a0200b42848007105a21dc00281ff0086055c10a80bf01f200c404d8b48800b05bc4d9804706aa156400280788037006c0fd800105d20b9c14d8017120e000417482e70536005c00f401986da082200bc28d0002004c35f816302f2047422d849d0c3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439571 : (runProg 6 (evenMask 217) (s2439571,get4 s2439571 0) p2439571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h42 h58 h59 h64 h122 h127
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2439571 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3716,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,Z1789,Z2663⟩,⟨⟨(R u1 Z386 1),Z3908,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1194,(R u71 Z1991 71),Z2806⟩,⟨⟨Z590,Z4027,Z590,Z590⟩,Z1415,Z2262,(R u57 Z3112 57)⟩,⟨⟨Z792,Z4106,Z792,Z792⟩,Z1587,(R Z2433 u127 127),Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3776,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,Z1839,Z2691⟩,⟨⟨Z469,Z3933,Z469,Z469⟩,(R Z1292 u58 58),Z2049,Z2844⟩,⟨⟨(R u6 Z638 6),(R Z4047 u127 127),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,Z2306,(R u64 Z3220 64)⟩,⟨⟨Z858,Z4125,Z858,Z858⟩,(R Z1639 u128 128),(R Z2486 u128 128),Z3491⟩⟩,⟨⟨⟨Z188,Z3817,Z188,Z188⟩,(R u70 Z1093 70),Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z507,Z3964,Z507,Z507⟩,(R (R Z1370 u89 89) u123 123),Z2175,Z2904⟩,⟨⟨(R u70 Z677 70),(R Z4066 u42 42),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1510,Z2360,(R u64 Z3277 64)⟩,⟨⟨Z907,Z4148,Z907,Z907⟩,(R Z1715 u42 42),(R Z2566 u58 58),Z3566⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3863,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2781⟩,⟨⟨Z559,Z3998,Z559,Z559⟩,Z1387,Z2229,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z729 71),Z4085,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2395,Z3335⟩,⟨⟨Z949,Z4165,Z949,Z949⟩,Z1749,(R (R Z2644 u113 113) u123 123),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1013,Z1799,Z2675⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3916,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u71 Z1999 71),Z2818⟩,⟨⟨(R Z602 u5 5),Z4032,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1420,Z2268,(R u57 Z3122 57)⟩,⟨⟨(R u1 Z804 1),(R Z4112 u127 127),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1616,Z2465,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,Z1847,Z2695⟩,⟨⟨Z477,(R Z3937 u127 127),Z477,Z477⟩,Z1312,Z2060,(R Z2856 u127 127)⟩,⟨⟨(R u6 Z647 6),(R Z4052 u42 42),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u64 Z3265 64)⟩,⟨⟨Z872,(R Z4131 u127 127),Z872,Z872⟩,(R u1 Z1649 1),(R u57 Z2496 57),Z3512⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3833,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z519,Z3972,Z519,Z519⟩,(R (R Z1374 u89 89) u123 123),(R Z2194 u59 59),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z697 7),Z4071,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1519,Z2365,(R u64 Z3281 64)⟩,⟨⟨Z925,(R Z4152 u127 127),Z925,Z925⟩,Z1725,(R u122 Z2585 122),Z3572⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3873,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2787⟩,⟨⟨Z567,Z4011,Z567,Z567⟩,Z1391,Z2240,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z739,(R Z4089 u127 127),Z739,Z739⟩,Z1553,Z2401,Z3351⟩,⟨Z973,Z1760,Z2649,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),Z1814,Z2680⟩,⟨⟨(R Z443 u42 42),Z3922,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u57 Z1220 57),(R u71 Z2004 71),Z2823⟩,⟨⟨Z616,(R Z4037 u42 42),Z616,Z616⟩,Z1428,Z2276,(R u64 Z3172 64)⟩,⟨⟨(R u65 Z821 65),(R Z4116 u42 42),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1625,Z2472,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1071 6),Z1851,Z2704⟩,⟨⟨Z484,Z3950,Z484,Z484⟩,Z1330,(R u57 Z2080 57),Z2886⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,Z2337,(R u64 Z3269 64)⟩,⟨⟨Z895,Z4140,Z895,Z895⟩,Z1661,(R u57 Z2503 57),Z3521⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3840,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R Z1901 u69 69),Z2759⟩,⟨⟨Z527,Z3976,Z527,Z527⟩,Z1378,Z2214,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z706 7),Z4075,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1532,Z2369,Z3318⟩,⟨⟨Z931,(R Z4157 u127 127),Z931,Z931⟩,Z1736,Z2613,Z3578⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3877,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),(R u70 Z1950 70),Z2792⟩,⟨⟨Z575,Z4016,Z575,Z575⟩,Z1406,Z2253,(R u64 Z3069 64)⟩,⟨⟨Z775,Z4096,Z775,Z775⟩,Z1563,Z2409,Z3375⟩,⟨Z986,Z1774,Z2655,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3756,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z1824,Z2684⟩,⟨⟨Z459,Z3927,Z459,Z459⟩,(R u57 Z1229 57),Z2042,Z2835⟩,⟨⟨Z625,Z4043,Z625,Z625⟩,Z1453,Z2297,(R u122 Z3201 122)⟩,⟨⟨Z845,(R Z4120 u42 42),Z845,Z845⟩,(R Z1635 u128 128),(R Z2482 u128 128),Z3477⟩⟩,⟨⟨⟨Z141,Z3801,Z141,Z141⟩,(R u6 Z1077 6),Z1866,Z2726⟩,⟨⟨Z501,(R Z3957 u42 42),Z501,Z501⟩,(R Z1347 u59 59),(R u122 Z2160 122),Z2892⟩,⟨⟨(R u70 Z670 70),(R Z4062 u127 127),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2356,(R u64 Z3273 64)⟩,⟨⟨Z900,Z4144,Z900,Z900⟩,(R (R Z1687 u105 105) u113 113),Z2560,Z3547⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3859,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),(R u6 Z1918 6),Z2771⟩,⟨⟨Z552,Z3984,Z552,Z552⟩,Z1383,(R Z2221 u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z721 71),Z4080,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1538,Z2382,Z3325⟩,⟨⟨Z939,(R Z4161 u127 127),Z939,Z939⟩,Z1744,Z2639,Z3591⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3883,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1187,(R u7 Z1973 7),Z2801⟩,⟨⟨Z579,(R Z4021 u42 42),Z579,Z579⟩,Z1410,Z2257,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z784,(R Z4101 u127 127),Z784,Z784⟩,Z1572,Z2415,Z3382⟩,⟨Z996,Z1780,Z2659,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3718,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1794,Z2667⟩,⟨⟨(R u65 Z396 65),Z3910,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u71 Z1993 71),Z2807⟩,⟨⟨Z596,Z4029,Z596,Z596⟩,Z1417,Z2264,(R u57 Z3116 57)⟩,⟨⟨(R u1 Z795 1),Z4107,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1589,(R Z2434 u127 127),Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3778,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,Z1841,Z2692⟩,⟨⟨Z472,Z3934,Z472,Z472⟩,(R Z1293 u58 58),Z2051,Z2845⟩,⟨⟨(R u6 Z641 6),Z4048,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1476 u89 89) u125 125),Z2317,(R u64 Z3221 64)⟩,⟨⟨Z860,Z4126,Z860,Z860⟩,Z1640,(R Z2487 u128 128),Z3501⟩⟩,⟨⟨⟨Z189,Z3820,Z189,Z189⟩,(R u70 Z1097 70),Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z510,Z3966,Z510,Z510⟩,(R (R Z1371 u89 89) u123 123),Z2183,(R Z2906 u128 128)⟩,⟨⟨(R u70 Z679 70),Z4067,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1511,Z2361,(R u64 Z3278 64)⟩,⟨⟨Z913,Z4149,Z913,Z913⟩,Z1720,(R Z2567 u58 58),Z3568⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3864,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z2782⟩,⟨⟨Z560,Z4000,Z560,Z560⟩,Z1388,Z2231,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z730 71),Z4086,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2396,Z3337⟩,⟨⟨Z950,(R Z4166 u127 127),Z950,Z950⟩,Z1751,(R Z2645 u123 123),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z1801,Z2676⟩,⟨⟨Z421,(R Z3917 u42 42),Z421,Z421⟩,Z1204,(R u71 Z2000 71),Z2819⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,Z1421,Z2269,(R u57 Z3123 57)⟩,⟨⟨(R u1 Z806 1),(R Z4113 u42 42),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1618,Z2466,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1060 6),Z1848,Z2696⟩,⟨⟨Z478,(R Z3938 u127 127),Z478,Z478⟩,(R Z1316 u89 89),Z2061,(R Z2857 u127 127)⟩,⟨⟨(R u6 Z650 6),Z4055,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),(R u64 Z3266 64)⟩,⟨⟨Z873,Z4137,Z873,Z873⟩,(R u1 Z1650 1),(R u57 Z2497 57),Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3835,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z1892,Z2753⟩,⟨⟨Z521,Z3973,Z521,Z521⟩,Z1375,(R Z2195 u59 59),(R Z2910 u128 128)⟩,⟨⟨(R u7 Z700 7),Z4072,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1522,Z2366,(R u64 Z3283 64)⟩,⟨⟨Z926,Z4153,Z926,Z926⟩,Z1730,(R u122 Z2587 122),Z3574⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3874,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),(R u70 Z1946 70),Z2788⟩,⟨⟨Z568,Z4012,Z568,Z568⟩,Z1395,Z2243,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z763,(R Z4091 u42 42),Z763,Z763⟩,Z1555,Z2404,Z3352⟩,⟨Z975,Z1763,Z2650,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,Z1820,Z2681⟩,⟨⟨Z448,Z3924,Z448,Z448⟩,(R u57 Z1223 57),Z2005,Z2824⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,Z1439,Z2283,(R u64 Z3173 64)⟩,⟨⟨(R u65 Z824 65),(R Z4117 u42 42),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1627,Z2474,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3791,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),Z1852,Z2721⟩,⟨⟨Z490,Z3952,Z490,Z490⟩,(R Z1344 u59 59),(R u57 Z2081 57),Z2888⟩,⟨⟨(R u70 Z664 70),Z4059,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2339,(R u64 Z3270 64)⟩,⟨⟨Z896,Z4141,Z896,Z896⟩,(R u65 Z1670 65),(R u57 Z2505 57),Z3524⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3841,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),Z1905,Z2760⟩,⟨⟨Z529,(R Z3977 u127 127),Z529,Z529⟩,Z1379,(R (R Z2217 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z714 71),(R Z4076 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1533,Z2371,Z3319⟩,⟨⟨Z933,Z4158,Z933,Z933⟩,Z1741,(R Z2615 u59 59),Z3579⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3880,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1158,(R u70 Z1951 70),Z2793⟩,⟨⟨Z576,Z4017,Z576,Z576⟩,Z1407,Z2254,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,Z1565,Z2410,Z3376⟩,⟨Z987,Z1775,Z2656,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3757,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,Z1828,Z2685⟩,⟨⟨Z460,Z3928,Z460,Z460⟩,Z1269,Z2043,Z2836⟩,⟨⟨(R Z627 u69 69),Z4044,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1456,Z2299,(R u122 Z3202 122)⟩,⟨⟨Z847,(R Z4121 u42 42),Z847,Z847⟩,(R Z1636 u128 128),Z2483,Z3479⟩⟩,⟨⟨⟨Z161,Z3803,Z161,Z161⟩,(R u70 Z1086 70),Z1869,Z2729⟩,⟨⟨Z503,(R Z3958 u42 42),Z503,Z503⟩,(R Z1348 u59 59),Z2161,Z2895⟩,⟨⟨(R u70 Z673 70),Z4063,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1505,Z2357,(R u64 Z3274 64)⟩,⟨⟨Z902,Z4145,Z902,Z902⟩,Z1693,(R Z2562 u58 58),Z3550⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3860,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),(R u6 Z1923 6),Z2776⟩,⟨⟨Z553,Z3986,Z553,Z553⟩,Z1384,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z723 71),Z4081,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,Z2388,Z3327⟩,⟨⟨Z942,Z4162,Z942,Z942⟩,Z1745,(R (R Z2641 u113 113) u123 123),Z3593⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3884,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1190,(R u7 Z1977 7),Z2802⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,Z1411,Z2258,(R u57 Z3106 57)⟩,⟨⟨Z786,(R Z4102 u42 42),Z786,Z786⟩,(R Z1584 u127 127),Z2419,Z3384⟩,⟨Z998,Z1783,Z2660,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1795,Z2672⟩,⟨⟨(R u65 Z399 65),Z3912,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u71 Z1994 71),Z2811⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,Z1418,Z2266,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z798 1),Z4110,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1614,Z2435,Z3413⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3780,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),Z1842,Z2693⟩,⟨⟨Z473,Z3935,Z473,Z473⟩,(R Z1294 u58 58),Z2054,(R Z2853 u127 127)⟩,⟨⟨(R u6 Z642 6),Z4049,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3231⟩,⟨⟨Z863,Z4129,Z863,Z863⟩,(R u1 Z1644 1),(R u57 Z2490 57),Z3508⟩⟩,⟨⟨⟨Z190,Z3823,Z190,Z190⟩,(R u70 Z1099 70),Z1886,(R Z2750 u125 125)⟩,⟨⟨Z513,Z3968,Z513,Z513⟩,(R (R Z1372 u89 89) u123 123),(R Z2191 u59 59),(R Z2907 u128 128)⟩,⟨⟨Z682,Z4069,Z682,Z682⟩,Z1516,Z2362,(R u64 Z3279 64)⟩,⟨⟨Z916,Z4150,Z916,Z916⟩,Z1721,(R u122 Z2581 122),Z3569⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3866,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1146 71),(R u70 Z1940 70),Z2783⟩,⟨⟨Z561,Z4009,Z561,Z561⟩,Z1389,Z2232,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z732 71),Z4087,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2398,Z3339⟩,⟨⟨Z951,(R Z4167 u127 127),Z951,Z951⟩,Z1752,(R (R Z2646 u113 113) u123 123),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z1803,Z2678⟩,⟨⟨Z424,(R Z3918 u42 42),Z424,Z424⟩,Z1207,(R u71 Z2002 71),Z2820⟩,⟨⟨Z610,Z4034,Z610,Z610⟩,Z1425,Z2271,(R u57 Z3124 57)⟩,⟨⟨(R u1 Z811 1),(R Z4114 u42 42),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1619,Z2468,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),Z1849,Z2697⟩,⟨⟨Z480,Z3944,Z480,Z480⟩,Z1322,(R u57 Z2076 57),(R Z2858 u127 127)⟩,⟨⟨(R u6 Z651 6),Z4056,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R (R Z2328 u105 105) u125 125),(R u64 Z3267 64)⟩,⟨⟨Z882,Z4138,Z882,Z882⟩,(R u1 Z1653 1),(R u57 Z2499 57),Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3837,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1895,Z2754⟩,⟨⟨Z522,Z3974,Z522,Z522⟩,Z1376,(R Z2196 u59 59),(R Z2911 u128 128)⟩,⟨⟨(R u7 Z701 7),Z4073,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1523,Z2367,(R u64 Z3284 64)⟩,⟨⟨Z928,Z4155,Z928,Z928⟩,Z1731,(R Z2590 u113 113),Z3575⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3875,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2790⟩,⟨⟨Z570,(R Z4013 u127 127),Z570,Z570⟩,Z1400,Z2250,(R u122 Z2998 122)⟩,⟨⟨Z771,Z4094,Z771,Z771⟩,Z1561,Z2406,Z3372⟩,⟨Z977,Z1768,Z2651,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,Z1822,Z2682⟩,⟨⟨Z450,Z3925,Z450,Z450⟩,(R u57 Z1225 57),Z2011,Z2829⟩,⟨⟨Z619,Z4041,Z619,Z619⟩,Z1450,Z2287,(R u64 Z3174 64)⟩,⟨⟨(R u65 Z830 65),(R Z4118 u42 42),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1630,Z2476,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),Z1860,Z2722⟩,⟨⟨Z493,Z3954,Z493,Z493⟩,(R Z1345 u59 59),(R u57 Z2083 57),Z2889⟩,⟨⟨(R u70 Z667 70),Z4060,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,(R Z2351 u42 42),(R u64 Z3271 64)⟩,⟨⟨Z897,Z4142,Z897,Z897⟩,(R u65 Z1673 65),Z2541,Z3545⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3854,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),(R u6 Z1912 6),Z2761⟩,⟨⟨Z542,(R Z3978 u127 127),Z542,Z542⟩,Z1380,(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z717 71),Z4077,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2380,Z3320⟩,⟨⟨Z935,Z4159,Z935,Z935⟩,Z1742,(R Z2616 u59 59),Z3582⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3881,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,Z1952,Z2794⟩,⟨⟨Z577,Z4018,Z577,Z577⟩,Z1408,Z2255,(R u122 Z3092 122)⟩,⟨⟨Z778,Z4099,Z778,Z778⟩,Z1566,Z2412,Z3378⟩,⟨Z990,Z1777,Z2657,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3763,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,Z1834,Z2686⟩,⟨⟨Z463,Z3930,Z463,Z463⟩,Z1274,Z2045,Z2838⟩,⟨⟨(R Z628 u69 69),Z4045,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1457,Z2301,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z854,(R (R Z4122 u42 42) u127 127),Z854,Z854⟩,(R Z1637 u128 128),(R Z2484 u128 128),Z3486⟩⟩,⟨⟨⟨Z162,Z3805,Z162,Z162⟩,(R u70 Z1089 70),Z1880,Z2736⟩,⟨⟨Z504,Z3960,Z504,Z504⟩,Z1354,(R Z2165 u105 105),Z2897⟩,⟨⟨(R u70 Z674 70),Z4064,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1508,Z2358,(R u64 Z3275 64)⟩,⟨⟨Z903,(R Z4146 u127 127),Z903,Z903⟩,Z1696,(R Z2563 u58 58),Z3563⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3861,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R u6 Z1924 6),Z2777⟩,⟨⟨Z554,(R Z3993 u42 42),Z554,Z554⟩,Z1385,Z2223,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z726 71),Z4083,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1545,Z2393,Z3328⟩,⟨⟨Z945,Z4163,Z945,Z945⟩,Z1746,(R (R Z2642 u113 113) u123 123),Z3596⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3904,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1191,(R u7 Z1978 7),Z2804⟩,⟨⟨Z583,Z4025,Z583,Z583⟩,Z1412,Z2259,(R u57 Z3110 57)⟩,⟨⟨Z787,Z4103,Z787,Z787⟩,(R Z1585 u127 127),Z2421,Z3385⟩,⟨Z999,Z1784,Z2661,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z1798,Z2674⟩,⟨⟨(R u65 Z405 65),Z3914,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R u71 Z1997 71),Z2817⟩,⟨⟨(R Z601 u5 5),(R Z4031 u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1419,Z2267,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z802 1),Z4111,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1615,Z2463,Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3782,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),Z1846,Z2694⟩,⟨⟨Z474,Z3936,Z474,Z474⟩,(R Z1295 u58 58),Z2059,(R Z2854 u127 127)⟩,⟨⟨(R u6 Z644 6),Z4050,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),(R Z2324 u105 105),(R Z3237 u59 59)⟩,⟨⟨Z868,Z4130,Z868,Z868⟩,(R u1 Z1647 1),(R u57 Z2493 57),Z3509⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3830,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z516,Z3970,Z516,Z516⟩,(R Z1373 u123 123),(R Z2193 u59 59),Z2908⟩,⟨⟨Z686,Z4070,Z686,Z686⟩,Z1518,Z2363,(R u64 Z3280 64)⟩,⟨⟨Z919,Z4151,Z919,Z919⟩,Z1724,Z2583,Z3570⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),(R u70 Z1941 70),Z2786⟩,⟨⟨Z565,Z4010,Z565,Z565⟩,Z1390,Z2233,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z735,Z4088,Z735,Z735⟩,Z1552,Z2399,Z3341⟩,⟨Z954,Z1754,Z2647,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1025 u5 5),Z1808,Z2679⟩,⟨⟨Z433,Z3920,Z433,Z433⟩,Z1210,(R u71 Z2003 71),Z2821⟩,⟨⟨Z612,Z4036,Z612,Z612⟩,Z1427,Z2273,Z3158⟩,⟨⟨Z814,(R Z4115 u42 42),Z814,Z814⟩,Z1621,Z2470,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1067 6),Z1850,Z2700⟩,⟨⟨Z481,Z3948,Z481,Z481⟩,Z1328,(R u57 Z2078 57),Z2859⟩,⟨⟨(R u6 Z653 6),Z4057,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1482,Z2329,(R u64 Z3268 64)⟩,⟨⟨Z894,(R Z4139 u127 127),Z894,Z894⟩,(R u1 Z1659 1),(R u57 Z2502 57),Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3839,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R Z1900 u69 69),Z2758⟩,⟨⟨Z526,Z3975,Z526,Z526⟩,Z1377,Z2203,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z703 7),Z4074,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1528,Z2368,Z3317⟩,⟨⟨Z929,Z4156,Z929,Z929⟩,Z1733,Z2594,Z3577⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3876,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2791⟩,⟨⟨Z574,(R Z4014 u127 127),Z574,Z574⟩,Z1402,Z2251,Z3052⟩,⟨⟨Z772,Z4095,Z772,Z772⟩,Z1562,Z2407,Z3373⟩,⟨Z981,Z1773,Z2653,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,Z1823,Z2683⟩,⟨⟨Z451,Z3926,Z451,Z451⟩,(R u57 Z1226 57),Z2035,Z2833⟩,⟨⟨Z622,Z4042,Z622,Z622⟩,Z1451,Z2289,(R Z3183 u58 58)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4119 u42 42),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1634,Z2479,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3793,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),Z1863,Z2725⟩,⟨⟨Z496,Z3956,Z496,Z496⟩,(R Z1346 u59 59),(R u122 Z2157 122),Z2891⟩,⟨⟨(R u70 Z668 70),Z4061,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1499,(R Z2355 u42 42),(R u64 Z3272 64)⟩,⟨⟨Z898,Z4143,Z898,Z898⟩,(R u65 Z1679 65),Z2548,Z3546⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3858,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),(R u6 Z1915 6),Z2770⟩,⟨⟨Z551,Z3980,Z551,Z551⟩,Z1382,(R (R Z2220 u105 105) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z720 71),(R Z4079 u42 42),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1535,Z2381,Z3321⟩,⟨⟨Z937,Z4160,Z937,Z937⟩,Z1743,(R Z2618 u59 59),Z3589⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3882,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1164,Z1958,Z2800⟩,⟨⟨Z578,Z4020,Z578,Z578⟩,Z1409,Z2256,(R u122 Z3093 122)⟩,⟨⟨Z781,Z4100,Z781,Z781⟩,Z1571,Z2413,Z3380⟩,⟨Z992,Z1778,Z2658,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3775,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,Z1837,Z2690⟩,⟨⟨Z468,Z3932,Z468,Z468⟩,(R Z1291 u58 58),Z2048,Z2839⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,Z1462,Z2304,(R u64 Z3219 64)⟩,⟨⟨Z856,Z4124,Z856,Z856⟩,(R Z1638 u128 128),(R Z2485 u128 128),Z3488⟩⟩,⟨⟨⟨Z187,Z3806,Z187,Z187⟩,(R u70 Z1091 70),Z1881,Z2742⟩,⟨⟨Z506,Z3962,Z506,Z506⟩,Z1365,Z2170,Z2898⟩,⟨⟨(R u70 Z676 70),Z4065,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,Z2359,(R u64 Z3276 64)⟩,⟨⟨Z905,Z4147,Z905,Z905⟩,Z1705,(R Z2565 u58 58),Z3564⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3862,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),(R u6 Z1925 6),Z2780⟩,⟨⟨Z558,(R Z3994 u42 42),Z558,Z558⟩,Z1386,Z2228,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z727 71),Z4084,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1546,Z2394,Z3333⟩,⟨⟨Z947,(R Z4164 u127 127),Z947,Z947⟩,Z1748,(R Z2643 u113 113),Z3598⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3907,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1193,(R u71 Z1988 71),Z2805⟩,⟨⟨Z586,Z4026,Z586,Z586⟩,Z1414,Z2260,(R u57 Z3111 57)⟩,⟨⟨Z789,Z4105,Z789,Z789⟩,(R Z1586 u127 127),(R Z2432 u127 127),Z3386⟩,⟨Z1000,Z1786,Z2662,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439571 ok2439571)
