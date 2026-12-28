import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2368195 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 12214902838) (lf 548883) (lf 548883)) (lf 7449468967) (lf 114912858317001) (lf 140203907735727)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 16711622809) (lf 123709622493385) (lf 8255266907)) (node (node (lf 102815008792731) (lf 139653681234026) (lf 102815008792731) (lf 102815008792731)) (lf 12819341489) (lf 1826911) (lf 17249018081)) (node (lf 11208532131) (lf 972888033719779464) (lf 66528037642313) (lf 3227975))) (node (node (node (lf 1220741) (lf 17046741118) (lf 1220741) (lf 1220741)) (lf 1450159) (lf 6107603027) (lf 13577312605488242360368)) (node (node (lf 99516339626131) (lf 16912908412) (lf 99516339626131) (lf 99516339626131)) (lf 1126003273486385306) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (lf 4093911069) (lf 1597507) (lf 105785658223678075989245982) (lf 3293449)) (node (lf 1433767) (lf 129207314768067) (lf 131407411765419) (lf 3391835))) (node (node (node (lf 368657) (lf 15033491552) (lf 368657) (lf 368657)) (lf 31339772796951) (lf 1531274456545771588) (lf 811059)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 12685058221) (lf 53332555817037) (lf 2089087)) (node (lf 1302559) (lf 13490495683) (lf 140202699579551) (lf 3375385)) (node (lf 1400875) (lf 14832771277) (lf 132507057873101) (lf 3342703))) (node (node (node (lf 1302663) (lf 12215001142) (lf 1302663) (lf 1302663)) (lf 12416639157) (lf 122609976533143) (lf 16443416757)) (node (node (lf 10330428900450345598984) (lf 136353804124246) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11732412989545260630046) (lf 123709890977949) (lf 141304359002361)) (node (lf 14966579351) (lf 13893165251) (lf 9445746397715736690848) (lf 3178809)) (node (lf 7315365933) (lf 14966989007) (lf 69826572574827) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 14362386518) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 132506252353743) (lf 140203773485263)) (node (node (lf 10134659219) (lf 138548666662936) (lf 10134659219) (lf 10134659219)) (lf 33539064487963) (lf 119311307448473) (lf 16980599019)) (node (node (lf 120409073885339) (lf 138555109113976) (lf 120409073885339) (lf 120409073885339)) (lf 12819243169) (lf 53332690034719) (lf 3187075)) (node (lf 12148056227) (lf 58829979607107) (lf 61030211084363) (lf 3162443))) (node (node (node (lf 188423) (lf 1474695) (lf 188423) (lf 188423)) (lf 1974449) (lf 5839151171) (lf 141303419363537)) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723570860061) (lf 121510733373595) (lf 141304224719085)) (node (lf 6241624093) (lf 6644359235) (lf 123710025195679) (lf 3260685)) (node (lf 12282355879) (lf 1679437) (lf 1126029664986939562) (lf 3318163))) (node (node (node (lf 1417373) (lf 16107233392) (lf 1417373) (lf 1417373)) (lf 11437233557518980268054) (lf 121510599237829) (lf 2007251)) (node (node (lf 100615985488019) (lf 117661971955796) (lf 100615985488019) (lf 100615985488019)) (lf 16980091037) (lf 68725718605901) (lf 1720444884832075838)) (node (lf 2080595991) (lf 14295834821) (lf 1843297) (lf 3277083)) (node (lf 102816082665643) (lf 15906611405) (lf 15906726061) (lf 3482023))) (node (node (node (lf 1695903) (lf 14362001425) (lf 1695903) (lf 1695903)) (lf 16711622839) (lf 999917878962077846) (lf 140754200461528)) (node (node (lf 6789122479188201341064) (lf 128657491050586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 17114325179) (lf 139103053766861) (lf 141304358969585)) (node (lf 10625473221738958618640) (lf 1646665) (lf 15906414757) (lf 3506491)) (node (lf 15906218155) (lf 16040714443) (lf 69826572574767) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 15704563818) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 945840594210685075) (lf 13423247432) (lf 945840594210685075) (lf 945840594210685075)) (lf 94905178124557991190806554) (lf 136903761928345) (lf 17114816731)) (node (lf 120409073868947) (lf 17248526521) (lf 69825498701855) (lf 3260675)) (node (lf 12148056227) (lf 120410416455883) (lf 109412288176133265261609034) (lf 3391829))) (node (node (node (lf 1237127) (lf 13422362631) (lf 1237127) (lf 1237127)) (lf 3959840803) (lf 14295916739) (lf 1153054011731837104)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 12685107381) (lf 9224371956933029675210) (lf 139104664527069)) (node (lf 14832345243) (lf 14161600707) (lf 140202833862863) (lf 3244303)) (node (lf 11879637129) (lf 7315529805) (lf 62129722712109) (lf 3440993))) (node (node (node (lf 253969) (lf 16912539772) (lf 253969) (lf 253969)) (lf 104465954168998) (lf 9002984002601856041108) (lf 2040053)) (node (node (lf 6715326495144419672198) (lf 131955623329876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564735) (lf 53332555767837) (lf 141304358756543)) (node (lf 10805829787) (lf 47833655337027) (lf 1585320401457250336) (lf 3227943)) (node (lf 129204361715875) (lf 7449747535) (lf 16175177933) (lf 3506547))) (node (node (node (lf 270353) (lf 15704342545) (lf 270353) (lf 270353)) (lf 1515701) (lf 136903762043093) (lf 2056315)) (node (node (lf 7969822190145161560200) (lf 128657893703776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17114325167) (lf 123709890928797) (lf 17249067249)) (node (lf 15100813471) (lf 12101532526851584983048) (lf 16376168612) (lf 3309885)) (node (lf 15906218149) (lf 1712209) (lf 16175194347) (lf 3383707)))) (node (node (node (node (lf 73733) (lf 16644087928) (lf 73733) (lf 73733)) (lf 1450033) (lf 8855446076609906933904) (lf 62129722695761)) (node (node (lf 10182728842672787832836) (lf 15033860192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 855787295844155546) (lf 9150593986187843141784) (lf 16846119099)) (node (lf 2214830107) (lf 1153025970829459616) (lf 69825364451359) (lf 3449251)) (node (lf 1368103) (lf 129207314784459) (lf 109412288176132714901618730) (lf 3408215))) (node (node (node (lf 9740205138888510980100) (lf 14362001415) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1098981675520925844) (lf 14430134419) (lf 1153054011597390000)) (node (node (lf 47832446984211) (lf 119859250413626) (lf 47832446984211) (lf 47832446984211)) (lf 103916399665325) (lf 9224362949183415074970) (lf 9445872513900345000124)) (node (lf 12684861589) (lf 46734143692867) (lf 122610245099679) (lf 3178773)) (node (lf 101166882275492) (lf 13758980293) (lf 68727060930605) (lf 3391851))) (node (node (node (lf 9961593105864873607174) (lf 10201735192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104465886920854) (lf 1540282755446358038) (lf 16980549845)) (node (node (lf 7896026205551422750854) (lf 119861129461846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823216705583) (lf 68725718556701) (lf 1153061709118554302)) (node (lf 10671579287) (lf 13490512067) (lf 9445746397716005191888) (lf 3260721)) (node (lf 1053937981860438178) (lf 7449731143) (lf 16980484301) (lf 3424633))) (node (node (node (lf 1319057) (lf 17046683665) (lf 1319057) (lf 1319057)) (lf 16711622837) (lf 123709622509721) (lf 8389615675)) (node (node (lf 50031738707987) (lf 139653010145376) (lf 50031738707987) (lf 50031738707987)) (lf 140200551866527) (lf 139103053717661) (lf 141304224686305)) (node (lf 15100813465) (lf 119310502125765) (lf 1949862) (lf 3227973)) (node (lf 4228259887) (lf 62127843418185) (lf 17114734831) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422862408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 123709085573325) (lf 17114718443)) (node (node (lf 3422724115) (lf 128653061865496) (lf 3422724115) (lf 3422724115)) (lf 16711622809) (lf 136904298930389) (lf 8255266875)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (lf 12819341473) (lf 53332690034775) (lf 17248952545)) (node (lf 11476967587) (lf 972891882211819656) (lf 197919610052680) (lf 3342663))) (node (node (node (lf 1351813) (lf 10200743943) (lf 1351813) (lf 1351813)) (lf 16174686383) (lf 5704933443) (lf 13577312604388730732592)) (node (node (lf 117108525670547) (lf 17047126142) (lf 117108525670547) (lf 117108525670547)) (lf 1126004372998013082) (lf 104576584825608357357895706) (lf 1711436586065690684)) (node (lf 6241394717) (lf 4765294659) (lf 123710025195735) (lf 3178765)) (node (lf 1499303) (lf 981897982156300482) (lf 1126030764565946570) (lf 3440987))) (node (node (node (lf 630801) (lf 15704342535) (lf 630801) (lf 630801)) (lf 34638441930775) (lf 1531274456545771540) (lf 679987)) (node (node (lf 100615985504407) (lf 139650460008506) (lf 100615985504407) (lf 100615985504407)) (lf 12685058205) (lf 68725987057755) (lf 69827243532351)) (node (lf 2214846487) (lf 13758931139) (lf 8265145767599913156766) (lf 3490073)) (node (lf 58827831877675) (lf 15906513101) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 1433735) (lf 12482723857) (lf 1433735) (lf 1433735)) (lf 12416639157) (lf 999917878962176198) (lf 25233924200)) (node (node (lf 10330428900450345582600) (lf 138552827412566) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819325111) (lf 121510733455565) (lf 141304359002353)) (node (lf 14966841503) (lf 14430036163) (lf 9445746396616225063072) (lf 3359035)) (node (lf 11879686315) (lf 16040730831) (lf 62129856929871) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 15033171973) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (lf 94905178124558541550665770) (lf 136903762026649) (lf 16980599003)) (node (node (lf 102815008776339) (lf 139654620758136) (lf 102815008776339) (lf 102815008776339)) (lf 17248542897) (lf 69825498701911) (lf 3195139)) (node (lf 1351843) (lf 12175256455500821782594) (lf 59930565173323) (lf 3342667))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 3959873587) (lf 6107586627) (lf 132507191877809)) (node (node (lf 7822122132367603810436) (lf 123157516910646) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1423171021246398492) (lf 122610245066955) (lf 141304224719069)) (node (lf 10805813403) (lf 13356277955) (lf 123710025162959) (lf 3326221)) (node (lf 12416508069) (lf 5167996997) (lf 1126030764498567338) (lf 3342687))) (node (node (node (lf 1679517) (lf 16643981319) (lf 1679517) (lf 1679517)) (lf 11437260579666835849238) (lf 119311307415701) (lf 2056403)) (node (node (lf 118208171532435) (lf 119860995244116) (lf 118208171532435) (lf 118208171532435)) (lf 139100905971885) (lf 68725718605853) (lf 1720444884831944766)) (node (lf 4228112411) (lf 14295867589) (lf 53332690051153) (lf 3178785)) (node (lf 129204361732267) (lf 1695823) (lf 139104127639757) (lf 3359091))) (node (node (node (lf 1695919) (lf 14630469649) (lf 1695919) (lf 1695919)) (lf 12416639129) (lf 999917328870719638) (lf 140754200461496)) (node (node (lf 7969714099905612644488) (lf 136354072559706) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819292335) (lf 139103053766813) (lf 141304358969569)) (node (lf 10625756950164884652048) (lf 57729259987013) (lf 16376496324) (lf 3178813)) (node (lf 11879686309) (lf 14966972615) (lf 69826438324303) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 16107044869) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 1220629) (lf 14228553812) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 9150593986187843240136) (lf 17114816699)) (node (lf 837756402579759250) (lf 17248526497) (lf 69825364451415) (lf 3326211)) (node (lf 12148121765) (lf 129206509478091) (lf 109412288176133265261609002) (lf 3424597))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 3959840787) (lf 14295916691) (lf 1085498367919390896)) (node (node (lf 30238650343447) (lf 139650191573046) (lf 30238650343447) (lf 30238650343447)) (lf 12685107373) (lf 8191345281055680184474) (lf 139104664527037)) (node (lf 10805813397) (lf 14161633475) (lf 140202833862815) (lf 3260687)) (node (lf 12416589989) (lf 6241755205) (lf 68726792478797) (lf 3490145))) (node (node (node (lf 385041) (lf 17046683655) (lf 385041) (lf 385041)) (lf 104465954168982) (lf 9003002017000365523092) (lf 16712114389)) (node (node (lf 7895918115861830975622) (lf 136353669906516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576148527) (lf 68725987057741) (lf 140204578824383)) (node (lf 10805829783) (lf 47834058006599) (lf 1585320401323032608) (lf 3309863)) (node (lf 129205167055019) (lf 5302214727) (lf 16175177901) (lf 3252619))) (node (node (node (lf 401425) (lf 16107044881) (lf 401425) (lf 401425)) (lf 12416622745) (lf 119311441764505) (lf 8523849851)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 17114325151) (lf 139103322218701) (lf 17249067233)) (node (lf 10805813401) (lf 12101532530700077023240) (lf 134156257886372) (lf 3277119)) (node (lf 15906349229) (lf 53331750412365) (lf 140203907735787) (lf 3408255)))) (node (node (node (node (lf 172037) (lf 16912449541) (lf 172037) (lf 172037)) (lf 1369121227842879504) (lf 8855446076609772716176) (lf 13577312605488510992464)) (node (node (lf 86321931657363) (lf 15704948842) (lf 86321931657363) (lf 86321931657363)) (lf 1126004373065261226) (lf 9150593986187708924056) (lf 9372081034554964132026)) (node (lf 1946378261) (lf 1153025970829394080) (lf 69825364418639) (lf 3383707)) (node (lf 1324083581831888902) (lf 120410416439491) (lf 138004750246123) (lf 3424599))) (node (node (node (lf 13490135177) (lf 14362402902) (lf 13490135177) (lf 13490135177)) (lf 1098979476296204436) (lf 14698569923) (lf 1007715)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 103916399665309) (lf 9224371956382669815962) (lf 9445872513899808129212)) (node (lf 14832345237) (lf 46734412128323) (lf 140202699612367) (lf 3227925)) (node (lf 101166211170440) (lf 14832738507) (lf 13429734148749316948012) (lf 3457387))) (node (node (node (lf 1302673) (lf 1474577) (lf 1302673) (lf 1302673)) (lf 1515577) (lf 1540278906820018198) (lf 16980549813)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 69823216705567) (lf 123709890978005) (lf 1153061709118423230)) (node (lf 12819095707) (lf 118211393167559) (lf 8302034753247350751392) (lf 3309873)) (node (lf 1417261) (lf 7449862223) (lf 16980484269) (lf 3449251))) (node (node (node (lf 1450129) (lf 12080840728) (lf 1450129) (lf 1450129)) (lf 136901614280857) (lf 136903762043081) (lf 8523833451)) (node (node (lf 10404224882845128286226) (lf 131957099724906) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551833775) (lf 8265136760400524181660) (lf 17249050865)) (node (lf 8264866511433774596240) (lf 119311039013063) (lf 15973531814) (lf 3342661)) (node (lf 7449485359) (lf 62128917192781) (lf 16175194319) (lf 10201636888))))) (node (node (node (node (node (lf 1204357) (lf 14227767301) (lf 1204357) (lf 1204357)) (lf 11879702699) (lf 123709085573321) (lf 16040943823)) (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 123709622493337) (lf 8255135803)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 17248542909) (lf 53332690034767) (lf 9482770506747171700960)) (node (lf 11476983971) (lf 972891882211803272) (lf 1925227) (lf 3408201))) (node (node (node (lf 1613957) (lf 10201653272) (lf 1613957) (lf 1613957)) (lf 1450157) (lf 5704933395) (lf 141303419363565)) (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 104576584816600607743361050) (lf 1711436586065559612)) (node (lf 4093878293) (lf 6644342851) (lf 123710025195727) (lf 3195149)) (node (lf 11745419427) (lf 1053955576194228418) (lf 1126030764565946538) (lf 3490139))) (node (node (node (lf 368669) (lf 15704580202) (lf 368669) (lf 368669)) (lf 11437260579666835947558) (lf 1531270608053633044) (lf 1666398938913718322)) (node (node (lf 118208171548823) (lf 116561655005256) (lf 118208171548823) (lf 118208171548823)) (lf 16980091061) (lf 53332555816989) (lf 69826438225983)) (node (lf 4228128799) (lf 14295802051) (lf 9371954918371161129118) (lf 3162395)) (node (lf 58827831894059) (lf 14832738501) (lf 16980484331) (lf 3441009))) (node (node (node (lf 1695879) (lf 13422362641) (lf 1695879) (lf 1695879)) (lf 1515703) (lf 999917878962176150) (lf 206716307046456)) (node (node (lf 119307280507017) (lf 139652339056726) (lf 119307280507017) (lf 119307280507017)) (lf 12819325103) (lf 139103053766869) (lf 141304359002337)) (node (lf 8191210140627843104918) (lf 14430101703) (lf 7181459523) (lf 3391803)) (node (lf 11611234469) (lf 13893198023) (lf 62129856929839) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 15033475168) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 132505178579145) (lf 17114718415)) (node (node (lf 14161191059) (lf 12215287862) (lf 14161191059) (lf 14161191059)) (lf 94905178124558541550665754) (lf 136904298930377) (lf 16980598971)) (node (node (lf 120407194820755) (lf 139654889193596) (lf 120407194820755) (lf 120407194820755)) (lf 17248542881) (lf 53332690001951) (lf 3219847)) (node (lf 99517413499043) (lf 12175328513094859710530) (lf 59930565173291) (lf 3342673))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 3691405347) (lf 14430150867) (lf 141303419347121)) (node (node (lf 7822230220957683957892) (lf 128655075131446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1423205656064114732) (lf 122610245066907) (lf 141304224653533)) (node (lf 10537361557) (lf 13624713411) (lf 140202833862871) (lf 3162383)) (node (lf 11208532105) (lf 7315497035) (lf 1941613) (lf 3375457))) (node (node (node (lf 1679533) (lf 16644104312) (lf 1679533) (lf 1679533)) (lf 11437260579116744491030) (lf 9003002018649834406084) (lf 16779215058)) (node (node (lf 118209782145171) (lf 123159530176596) (lf 118209782145171) (lf 118209782145171)) (lf 139100905971869) (lf 53332555767885) (lf 1720444884026638398)) (node (lf 4228112407) (lf 7822338331541218279556) (lf 1585320401457348688) (lf 3277089)) (node (lf 129204227498147) (lf 5436465223) (lf 139104127639725) (lf 3391859))) (node (node (node (lf 927837191354318982) (lf 15033171985) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622839) (lf 123709622509781) (lf 136905573990584)) (node (node (lf 7969822190145161576596) (lf 138553095848026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819292319) (lf 123709890928845) (lf 17249067257)) (node (lf 123705863954589) (lf 12101532530700077023300) (lf 16376496292) (lf 3195197)) (node (lf 15906250925) (lf 16040714439) (lf 69826438324271) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 16107217008) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 8855378520966094717072) (lf 62129856946281)) (node (node (lf 46730922074131) (lf 14362771542) (lf 46730922074131) (lf 46730922074131)) (lf 103916399583387) (lf 8265118743802991411352) (lf 16846250203)) (node (lf 981886983952629915) (lf 855787295642878112) (lf 52232909938719) (lf 3350935)) (node (lf 1417381) (lf 120410282221763) (lf 109411845445267746617638954) (lf 3473749))) (node (node (node (lf 1630343) (lf 14227767303) (lf 1630343) (lf 1630343)) (lf 846777897163456660) (lf 14698602707) (lf 9445818464107209818288)) (node (node (lf 47830836387863) (lf 116560715481146) (lf 47830836387863) (lf 47830836387863)) (lf 12685107357) (lf 9224371956933029675162) (lf 9445872513900345131228)) (node (lf 12684894365) (lf 945866985711370435) (lf 122610245099727) (lf 3293455)) (node (lf 11879620745) (lf 7315497029) (lf 68726792478765) (lf 3514795))) (node (node (node (lf 647185) (lf 17046757502) (lf 647185) (lf 647185)) (lf 101167352037526) (lf 1761367) (lf 16712114357)) (node (node (lf 7896026202252887867526) (lf 138552693194836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638576148511) (lf 68725987057693) (lf 140203773386943)) (node (lf 12819112095) (lf 12027628456416746422278) (lf 141302345490649) (lf 3178801)) (node (lf 129205167022243) (lf 7449731147) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 663569) (lf 16643981329) (lf 663569) (lf 663569)) (lf 16711622837) (lf 123709622509769) (lf 8389615723)) (node (node (lf 50031738724379) (lf 136354475212896) (lf 50031738724379) (lf 50031738724379)) (lf 140200551866551) (lf 139103322218653) (lf 141304224751857)) (node (lf 123705863938201) (lf 12101532530700077006856) (lf 16040648871) (lf 3350935)) (node (lf 8707709976289488486564) (lf 53331750412361) (lf 132507192090831) (lf 3441023)))) (node (node (node (node (lf 565253) (lf 16912523388) (lf 565253) (lf 565253)) (lf 1369155862660481040) (lf 1728595) (lf 13577312605488510992432)) (node (node (lf 99516071190675) (lf 16107602032) (lf 99516071190675) (lf 99516071190675)) (lf 1126004373065261210) (lf 1794139) (lf 2072701)) (node (lf 4093878299) (lf 1153025970560958624) (lf 69825364418591) (lf 3178761)) (node (lf 12282290339) (lf 129206509461699) (lf 131407546245323) (lf 3490135))) (node (node (node (lf 7379382255801213173892) (lf 14630469639) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1098981675319459988) (lf 14698569875) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 128655343566906) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100906021037) (lf 1810525) (lf 9335178535360133824700)) (node (lf 14832607389) (lf 46734412161093) (lf 140202699612319) (lf 3277077)) (node (lf 101166882275464) (lf 15906480331) (lf 16175177963) (lf 3342701))) (node (node (node (lf 1433745) (lf 1474705) (lf 1433745) (lf 1433745)) (lf 66524279136281) (lf 1540282755446259734) (lf 2007253)) (node (node (lf 18143619768341) (lf 128657222615126) (lf 18143619768341) (lf 18143619768341)) (lf 69823216672815) (lf 123709890977997) (lf 1153061708313116862)) (node (lf 14966579355) (lf 13893181639) (lf 9445746397716005191840) (lf 3359031)) (node (lf 4094042157) (lf 14027448523) (lf 9298240007368015970476) (lf 3473785))) (node (node (node (lf 1712273) (lf 100065759117336) (lf 1712273) (lf 1712273)) (lf 1515673) (lf 119311441666201) (lf 8523833435)) (node (node (lf 10404368998033204142098) (lf 136355146301546) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551833759) (lf 9298154428528259072156) (lf 17249050849)) (node (lf 2886000675) (lf 972891882211819716) (lf 1622182) (lf 3162439)) (node (lf 7449468971) (lf 62128917192777) (lf 16175194287) (lf 1474565))))) (node (node (node (node (node (lf 1335429) (lf 14228168788) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 132505178595529) (lf 16040943791)) (node (node (lf 3422740499) (lf 136349643374616) (lf 3422740499) (lf 3422740499)) (lf 34638710399003) (lf 136903762026697) (lf 17114833147)) (node (node (lf 120407060603027) (lf 139654083887216) (lf 120407060603027) (lf 120407060603027)) (lf 12819308705) (lf 69825498701915) (lf 3162371)) (node (lf 93469629776035) (lf 1663051) (lf 61030211084387) (lf 3457353))) (node (node (node (lf 73735) (lf 1474567) (lf 73735) (lf 73735)) (lf 16174686381) (lf 6107619411) (lf 132507192107217)) (node (node (lf 117110136348821) (lf 116560447045686) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860077) (lf 104576584825607806998102042) (lf 1711436585126035516)) (node (lf 6241361941) (lf 5033746499) (lf 140202833862875) (lf 3244301)) (node (lf 12282290339) (lf 1053962173398221003) (lf 1071986469458493610) (lf 3277151))) (node (node (node (lf 9887797121271134814212) (lf 16107044871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11437260579666835947542) (lf 1531274456545656852) (lf 2056437)) (node (node (lf 118209782161559) (lf 139651399532616) (lf 118209782161559) (lf 118209782161559)) (lf 16980091053) (lf 68725718605909) (lf 1720444884832075870)) (node (lf 6375612447) (lf 13758963909) (lf 9371954918370892693662) (lf 3195163)) (node (lf 58827831861283) (lf 15906480325) (lf 15906726093) (lf 3457393))) (node (node (node (lf 1433759) (lf 14227767313) (lf 1433759) (lf 1433759)) (lf 12416639129) (lf 972895731106496662) (lf 25233924152)) (node (node (lf 119307280490633) (lf 123159932829786) (lf 119307280490633) (lf 119307280490633)) (lf 12819325087) (lf 121510733455517) (lf 17249067261)) (node (lf 1318945) (lf 7896134315035445444742) (lf 7181459491) (lf 3440955)) (node (lf 12684992683) (lf 14966972619) (lf 69826572574799) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 15704342533) (lf 1597575) (lf 1597575)) (lf 16040452267) (lf 132506252353741) (lf 17114718383)) (node (node (lf 10403111059) (lf 12483723322) (lf 10403111059) (lf 10403111059)) (lf 94905178115550791936065562) (lf 123709622395033) (lf 17114816747)) (node (lf 120409073901723) (lf 12685090977) (lf 69825498701903) (lf 3227907)) (node (lf 11611185315) (lf 113813212455107) (lf 61030076801067) (lf 3375445))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 3691405331) (lf 14698586323) (lf 1153054011731837136)) (node (node (lf 7822230220957885309060) (lf 131953610063926) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1423205656064114716) (lf 120410684874907) (lf 141304224522429)) (node (lf 12684861595) (lf 13624729795) (lf 123710025162911) (lf 3211535)) (node (lf 12416589991) (lf 5436448837) (lf 68727060930667) (lf 3408225))) (node (node (node (lf 918828892453732484) (lf 16912449543) (lf 918828892453732484) (lf 918828892453732484)) (lf 855785096552431766) (lf 9003002018649834406036) (lf 16980582645)) (node (node (lf 118209782210711) (lf 128657088397396) (lf 118209782210711) (lf 118209782210711)) (lf 9298010295745849426076) (lf 68725987057749) (lf 141304358887615)) (node (lf 6375858207) (lf 1630279) (lf 1585320401457348640) (lf 3326241)) (node (lf 129205167038635) (lf 6376005711) (lf 16980517101) (lf 3424627))) (node (node (node (lf 139273) (lf 15033573472) (lf 139273) (lf 139273)) (lf 136901614297241) (lf 119311441764553) (lf 140754200232120)) (node (node (lf 7969822190145161576584) (lf 139652607492186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 17114325175) (lf 139103322218709) (lf 141304358904033)) (node (lf 10805829785) (lf 12101424440460528091144) (lf 15839297700) (lf 3277117)) (node (lf 12684992677) (lf 16040845519) (lf 13503521126143666798638) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 16643981317) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715651750) (lf 8855446076609906966672) (lf 62129856913489)) (node (node (lf 46731190542357) (lf 14631207002) (lf 46731190542357) (lf 46731190542357)) (lf 105015911211163) (lf 9150562459341049888920) (lf 16846250171)) (node (lf 1286173) (lf 1153025970829459632) (lf 69825364451407) (lf 3416479)) (node (lf 1482917) (lf 129206375243971) (lf 109412288176133265261412394) (lf 3359063))) (node (node (node (lf 9739988966106397196292) (lf 14228185172) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1098981675520925860) (lf 14430134467) (lf 1153054011731607728)) (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 16980091067) (lf 9224371956933029609626) (lf 9445872513900345131196)) (node (lf 14832378013) (lf 1613893) (lf 140202699612375) (lf 3326223)) (node (lf 12416491657) (lf 14027432139) (lf 68727060930637) (lf 3228009))) (node (node (node (lf 647215) (lf 10200743953) (lf 647215) (lf 647215)) (lf 855785096552431766) (lf 1540282755446358086) (lf 2072821)) (node (node (lf 7896026205551489900678) (lf 139652204838996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823216705591) (lf 68725718556749) (lf 1153061709118554334)) (node (lf 14966595743) (lf 12027664488512300269574) (lf 123710025113761) (lf 3211569)) (node (lf 837765199746654370) (lf 6375989319) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 1187977) (lf 16912449553) (lf 1187977) (lf 1187977)) (lf 12416622745) (lf 136904298930391) (lf 8389615707)) (node (node (lf 50031738740763) (lf 138553498501216) (lf 50031738740763) (lf 50031738740763)) (lf 140200551866543) (lf 139103053717709) (lf 17249050873)) (node (lf 15100813469) (lf 114912455614661) (lf 1949894) (lf 3178821)) (node (lf 1433647) (lf 62128917192783) (lf 132507192090799) (lf 3473791)))) (node (node (node (node (lf 1122437) (lf 17046683653) (lf 1122437) (lf 1122437)) (lf 11879702701) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 117108257235091) (lf 16644472952) (lf 117108257235091) (lf 117108257235091)) (lf 9224227824150619963546) (lf 104576584825608357357961290) (lf 68726792364093)) (node (lf 6241361947) (lf 1153024871049330848) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 1368227) (lf 129207314800843) (lf 130307900137643) (lf 3359067))) (node (node (node (lf 237585) (lf 15033171975) (lf 237585) (lf 237585)) (lf 1499191) (lf 1744981) (lf 811091)) (node (node (lf 87421443301523) (lf 131953878499386) (lf 87421443301523) (lf 87421443301523)) (lf 139100906021021) (lf 53332555817045) (lf 9445872510601273245884)) (node (lf 8117414157133615939732) (lf 11953832472922519257092) (lf 140202699579599) (lf 3277079)) (node (lf 101166882259080) (lf 14027432133) (lf 139104396091627) (lf 3285391))) (node (node (node (lf 1695889) (lf 12214255633) (lf 1695889) (lf 1695889)) (lf 171527639580696) (lf 122610110881991) (lf 2007221)) (node (node (lf 31337759301653) (lf 131955757547606) (lf 31337759301653) (lf 31337759301653)) (lf 69823216672799) (lf 139103322218715) (lf 1148555359906676926)) (node (lf 12819095703) (lf 14430052551) (lf 9445746397716005126304) (lf 3424567)) (node (lf 7315267629) (lf 14027448519) (lf 1957999) (lf 3506553))) (node (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (lf 2039993) (lf 136903762043033) (lf 8523833403)) (node (node (lf 87421711769747) (lf 138554169589866) (lf 87421711769747) (lf 87421711769747)) (lf 9371806279240076607646) (lf 9298167940976408625308) (lf 17249018097)) (node (lf 6644097059) (lf 936859236700815496) (lf 15973531814) (lf 3211591)) (node (lf 4228243495) (lf 101553901283135817486237712) (lf 140203907735759) (lf 1474693))))))
set_option maxRecDepth 524288 in
private def p2368195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276616b89b093af25743eb49d58e361e5c22b49d38d4227464aa87e4939f194433649cd9362252422b479b8fb61e6a49ac93508ad272e3f88796939311fc33647738b8a1af2170c05905c21ccc3df8772938f065c2b6476d8fc61db21e8c3cf07a125be138896e8f570ac411b47378f561c5602c87150e6d27161fe85508f231e443f487ae93871a5432649c182220a8a4dfc5d1009d26f616286b89377175431c49b98ba218e24dbc5d50bad245648a8792936b194c243866c9367068c2bc49b18a161b2a4d7c53f135b183436b49ab86be15da4d4c9550f59269e108806c934b1c643d843d187a21b1a2ebc5d7009d1d0e3da874293470d7c23349a18e321f623a2c7e10e89267e36583db0d911d1e3f18746933b193c37b866a93230adc4c8499b88ae0f6436349998bce1b1a4cbc229063926562ef8576931f007400d898e9327113432586b493231a3414e498f883e11124c6c535073e12ea4c5c4710cd1262613f866a92d7068c4b5498789ee1ad24c2c6a50fae260e3f487e688ef11dc4c0c7010cd125fe32984710cd925f6329847104fe19b24bdc65504f225e6376866a923b1a4c174891c84af0bbc12b4977885a11b4296846492eb14e423549738f221c5c3eb866692e3065c11b496f84520c7a4b6c271046d259e217896692d7099412b4969874212ea4b3c4db0969259611481bc92c70b1c027496192ae199a4afc6510cd525763f4879092b7195413c866c92b31b244abc7d512ab1fc43f74953832e197c11b49518fb21f6c3e2494f8a6e11aa3a8c7d30ea109a6134866a8ec71c6c3b1426184c209524a6c6e70d69252e2e286890d6d25263cd87db0fe9251e37f866a8f031f4c3c049458cb61a1c37382c50d6d250e1af857c927b0d2c225823d05860b04027492f877624ba49dc5710ada0f1c2e9804e925315c42b683c706990a561f682948d9f183c1f6806c8d5707542d54295842a01b2149c6e90dad0726338829511e219d433d88f711f2072414986e70dad0a4e14a88f10cea23dc33d88f910de19c434088e70392210449d82f7128d072614a88f10cea23dc338867b11f2072436a884110de1a04473893b041e0adc14d41c983920a54478867b11f219d447b868111ce19c4437884112521b3c35583e9096212dc32482930d7124be1de86b492530a54478867b11f219d447b8671124f1b9c36d46ab85f20bdc03641c9852a23c433a88f70d02239c274886f101a13ac02782bd0cf623e43388841124e0a6c14e81e90392043c03686ab1285249e14a88f10cf624ba14ac92911f221bc420892703a6251403682f9127a23dc33882950b42251e37386d8928b24f447b892911f219c449382950cae167c0e7886f101a0e4c02782bf12871b9c35b492d85d21b7a494c93d11ee0a5449381d303aa073c338886f1082203433e892911ce0e841cf8399125a005c036804f022213ac4a0493d852a249c0e981d5039e19c44378841101a19cc33b88f911ce0e841cf8399125a005c036804f127a044417c813d0539250614e893f82c612d249ec295124e074c0ea867110de210440686730cee23e447383a11276005c492c11109690a5649381d50ce221044068295125a239c33b88f7124a24f249cc0b7048d24d649c8796924b2034420892703aa0a54496893e852b249c0e981cf0ce221bc420880d052a249447c86730cfa23dc473810f021201b42e5804f0b4613a41f784b0924b0a5449381d3039e19c44378841101a24d447b867711ce043c084893b124a013c25883c90b4524d64938295052e19c4301864d126a1b6214ac671052a12ec473867711ee17144a086710b4525063388295097624fe473867d0c0623e249ac6a90b450a5614a892703a607540e78671126a239c33e867711f223dc49b893d8b8a168a49bc6d5053924d6338886f1082203425c893b11f219cc47b893509d6013a14ac92703a60754338886f1082203414a893711f20adc47b867711ce24b425d893b8a7a14ec03649398e361e3a49bc927052a07540e7867110de210440686730cfa23dc47382bf009e24d627484b9125b10f421d8016925713a40274927924e19c41508671108221bc49588f9126a24942d585a5124e203449688f70cee239c1cf806d05ee0a8a49ac92b11f2249c33882f9054524b615f85ca9257249c338886f101a19cc47b892b054224a633988f7057e24a2495c5a90b960afc15049278ce221bc420880d125a04bc495810f1266249447c8673125223dc2e58926926716942d581f3077a013a495c92b125924be17488f8925b19c44378841101a24cc0878109053624b42d285ab0b960e7c47b806d0ce624ba499c67111ce19f447c82e9053524c61088186925f0bdc47c492d82b621bc420880d042a01b430483e911f2249c339867d11ee239c08485ca9257239c33b82b711ed24a6437880d0ce619f447b88e7057a0e6402749278ce216a2492c60b0c1201b2397c72f0e4b011c386c70d0e491c1e383800292470e842d449218006011c38387e10e451d763f8875c8b9b176c02745cb8b9a172c027491f8cb21af248ec2b10539246e16b86c892330d7c23146ab8c92191c33d868111f2239c29d891907d212ec25882970d561b6a48cc6490c8e1b5c36f86ab052e12d248bc72f00b1245638c87ea9227067c2be4911834615f2487c1970ae1) (ReplayFast.packedGroup 6 0x1dd402340038eea000a3a7c7750e9d01663d480588e431ea439047298f7e1ca2389c7bf0e251c463df87108eb31efc3ac470f8fa61c3a3dac7d30f6d1cee3e9873a8e3f1f4c38f47338fb61cca3d2c7e90f991e863f487a08ecb1fa43b2472b8fe21caa3cfc7f10f3d1e763da87a48e6b1ed43ce46458fa21912399c7cf0c891cae3e5864480b31cd402c47298e660162023c72b008d1c9e39380468e271ca402340038e26000a388c71100051c3e38780028d571a5c3554a1b8d1a2b9a49ec025127926fe34b89be926f1a2449b45d78ca215aa03cc0790bad27ce01a8a7493b310f450d49bd8cfe276248dc65b13791b3e37889f287ff00d4367421d80e608720b4c07102d105ae038816a86af19fc48d421b80e6086a0cdc02b03350d560168356867f00b41aa4037803a0cfa00cc019006d026603a83fe8073006401c401b8036026254dc68f0c9929b633986c893fb1bdc54d47ab84e21eaa03ec07d14d9106e01289fc883301f420c4367806a0d9a20bc07d0835104e03e8412882b01f420b40a980fa1052010c021015102ae01080aa815b0084056403d805e00f20bdc07902f50a5601a829481a300c406840d38062034a06bc03101ad035601880d481b300c406c434d804a0d32057c021015d248e34a892282a301e40a84a9980422a6239fc3b90e7d2bae2e3856c95d300ec0774ae7856e175c18f4ae586ca15fa571c55f0ab205e424b4ae182e60c7a56fc3ef07c218da56ec63107c618e254dc68d0c9e2a6a3e4c03b07051eee3e487ba95b706b41bf4ad9807603c256bc7e70d451ee63f487b895ab0f7c2bb4ad38b8e168c1dc856a95a304c414e4acf82ba0a72566c42711912b2e207855e8baf1adc2eb86b8959317042e1804e958f196c35b472d8e5a0162562c5270db52b0e29986da958314b436d4201840608041224abf85be2af628886ca9577060c14d4ab98a262ade2138456956b1fac4d08664956704ec2ad4ab18cea16bc3514aaf8986232a4afc27f12bd2ab631883c30c6d2aae0ab831c9553260c3cc4aa7944227445204a9f953e09c44494aa582ee0c6a551c6730d4516662cc80028eaf130c520470d8436011c38687568ef31f4c3bc4aa183a60a6a4ffc65713fd2a7e3d58892953b10041ae837e95370adc35b4a978bbe1b1454b4a99811604b40564a9788ba0d3c2bd4a95807603a2549c18505352a4633b84c30d412a3e3cb8662951b102c2ad4a518a0e2942545c1d505352a2623d89ce8f57065c32f87aa950f14dc36f415182a204ac0bd4a8582ce1542541c2a50d45262e21388ca8fb31c0c20886368f2f1f543f887970fb21f6c3fa898b0d8d2a061a3856a937f0a8c14d812f12651f862e989be8efb1f843be4a7f8d2a169253ec1a304a10a3611582d7051929ee0d3825894f31fac3d884d50d4a04842a74a7785be14743654a7586ce0f7c1f6863294e713e427b804e94e313cc27a804e925324a4537c0250ae129b61e184128f9b1f343224a6b831615b24d3c033134d29a630082f70db1299e17e85410db529960af846a866712d425b833307491cb63f0872c8e7f0cb41d240bd80b202f439987bf0e7d0bd617a8258949f1b845274a198ce62862531c6730d412986350891508811e4e3ed879294bf19443264a4388de290a52ec65d0c99296e37886d6938710d44e14a598cf61b2252bc4350c99295632f864c94a709f418a4a518cfa198c4f2c9570d8d01ee0cf857880ef01ec03b827113c9293e34386d68f8f1f243e34a4d8cae15aa525c6631493275c2204a47885a118a522c1990af91cc639880588e2f160438b8a40935326a42a749f18dce27c23d9c7b50f65290e2168918948319d42d786a09437004c0888a1a947f096c18a4a3d868a15aa51dc427144d262e31e84588f5b272c3d647ef8ca6262a3e1c7ef0fe21f0a51cc9d10d4928de35089d10d8d28d634b864c9467153c3528a3193061eba510c67b144128be2c08a2d134a198a516c3fd0a9928ae12287f50ebf1f6c3af497392e6110a4d2c9a50fb124d649a8a1c9453272c3ea4a27816e1162512c4bd0abd288e20f8440944317843634a1f887a044a50ec41f0885286e1d284ba9433142c3634a178d261b623f1c3fd0c451cbe1fe861a8e171a3414d45998fc61c2a2c9c72f00b10e2e2cc8593075a0e2a391c723008d28562ef863294270bbc508c1a314051c261a7833706fd1c1e38487068fcf1fac38cc7190fb2199a38bc7170fcd263634a843513191e263f08788941f10bc25a49878cb21bec50789630baa261a507c6590d721adc27c89b68e3719cc35287e50e361fbc48d4a0d854a0c7a4dcc40f1371282e13281a30379258e164896294130f0c1df856a89fb10d421684fc940f17f4502c1a50af1280e132825093ff27fc500c4f30bb21ad24ffc5cd0d6a1adc27a896293c30d944f049fd878a0d324fdc5fd0c6d27e64fc85d90bb624ac02782c90d7127e635a86b7058e24aa4fbc46506f611aa4fac15302be0c6a495c4eb125527ce17886010db927c617786870db527be247856093db0d742bb49eb845218e238bc7170fae198a2ebc1370792175a4f4c229062d08260d081bd041215e24a9c2c512a5279e1a3890e93cb065c0df490f8cbe243a4f1c7f51342198a3c3c7c90f0d27862fd857693bf16b42b549dd833215fa4edc5f90af1)) (q (ReplayFast.packedGroup 6 0x1a1c5ec43078cb60b14183842897bb09c418b4bdb82660c6a5ecc68d05fd2f5e09b817a885304cc11c43cf879e10a25eac17d03352f4e285854c87af116c1eb845897a3275c2224b858d2e181c5c24bcf8c061b625e6c51314412f2e313855e9793033c12c4bc5884e2f125e3c3f106fd2f162898458978710243174bc18cfa144c36546e38d0e1b8c36d4bbf884e140c22c4bbd8cc208ea5ddc4cf14452ee632386da976f107c22d4bb589622ece1f785a282d705ac0a2c145028e1b2a069c06701a52ec633a86a4975f05c42ad4921867224825d6c4c70cee1a925d5c421098e110a5a4cb4900312ea605d824686a7146c1a98456974f178452c4ba58d96267c28f4ba38d1a1ae25d0c70112bd2e7e2f5872c81670b7c0598246973b199c514ca2908b52e6e217845293d31bec4f44b998c9e2e5e37b8988905b135c350400984fe19ba003c271046900164168005000e002432f8774972b192c36b4b93817611625c8c75d04912e3e389876f05550c46188823c96a719e45a94b8d8dda26225c5c72b0fa92af633f82db15792e26094812514392e1e23e8464842f088410b420185ba08043644b8583a616925c1c17906392e060b1815d053d2dfe17486ed0db52df60f8823696bb11b45ae4b7b8b92171c02742cb85960b340274b798b7a18ba0f3c29d03ce0a8a4e3c65f138d21be0cb85c90b8e08dc11d8139009d1f36437800d00161f325bbc6490c8e12d425d813d0776013a5bac53f0c1a1b7a5b9c3d70853053c48b41ff848e07fc124435188520d4422d438180760e025b8c00d001e00c25b7c5f10af12db61a5856a804302240104b6b844e18d25b4c65d0e6d2d9e26484cb15fd2d963f2879f093d2d8e0bc855c96c30f740544737885e136c227451f8e6e147a5afc32f07ca0d9a5abc4f50d710b6633f82d90b9b17a436440258bb21732011c65716ae171401180250ae52d76216844e96b719242314b59805a00a422d478d808e1e325abc68912960b243f84b558902136c2178b2e923311d448c4b53969e2d4439184d30b6e1a825a8c4d505521a925a7c2a70b721a8a5a6c79b0f262c6406e8a1c96970d2432e856a96931c7c3934b47885a11bc2264b4588e6113a3b9c6890ee52d0e24889ce968310b42178a6e967f10a422b499180ea264259ec41f08ad0ca6194833e86ab0ce41aa4b37966e12c259dc5bd0ad52ce621e864c898b131459c4af18a9e15340a1816907f62bc2091c3fd145a048c2a84b3981ea128259bc15d09711d360b487290e992cd60d4857e8947128c1c385a2966704b4045802096170dcc58583748ee7195c3b94b318b8a15ca582c22b16092abe36582d905b61a94350854d163a0a9c1d8859290bb0edc209414990ba002c007800d0ee903f62678aae810b052404280fc8f9700343e543d18e4a0f4448b43f587ea15421e8c50f163a0f442698af30aa12cbe32e834908992cb61a2844c9337146c4cd43d987b2115a58ec50f16392cae44d85e111392ca634586b90d6e176c4954b2786be15fa592c50b16312c8e47985e111e12c36328857706c624a219dc72d122e1cc43878723161a0cea590c18503ad2c7e20f88e4934711f44d14423834e0d9458a433b88460cec2204b1d87a2153258dc4230aca1cca58cc41f08b12c5e0ab831a962b003c005803296270f9c39f4b118be215da587c5e106ad252e32b894a961b13442668724884b108c212870695ef196457b4b0b86460d52215c56508561e924f2c9e50cc92c265048412818f031c12949d593aa1f52583c9490d8d2c1616b824696070fb41b34b0187be104a57fc2db05b2164a57ec0f912412bee03a80710aa12bde3448af709f213dc2e58af992c61ada001c03700061dea53aca7501f52bde34486b50d720b242e54777806e1ddc57ac77d067d2bce0b48af18e261d32577c02d07a60cfc001878295db225c281889495cf12fc50e4a758e8e245a537ca6f14ea239c28988da94eb141c28588d894df23e4472850311dd09161158244947b23d426188ea943714fc2a0800e93ff0f841f5838293b307544df499187f60fdc2c9493d8cc2029c161823888bb02dc22e487d91f2130c477485582ae05ea428c20f0426061a426c1a50afd212656485a2908b19e433a88bc9083058406b483b90fe20a443e48378cee19d44744833905222bc51088ac905b008c537482985ae1b2a412c0670a8d208603280610a8d207633c867311852066218864c901b202440686a0902b114409d844c90230334129480d9132130c44b48098cee19e445c41e383c61692403c035006615fa401c5a303d216aa400c6fb14351ffe330893c8ff7197451e47f18dfa27fa3f4c69913b1005e40a80168fb720243f447d3900e1f6a3e8c8010fa51f3e40e87d08f9b20343e747cb90321f323dfc8210f951ede40887be8f53200c3db47758ffe1ea2036c7fb0ee900be1718990803f007c017403d803e00f200cc06f003100e603780388033009c00c4039804e00e2007c00f00d90036006806c8017002c03640179092005a3f4c83b002d1f6e41b80168fa720b400b47d190a2005a3e7c841002d1f3642680168f97215400b47bf908a005a3dbc833002d1ea641480168eeb209400b406380c6005a030c061002d00d601a8016806700cc00b402f805e005a032c065002d00c60188016808f) (q (ReplayFast.packedGroup 6 0x226432b88a114da1fcc4c187f50f361e4c339885b0ffa22742f8889b0cba1f6444986a1143a288c352841f0b6a16cc09287270e761ed42c1836b08b601fc06f801a8133318c1b688a305a2177c28586cd0ff21ecc3f989830fea1e6c3c9885b0ffa19cc639841f099e115c35084430882153435283b506d618641e6809903c204943c647d98cae228432e8893042a192432384bd098e225c2df8c51096116fe0b18c4a87f3194444f86670cc60fe45a485ad0b7e226422a825b0ca2227c1b688a305a219243238c4f0af215dc3818657114219cc4d9888d04ba08a443d86370fb205e41ef8367063e017c19782a502b612ec35188970fca25545e045bf969216b4328889f06da228c331866707f20b442858577069e317445086590b7e224c44d841f0cf6273262ec34f06da228c5548c729693194444f86630cce0fe436a8b4911320fc462785790aee08441ef814905da056c1b688a30a161924323888d17de0b9c37d888f114220a43fc87b317a6308425e8c5c96931c0c5f746d58c5e0c2c31943f984b60db44518651113e192444e85810af215dc6378891033e017c32e865713660d643ba815f02b6055444988a1111a024420f825d012621ec01d80ef091e226428584cf0c2a110a1b6c36d0daa313a1b6c65705de223463887d50eba1f743c387d71306191c63686d70ca2227c634889d11420b4437982f305d20bc444c8149111e2d446378b4f07f209742bb834f06ba22441fe885b0ffa0db21fcc22b18de216c3fe8245033215fc1a7836506ba2254448893907fa0db61b68b4906e50db61fc836d067a31ce32e889298df1944637889e98e331b4634889d0ca2227c17982f10292198c637c5810aee0d744484c6d842a0bcc306814898d705e42b04c698bf2191c52d4c678bfe1b5a632c2f305e20522631c65711413186295852f0291032e065806098bf057c0484c5d896a225a42ec3dd10b9316e16b822b0499316605f8060946f19cc51b4b4d969a153a62bc19f0375315632480cb021a0242629c1a90af131461f484b502b60522627c1630af215dc626c3eb00bd24c602d81110212043c323839f07320e840a4804f0eea07444988a7f042a21440f7829a9263016c1d0839902120444027893100c5312e29281489893223c115888c988f0eec1d24c4586be2d6a621c5030a99310602484fe987f023c08948e780b6002c5b840fd81fa233426388e6987b30ec25d84b102620f0427f4c3b87ba0edc20a4c39818a119261ac2fb186930de29f86090dad30d630586d89867016c006800f00161f3a618c15f052930be01d81be985b084c02ec05b00b92fc6019803104b12db632e8b6c87a319cc1e84af195f62bc2530c67514c120ce33f8832871f0e3c5f8474d80e21d32586c9ab16192d4633c8b5096db17445b64b4f8cf22d3a262c68509892bbe1938aee88571a042154c2b8bfa2fa21e7c075079d2dce0168b72905319fc414428d8cfe0a32534c69314d12c861058b2097b3060c5ec4b1593da01da4d3c05b0c1a0ffc02f857c80ef016c005800f001a201a02fc05b134d01760068b1480b7017c02e805b00ee05225d1c2b7174530a632e834908a5309e1158248984b0b5c1224c238dda257a610c5070986153260fc50b1441307632b86b49837143c4cc494d8d0e253260cc4cf0fce298a60bca23182b0cdc487496d832e25b2336c2830cd9304e349864c982307542d2494f886a253a0cec19d04a1303e00880ac92371a1c373891a981b28e43644c0b899e298a554c50b083e133c22b8aa914c50fd628783f498131a3432644cb899613243924c078d2a29720a6c6cb029a116230ac6730f1e25743c989550fae1fac36386630c2a298a602c4d7067a1102601c6970539300617786da87b717a416e8a6c87b30f6c1ec499b939625544cd4bff887a044434c84b497fb1a5c2d14bfb8d42277e19b89de97f30e8425846bf8b02198a35dc6bf0c8e1aea5fbc111054129862d78a608c7b044425c4353939625541a985e70c7a1b1a5fac3670aed2fce07880ef011203625f8c5c70686168c1f6833497df08a43184bcf8d1e2f3a15dc69703aa16a215cc2b90576013a11dc65f047608dc2b6857102720f1c0f9804e926316740f88931137d07e60fc85cc97db1a8435285b705521c8a53ac2b5021204fa253c3c9027a013a08fc4a7093e052c08f8a7497d71a3435c86b5057e26da5f4c1a10af12f9e17986da97cb1b9c343860f10c30bc436c47d190c20034005800f0fa127ae37d89ea97c71044381856296ef15e42bb8359034e00d259fc04710b31ef42dd406d90b20034007800b00d90fee1fd84cd17a50c8e1918b3e800b00145bb42cb800a0b2a5b8c00516e10096002802496f700145bd4af7800a2bda437c00510dd2be60028af8965300145944423800a108a58ac0051629276600289d880c700140314821800a2082424c005109101860028060806300140184065800a0192019c005006500d6002803480f3001403c4801800a2002539c00514e51f8600287e094e3001453849bf800a26fa564c005159126de00289b6930f00144c349f9800a27e23f8c0050fe1258e002896292570014495493b800a24ea027c005009d24ce00289328b9700142e54be1827a04c414f4bdf8cfa144c3634807800a201a5ecc1e503ad254e13889528853) (ReplayFast.packedGroup 6 0x10b4253857d086215e41f6836708661f6c5bdc64916e30d245adc18b0ae1129e21684330862067c3ed4297852e075a02dc05b094d2d2602d8bea8477016c11d400580b60012165c05b0595009602d8024965f016c5bd4af780b62bda011c05b004521be02d886e95f3016c57c4b2980b62ca2211c05b0845276602d89d89093016c424400d80b60032005c05b0015003e02d800e9437016c50d480180b62002539c05b14e51f8602d87e094e3016c53849bf80b626fa564c05b159126de02d89b6930f016c4c349f980b627e23f8c05b0fe1258e02d89629257016c49547ff80b61ffa1ffc05b07fd24ee02d893a807b016c01e429580b60a52027c05b009d24ce02d89328b97016c2e54b2783c22e3a569c41f1716199a567c5fb06ba15ea4f9c8ed178224324e6c05b09ce138c0274451885a11cc22847cb80b6003c3e549958d2a168a49fc05b14e61772498c05b032e08ea068c43901a121664b08bc08573016c15c47d98cae1a2456947b580b6172c2d2478d8c4a2f2a3bcc05b04aa15f461885788eeb0fa404cc4350976253c258813101311b5604480d08d63058c567461980b613b4278804e8b7f16fc486867711dd16fe339867d11d9035606a816483af08340eb458380b60d24597856b0ae220541e481f1009d0fe61f2832f07450db600a839d03b1084602d8399009e138408184b4819b033412c40e78c1e1b7a04cc159187d01fe32b809900fe1f544aa87d713060db445182d10c92191c45086730d96140407385ad14c612f4108836507ca22542588bc1112d08461b688a305a201fc3ea89551142265453640e786da228c03f87d512aa0b4445086730d96140453685df01320f2c3eb898312ba216c3fe88270c8e039c44d85a3073e0f9444b8bc10a0e146444a889916b611d423684791122224c43d84210d662eb41088bab012e30140f08917008e17a442c40e786da228c168807f0faa25544508a6d0bc222742ef80990aee27841ae836107be27cc185862e8133195c04c861881bf16bc44d409986da228c04c807f0faa25541688657114219cc3658507112e140453685df0cba0fe42d680e7112a152406f86490c8e057c0ad846b097612d419783bb09fe0e9420d813b0b4a31543ba81830add0fe604c865d112601fc3eb898306da228c6058c62813301fc3ea89550fae260c1b688a305a2226404c88970b06195c4508a6d14c6177c25e83f88b07195c2d6836d114601fc3ea895505a2228433986cb0a0229b42ef865d0132225c44c80df0c92191c30c815f02b6160c25a846b0b7e225230cc36d11460b4403f87d512aa228453685df0c31160e02d86490c8e019c0ad84bb096a0cbc270841b09ba0e94027856f0b4a073c5ec40999132037c448865d112601fc3ea89550fae260c4ae836d11460b4442d87fd104e19f45e08421133e1b2436588950a321ac404c847910f61b5432b88a117562eb46028211012e078448b80470b051b561b688a300fe197444987d71306318c359c4c714c51ac61b688a300fe1f544aa82d10cfa1b2c28c899f0cba224c06f88910fae260c4ae885b0ffa209c0fb891718c6084621084c717562eb46028a6303c2049439240df8cba037c44a821101ce226403f87d512aa0db445182d11782225c2df83f987f2056c30cc05f0af10fe6324864707f212d22dfc05b112601fc3ea895506da228c1688bc1112e1f5c4c1895d10b61ff441384bd09c2137c26e8a23009e22840ed867314da298c4cf86cb0d4a0ed428e8b890e46011c39685838f7a17a42f685ba87f301fc3ea895506da228c16886470a0216fc365820d0ce619fc33d88a1111e226c15086b314fd0846073889900fe1f544aa836d11460b445e088970c92191c2ef821514da05242df88a102b6137c25a40e780fe1f544aa836d11460b445e088970c8e142c4d886cd0ce619fc33d85df1142223c44d80e7042229fc2d586b312620a82108c6490c8e083414b893f0291039e02d86470d6224ac0e785a481bf037c324814902c6057c1af846a81bf08541088b26813319240a48c6102be119203fc05b0ca2227c1b688a305a21924331866700fe225404c889907f2177c10a80df113a1604448865d0cae0d7c44988a10afa29b426781a30fe622344c1825d148221ec44d89a30c0a057c0608b7081bf0fe410a807f112a194444f866701be27840a440df84b6194444f864902c6057c0ad846508d6160c43d83630aea08a40de81b901ce062c06f458384ba0bb444643f980b6026444c807f112a194444f836d1146199c32486471356313c2bc8577112226cc108836506c61afc4468149113a09740cf815f02b6197432b887b0eea224c45080910126026c3f086d507e2104c1e084b5112e30843c88baa813301fc44a8651113e198c3338649013222741fc89e1189e15e44d9805f111a057c12e846508f221ea1fcc099113a0854630825b0ca2227c32485fb0292057c232846b08f215d443d82550643097444640998ca2227c2c08891135611d410a8c61188901fe328889f06da228c331866705a2216c3fe864907f2177c10a80991132195c450867314da1fd43f98793130601fc2c0865d0fb2224c3508a1d14461a9452085ad0b6e16e40498337024a226c393856f0c0a1de40c58149006e057c0ad832101bf02443ba407f86da228c16885df0132)))) (q (q (ReplayFast.packedGroup 6 0x33fe2e28cfd8cae15b24cac5bd132933ee2e28b438ad62d0c2b64cf9887624a25e3c34f178d33de44c887b111a02dc5924cf58c722b742094cf3877a15aa11dc191047533c61e2856a96870cb4337cc7917b216a2096c283168502ae140866e8117022c09680aa99df2a640744c8d801a3232676c3b70151191639a864499d7060401944b780d2012c26e8391096d33a60f581ef0635339e2ec84e918393396097804e99bf070466f4ce38de62f9a670cb2f0b3a138408184b28eeb1a441f6877499bf03cc1484803873e200a077c15502be03ba634c39918d1337617882f31865336e1128314924b10f44924cd9877612ea662c1770abd32ce13e831c97ef0e8465946618cc2012466246d1818200c214bc6910da20a5c25d4923839e2fdc49187be973732845cd4bf7839e2fda39bc0a50e6d061e0ea818697e316dc2698a6282a30adc17281510539109637d86bb063e05cc4db4233884a08cc3834b1782c62c5a50fc20d053912de2588a1f096d229e20f88a68f9b003c3e6481197160b9418d419d84ca06744088bf099af01d4038855299932e2c6644cd585a208a4138870305860c5a669c70312dd334613e8179063d333e1cc82ba98bf249462f800a85970b2c35c4ccd8d2a0aec5458ccb87322e2a3e5c2e505ce1f2a0c6c1cd0319332634a829d053604240e7804e93df13645c486a48fef1c0c0bc89ee8df31be435d47bb8f761fda663c4d909ae1c8a662c42f014e33120f4c2b303d20a6a633c53b18cd18d62ff8634993b327460e49d393a61b22662c9cd08a50e5621d84b5096204241ca804e924b044449281e7053a12ec4e68c99027a0eec27f400583ce001414e47cb80161f2a661c43b087a01825f0cbe109fd32162fb81d314fd2a866428aa09933137464c4995873e17d44ca4cb985ca32e21cdc39b001d31060268c4096d72dac0274cc18876003c08784ba857323341fe88c484f70ae413d4cbf97160a7a3c8c791144532f629d853d17d6003a65dc5250a52003a65cc223063532de34a8cb2996b1a5463c4cb388762cdc0fa8c79001d32c63748a68995f043c151406380c601940308c9295c71c0c5714cad83aa0a8a256c4ad0545209603588249497292c4714ac5920a133c479427b847a08dc13d80aa8dd71a443758ac4995716bc30e4833906632ac45e40df81be22724bac43512e92c7e58f88d69957288445f41f58d2a07d2654c0a5089d2ed60528c4e83eb0e7c5da41cb8396087c0fa4bb38d2a0e7c5d94ca78d2a0e7c29284b083bf18840ef861a97b721446444bd182722f6a525c8db099e23220a8c317063609f40a8412797a2049c525484d80ee21344034089811200c263cc5a3041e16a2086c10d00c1064e0c98c78994b0fa439f4ca3987e29fa650c4b1097205740894c9f839e16a264ec92b057a2ca264dc41f14953266270804e992f2274520889a992b01a464a40078586001a4fcc6910dce27e2635c6f318d5081e10a8206992b01ac17f463d8d3210f431e4c938c2201da595cb2b11450cb61dc832d06993246161823c991f0cac1b34c8d8016005a645c43b087a0192461c8c30cfe19ec45e48c391861a0c48041138116044a422c84511821a0c47f4c7391a62424470841f18e5322621d843d00c506360c681f4990f117c1b342f785ee0be40064c7b98ee31ea642c215041a169263dcc7b121912ce259864b096d044e096811297a32f443314c83883e2252640c8d1083e237a63fc68b12c61af263ec8b7083e22d263dc6730cf623fa63cc661046d31de3398675120131ce48188fd11a631cc47a49e393c61b2a63ac2b70d7931ce2678a6098e32264450889f113a226c4498891099e1c5a634c3c9132931860af81590545023e0ac808f01b12fe6025804d059d2d5e34a843b17f1249621e892485a70b4c16a8916800f065c00347f18dfa2d5c3f84c31801a31824f7c41113dd2bf6213850308ad12062408582846708cc39542598c06096250dc18b1251108e0cb892885fb183c5f442598d1e1b7a07ac0f515f906a636e82fd04b2286c21140cd83520964066846110992f263a280fa929b30c44a6424f8346250a061c0c3049d0bf60678c4a819b0bf412c80cd189631a401842fd85fa2f22637cc2d0af931b63ef87b30aa131a61b1857e98c70994508c1a30ef31de45084207840e18d2630c00b001e1efa62ec3ef02c608540064a1b8a82033c17e806714f615d450d846b0872018253ec5f90de21b72131c26314f9315600580348fb7003c005800d0fb5108e0d4842308d52a1e3488a8698a3013c1a5844c8267012c09980a90ab5313e2428619089d312e306860f11cd286e50d843708d530261ad8468973f243c45142118a5208422c1c65d0b052e5613f83170632089409b804e96cf17b45cf4b0385e61b62514c41f1452198a4cfc4c709490b0e16182c1009d260632585ab10062c8245cc6870dca2b0228cc6830d0222e228bc64f1811120e2418980899715e4581857c85b71a143eb87d51306255416c84cb05b6179c28b86c685b70b6c5a7868516ce1cb45f644cb8faa255416c87d713062d3c34286cb133e1464396891709962fb2561c6f10c962e5430085ff001a0bcc5614c3f83a20032618c6b9059200925cac64b172a1b640b1853105e200325f5c60f0db12f2e324856c97170ad4159804e894f) (ReplayFast.packedGroup 6 0x14f4007445f89160a0a1b0c42f1942113a1a1c6910a7626b217ac6ed0d2214f45f3426d8c0e2fa2075c3671a4d01b60d1826d0ef1018e45b8c7d114a289c43f401f8c0e16aa00bc6990012005c29e8b7e802f002400b86e91962319c2fc8076802f002434c86ed05d2344c5bf8a1717d61bac65e8bcf0a0214dc29d8c4b0fb60bd43e687d3001a002c00b801f0f6e30cc20f84cf14821fac3f687930f361ecc50e8a27145a153c049806d0f52059c24880ea806b18341b085768013018c0048529006a14e4555420f80ce0d0a0c2ca070019002601a86ff00c6145c69381850a8e117c00441858a2e0614006820e830b17f411189fb155a155c408403580c600d40878163030a32b46618185095b194451a42518ce628e4363418580c600d40b1810f00ce1a641a1806700d218440c2403580c612b452f843b087a10d401a882105f6151a01ac525034e349c1288525006a083a256c0630d32145c64981a7041612b452f45919152229c22b451787d60fbc2bb43439a160a8a01ac6990c0e074c2d589c1074200d2107c5291976002c637420b8416083c2bc406380c6297c324870113110c3e1bb855a85031a64088828117fd01962ba863280c7018c032819f07d90bee1cf86050d5501960318d2500c6322c17d8699096212ec62081090222013c032834306c20cd217dcc8b0a2d0a0666c87e880c7018c13dc2e7034d09a621d843d18dd069e693805f052a15e20c7ca1f05f5035610a861081a719ec2c887bb14b1018e34c806301a610d44f0818f140e1934006810f0009034e03180d3124a03542fd83ed0aee0d840cf806481ab034c49286990dfe063c503800d021e001414e82690cd60a0418780d4831f1bfc0698925031e31bc21d81a718822d24693800f06b2088c2fe807c834f1a6425884b5021e349c1978034831f249434c8d07109a17c45648077100e0424644896881a7193c37a406380c610d452f40638d322e64492806301a601ac620865107da063c660856d0ad606041e281d917c1063e30289d90aee0d8440340d380c62e6462089250d32034c66086510ada15ac109832b078a00d45c58aba81a72e6442685c71991018e34c8bff01a629ec1cd80630d320e6c5ff865107da34946758a9319f215c41a38b8a81a7297c21d8bff034e018c5bb86490d3233cc13d83330426061409680d302120d3c2ef861117b6083c0c7829b009e0a941a3889d0ad616b44518aa9195e232446688d5143227445584caf91422ac43f5879b19ee2252554caa9119d069e52f8b7717fe341c128843b034d297e34c8a5e955323c446e8aa911fd31be01980350af92dde32786f717452c8e007800d19390e6e035806908760e6c2584a7b97fe18145ab89d900c921364928d07170a003c137c00d034f00d40d342138afa15dc109861084a32764303800c834f31bc42641a5964623e20c2c6990af206940c28caf00ed034e5bb81a714f60944308826f01a5349e2be8c2d0aed09ee13d819100c533ce1b38cf3125134961f483e50aed33e634c8bff096210ec6758cf887db15e41f6857c99e733ac2be433389660ccc1dc8cf293831a644e04d238d32287a690c41f144d2a9655287e09a3f19cc36589d1154530363398c0c990b16f4642421f843e204268ec1cf165e16a21dec1f10ad60ef402748a7914e22a24e9c67313a507c62b881f10ad5341e683810f124a32b40304d0780ce01a468342838506273a68ac2e90db5210e11182eb1a29203e10985aa8b27203c42188710b2533061e485dc993b00d4018846a928f09fc4a34b498d3201a4033810f00c233040ec83bb197d287e50f82a08deb1bd464e8b4909d626da067c0cf11cd272614189c8815f04ec0574c478976311c25a4d1b832a15ba68cc4eb1256009468bc1950ad907be0f78aa09a2b0c7418b813502f528ae51586c89a270ba4376864f056e2e8c2748b949a230e7c64584b89a1f177c5f74935845e1c3a3dfc41f1269195602587be84f719542b68571078e09ec3dfc0490bb918f631e87be9a1b09e449847d186460cfa17ac05d11ce0bd43e842978b56322c14b4d0b83ce0762684c2f90db5327634c8c9c8cdb12443364d078742330233cc6790cfe24325fdc4cf12ba260c5fd8bba9a0b1fd43cd8b249a071c0c11185bd0bee18c2555c6ff04fe08a456f854702c62aaa03ec63700fa18c23e9c00b001e00343e94d018786105265bc68b0fe1317e1128195185d30d61a3804e8f93123c20887c8937710344dd4bed969e2fb217dc69918bd05463468150819b0bec06643958d320e52492c6991249267e210899e81331a4404c4afb874232da500c68f18691fc632b86fd0fe228044b140ab892202aa557cafb155d2fb633c8bec98bf044462f41518442054263ac68d18e924b6349892c86a7146c1a940cd8c1e0332099c13b02652be632b8af899c314a46704a0385da280a550c6971541330634c8cc0997b1a4465e4a1b802a286a4cfc677133d084634a8210988712fc62140998a6e0262437c65f10dd1cde242873690071a544014ce38a66338a002c6470009327e34b8c9e98cf1a4463347f18cae1fc249fc3c9127d30de3478c368f6b1a243da4ce78d16339a545c697151532b634b8cac93f3195c4fc4c8787d6321a1b6c06b06d9008e37e80229653195c594405b83e6016a617c27d185d)) (q (ReplayFast.packedGroup 6 0xdfc199808b063e057c09c80e8866718a42bb40bf84fa026c05f4065809610341a387e100ca0dfa188c543000a151a17ec53f08c50bee0b98ad8853f0bdc14f844285ef108420f88d885eb279c00342d593ce0b0a147c4bf0a060a3a15cc6f112dd0a7e07e84bf11d90a5e0358067044206f402f8314817f02fc0b78a948527194c241428f8fae1f543ef895d13961ecc5118afd0a9a0cdc5e3400b88ca0314005428184fe273a139c277114108ee138893083c7097433341498b86078c318400f801e3232073c8e700ba0522002c0e706861a44002852701ce1b6c67181a6832316cc2da872682b316dc41640eb8c1e1b5a073c6f30009022e0b78cb2800b1a4417e80050116180c37686d681171a44002865114ae022c00280e702b20bd458a83ff1a4d022e34882fd000a0a4c0ac86f5000a194407380eb011610ec21e8cf281171bd4002808b0ca21cfc17e8691096212ec6208cc1020633c402741598dda0d0a075c00f01d5022e00282fd0d221b8452786db135a180c045815b0c9e2ca4673833300b62be2045c08b000a0bf434886e1135a349a045c00505fa293c30186910dc226b436d864f07fe08ec0ad866907ca10ec1b3837903e224ac199400581160bf40ac8191000a1dd42bb4191800a022c34882e916e905660028365011502660628b86800b0bf4073808b000a10d400582f304b10016045843505fa1bd434880e7001608ec0c88a7d187a2a1c0028273013225d42318ca5018a056424d84b5188233042be837f035a15ba139c2fd0116039c21a800b0476064437a869114fa0d7c52a8c70847710d4348815f02b60f944a7419185fa1a44493400b80162c8a002c08b086a039c17e82810476001404582fd01ce10d4140823b150e1bd43488191021e311c25a801518822d2211dc2f905ee003c64e400585fa039c0458a870322043c00286910db610d425a86ad0976329462383950d5e0a7c0f285728323239c1ff894e8117022c0c8823b073e1824348880304df16ac59085788477022c07382fd0475098e5a78cc717d908ee12c86030f5107fe63484fe83230bf404580e70d22096430182f90dae01dc1cf82fb10060a5a045c6f505fa1a444fc808b0ef231cc19b890f113d022e509808b05721a4417e87790dea27e40c8884504c608ec45788df158a320443988f311f622fc423881303fe097413b888483ff08ac3338ad30fae1f542b2856713061d744e58bb10d422d4424582a70b6607fa11dc6f513f20ae404582630d220bf43bc826f11ba229c32f87eb13421cfc333825b047609a44e384b118823302137c9f90572022c0c8826304de211432f827305aa0a3c45642d584ba0a3c13b8882851f107c267855684e7199c5fd87d684df2114405883f10da236c45d88ab11e227ec2d7822b083e199c5698ad70fae1f542b2856705520a9c4c1875d1396290426b81ff05aa2ea2131c69105fa1de444c84cf192e1fac3c9879b1342199c44a889d01ce0bf435f889104de098c306823c84df096c267841f1776287419b809306421a443bc86f502de00ec54a80b108b60d3c489837f04d230f2131c53b1629064604582b905fa27e4073892d0c1a064415889890479064644a869105fa0ba43bc80e71132226c267841f113a298419b8191021e08f6007826e83230014188856b03e23302045c9f901160bbc13188a081170ae44fc88e30d220bf43bc890511fe23dc07388b111421f4c42288c107ae12f426684d10736177c3068c3313f6050432f822b083e213c40d88770dea1a443338ad30fae1f542b285670eca1ee43ae89cb03fe070c2d883b3070e2cdc259843b087a03cc3e7828f03220a9411b823d04e6022a1cdc3d7097a1bd44fc869105fa228432f80e70dbe0bcc66e8b150736108a1ebc9f90572238c45089fb0cce1f5c4ae8c1683ff1c9c391870f07ae02e40ff47d385fa039c49682b10c1a26246194311800a0cca15cc9f90dea2354467869105fa1de446885af119a219c40280e71126270445a831100d218345038b1509a6135415c88c50b02198c3eb87dd13061f1c5a7861b0c46179438643118dea2354467869105fa1de446880e70fa60bcc36d865f140e12f439f8333166e09a411d819104e6022c1884a078b5e19d435087eb1342199c4fdc25b1261270617e80e70dea24b4158860d0fa62626348810f05f20a722abcc1514c114f60168029176e20e21ebc72d0e0e02e41eb453b8aae01ec134439592560e52286c93b032a013a245c50d1725039e17e869101cd09862f98b78829309840a442fd85fa14ec29e848b04df002c1374925899e107c3eb87d50fbe26844ae89cb0f6629e450e8b3d16322d642a6854f079a249209ac317063a2e2c16181f3026a0b3a492c14301ba1d32453ca4b1482238a15cc2b911a10f961f284ba90ff1f8468d4321864221ea2cbc19503710f961f2832f188d165613e8ae8876716542cb43af87660ebc2a6484d86b20cd2410c89b113a2ac4450481185e2182c36e48078e5a2d4a3f4c6e715ed1eee2428b628c770fc450a427784ee24c22cac63b0b291ede32e8a9a8f530bcc03b473f9a4a1cfc2b586550779155e034855681cf0bc407347798bf2296a37ac691085e2972375c16f14a51ba65c5829a8cd7323c2be45578d221b7c0ad8c47097614de1978576852717e4149448b8a76) (q (ReplayFast.packedGroup 6 0x24b445d8a9f0b5a07243f587e50fda26844aa87b3113a228c44c8673099e198c4a486c683931a8c55186a70a7607224a4c6170a9924f6152829c926332b462e86aa925b1eac2e288a0917719742178a34831f2cbc08485c7031e2e2c457418f8d2a2cbc08488b30b92171445d892d18de016c09d843d031d24b645d869919160e7c25d81310222013c1c78c6e9257107c4cd4927883e292433347bd82f2123c2ad43c98f7a08f215ec475057907b61e48319062e04dc0f6804e924b1a1c48d83c9158d0f3659e8a230a9e15341918169079a2bd43a549218faa24944aa820291ff08ec44e4129824204a42a748cb9016271a462c0a509ce113a461c4c3118916c6285878f12ba1e4c4aa899b0f5e29e453b82030b6120de0b181a688ff1a3c23f46e18bfa15ea327c31f062e05545eb433f86c615da004c33f000a31ec461800916ed146644d867b11450cfe28c833f0c16193c370460b906e182c47f46e18dc22e8c4fe82e90792232a19fc33f12021a0447749158bd2077a305c68111d91826304860b047923a60cf894289e713cc4b148bd85ae24e2064c09118dd00c606480308a33146445e868511d1244e1f78460922305e4381831e9087019c42141e98792016c0f449058d7e26944e246f98ed21b622e1c4ef0df1129634485c284d70a4413584a492071bf435d447f986e2804533823c850711fc14148fb912a2bb428588f7800a228a479cd05183d14ce3448cfa8143028463745318a6214ca3cec6870fe11da61f783108a6714cc11e426b8f3a1da2061c26b0185132e00a84ca8bef00540088ceb0ad917d62fa85f7047923c61088b3691cf10e432648e58cae2cc246cc5a507d216a2468c60515c910e621c843718dd233e0b1823c919b029409e844e8a83150411e48cb97161bdc5ca48c58a0e28da0f4c29d03d204c402748bf814631ba385c2b70e15201e288880691772d5c5ff8c6e916b1acc48a8baa812b10845d58441180a025c04a8920916710ec4b448af8d2e075415048ad89862d9454848ab8e063312454c43308622dec63748a78a5e2eba442c3631107118c295846188ce1184231487d8c323142437c1530ab5212621c8437122631ba422c52b0a5e349a419c5171a4d20b6138886e90371814303823c841b075c10682e70479204e2bc83ed0c21126e235846506be126a407c16314c9202e0c983c7121d1f6e2f089028f9f08a40dc419384e224f416181928f5316fc3eb87d51306255435089f311c517062de82290b821f6c3e788b30be2242c3198b6f033215dc1a783df082601944d5888b11ca097405b8667173a1f543218b908b8317c4025804d0b8218cc1db87a88fb71c0c40547a98f521f6c2d3480b8be216f45f7480397160b9c18d47db96422dba3e9c179091e16523e7c1a316dd17f62fe85fb0479125e2af855d0822125a3e6c6fd12c60c623e5c06b00d21ef63028b148f531a5c424478392c220a23bac64b18711c9e2fc89aa8e271bbc29686dc852b2c842d54255936606740d18911052a057c12a46f58b16127a35cc68f000a1ae42d285a303ae01341fc46b98d1e00142e385c907f2075c2d54691939a2e6a101c6c704061b2a27ac27d132d0afe3288978804b1a3405f802509ea0afc35c466991662f7c454463d8b8a1a241e2cc1d0ad60f1457c400989ca0022198c4cb066215f2314c5b314c5115e2138513023e115c193838c8c2b12f43b945c38b961af22ddcb1d0b631d342a745758d0e261a2accbc50a262c1a2a3c3490cba07c453945438092073c3da446988ea0d7c23444ed89da2a3229dc8d7099e2432060c0c501820614018446188c205846934537812e110a0cec91106c60672293c9850cc9133602d856c89231974596448397ee18f2211c86b000a21e2023c98312ba19dc2108bad0d4211040f08125076a1c4c023873d0f7a25742108441076a19dc3d085bb0036020c04087a50b16267a206c6931a290f96283867d0d8d0f5e0d58b0c8767071414543a58a6e34945fa439b90fa24321cac8db11c6130c46c43838a1626c44a48b3c85ef2c7c002838305ee23221c1c2f713150de6296855886cf1a64507433f8cf619f447441938326013a197c0b7177d0c2e5188a2c81fb03f447688f7097e235215ec52b181102fe34686b70d6a0af453840bd8ace1e92055c32f1a4a0e9203bcb21101d01860b0831080bb1c543c1841f1632115c05e8001067d00ce62f8c34801f00ec13e82090066122423e848f001d00ce1c180ef06b23152007c00f05e6069a007cc5f053e00ec13e8209001e01dc1738060801f317c14f803b06860c2c055806504fa082406a836706fe0cdc1a3804f006606f4180806112960b9c54f87cb18661f343ed800f1862133c5dd850b0c2900ce02e80bf00650d9e14f827d007615d414a81bd05ce0894030429f93662444176829480c300ec1a1806504fa082413b82ff02de057c0b1815b01d2024c030809b009e0ccc1a3837f069e01fc1a3856b077a2cbc1e484b314de0a7c3f9883311450a7e537895d11462264419829f0fea2324465879b15f90c2e032803b04fa082418581bd185e017407782f30922123c3828195066602fc675834386b20d041bf43338cae013c0128a8080cb00ec13e820904522594617805d032a00ec114827d12ca30bc032816f009e02fc67583590682) (ReplayFast.packedGroup 6 0x254431140a38e0a242c48388f90ec20e6c053834506960d2446385810cc61f743e382bf0bbe160448686630fba1f1c3f181fb0fae260c26984d510f2207c0518c7b0d46077438640a38b02243433187dd0f8e1f8c10c87df0f661f5c4c1842f0cba12f405186950ada16940fa818303ca08340278bd100c6283c28089c502ce29d409f801f15051d86486890b120e23e43b087eb15221a844778c7701221dee4e388a28ec30cdc4d0876106921afc463476193421e4c46b86bf088e231c04982f511451796118872a8bc700541d145578b7e005c00f440b93a21aca1c2c40b068e0e12290c69501222d0a23bc933115d0e8e2d285a907d20e8a1ebcd0d11450afe483872f11f1069613f89b4828f2e840a3827f057e2caa0a3c27f133a051c0d2876105ee1dec4bd8901014e235c2ab890c834b1d843298b8d1196228a0a3c97d0bbe1e0c2bc865108ee26ac22a877b0ec20f5c4bc890110a621e446381a5121a029c46b85e50bc60ff452087ed0f6628b42a981470e521e9c290842114c20cdc5cf47838af21bdc4ce87ef07ad1dee44e876112f6241a3b0c6c11a1a2caa3a7c69314a90f9e3a78a1f096a12e41f3823c8e9f043c4a047378d32005c21786530c99130605b834f148a316a06ec503177e03742a743f38a0a13041f9854c8e1f1a64151466d934611f4336454192ee224a29fc5311a1208f228aca0901510256263809485131f0c5ef40b5884e145405a8458808f131c02340878a06130c3eb87d50fbe260c4e587b30d4a078404341298a7e1502043c7a1084e1164094854f19ae1e942508143010e1c8c1448bc88d4f1bbc3498a690a621b5a315c1710e0618ac2078802830b17f419f80d913c20612348c5fd00be15ea31ac6f10c6919e629c85350479088e38185fd178617f411e82230c6102f611680bc88cf2124233866d88c6031441944138782104a060c36306ca0302330c5fd0c65175e2478be2829b14740a642eb85d60bb411e4591844e013a29dc5310db9146e236836508c513d612d8a10829317c43238b6f02922c82255c1790e0613d224ac9ab06be19244898c44892317f458a448d866e175a241cd0d111d097e1df825e88df146c4cc443d9182007c0028808886f0d2c4b144338b960e6463f44319372195c2e789630ada1aec0ca8a7087db24644748438878f14bc0628468876b136404b89728767199c3eb898309ae249c1da8a62861f14440a2854e808f25740238baa86170f1c2ee42958c960d04426428384561c3c2cc873105a60eca137c64b06be11d44414031806203fc0644111890a113c088809e84bf02a41ef852b148d08fe2378582842319cc557420f800a120a102c0051245075e11588bc83a3042c107419d885e23120b6c437110904462188490815b10c40564105820a31ba07fc0ff18dd042e0858c6e8137026c637409f813e31ba04ec09d18dd03660888c6e811b023463740ad886631ba009c0130159004600880d8825f05a43a7877a8257024c3df4091905a0242053c53b11f1028e006800511f2024432f8b2f0b8a12f429d842f0cc2029c2b487ff089d0246048842f180d024604880a3113d041e14f819c8147003405186510502041c4e18494820f1714002800d050217240c781070b5a028c44c826d047a04ac23d88a11146007c09784cf112504be47d86a10fda1ecc3f289550fd6224c44a8b4d107504ae0d18a02820f1a541cf8605052a0fb2051c0910b8a16f400685ad0145039e13683c88147001444e88a31142227c44c865111260a0c3368c0b099e23ec1858890812300142e285bd001a063c00f8b2f022e16b444e88a31142226444788271126216c60584cf18321fac3f287ed134225543d986630d7e0b6455e8c1b11221cb43b08091014622341ab874d0c2e154a051c23f04bd024612e888d0f96068c1368a0301cd01ee64c869511e101de402898f13ae198a031c10718dd007e33c881d11810036006859d00f6018a006c0630b92063c34a801f04de018c3028ce10019007e0e8801e80c7172464c818f0d2a2cbc031865d085e2d5439b8ca700ee31bc08380a30972259c5b48b5d04221674643823d166a21040484077885e197434a83a1068a1a42031c16d0b9232640c78695165e0c3c637843b16ae0e8465d85010a4612e403b8607025e04ac2bd89b30656243c1a7818f0b921a541d0801f03ae001444f8205147e199c3ea89cb114616443c18a5300c50c3e00285c91932063c34a8b2f087a041c25a8ca70972140429185290b3a08f4246865f1a4e314c187448d8d2a2ce2187c34f112a224c59e88a30f361fd44468829111d072620f89d50ccd05b634a86511672172464c869502da31bc5ab83a11976082c00f416d82da19440c78695165e040c32684af0d4e18144c083ec82db19442e48c99165e072421a84ab09660e7c2ce83a50af215dc502848d030200342b8816d061d12ae34a85290a4a12ac353c23d187e007a0e4c5c919321a5425c8ca704221674502823c831f063c45d8016831f063c0e485290a4a2cbc084823d0b8e2e2c69141c9800a063c28085c70b5a24b445d81c911ea242c4698c0b0ce61f944aa800512161b2c1688cc8839322ec49687ab031e2a7c0e480050a0216b445186730d961fcc4c18c0b1131072659781090d2a0b4449e85bd0f56063c28085c5000a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c57f43c3804e001c1e84397804e1d321bec02713210846013821086e3009c388436f804e16621b3c0270e0d0cae0138007122d0bd601380070e610b2e00380270e590ae601380070e290ac601380070e510166013800700b10a7e00387248523001c391428982c61572143c61916b9092e1588c0280df01bc21e423782de0314076423582c61dd2107c027040629e42dd41cb800e263c0e5420585160a4408e808483972e2459341c98ce624820d3c6f30a5a15720c9c52b0a5e08f20c6cbc504862f02061c1790bad009e01380c31016209a0c4c42d041d061645f80ff027d030e4e38826805716043974027906a00ac3ea875d1396009c083853c80570614425866713f6209a013c027105500a60d189b3053e030c2fe4027804e214c015802918b620bc3d5882681d717dc2be4027904e30540c48839106a03ac002883d0842009c220402d86be11f42334027831220e4013824f10560d7c424878f0eba0d7c0c2884b005600a4336874f104620bc12e8c26804f20d40c4883901d6001441e8421030a212c013802d1062305422087950f0e0dc42c08847032e197c2fc80430aed03ae002883d097a12fc263883f109e14b437288b90d0e196c35a80eb135e0b2c11e83c302aa157a0c4c005107a20d422a853d0f3225744138c15144612f4263891b109d06166868826818f099c17780c68307195c31e418186be26ac24a857d06fa15c40c083e308721182071c22d126901d625082870d9501ce23c8c6a80e309a403180c880df202434288ec80ab23ec44c405383aa073c0858101072e013a028c07d07be18da021c571065624a2003c00710ea343442d40078392001c42d403f887200361af866c800f16b40e5800710e60814039806f00e201d433380a70fbe16043a1886501c6024c17a4007807e1c0c0218879000e17e45f74007807e1c0c0218879000e219c2828229137200340cc8c6310be08142e987610c32215c0d38869030602dc3a0875d0496335442d4043807e001c4338703045226e40218877040a19cc02885ad0fc205dc56b82a519a6216a028c703045200340cc8c6310be08145f78add0c72177c616862b10c608ac16b8a2a8087173c4b185c2800f0814333800d0332318c42f82050faa1d740038c2510c61eac42d4007807e1c0c11489b90fae257443c84230f3a21dc5d58093000e216a01fc86d00861bc437d887910ee014c433803f10d200340cc8c6310be081403880750cce08dc3ea87df0a02141c3ae87b310d6154c25e8c2510c60d9c0878184808708a4436804310ee014402988670326216a029c205099e063433340518ba218e41df856f032e216a021c5cf0cae27ac504800d04522b745f78c2d13d621b467a89630d6e27d458b803f0c9627dc4344041845210c2006c00d10ca081403780750cce1f743c3857d069e0dbc60a885a801b0034436894310d200fe11a8236801b01cc02a805300a2010c01f8075008211a443985790bbe06240348067001a164c30882b90fba1f1c30f85ad0b5e21dc34386e50cae0f12006c46910e615e42ef807300ea180c43c894310d2072400685ad10d60a2430f41c9938e216a0c4c579031221c430383c8831311a443985790bbe081403980750afa250c1a783ff10d221e428d861f0b5a16bc5a5887710ce32dc0c481c88a37081438c87c48a0717f42bc4469808201540218053007e01445b7859313b621e433d820500de01c42bc85df0772215c33387d50fbe25543a186c7030603842808869016211a225bc6930dde1a9c53485ff0a7d0ee6567806483d307a435b42c1820a013a15cc2050ccd060e631885f040a01bc038818284ef277c2204237840a01c403a8c6d0ccd08d6281850b0845083e295851a80f31bc432d82c50d0e01e415c420598c6217c12e885b039709dc42b418d8fbe1ecc66b41898a2621aa0c1c0b701c1044e2de85f1021a2cec32385a4821b17c453f85a707720fe458840a183f2086a03dc8a3032e0afc048807b04d207d41388afb0d2a1a741eb8113014604346188cb507320b0c11a81cb0142013a089c3d70b8101ee04882bf03061a741eb85c103120f5c051807b0226081203dc189031a0b045e5807a831b062413882370c9201ec112818c840b328c4288c3082271a541cf8ca70a4a12cc32484b7022619bc648410d821a14a425a41838122081466682bb03060b9c1cf8c30840b1a5434e83d7040a1e0c05142058d2a0814134878d1932036410787a799960f9a102c2b304091e361d08afb193e32623c1c2bf132a32141078c3107320b9c664477b81222d2a3bbc225009d083e15d820e8ec319743f085d3176913c6278865d12751c4e0bc891108122b7431b8adf00b61e32311c52d0de6204431146d78d1e1bcc30183f68c471a3c3798c370a77338c11e437997d214ea0d3c6ef034e11b431383788a0b2b0c05644cd985608f20d3c6ef0e2611b44bb837902be10240d343f78db21b5c178853087a70fac2bb43ab8a2e20da1cdc6fd15ed0c96192849f167a0eac1e98776866b2ad435042bf91ee0afc686800512160cd425e890d0cce1f5c4c189c7000a16b40488c7b0d410cd600288a3032e197c12d82370cbe133215fc6571a3108361b1833483f70fdc282854c83cb1b44064418385ca32d41cc8cc88147028c2d6877a8147028c5cf40a78cc6) (ReplayFast.packedGroup 6 0x84597840b0b7a17141a488a90b06121c240865d0ae2035438280fe820b2d2c01085bd11520d24426859d074503fe1fb88bf0b8204dc0d940d5804222a43db4031804222a45a5865d1366166c326402187ee0d2448788a90b0612242438481047e19740f88b4b0b5a00c449f85c11666008408288bf0112304c1de833318f619b405180d512d603fc15288a10d461f944aa86c70b760c8456b40ff83b20a6206ac8a90b06121c1a4890f0cba07c45a58031127e17041fb8105117e0ccc01083bd0b62120460980a3047e1224599866d18f616b416886cb0fea1fcc4d0898302f603544d988a10d4203fc51e417b915208fc2c184870cba00840828c13090200c41a481f1169624fc2e083f7117e0ccc05183bd0912243c599866d05a21c1402785710b5a01a454e817b036e06d44508a0d1a3d04161a4865d006215c41ac83dd035a15f2010cb4b0cba0d240f88031127e17041fb88a9020a0b3c0108105075622a42c184890692243c5a5865d03e200c449f85c116660ef419984b30d361b4c219cbe905e62c521d1c65d069215c41ac83dd035a15ea010c105169619741a481f1006224fc2e083f711520084167c04b0caa22fc345843310990086454858309120d244878b4b0cba07c4018893f0b822ccc2438481047e15c42d683bd06660084167896b08a200141d188a108f61fac406447b8f362684238832111c223ac47a832f110d11c6333889e83670c640d9831a88a31a6c38284b3104a215440981ab063110de25e84e714de1ea40f186a10fca255436588a2806300c4082c8a914b903fe190866680632d2c3f0840b1152160c1a485cf16da0fdc244823f0cba07c40ec8c2b0922041421b8359117e03fc01885c10192139c420815f14fa1a6a21bc65d069215c45a585770afa189c56d41058d3210cc42688bf020a03240af8298886734941d3440b8272016c2e041d9841607621eec8a909020d245a58343109a0f7468043f78cba2dc21eac18b18ad0ec62f8863285ab0584437420f93420b5410743a3919622321cec39d0de60fda1cec60d0c1e14ea043c7d70f42260c34084c315221bd4043439b8de201462fc805086e3130c51742118ce61ec43f587f514f2153435086a504220ec421141e3921222c40f1888886c31be4600430f95be08f20d3c47902f2069a180c2f105e608f4180805b0c69089e1138802861701643ad42fb84fa2b8216ac7df0f661f544aa830e850308a46684277862a18b418c414b8e0608a45528bee825b134c314411b8d2e347207ec40b178103ee00986d0802f2e8400b40cd80360dc439e408182ce03b200bcc23002d01d60668128802f01b43288947087e04b417d807501fa02040a3801709060f5c2678d0d192e1f944aa83571119020600b86510a4101d603a87f50f261fcc21082fb099e110426783d71306298c2d6848c80eb0bec03a84210ca2133c13b83d70a0e1a7421f855704061b1c3658421099e2a4445687e507aa1e7c250814b06561d1c08e88290886020408d80fa823b3434446407587ae141c210869d087e155c267878f0f261e7c3f58a630d4a0784250811d0b5a127c1d683870d961b1c10180750296177c2c483d509062ff42c9412d825a194417d869d087e155c140827f08f6073418582d512e10c2e43d8895111a2fec3cc8d2085f7343444c42c38a0e26a4414410b82160a7213ac431052108de68688a083cb018412941cd9a1a0152028c22900a215da0cec2f3011504562168af70fd20e6c239819d039a29cc27b84e50d5e04542168689039e327c1d183f9073a151423141cd95ee10b40ce865918ea04520cec6590c71045621686590d12045448f8437089904560ce86590d1213e40e681151032027a08ac27d085a114411b8115068a07920dec0a50379067632c868909ca06742198360839b13dc53984e50d1207342f141eb8cb2264a0dec27d05f506ee0dd81eb0379094600c871f05e9065e16e85cc81fb257c44b80fd04ea2a2437f86f70ca2065c4e4803d037e089448789c7105a0c2a07ec95f0dee1c0423880fd11da1bb41eb86ff0ca229bc4b68197054a0b0c1288aeb028d11c613c8896834b06941408471099612b21e9c06b00ce0c42166cb0307a60c4211cc65b02760b3411c46ad8b8a197467f856b032a0d2c53989630ee51a9e3d087988d0b258c481466d8a0212cc537465f82c631322a2cb810a8918f62168b448c731ab465485ca8c3f10b426545f79a2e29ca265c44b015904ce23281330041112e0cf84ca84f3065c4ad8279121e112c5de45738d1e19bc2b945d7969622422e1c0a5027d16ee0a385ba8b8322a461445bb8fb623f22d8c69904d2036425c45af8de20bbc36e45a78b6a16cc14845998da21192107c7b1041d14fe27b8a7312c6176c35b40e385960a42013c02701c5001e0038b3e8a7b001c5794047800e011a28fc027000e2e92141c027000e0a0a170c027000e0b8228dc0270b6114160138007100d025601380070129115e003802708ad0176013800700b90cee01380070675098e00382628323001c0c84003804e000a234c0070e1908ce013823288c3001c5c7443d800e009c28f42d3800e009c16940f5804e001c07a4431804e001c5b342db800e009c16d4423800e2c9a08fc027000e047a1e7c027079d0ffe0038b7287a3001c5a943c9800e)) (q (ReplayFast.packedGroup 6 0x1f7c00441e584b62e0c190419d80de0f4c12d86f103560c84114819d061d06ae17781e501ff1bc42ff80ff07c208a431b4087884e1f5c04385b3092103fe2ff85ae81df05540af8595046a05540ad816302be01a407f82e705e609f407780ed077a173c2de87e10356120409d83a503e90ef6323856d0ad606b433541ab84521f84312827d063e04e407640ff846a019c034864701fe06ac2be8579191e1b4c2b5859b102503fe32380430aee03fc3698212835706ac0d680ee843b017c281417582ea0f5c2ad40a1814208720e4c50b0391014e048805284bf0ef412f424b8dce092a08dc0490235120624e869a88f7127427d43a7893a0e9a23bc4b9090d11c6258848688bf12d424340d981b2121a031c063090d1176273848688af13ac24344518952121a081c103090d04260848486821f043c243443b89ca121a21ac4e9090d10be29c848687f314a424343ef8a4a121a1f3c523090d0f5e2708486876f137c24343a189ba121a1cfc4db090d0e661cf8486872b14d424343918722121a1c7c3a1090d0e061cc848684d309a4243436d886a121a171c42f090d0b3e3458486857f1a6424342a38d2a121a150c69d002a1a92149c67d08ad0a0e341828284ff19d41b642798e061c4a09ec13d15a106a60f98b7c80eb01d40d440538d2e014a139c6570a65098632e887c803b19f42ac4003803a000a12fc4b708a106f624481bc84970b1449241ed80b607b210fc5fb13d90136026821e81231a5c608407780ee0242012c657004908de1a0838083ff17f44d941f58966121a0f7c4bb090d078e1a0809b1529002600484708147002405141cd8012126a0c7c009092d035e0048ae2813b002424940918012205a03dc0090e0901c6004849880df002444f401f9142130c44c4005800a1bc413040058d1e17cc2de85a3000a0edc1fc4015802a182c0028c7a802b00542df8603003d014e2d280530b45007e00a84870cee01bc2df867100f6169400f85a300a601c203dc0150b7e121c33b806f090219c41ce8b2f17d204a42bb83eb06220404038c91d1141018615c87c0803f005403785bf05d2276200ac671000a007c00a806101b2075403885ab137e0e7c13d4071802a001400f806101b2043c0848091031e0aec2578ccf03ea013c11e81ef10a10186002801f03fe005603080150ce619c421d83a1057e12e2030c005003e19c4030807b115e09a41f381e300e101ee04e8673000a01ea04ec061000a007c5c583990d560732030c005003e19c4030839f0b4209ec1514061800a007c3388061097612cc13481d50b52016c45740618ce2001400f80d707de24c413485b1097a32644e682cf0e1e074c33c8061019202740f1c67300f5035e0e782a103e616a2048c005003e19c404881e301b102462548005003e19c40ea80910b5101c600a8005003e01c406c84a90d5501c6002801f002a08dc09e813b115e035c0384237800a007c33881cd03aa11da00ac015039a001400f81ff8ce2078e087810908760e840c78d1d18f2013c1c7823c839b073406bc005003e078c13d82e305ce263413980d683c7001411b801e839b001400f8671039a092c0f181fe8497273425681e683c712f4002801f03c6263412541ff84d2001400f80c903fe092e13d8237849622820ffc671116602445d941e3800a007c338813b013a22cc009824b04f60b3c29281fe813b002446a88e3012628744ae87d7003e228404e81e305c6092a0e6c269000a007c33887a70971005e325864708da25dc5ae844d0daa097c16a40099a1a19445cb8009046e005c449411d8c9e1aea036c47b04ad00264be8ba108be257c37683d7001201b408e4009839a002424188290fea1d7c3cd889510f6130422e41a58a1e14120a3c005090d00262468279091a117c3298293172e09fc4a38b8d12fe0f5c39b81a5001208dc0e681470d8e1fcc4c184870996237446f83951481132e0d2800900da132c08e448d953e005c5cc8236834b069424685c513f9134e1f783e30ab5132e2ac80b710f51166213864508b112b634b827b1a22138c4e68b8b039e0a82248c9831521123611b8017153d121e11d889687f30fe42bb448185d2096223dcbe5025108165ea820484af1a1c3738be504ad114637d82b70d1a0ba437186d90d621da221bc2b70d1a1b9c174840d0db21da40ae893688671b9c34386570b8a252c4b1892f068e15ca205c6570d0e1b9c29f83f78cae1a1c373894c87bb168c42e8632877b1a4c1b043a3824a25ca1c9c6030af10db62da82a715ad0d8637887790252180443042578db60bcc4d6823c8347068c34382ef0dce095c0b083608693013402584850c3219742ad83b710fa0aec05642f985a22e9a167c21502c60fbc11e42c18e062b2c34240418e060102029c1d3039e014c11e839306da0b02131c957161d08fe37e89630f9a0c5c0bb8776837708a45ee41b785b20b2c13141b5890a05e401d81bd09da06ec027417b84522442093c445024e006a071c6670faa19cc4cd83b301c504de5c58c5f05820a82082c27d013603a207fc6470ada166c2bb40d588660bcc4d340318c06039c2bc857705f2067c35c40218cba2d2c1a485ad115208fc2408583090e122448783f7004217143bd8b2f0062041445f85c101aa0b4407f860318261ae42bb40ff8b7e10da06ac1051696) (q (ReplayFast.packedGroup 6 0x10241f488ab16d5039e38182bf021e0fe40b8845f06da063a06ec40907de157a028c2bf00a1035665c823c81a31c0c11481711372200a067c42116361ccc2b3858d0b1603d413540cd8cf6255439585870d8d031e0b9810480e7115c039403f807e0d7c24a80ea81770db432640998cba0afc32640758a020732039c435009d0146087829c806b10bc1ca823c805f0b3c35b86b5086a258a00dc4d10a6d005e016803b051e2252002ca8b0215000e03780171132000c002889d0d7e224401781470012096c190803b07aa00b4010889500aa224c25f803500a2226c340801a80a3039c301816f18b215dc54a834f0255006e00b802f000a01bc44c8003113a1afc4488009064200ec01a86c1005a008417b889300aa225412d820901aa0f5462f888d04ba051c44d81d90036223c3498050806b00d41a083431876105450486491099014601d813703a20d1c54e823c806302e41b7401b897e00c42b28567003603e405c84a10d4e2efa00dc4bf0ffa0d9c1b787390efe01444ae87a1143a131400d40518f321ebc57e81fb065100c611584bf0f4a1cac22c87330f321ebc3c780bb0f4613141e64005800a1bc4001801700de17e4393821f18ca199c0ce86dc800b1bc400b80508007005c00280030e4e0e6a001c89d0006228400b88990fae260c0a38a910b6e005400f86a503c200143ef87b30ffa00c4284807310f601d429e855307fa021e016889080eb01cc43d80310a02227400188a1002a1f5c4c180171132051c00f86a5054a325c34780050fbe1ecc5a88121111e154c1748a8b07fa1b7c21c889101321822039c89d0006228400a87d71306005c44c806f028e007c3528a910b5a1f7c3d9895d005e223412e8073024a04845d5855311260ff42eb4073802e22640a387df0f662274001801f03f622843eb8983152216dc00a86a503c2325c3ea875d005e22343fe8423053e0b4c1228199072500c63ef87b3028e005c44e8003003e226403781fb11421f5c4c18a910b6e005435281e10b5a325c00287a113421ff41b88a791122108c1488073059607dc094803104b101ce3478147028203dc30484a2800b1f7c3d987d513961f5c4c189a1005e223400b88990ffa051c44a8055065e2efc002889d00060054450801f152229e435281e115e10016017888d112a005c44c81470faa272c5df80b9065e109c02a87d70f4225743fe800511361a0404380bd114215d412f8893111e312425f8a1d098a10ac066402f802e00bc44e806f00e601d4333819d04b6005c017889d01fe1bc417786cf047a094c0a9899680eb01cc00b802f113a03fc37882ef00de031c333825b04a6210c0674073828e005c017889d000a226c37882ef00e6228404383610c9601d2043c8990ffa225402a808680e71f7c3d987d513961f5c4ae8017005e227444c81470d0e15d44f88361112622540d584bf143a099c06e887a802f284c3798073002e17e41bc408389560c8200bc89d01e601cc44e801700de051c3608581073a1b5c3ce88910c8e226c450802104de1cfc449889505ee0a54263866714c208d41908083066e03443e98b5b18b208f2039c06f05e20bcc63281e5064201cc0d3889d0b02183458a889083cb0bc42988c650de605e40f284090abe0c0414041e598ca0bc429880d1112201bc44e858101e701bc03980830a620c84379814701e6319406888910dae095c44d88a10e2e12f426387bb112503ce03780170cc50346202848f18d501ce0798073112a2234379889d01a21f5c3ea8003002e260c3ae88a105a20bc41748c650a62223c62482451272066443d81790dae18342bf8c9707be2892068c66500dd01ce44e806f00e6005c33240738a5a1bcc2068c49111a0b441798c6503ca224423a82bd080a0d6c03980d105f9079644e8623113601bc0a386650faa000c3ae88a1048e1c5c05884c70a8103ce379822903ca22541b081e918ca1b4c07941e98a5a29f20f2c88d00de051c21386650faa272c0d384ab10f6289c2808a7c834f08a43798c650bfe03ce204863681071bcc178822103c900be01788990ffa051c44a8055084e020c3eb87d50fbe268400189830f42272c3d980151142007c24f8afd14f22a443ab86a503f60c9c1d68423071a1e241e8408389ea0022017c02f049e2242017c06f11320bbc30981470d7e1f5c00189831142007c1b88c970a020962001c7df0f661f5c3d0895d00de051c34387f107ee102c0d38899097a224c4f884210a0211041d78443145e22440f4889b0d020b3424f84a101060e240798003005e08c444741e98d0e1fc4373847f086e10ca0d3c1a70f3a226437386870fae25740a3865707ee102c25e88930842110419b81e9059a226c4a585c511ca258c15b892f0cdd07a662482b703d10b360a386810816224c210806f07ee12f43eb895d08821f544e587a10e56095c0368501112a28bc19241a78f3a1b9c3438c6504ae183403682cc802f1e743eb89830c261bcc0a388a1061e2254560852d0c46191c64b84bd098e069c4498b5d12ee005c2368a47168e1b541bb82d4861f184c11a86f317721b7445087d71306051c12c860f0c1a325c11e84bd098e05c4449855f0042145211ac88d0a620bc43798147084e1404037822103ca0c3c13e8234861f14c417886f3028e109c280831d02f208d643d8a270e6a) (ReplayFast.packedGroup 6 0x3c644a803b0006228c4e980fd097a133c1518899091e1f4c5f9808f02c20f54134845e81a7223403787fd0006228c19085ad04b6226c28c80fb046a03c444e86410c860904116822f174e034c3fa879b13421afc4488aef005a116c44a40fb82de03ec448416f80de223400188a304b60c8416882d7111e08c444e82dd048616b40b7858100561afc44a801d151e28a444c87d70fba0afc1ff895d13061f1c3f8876d104218745c481dd055508c63f08173056a09da0b7c06f0006146444d88a3064216b444e858100561afc44c87dd0faa05e423c87c712aa08c430d86c707e214040908cc10ab503ee03783210066019407d8165805a225207dc06f0642317c01d888d0006228c16b888f0486226c44e88f3003a226415f848f070a1fc42ee40f1911a01bc00185191136228c190803304b608d444e8ba70fea1e4c3af879b13421afc448803b01e218fc10483d5047a18440b780fb01623164126835913b903ee0168895087e1f4c54a889900aa024c01b844481e322744d086bf11220c84399841d083e003444a40c588fa00ec0b280c501e208f407d8139052d08d600188a30b5a08a42e788a114da274c3f984cf1306226435182a5122107ee30f876083c7177c5f440c5818a059623e859480d705bc37580c503e633940b24033800601bc0fd806b0b5a096c190889d006605cc0f1889104261714595802a84270ff42c08549002a228403d86bf014e1f5c10c898315060c7a0f1c033022e07ec44e888d04ba0c8403588a3079616b40de889303c6171400a88a1099e302c3f287ed12aa1ecc1ed8abf072e00b447d854e83c701ac1908033037a224c01d817303f62274451825b11360d7401683d5112a23cc00980b103c60dfa019c1fb113a0c8403585ad165e2cac01588910076317c0198a9d009d00ae35f8951005501ae45181fb00d2096c0378321113a22640bc806b0cba12140088b2f11360084448861f04c21afc11281f30faa0c544aa82f88023121402480a5050e313c0768011015901ae12d806f113201ac450832102f2228c0fd889d0b5a224c109889b165e08d444886bf0fae260c53186b3097a0fbc1518399043e11c211ac03b080a123c56c89ff156508ce2c086bf0fae1f743ea89830f8e2554351815904661872109c893111a01bc12d889900d622841908179114607ec44e87fd0b0a178432a82130462013c66083a908061ef444885810d7e1c5c3eb87dd0faa13644c187c712aa2ac4655823387b6077423442319146178433d832104b6317c11281f311220c5435f82d112b101ae2ec806a843f192450d8268842714041f784c7154d01ae03580690fe210a411f420f85920bea0fdc5ad0b9e1f842e8800303f601bc114825b064209e444c41fb802a08a40378321114227840b988a300d601a4446825b112a07e43f9898314c61a8c60584bd054a224c2e1831505fe124408441f9936226f4168888f17160c520fbc5df03d32b5431941e58732168a09ac50706da30ac11e80c502ca1194235810f020611cc1b18bf9009e0d3468d407d845204d417d807d056a32520ecc58f0e650746084845e839b11e419f8579033e10e42cc41ab81e609a41cc83ef08e1069e32e8261014a0a1a0cec2b3056a09820c7c1930312002a0aec5110a1e1b0c362862103be07e418580a082a71f544aa85070986083a0a1c38108e104de381896305920adc4db84f3081e325410388cf058104be60d8abd05b20e5a094c2c9066503ee60780fa811b049c114808d0c65049e2fd80648247317c19941218dfa29c42b140e98642020c3fb87c90cbe0ee2046c40700c9020637d822913d617544db896305f5017619080db113a224c33187df0f66019c448803b0faa272c59e834f12aa288444d87d712ba0724009841f07b217a402e8abd091622941bf8337193622c415b861480ef042423b405d967a2c6420f805d05ea02e439d87810fa2049a033c3fb0a161afc2c083fd024624143ee87d500ee1f1c4e583531632050c29e8915072d004e44983210a92096c1f88c3b010201a40b784150832012c1e0803b025205840ae859501d20dec6078013011a019c3d88c43028e11dc151821280cf0c842a4808102de01a420c803b04b60fc461d8415078204a40b080671126107c3c981208253224c1908455025202c404781f518861eb45df41299126096c074815301262a643d881f50f262b9a040c54918760fc4449889d0642096c22a812f026e0f84094809d1122105c35f83c10fbe1ecc621814703ea228c54c850b010224120a9c89304b6310c0a388a30a162f4c2a884bd02ce33bc0fa41378a921064094c129112504be22a8011025d04a644e854918760fc4190803b04b60f54097812b025104be22a808f0162000c47d88a3163223cc3cd889b0f62310c2a68269054612f423b412b80760d040638032825300ec1048549025619242b581291a0104ae01d83d50412152461d83f118be107c42680c7009e0f0450484010c8e08f4090816f12ba03a43d78a99188611da01bc03b0412107c06d8337121e0da41918b19167a02c41a7837f07e200dc3d88793024204a603483e3162904862a48c3b047a10540b783c1141203a4323864901262a6422184bf08ed00de1d7854d0aa200dc2688143025d04161a5868481ff179411940f387420f5c02740eb8e06)))) (q (q (ReplayFast.packedGroup 6 0x255400188a3010222741ab888f056e1a34045889900d6012c528836d01a6042422b845f00221404072ca211135034e446800311460d5c44782b70d1a003c32b86bd086a345c02740c58116226404488a10102000c451806b02e6031c52880c4818f2274035858102462242062c06b001e223404488a10faa255400188a306ae223c0b980c5009e10d432b8c74818b003c0ca8cfc81171f544aa888d0112228400188a3001e01ac12d81790dfa031c1ab80c5111e19f415b808a818f022445086fd0102000c0c18b2a818b1b241ab82d1111e0adc18c404b8faa272c4aa888d0112228400188a30102224c0078895009619fc33e888f056e022c44c8055164a017602e82430d99022e37e83b70d75012e3ea895501122284040806b04b6022c0bc86fd00960b1c112831e8117225400188a31132015402e86c680971f544aa87d70eca223404488a10006228c040889d001e1bf453886850d76012c15b8c49111e0b5c58783570516226c2ef81c10f690226449808b09b2131c26b84bd00d62234044889902f2000c45186730d3a020444e87fd01261f5c3ea898312aa1a8c41083db0b720a8c14f809d112a11e41b683e7005a156c238838116c102764aa892b14ee0caa049c06b02f2227412d86bf112201962478064811701ac044889902f2000c451867301022274449825b0d4a1fac3c989a10d7e22442478ad9012628740b240898006228c3398081113a224c035825b0a92133c35287eb0f261e6c4d086bf112200b444a8055006e2eea040c893111a000c451800f00d6036c12d82290102244444c8087002a228426786a50fca1fb44aa87b3163a0224447808b062a1bac0b3855307e21982045c003114608a400782d104f607dc60640898d4a1f944aa8abf0fda1ecc3b182d704561c6c146828b0bbe07f431982cb07e21d2c2a9811902d1021e11489111132000c45186fb084a27a418f84bd00fe059c400802f0586223a040c0871142258c007806b01020efc52640879126027444c8003114608a4007806b0ce6133c35287e50fda25543d980a900aa021c00188a30d3a003c035836901120c4c18289e1011502a6363863b0a99022e2808134811308a40448bef05a2022c2fe409d9126000c451800f00d6020c381817905a204dc00a88a101122eb435284bd01ba09ec5fc808300fe03a4381800f17de17f42b5850d02060fe419681f481131f944aa8d0f14d901f611489b70df6083a035c32100dd017e295836511a2118c0cf843880871e143d787f306e60fd455f82508067000c451888d137a0592008c109115e04fc134809b071e11da007c5ad04b601bc1908003008616f459785c50b9222740b9800f0cba02940de88910c3e084c6278898801f223403780031146004402185bd113a179c2e288a1002a0c8459781730b8e1ff401985ad04b6224c02f800f00d6224410986bf11321f5c3ea84791306255444a8a630d461acc53b84bd054a087c15181b70632223c2aa81d080d700ec247820907aa340411e834318b2031a007c5ad006601bc02185bd0b8e2cbc2e280031146004402f889d0bce0c840b9825b05a209ec447806b112200ec24783d51a02003a035c8a1002a1ff4451858104261afc4f188990fae1f5423c898312aa225428e81b680bf22840018015064205cc44e87fd1146096c03288910152017c2c082130d7e0b4413d889913c6223c28082db02e9019601d8ad90b2a0f540448359046d017e4508003002a0c840b9889d1146096c44880a904261afc44c87d713061a8c35982a502ea0c541fc82210479010e008888d00de000c4518321006616b412d8b2b0a3208a42e787e1114205cc02f88930086019418a808304620a9409c888f01da0b5c68f80550182119a032c17300ca000c451821d01de057c0ad816301da024c09d88b5043e117a021c25b111a00cc03783210006004459585191146173c450805f11261f840b9811700ca174444d85ed0bd60974062823d02820e5c035807f008501ae44982290642096c18a8083054a226404e84cf00d61404519404380ca286c2e887e10b9e08a42ef827b02be3124447807d122202742bb833f0af2010c0d680c680fb0b4445085df0006228c2d682a5060a2a8c03e87eb0fca11e43b188950516107c0ec40c583c6004202fc7e102e6173c45080650ba208a400188a30b5a19740fd861f014a226402f8473112a07e43f9898309221a8c22e82a508a609dc2e18c8f02061a4202fc7e1014a019430f865d02e603b4466881504ee15a40af805f0f9d00460628893002200ae010889080230314449865d00de0c8412d802b0ba61f840b980d31132020c38184850c320a2400840d38006228c2e788a10fc2029411483690cba16b4461861f08ba114c2278569068a1f3c0df819f01ca018c064402b86d201bc06980c511260c8401985ad04b62274078802b113103c60bc848501e2176c2ec80a9024103c624281790cba195430f8261044a07cc2cb81f1062a067c1a2805f02be027c07640d3818a224c32e806f064200cc2d6825b0b7a171c59785c9113a05cc0de80a5112202a40158899090a186400882d501d90316446806f0ffa000c4518321006616b412d843f01a616f42e38b2f0b8a227408b8173002a228411988910076031444a80f105a2090c16b801d111e2e2c14b80510479) (q (ReplayFast.packedGroup 6 0x255449581b6808b05e403240438066227400e8893003e223400b88a105520a9c00188a305ae00543fe806b0b021afc4f187d70faa14044c1895502b229b41ed829f0bbe069404e8899039a2252019c88d00d6036c00188a3002e0054450801d1126007c152825b04522444007808d112200cc44c84cf00560a9c11582d70ffa1334375807f0756056c2b58a6b16120cb421c86330762203c2ef889b06c60d5c4e985b308361fd406781f48067226426782d7112a320c0e486630706146c1b58a22805717ec0f4401d80060a1400f82a5001e01ac12d801d04522db432e87fb0ad614345358173014a0c5464a84cd02be061422480ec803b2234115800311460b5c00b88a1002a003c035801d113200cc53688290bbe2cac28081cd112a00ac5e0876705c60e7c151845f19be1692019c06b003a22642428179003e0a9412d87f5005610b40c4800b04420c5410a8be8805726843af806b111a007444c848502f22274115800311460b5c12d86bf112200ec3e98bf30162058412681990369007644e801d0fea268435f802a803b227400f888d002e228415482a70006228c00a87fd00d6036c1ed8abf137a00cc414812f06fa22544488501034a11cc523858113060d3c0214017803e0a9444680031146003c0358053113200743ea895500c6227400b804506ae26f459581151129011632c88a311321a74447804518ea1dbc21d867d032e2afc60d82b0802f018c4468003114601ac007801f054a014c44c801d0faa272c4aa889300ae00b40198017112a015444782bf1632034c02e4057911a01ac007801f054a014c44c889300c6227400188a3003a1f7c3d987d512aa1f743c387c70d3a036c448858107fa019c02b8b2b01020a141394081911a000c4518063113a01ac06d801f0d3a003c1528053113200743ee87c70f0e1f544aa88930b020ff43ef87b300ce015c2f385e91656223c5c2808105621dbc022c2ad008a0aba040c88d0006018c03580db1146007c34e800f054a014c44c801d0fba1f1c3c387d512aa2274449858107fa1f7c3d9806700ae2cac34485df0b460504692823c80af0d5c0ef8621055a1dac3b8876f0efa1c843ac801904360dd41b9805706a9018e446806b001e007c152825b010d0076035800f003e0a94446825b003a021c44e401d803e0a94001800f0c26018c040891f0d122cac3318581003a2242040c0630cb2003c2fb40638c2601ac007808b1125014e37e8cd10d760894538404b8702013a005c1930015007e025865d003e22343fe80031146003c03580db04b61fec53580ad013e014c44e8b2b0bd21ab40108d17002a22842b58891189e0d2c44c804f0d7e045c0b987d50fbe084c4aa87b30b6e16e455f83c280a701ac025800f0ff61974535809f015a014c00f85df111a000c451825b045218c431987030df60fc444c80151142198c3eb87d50fbe260c4aa87b30d4a12f4229863d0696225402a8a8503f1014e00f85df0096003c035865d0ff629ac056809f0042345c4488c4f0ad616041a5889d045218cc5808576803f012c446800f00d6096c00f848502f219743fd8a6b010202b404f88a1011e113a00fc0530096003c03588990106005445080850136260c35284bd003e0b8c32e87fb14d6027c2e084530c7a22441a585811a2e2274027856d02e6018c22f84770b860f4c5898b8b17b2043204dc88d1132000c451800f00d61fcc1ab86c7111e01545a085070cba1fec53586d101b2027c0644085911a226404180150006228c04287f306ae1b1c4478507057d021644688990106228400a87fd0006228c4c187650d461a9400f84d5057e0a8c624888f11360b5c1ab828d0322169c14587f50ea21d140e281c70ebe02140cd8c5a8107014c025888d0006228c007809b0ce2020c3f987f90f6602fa04dc987013613e406340bf8eca22343fe800311460b3c344868d11363124447842b05ae0a3414580f701f2070c0e380f507e60a0a04dc00f130e247c16480c681070d5c363888f0a0e1a3415b843b123d014e025806b00a612140bc86630faa25543ee87c70fae260c44680031146003c12d8357111e026c00a88a10d8e1b24047850105a2156c04183f1113a20843108219062a0d245c5409b8cb21bf405f40538cc61f544aa804b111a000c451800f11320d5c447805311421a3415b891f07ca10ea029c88d0cc61f544aa8003114622641ab888f0fba1f1c3eb898300961ff4007869d0ce61a8c3528a6d14321b1c55f84bd003e135416e84a70a02143c2a582cb057e05742d3845f113a226c08785f500a5023e00188a30c32089425e86190e36303444782d105660c52044c12717dd020637e84ef090a04140f5404b801e01ac4498081113a0224450804b01171afc448808b0cc60076035803b0006228c007825b018e00b432b8c5f07aa04a40b988950ad60d04095809b0162023c00e8457027d022e0018b2b0d1200b444a86630c2e008c32b8c5f025215ac44c80550d7a0cdc25e87910a99012e04488a10102224c001800f00d6022c44c80c50bbe2cac34485a301a6012c016832d1499034e44e800f00d6160406388910cae0b2406940c5911a022c44c87d512aa022445080031146020444e8893001e01ac1ab888f0d1a0adc0628581018e224432b80d3802e115c35e40c5818a223404488a10faa) (ReplayFast.packedGroup 6 0x2afa03dc01514ed01e600784fc80e70054363406d801e2282033c00f09fd018e00a86a080c30054351404b8d2e0e7c030804b0702074c374406185c60e7c1518470809f141c027405f802a16dc264833480bb1a5c0b6826d032608f423280cb03aa318202dc5131475014e15f8066809f00543ef87b30faa25543eb89831522130c2d680a8807b00544e58955084e144c5ef899b029a080c02f402f802a05aa014c02f005200f2024c3e706da1192022c3e700c50106381822904ca01140ff403b857e043c07381e701e500be1148a0a802b0054007c00f0082014c00785cf13d6195c53586fb030608a456e8bef005e012401d89bb009e258c1d386b70d76192c2a3847b015e17f414a813113ea0322029c00f0b9e27ac37d822915ba195c13282eb062e28244b1403b80f200ea027c6fb00fa022201dc2290df6196c162827112de06ec183880102aa26dc01d82290df626ec04489630239012637d85cf15ba195c584404582e20bb418e400f92a601bc00780450496251432d8271009206a40274049801e011448d827104710116007879d008a001400782570a02102c360806d05ee2f941fb84bd0cae1b9c0a383ab0a2e08f40ab804903da016c18d81b3035e15c42be8337069e199c3eb87d512ba272c2208ab71191012632b86e70d0e0f12022c26513e201b40d1400f92a6003c4514033885e20ca011cc630009003e6318953113a08ec011800f0066226447d80488067008c0078005008a199c3eb87d50f42255435685c50cae345c029803300e609cc094877280a71714344867d0a0e014c04285df0b461f641c389630c2a127a024c0050cce1f544aa80e4801f011400780050cce1f544aa805d0a0e0392007c5c50d12195c007404580462262019c2b70d1a00ca01ac36d006a012a01bc67f184a2c1411582d7040900ce01b8061008a1924550804b006a1ac43b480490a8600ca025c04b08be043c11e406b86da0e3c1064049808a192415b86890092042403b806b073201ea030c037008a192434486a90b9605440418077073208f2022c2b7008a12940308268806f1a2422b84350b96013c0e78036808b0adc34486bd094a01dc1cc859f04f61c2a011c0230476228a012c27d0089008e63180230dfa009447f823b000a226c446888f04c6199a043cc83112502162108acc81071a2415b82e70d760a7408085ca810302e45e2407f831211b42168a43026501ee358831080e3044c6158bd880d71a24035845f08ae013a035c689086a050a034c33d067203fc1484067821e0fe422f406586da0f9c231406386da2462019c6890b9600ca030c109115d017e03085ee80bb195c16780ba80030004193811e80a304240288453089a0294038405791022f04445405397be1b1c28388da80a311dc589845e80970e64238403b8df60c0c64a82ff0d76104c103403791b2073c64f827b08a232fa015c1970d8e0f3c364401f8316067c0dc401d8316067c0c3401782f2005c13d801d0566336a00ec69702f203cc00e838117160044027401d8d2e31e415d823d04d20fe423840178d2e0e6408d82bb03550016002806e80272e1415180910b460e641c7838104f608f45c5810a801f29ac473400580d6036c44680031146005c00a88a1003a22440028899006e225402a800f113a160435f8a2f120a278c3ea84d505ba0b7c1a98396801f004c447801f054a01ac114800f04f61bac266400f801e08a401540378026223c01b82e704f60d9401d85fd0aed00ee01d8013111e00dc13d801d1122001444c80031146005c4508015001e01ac06d825b113a1afc109815301be0afc30281e48077004c447803704f6007444880051132000c451801711420054007806b01b6059c186830915ba227435f83fd02a60db4692803a806f00140018017003e0a94035825b006e0c5c375807b00872784266403b8fbe054c3d982bf0aa6154425e850108e100de00e8891000a226400180171142007c152825b043208a444e807b0b021afc1fe83190fbe029c0b387b30d3e154a002c01d1122004c44780171142005400f82a5000601ac12d817902f622740028893090a00dc18a822100762254253818e8077096c035801f054a05ec002889302f222340018017002a2284009888f003a224444e803719b6186418a822111461afc3ea89551396063415f8051047a1154242806909a62fcc0d8861f0af60d3c5af83eb157211c201bc58111460b4413d8189112a1afc4f187d50a02144c4aa82e3057e0e7c536847107322caa002c06b02f20074448888d0026223c00188a3002e228400a801f054a003c44e86bf0fae260c01b889508f200ec06f8b850d2e017c13d823d02da001201dc6b30d420afc1b683e7097a118c238855b06ca33b201bc8a30d7e1f5c4c1815912ba223c15287fd1712072c23082330d66076c2ef8b2b057e03cc00880338096168a00ec06b04b600740228898803b00740108892803b2234035802d112a23ec007808d0006228c00b88a1002a1ff406d825b087e107c267851b0422288c3cd80368027223400188a3002e228400a806b01b60b5c00e88930066010c448803b005a225420f80531132133c00983830a361c24511405380d6010c448802d112a00ec019889d003a224c00188a3002e228400a87fd04b605e4247809317e61f5c3ea81411306))) (q (ReplayFast.packedGroup 6 0x224c07080bf005d001e0028001001e009463187fd113a228c44a888d11221afc2c087d70faa0d4c3d089551396031403d82b90f16001c02f82db179a2f040408292800f000444e8005001e0094631888d1146224444a86bf0faa2554062835300f60ac43a482f50ea21d743ee87c70fae1d944c1895d0b021ff40058037010e224c4478c05017e002459580068017009430f839f08960142002c0050036002c00688a310f61ff400780111122199c2c087d705b6017c4c1888f0026006454f4013801e0044000846d03121974216819d00ba145464b84bd001e11b40c4827b114e0324105823c80230fb41af8844801b0004007800b002e011433387d50eba15244aa8455020e228c43d80a9057e006c3eb89831126027c4488581111a03143ee87c712ba1ff4006809314da001c0a782d109b2025c21e8c97014e111c1e5801d00d20a9419b823d00d6042a006c2bf001e00042ef8b2b17d2004c01a85c901e5001e0628015000d002e00d8001001e05e4005800d0ffa228c44885810cca017c3eb82db1306223c00888930842131c3598bad0746108a008c18904f60042006c4790019002e007847906da0194024836306ca1b44005827d0442007a00dc001113900361e389ab06be00340c0803f1036349c1a3809d00f2134a00cc421175a013c359401787ce00041cf865d00fe2d72007c06d0006008c00b8001001e199c3eb87dd0faa1f7c4d089830f8e25543d987fd1132227402a8895010602940e48893004222442c089c5011600ac2dc806103ba1f8a00bc017000b096c12a8004802f000400781070ffa226444e888d0032199c3eb87dd0faa1f7c4ae89830f8e25543ae87b300fa02441ed82cb0eaa0f44447801b11220ff42c08c21002e177c5958be9002616b4063401b9132000403e887b113a1ff401080291126190c116822f1816006c2dc833a8033000444e845501b600b444886bf07fa16043ee87d50f0e255403e809107b60b2c17a871d0f020064585402b81220cac5f8829e805300844a189ab11d206642ef8439049201cc0588074802311e4216819d0021005e0ef80a10c4100562dc861d03ba0182008c46d085a05e413e8cdb034d002615f827d02f2005c2e48b2f01e60ad40084007853e11a401586208003008c00188a3002a0a1400480070076184c0378085112a199c3fe85130fae1f543d089551396023401e80af178202945e28ab900020b84018832a802b005400480070076184c03788a31892021433388950fae1f54289803d1306224c06686b300d900560208028801300a400480d100520024020801502822db432e850d022e01bc45180070cce1f543ae806d12aa1f5c4c187fd189200a403387030076010c2ef8bef0b5a223404482a51136052c21882d10066015c49c827f116d010e3348bdf06ae22da00ac70300422db432e84850c3e0a04466850c8013001c014803b0bfa1c0c1148637081208f40d086e1069e00243ea89cb11462ae444a400780de00a401d8043009a014c30987fd00da224444984c70842199c4b980710fae1f54092895d1306011c2208c0500c6108c0f08015012a159c00340718fce0a82029c9e1099a11b4216870302e214bc2ae84650c3213c40af8ce8809f0ed4211404d82e21c0c208852f08ea158201dc06f005201c4027804d00a60b9c01d40538e0617f4029817701310136381807702f2013402980ab0742089c07940ab821e0fe406b81f50c560e92029c7030bfa014c04cc7e10c5e18c4207859080a71c0c1eb82b501ba0352027c2bf16da0b8c1cf804f1716014c13d85fd029501de03b89e106da0f9c02282bf185608f4087805303de0f5c079832d10fd01de1b6809880e3228c0148071112a223c033889b00ee21ec33387d50eba075c020888c80ef225403687fd00ee224c043866704fe0ecc3eb87d512ba260c4aa89cb015a02fc05780e3079217b453640718a921154038887b0cce1f544aa875d008202a64478c49111a0b5c05d80b3017101c61b6847900e101de1cf82e30e061eec3b083f9044501c644180c10091019e38181130b7a340c5ec81490ad9013638187f702f2030c1f783f901e6013411e40518cba0442027c39f05c610241f788ab08e21f841c880ea805300a403740338b4e0a44264806280532264014806c806302f401840298052228c33387df0f661f544aa8229009e00cc0288a9f099e30640e485ad185602a42808895057e27841b6827b047a043c0f7845f027a0eec03340518cce1f5c4c1888f16a2318c0674033845217c42de83b10196004c038856f06ee15da014c2290cba2db4010850d0c3e00a44518667022e00845b6865d009e117406580cf057e042403b805108be02ac01940cf8cce1f544aa87d713061ff4447888d11362af41ab827f025a09d2065c5f10b7a0a8c1ee40c985320a6c599864716b9031e34b8a63152212f401a40698342181c17281d3042d005600a80688057005401540c5802a065a000c015000102a600a80a8817b005405e40a3802a11ba007c00f0145028600a80a0817f00544f740bb802a080205cc0150a3d02be00a814c815b005449540a7802a149a052c0150405027e00a8158813b003c32a409b802a0e2a049c01513c9024600a8c1a811f0054569408d802a266a045c0150289022600a8ad68107005453c407d802a) (q (ReplayFast.packedGroup 2 0x444e889510f6199c3ea895501461f7c3a189cb0eba1f5c3dc898312ba1ff4007854918c62234062807b016e075c02c82f50572223c3a9878b001222441a8802712720924168819903360cc454b817f02fa1e5c047809b0a02224c025889a8013000444e80c5014601ec165874b0e3a02dc1b480210072) (ReplayFast.packedGroup 1 0x11d806f000601b401180050002001c3fe889d1146225443d86670faa25544e580a30012216428982db016a016c05282e08013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368195 : (runProg 6 (evenMask 217) (s2368195,get4 s2368195 0) p2368195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h44 h58 h59 h64 h84 h89 h96 h114 h115 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2368195 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3910,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1129 7),Z2038,Z2841⟩,⟨⟨(R u1 Z373 1),Z4022,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1420 96),Z2260,(R u57 Z3122 57)⟩,⟨⟨Z609,Z4161,Z609,Z609⟩,(R u96 Z1615 96),Z2382,(R u96 Z3309 96)⟩,⟨(R u65 Z821 65),(R Z1849 u116 116),Z2664,Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3938,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u96 (R u84 Z1194 84) 96),(R u57 Z2070 57),(R Z2884 u64 64)⟩,⟨⟨Z453,(R Z4061 u26 26),Z453,Z453⟩,(R Z1479 u89 89),Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u6 Z647 6),Z1640,Z2408,Z3357⟩,⟨(R u115 (R u84 Z931 84) 115),Z1895,Z2742,Z3735⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3964,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1325,(R (R Z2138 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,(R u96 Z1518 96),Z2331,Z3211⟩,⟨Z686,(R u114 Z1722 114),Z2427,Z3432⟩,⟨Z1004,(R u70 Z1946 70),Z2782,Z3825⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3986,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1402 96),Z2214,(R u121 Z2982 121)⟩,⟨⟨(R Z552 u44 44),Z4129,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1555 u32 32),Z2359,Z3291⟩,⟨(R u71 Z730 71),(R u115 Z1784 115),Z2486,Z3581⟩,⟨(R u6 Z1077 6),(R u71 Z1993 71),Z2808,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3920,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1146 71),Z2045,Z2846⟩,⟨⟨(R u65 Z396 65),Z4030,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1434,Z2264,(R u121 Z3136 121)⟩,⟨⟨Z616,Z4165,Z616,Z616⟩,(R u96 Z1621 96),Z2386,Z3318⟩,⟨(R u84 Z873 84),Z1869,Z2703,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3948 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u96 (R u84 Z1207 84) 96),(R u57 Z2078 57),Z2893⟩,⟨⟨Z468,Z4067,Z468,Z468⟩,Z1491,Z2311,Z3195⟩,⟨(R u6 Z653 6),(R u1 Z1656 1),Z2412,Z3376⟩,⟨(R u115 Z942 115),Z1905,(R Z2751 u113 113),Z3756⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3972,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1346 u59 59),Z2154,(R u121 Z2933 121)⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,(R u96 Z1523 96),Z2337,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u7 Z697 7),(R u114 Z1733 114),Z2435,Z3446⟩,⟨Z1032,(R u70 Z1951 70),(R u114 Z2786 114),Z3830⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3995,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1408 96),(R Z2221 u123 123),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z574,Z4135,Z574,Z574⟩,(R u96 Z1564 96),Z2363,Z3295⟩,⟨(R Z760 u32 32),Z1799,(R u114 Z2586 114),Z3595⟩,⟨(R u70 Z1093 70),(R u71 Z2000 71),Z2815,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),Z2054,Z2856⟩,⟨⟨(R Z417 u89 89),(R Z4051 u26 26),(R Z417 u89 89),(R Z417 u89 89)⟩,Z1454,Z2269,(R u121 Z3143 121)⟩,⟨Z625,(R u96 Z1626 96),Z2392,Z3323⟩,⟨(R u114 Z880 114),Z1880,Z2721,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1234 57),(R u121 Z2098 121),(R Z2907 u116 116)⟩,⟨⟨Z474,Z4075,Z474,Z474⟩,(R u96 Z1508 96),Z2323,Z3201⟩,⟨(R u70 Z668 70),(R u65 Z1681 65),Z2416,Z3385⟩,⟨(R u84 Z983 84),(R u6 Z1921 6),Z2757,Z3760⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3976,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1370 u89 89) u123 123),Z2167,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z521,Z4119,Z521,Z521⟩,Z1534,Z2342,Z3247⟩,⟨(R u71 Z714 71),Z1748,(R (R Z2460 u44 44) u64 64),Z3501⟩,⟨Z1043,(R u7 Z1968 7),(R u114 Z2791 114),Z3840⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4005,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 (R u84 Z1412 84) 96),Z2252,Z3105⟩,⟨⟨Z579,Z4142,Z579,Z579⟩,(R u96 Z1569 96),Z2368,(R u96 Z3299 96)⟩,⟨(R u96 Z775 96),(R Z1823 u44 44),(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3603⟩,⟨(R u70 Z1102 70),Z2011,(R u115 Z2833 115),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3934,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1163,Z2062,Z2871⟩,⟨⟨(R Z442 u26 26),(R Z4055 u26 26),(R Z442 u26 26),(R Z442 u26 26)⟩,(R Z1475 u89 89),Z2274,(R u121 Z3150 121)⟩,⟨(R u6 Z635 6),(R u96 Z1636 96),Z2398,Z3333⟩,⟨Z898,Z1886,Z2726,Z3718⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3959,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1318 u89 89),(R u121 Z2106 121),(R Z2911 u116 116)⟩,⟨⟨Z490,Z4081,Z490,Z490⟩,Z1512,Z2327,Z3207⟩,⟨(R u70 Z676 70),Z1695,Z2421,Z3412⟩,⟨(R (R u84 Z999 84) u116 116),(R u70 Z1938 70),Z2768,Z3803⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3980,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2193 u44 44) u59 59),(R u121 Z2978 121)⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,Z1549,Z2348,(R Z3259 u123 123)⟩,⟨(R u71 Z723 71),(R u115 Z1775 115),Z2482,Z3548⟩,⟨(R Z1053 u69 69),(R u7 Z1977 7),(R u114 Z2796 114),Z3860⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4013,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u84 Z1416 84),Z2256,(R u57 Z3112 57)⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,Z1576,Z2374,Z3304⟩,⟨(R u96 Z784 96),Z1827,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3635⟩,⟨(R u7 Z1118 7),Z2023,(R u115 Z2837 115),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1130 7),Z2039,(R u115 Z2843 115)⟩,⟨⟨(R u1 Z376 1),Z4027,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u84 Z1421 84),Z2261,(R u57 Z3123 57)⟩,⟨⟨Z610,Z4162,Z610,Z610⟩,(R u96 Z1616 96),Z2383,(R u96 Z3310 96)⟩,⟨(R u65 Z824 65),(R Z1850 u116 116),(R (R (R Z2670 u20 20) u50 50) u51 51),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3943,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u96 Z1198 96),(R u57 Z2072 57),(R Z2885 u64 64)⟩,⟨⟨Z454,(R Z4062 u26 26),Z454,Z454⟩,(R Z1480 u89 89),Z2300,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u6 Z648 6),(R u1 Z1644 1),Z2409,Z3372⟩,⟨(R u115 (R u84 Z933 84) 115),(R Z1900 u69 69),(R Z2747 u113 113),Z3737⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3969,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1328,(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z506,Z4089,Z506,Z506⟩,(R u96 Z1519 96),Z2332,Z3227⟩,⟨(R u7 Z691 7),(R u114 Z1725 114),Z2430,Z3437⟩,⟨Z1013,(R u70 Z1947 70),Z2783,Z3826⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3987,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u84 Z1403 84),(R Z2217 u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z553 u44 44),Z4130,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1561 96),Z2360,Z3292⟩,⟨(R u71 Z732 71),(R u115 Z1786 115),Z2487,Z3589⟩,⟨(R u70 Z1086 70),(R u71 Z1994 71),Z2809,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1148 71),Z2048,Z2847⟩,⟨⟨(R u65 Z399 65),Z4031,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1450,Z2265,(R u121 Z3137 121)⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,(R u96 Z1622 96),Z2388,Z3319⟩,⟨(R u114 (R u84 Z875 84) 114),(R Z1874 u5 5),Z2706,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3949,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1229 57),(R u57 Z2081 57),Z2895⟩,⟨⟨Z469,Z4069,Z469,Z469⟩,(R (R Z1502 u26 26) u32 32),Z2313,Z3196⟩,⟨(R u70 Z661 70),(R u65 Z1670 65),Z2413,Z3380⟩,⟨(R u84 Z979 84),(R u6 Z1912 6),(R Z2752 u113 113),Z3757⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3973,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1347 u59 59),Z2158,(R u121 Z2940 121)⟩,⟨⟨Z513,Z4114,Z513,Z513⟩,Z1525,Z2339,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u7 Z700 7),(R u114 Z1736 114),Z2437,Z3469⟩,⟨Z1034,Z1958,Z2787,Z3833⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3997,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u84 Z1409 84),(R Z2222 u123 123),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z575,Z4137,Z575,Z575⟩,(R u96 Z1565 96),Z2365,Z3296⟩,⟨(R Z763 u32 32),Z1802,(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3598⟩,⟨(R u70 Z1095 70),(R u71 Z2002 71),Z2820,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),Z2059,Z2859⟩,⟨⟨Z421,(R Z4052 u26 26),Z421,Z421⟩,Z1457,Z2270,(R u121 Z3144 121)⟩,⟨(R Z627 u69 69),(R u96 Z1629 96),Z2394,Z3327⟩,⟨(R u84 Z882 84),Z1881,Z2722,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1235 57),(R u121 Z2100 121),(R Z2908 u116 116)⟩,⟨⟨Z480,Z4076,Z480,Z480⟩,(R u96 Z1509 96),Z2324,Z3202⟩,⟨(R u70 Z670 70),(R u65 Z1684 65),Z2418,Z3386⟩,⟨(R u84 Z988 84),(R u6 Z1923 6),Z2761,Z3762⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3977,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1371 u89 89) u123 123),Z2168,(R u121 Z2975 121)⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,Z1545,Z2343,Z3252⟩,⟨(R u71 Z717 71),Z1751,(R (R Z2461 u44 44) u64 64),Z3505⟩,⟨Z1045,(R u7 Z1971 7),(R u114 Z2792 114),Z3854⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4007,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1413 96),Z2253,(R u57 Z3106 57)⟩,⟨⟨Z580,Z4143,Z580,Z580⟩,(R u96 Z1570 96),Z2369,(R u96 Z3300 96)⟩,⟨(R u96 Z777 96),(R Z1824 u44 44),(R u114 (R Z2592 u113 113) 114),Z3610⟩,⟨(R u70 Z1103 70),Z2013,Z2834,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3935,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1184 u20 20) u32 32),Z2063,(R Z2880 u64 64)⟩,⟨⟨Z448,(R Z4058 u26 26),Z448,Z448⟩,(R Z1476 u89 89),Z2275,Z3155⟩,⟨(R u6 Z638 6),(R u96 Z1637 96),Z2399,Z3341⟩,⟨(R (R Z921 u20 20) u51 51),Z1889,Z2728,Z3719⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3960,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1319 u89 89),(R u121 Z2107 121),(R u57 Z2923 57)⟩,⟨⟨Z493,Z4082,Z493,Z493⟩,Z1513,Z2328,Z3208⟩,⟨(R u70 Z677 70),Z1698,Z2422,Z3415⟩,⟨(R (R u84 Z1001 84) u116 116),(R u70 Z1940 70),(R Z2776 u50 50),Z3806⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3983 u26 26),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1375,(R (R Z2194 u44 44) u59 59),(R u121 Z2979 121)⟩,⟨⟨Z527,Z4124,Z527,Z527⟩,Z1550,Z2356,(R Z3260 u123 123)⟩,⟨(R u71 Z726 71),Z1777,Z2483,Z3550⟩,⟨Z1057,(R u7 Z1978 7),(R u114 Z2797 114),Z3861⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4016 u26 26),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1417,Z2257,(R u57 Z3116 57)⟩,⟨⟨(R Z601 u5 5),Z4158,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1578,Z2377,(R u96 Z3305 96)⟩,⟨Z787,Z1830,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3641⟩,⟨(R u7 Z1120 7),Z2025,(R u115 Z2838 115),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1139 71),Z2042,(R u115 Z2844 115)⟩,⟨⟨(R u1 Z379 1),Z4028,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1428,Z2262,(R u57 Z3124 57)⟩,⟨⟨Z612,Z4163,Z612,Z612⟩,(R u96 Z1617 96),Z2384,Z3311⟩,⟨(R u65 Z830 65),(R Z1851 u116 116),Z2700,Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3944,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u96 (R u84 Z1200 84) 96),(R u57 Z2074 57),Z2887⟩,⟨⟨Z460,Z4063,Z460,Z460⟩,Z1481,Z2301,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u6 Z650 6),(R u1 Z1650 1),Z2410,Z3373⟩,⟨(R u115 Z937 115),(R Z1901 u69 69),(R Z2748 u113 113),Z3739⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3970,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1344 u59 59),(R (R Z2141 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z507,Z4102,Z507,Z507⟩,(R u96 Z1520 96),Z2333,Z3231⟩,⟨(R u7 Z694 7),(R u114 Z1727 114),Z2432,Z3441⟩,⟨Z1019,(R u70 Z1949 70),(R u114 Z2784 114),Z3828⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3991,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 (R u84 Z1406 84) 96),(R Z2219 u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z562,Z4131,Z562,Z562⟩,(R u96 Z1562 96),Z2361,Z3293⟩,⟨Z735,(R u115 Z1789 115),(R u57 Z2505 57),Z3591⟩,⟨(R u70 Z1089 70),(R u71 Z1997 71),Z2810,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1150 71),Z2049,(R u115 Z2849 115)⟩,⟨⟨(R u65 Z403 65),(R Z4048 u26 26),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1451,Z2266,(R u121 Z3138 121)⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,(R u96 Z1623 96),Z2389,Z3320⟩,⟨Z876,(R Z1875 u5 5),Z2707,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3950,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1231 57),(R u121 Z2093 121),Z2900⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,(R (R Z1503 u26 26) u32 32),Z2315,Z3198⟩,⟨(R u70 Z664 70),(R u65 Z1673 65),Z2414,Z3382⟩,⟨(R u84 Z980 84),(R u6 Z1915 6),Z2753,Z3758⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3974,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1348 u59 59),Z2164,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123)⟩,⟨⟨Z516,Z4115,Z516,Z516⟩,Z1526,Z2340,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z703 7),Z1741,(R (R Z2456 u44 44) u64 64),Z3472⟩,⟨Z1037,(R u7 Z1965 7),Z2788,Z3835⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3999,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u84 Z1410 84),Z2250,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨Z576,Z4138,Z576,Z576⟩,(R u96 Z1566 96),Z2366,(R u96 Z3297 96)⟩,⟨Z769,(R Z1820 u44 44),(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3599⟩,⟨(R u70 Z1099 70),(R u71 Z2003 71),Z2821,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3932,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1156 71),Z2060,Z2860⟩,⟨⟨Z425,(R Z4053 u26 26),Z425,Z425⟩,Z1462,Z2271,(R u121 Z3148 121)⟩,⟨(R Z630 u69 69),(R u96 Z1634 96),Z2395,Z3328⟩,⟨(R u114 (R u84 Z884 84) 114),Z1883,Z2723,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3957,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1316 u89 89),(R u121 Z2102 121),Z2909⟩,⟨⟨Z481,Z4079,Z481,Z481⟩,(R u96 Z1510 96),Z2325,Z3205⟩,⟨(R u70 Z673 70),(R Z1687 u113 113),Z2419,Z3388⟩,⟨(R u84 Z989 84),(R u6 Z1924 6),Z2762,Z3763⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3978,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1372 u89 89) u123 123),Z2170,(R u121 Z2976 121)⟩,⟨⟨Z524,Z4121,Z524,Z524⟩,Z1546,Z2345,Z3257⟩,⟨(R u71 Z720 71),(R Z1769 u51 51),Z2467,Z3545⟩,⟨Z1048,(R u7 Z1974 7),Z2793,Z3858⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4009,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1414 96),Z2254,(R u57 Z3110 57)⟩,⟨⟨Z590,Z4144,Z590,Z590⟩,Z1573,Z2371,Z3301⟩,⟨Z778,(R Z1825 u44 44),(R u115 Z2639 115),Z3613⟩,⟨Z1105,Z2016,Z2835,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3936,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1189 u20 20) u32 32),Z2064,(R Z2881 u64 64)⟩,⟨⟨Z450,(R Z4059 u26 26),Z450,Z450⟩,(R Z1477 u89 89),Z2276,Z3158⟩,⟨(R u6 Z641 6),(R u96 Z1638 96),Z2401,Z3351⟩,⟨(R u84 Z926 84),Z1890,Z2729,Z3722⟩⟩,⟨⟨⟨Z189,Z3961,Z189,Z189⟩,(R Z1320 u89 89),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨⟨Z495,Z4085,Z495,Z495⟩,Z1516,Z2329,Z3209⟩,⟨(R u70 Z679 70),Z1704,Z2424,Z3417⟩,⟨(R (R u84 Z1002 84) u116 116),(R u70 Z1941 70),(R u114 Z2780 114),Z3817⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3984 u26 26),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1385,(R (R Z2195 u44 44) u59 59),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,Z1552,Z2357,(R Z3262 u123 123)⟩,⟨(R u71 Z727 71),(R u115 Z1778 115),Z2484,Z3572⟩,⟨(R u6 Z1071 6),(R u71 Z1988 71),Z2803,Z3862⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4017,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 (R u84 Z1418 84) 96),Z2258,(R u57 Z3117 57)⟩,⟨⟨(R Z602 u5 5),Z4159,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1579,Z2380,(R u96 Z3306 96)⟩,⟨(R u1 Z804 1),(R Z1846 u116 116),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3642⟩,⟨(R u7 Z1126 7),Z2028,(R u115 Z2839 115),(R Z3907 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1144 71),Z2043,(R u115 Z2845 115)⟩,⟨⟨(R u1 Z382 1),Z4029,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1431,Z2263,(R u121 Z3132 121)⟩,⟨⟨Z613,Z4164,Z613,Z613⟩,(R u96 Z1619 96),Z2385,Z3317⟩,⟨(R (R Z840 u89 89) u113 113),Z1852,Z2701,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3947 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u96 Z1204 96),(R u57 Z2076 57),Z2888⟩,⟨⟨Z466,Z4066,Z466,Z466⟩,Z1490,Z2302,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u6 Z651 6),(R u1 Z1653 1),Z2411,Z3375⟩,⟨(R u115 Z939 115),(R Z1902 u69 69),(R Z2749 u113 113),Z3754⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3971,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1345 u59 59),(R (R Z2143 u44 44) u58 58),(R u121 Z2931 121)⟩,⟨⟨Z510,Z4112,Z510,Z510⟩,(R u96 Z1522 96),Z2335,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u7 Z695 7),(R u114 Z1731 114),Z2433,Z3443⟩,⟨Z1022,(R u70 Z1950 70),(R u114 Z2785 114),Z3829⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3993,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1407 96),(R Z2220 u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z568,Z4132,Z568,Z568⟩,(R u96 Z1563 96),Z2362,(R u96 Z3294 96)⟩,⟨Z739,Z1794,(R u57 Z2506 57),Z3593⟩,⟨(R u70 Z1091 70),(R u71 Z1999 71),Z2814,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3929,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1152 71),Z2051,(R u115 Z2850 115)⟩,⟨⟨(R u65 Z405 65),(R Z4049 u26 26),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1453,Z2267,(R u121 Z3142 121)⟩,⟨Z622,(R u96 Z1625 96),Z2390,Z3321⟩,⟨(R u114 Z878 114),Z1879,Z2713,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3951,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1232 57),(R u121 Z2096 121),(R Z2906 u116 116)⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,(R (R Z1504 u26 26) u32 32),Z2320,Z3200⟩,⟨(R u70 Z667 70),(R u65 Z1679 65),Z2415,Z3384⟩,⟨(R u84 Z982 84),(R u6 Z1918 6),Z2755,Z3759⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3975,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1369 u89 89),Z2166,(R u121 Z2973 121)⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,Z1532,Z2341,Z3246⟩,⟨(R u7 Z706 7),Z1746,(R (R Z2458 u44 44) u64 64),Z3475⟩,⟨Z1039,(R u7 Z1967 7),(R u114 Z2790 114),Z3837⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4000,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1411,Z2251,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z578,Z4139,Z578,Z578⟩,(R u96 Z1567 96),Z2367,Z3298⟩,⟨(R u96 Z771 96),(R Z1821 u44 44),(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3602⟩,⟨(R u70 Z1100 70),(R u71 Z2004 71),(R Z2829 u51 51),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1158,Z2061,Z2865⟩,⟨⟨Z434,(R Z4054 u26 26),Z434,Z434⟩,Z1468,Z2273,(R u121 Z3149 121)⟩,⟨Z633,(R u96 Z1635 96),Z2396,Z3331⟩,⟨(R u114 (R u84 Z886 84) 114),Z1884,Z2724,Z3716⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3958,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1317 u89 89),(R u121 Z2104 121),(R Z2910 u116 116)⟩,⟨⟨Z484,Z4080,Z484,Z484⟩,(R u96 Z1511 96),Z2326,Z3206⟩,⟨(R u70 Z674 70),Z1693,Z2420,Z3390⟩,⟨(R u84 Z991 84),(R u70 Z1935 70),Z2767,Z3795⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3979,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1373 u123 123),(R (R Z2191 u44 44) u59 59),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1547,Z2346,(R Z3258 u123 123)⟩,⟨(R u71 Z721 71),(R Z1772 u51 51),Z2470,Z3546⟩,⟨(R Z1051 u69 69),(R u7 Z1976 7),Z2794,Z3859⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4011,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u84 Z1415 84),Z2255,(R u57 Z3111 57)⟩,⟨⟨Z596,Z4145,Z596,Z596⟩,Z1575,Z2372,(R u96 Z3303 96)⟩,⟨(R u96 Z781 96),Z1826,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3632⟩,⟨Z1110,Z2019,Z2836,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3937,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u96 Z1191 96),(R u57 Z2067 57),(R Z2883 u64 64)⟩,⟨⟨Z451,(R Z4060 u26 26),Z451,Z451⟩,Z1478,Z2297,Z3178⟩,⟨(R u6 Z642 6),(R u96 Z1639 96),Z2404,Z3353⟩,⟨(R u115 (R u84 Z928 84) 115),Z1892,Z2736,Z3733⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3963,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1322,Z2117,(R u57 Z2926 57)⟩,⟨⟨Z501,Z4086,Z501,Z501⟩,Z1517,Z2330,Z3210⟩,⟨Z682,(R Z1716 u50 50),Z2425,Z3427⟩,⟨(R (R u84 Z1003 84) u116 116),(R u70 Z1944 70),Z2781,Z3823⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3985,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R Z1396 u20 20) u26 26) u32 32),Z2201,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z530,Z4128,Z530,Z530⟩,Z1553,Z2358,(R Z3263 u123 123)⟩,⟨(R u71 Z729 71),(R u115 Z1780 115),Z2485,Z3575⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),Z2806,Z3863⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4018,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u96 (R u84 Z1419 84) 96),Z2259,(R u57 Z3118 57)⟩,⟨⟨Z607,Z4160,Z607,Z607⟩,Z1586,Z2381,(R u96 Z3308 96)⟩,⟨(R u1 Z808 1),(R Z1848 u116 116),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3644⟩,⟨(R u7 Z1127 7),Z2034,Z2840,(R Z3908 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368195 ok2368195)
