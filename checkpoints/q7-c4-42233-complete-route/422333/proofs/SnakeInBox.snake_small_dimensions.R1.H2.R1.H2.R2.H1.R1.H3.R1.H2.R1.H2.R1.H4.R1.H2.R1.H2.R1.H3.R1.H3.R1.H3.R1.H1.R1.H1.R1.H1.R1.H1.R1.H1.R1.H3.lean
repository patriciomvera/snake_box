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
private def s2176902 : Store4 := (node (node (node (node (node (lf 1204357) (lf 16711622839) (lf 8265136760400524181660) (lf 3514795)) (node (lf 10134659219) (lf 1153025970560958624) (lf 130857723322570) (lf 17046683655)) (node (lf 10537361557) (lf 15906513101) (lf 16980582645) (lf 136353669906516)) (node (lf 102815948431523) (lf 999917878962176198) (lf 17249067233) (lf 102815948431523))) (node (node (lf 1613957) (lf 104466155389082) (lf 140202833862875) (lf 3416479)) (node (lf 702645114753925252) (lf 14295834821) (lf 139104127639725) (lf 15033171985)) (node (lf 12819112095) (lf 16040714443) (lf 140754200232120) (lf 136354475212896)) (node (lf 12684992677) (lf 136903762026697) (lf 3178761) (lf 12684992677))) (node (node (lf 630801) (lf 69823216672815) (lf 9371954918371161129118) (lf 14362386518)) (node (lf 7896026205551422750854) (lf 57729259987013) (lf 132507192090831) (lf 131951596797976)) (node (lf 15100813471) (lf 8855446076609906966672) (lf 141304224719069) (lf 15100813471)) (node (lf 12819226791) (lf 120410684874907) (lf 3277089) (lf 12819226791))) (node (node (lf 1302663) (lf 12819341497) (lf 9445746396616225063072) (lf 13422362631)) (node (lf 102815008792731) (lf 129207314784459) (lf 62129722695761) (lf 119859250413626)) (node (lf 1433767) (lf 186922681532436) (lf 141304358756543) (lf 1433767)) (node (lf 1396149973103861782) (lf 123709890978005) (lf 3457353) (lf 1396149973103861782)))) (node (node (node (lf 1335431) (lf 2039993) (lf 53332690034775) (lf 3457393)) (node (lf 14161207443) (lf 13624713411) (lf 1941613) (lf 12214255633)) (node (lf 14832378013) (lf 1695823) (lf 16980549845) (lf 123159664394326)) (node (lf 129205167055019) (lf 123709622509781) (lf 141304224686305) (lf 129205167055019))) (node (node (lf 581639) (lf 8389107741) (lf 140202833862863) (lf 3408255)) (node (lf 47832446984211) (lf 47834058006599) (lf 139104396091597) (lf 16107044881)) (node (lf 14966579355) (lf 1712209) (lf 1024059) (lf 136355146301546)) (node (lf 3288719399) (lf 123709622395033) (lf 3244301) (lf 3288719399))) (node (node (lf 1679505) (lf 12819325103) (lf 1585320401457348688) (lf 15704563818)) (node (lf 18143619751945) (lf 12101532530700077006856) (lf 16175194287) (lf 102266795671606)) (node (lf 8264866511433774596240) (lf 14698586323) (lf 139104664527069) (lf 8264866511433774596240)) (node (lf 1450033) (lf 990912328639266970) (lf 3506485) (lf 1450033))) (node (node (lf 1695903) (lf 12819308705) (lf 15839297700) (lf 14362402902)) (node (lf 120409073885339) (lf 129207314768067) (lf 13577312605488242360368) (lf 138550948364346)) (node (lf 11879637157) (lf 134705007239381) (lf 140754602934462) (lf 11879637157)) (node (lf 104465954168998) (lf 121510733455565) (lf 3490133) (lf 104465954168998)))) (node (node (node (lf 1597603) (lf 105016045559963) (lf 69825498701911) (lf 3408249)) (node (lf 1946361877) (lf 14161633475) (lf 13429788191944845393964) (lf 13422362641)) (node (lf 8117414157133615939732) (lf 7449731143) (lf 206716307046456) (lf 139652339056726)) (node (lf 4094042157) (lf 136904298930391) (lf 17249018081) (lf 4094042157))) (node (node (lf 1630343) (lf 16980091067) (lf 122610245099679) (lf 1089553)) (node (lf 118207768879251) (lf 13893181639) (lf 9298240007368015970476) (lf 16912449553)) (node (lf 8191210140627843104918) (lf 114912858317001) (lf 876635) (lf 139654083887216)) (node (lf 7449468967) (lf 8265118743802991411352) (lf 3211535) (lf 7449468967))) (node (node (lf 918828892453732484) (lf 12819292319) (lf 123710025212121) (lf 16912523388)) (node (lf 10330428900450345582600) (lf 936859236700815496) (lf 16040943823) (lf 119858981978166)) (node (lf 93469629776035) (lf 14430134467) (lf 1153060609204125884) (lf 93469629776035)) (node (lf 1450157) (lf 68725987057755) (lf 3522871) (lf 1450157))) (node (node (lf 139273) (lf 17248526513) (lf 1949894) (lf 15033491552)) (node (lf 837756402579759250) (lf 1679437) (lf 1153054011731837136) (lf 128656283091016)) (node (lf 11879620745) (lf 9002984002601856041108) (lf 141304359002353) (lf 11879620745)) (node (lf 104465886920854) (lf 139103053766813) (lf 3490135) (lf 104465886920854)))) (node (node (node (lf 303109) (lf 104466222637226) (lf 69825364451415) (lf 3506553)) (node (lf 86321931657363) (lf 13490495683) (lf 16980484331) (lf 14362001425)) (node (lf 6375612447) (lf 14966989007) (lf 140754200461528) (lf 136354072559706)) (node (lf 12684992683) (lf 136903762043033) (lf 3416479) (lf 12684992683))) (node (node (lf 13490135177) (lf 16980091037) (lf 140202699579551) (lf 12214902838)) (node (lf 118209782145171) (lf 14430101703) (lf 69826572574799) (lf 100065759117336)) (node (lf 10625473221738958618640) (lf 123709085556937) (lf 8389501021) (lf 10625473221738958618640)) (node (lf 16040468655) (lf 122610379350227) (lf 3375385) (lf 16040468655))) (node (node (lf 9961593105864873607174) (lf 140200551866551) (lf 9445746397716005191888) (lf 1187975)) (node (lf 7969822186296669536392) (lf 113813212455107) (lf 17114718415) (lf 136351656640566)) (node (lf 1417381) (lf 8043744303020015894674) (lf 8523604031) (lf 1417381)) (node (lf 169328549068820) (lf 68725987057749) (lf 3309887) (lf 169328549068820))) (node (node (lf 1187977) (lf 855787295642878112) (lf 66528037642313) (lf 16643981319)) (node (lf 4093911069) (lf 14832738507) (lf 1153054011731607728) (lf 119860995244116)) (node (lf 101166211170440) (lf 188022797295638) (lf 141304358969569) (lf 101166211170440)) (node (lf 66524279136281) (lf 139103322218701) (lf 3408225) (lf 66524279136281))))) (node (node (node (node (lf 1335429) (lf 12416639129) (lf 9298154428528259072156) (lf 3309933)) (node (lf 10403094675) (lf 1153024871049330848) (lf 130857723322538) (lf 17046757502)) (node (lf 12684861595) (lf 14832738501) (lf 2040053) (lf 138552693194836)) (node (lf 129204227498147) (lf 999917878962176150) (lf 141304224751857) (lf 129204227498147))) (node (node (lf 73735) (lf 1548349) (lf 123710025195679) (lf 3441021)) (node (lf 954848892909928580) (lf 14295867589) (lf 16980517101) (lf 15033573472)) (node (lf 14966595743) (lf 14966972615) (lf 1040509) (lf 138553498501216)) (node (lf 15906218149) (lf 119311307448473) (lf 3211529) (lf 15906218149))) (node (node (lf 9887797121271134814212) (lf 69823216672799) (lf 9371954918370892693662) (lf 14630821978)) (node (lf 1253401) (lf 57729796874311) (lf 132507192090799) (lf 136349643374616)) (node (lf 10805813401) (lf 8855446076609906933904) (lf 141304224719037) (lf 10805813401)) (node (lf 16040452263) (lf 999920078253867210) (lf 3211569) (lf 16040452263))) (node (node (lf 1433735) (lf 12819341489) (lf 16443613349) (lf 14227767303)) (node (lf 120407194837147) (lf 120410416439491) (lf 13577312605488510992464) (lf 123157785346106)) (node (lf 1499303) (lf 1531274456545656852) (lf 140203773386943) (lf 1499303)) (node (lf 1396146674501730326) (lf 123709890977997) (lf 3375445) (lf 1396146674501730326)))) (node (node (node (lf 1597575) (lf 16711622809) (lf 69825498701915) (lf 3482023)) (node (lf 14161240211) (lf 14161584323) (lf 68727060930667) (lf 12215001142)) (node (lf 12684861589) (lf 5436465223) (lf 2007253) (lf 128657222615126)) (node (lf 129205167022243) (lf 136903762043093) (lf 17249050865) (lf 129205167022243))) (node (node (lf 1122439) (lf 11658900734477227884572) (lf 140202833862815) (lf 1089543)) (node (lf 47832447049751) (lf 12027628456416746422278) (lf 139104396091565) (lf 16107315312)) (node (lf 12819095703) (lf 62128917192783) (lf 1040491) (lf 138554169589866)) (node (lf 4228259887) (lf 136904298930329) (lf 3260685) (lf 4228259887))) (node (node (lf 1417373) (lf 12819325087) (lf 1585320401457348640) (lf 16643981317)) (node (lf 31338296188937) (lf 119310502125765) (lf 140203907735759) (lf 109963377180726)) (node (lf 11208532131) (lf 14295916739) (lf 139104664527037) (lf 11208532131)) (node (lf 1369121227842879504) (lf 999919527894007962) (lf 3359031) (lf 1369121227842879504))) (node (node (lf 1695919) (lf 17248542897) (lf 16376168612) (lf 14630469639)) (node (lf 102815008776339) (lf 981897982156300482) (lf 13577312604388730732592) (lf 139650460008506)) (node (lf 12416508069) (lf 121510330671253) (lf 1153061708313116862) (lf 12416508069)) (node (lf 104465954168982) (lf 139103053766869) (lf 3359063) (lf 104465954168982)))) (node (node (node (lf 873787397950718084) (lf 103916399583387) (lf 53332690001951) (lf 3424633)) (node (lf 5704458261) (lf 945866985711370435) (lf 16175177963) (lf 13422960712)) (node (lf 1302559) (lf 7449862223) (lf 25233924152) (lf 123159932829786)) (node (lf 7315267629) (lf 123709622509721) (lf 17248952545) (lf 7315267629))) (node (node (lf 1122313) (lf 139100906021037) (lf 140202699612367) (lf 1187973)) (node (lf 118208171548823) (lf 14430052551) (lf 1957999) (lf 16912621692)) (node (lf 1318945) (lf 123709085573321) (lf 876603) (lf 138555109113976)) (node (lf 7449600047) (lf 9150562459341049888920) (lf 3260687) (lf 7449600047))) (node (node (lf 253969) (lf 17114325175) (lf 141302345490653) (lf 17046683653)) (node (lf 6789122479188201341064) (lf 972888033719779464) (lf 16040943791) (lf 123157516910646)) (node (lf 1351717) (lf 14430134419) (lf 1153060608667254972) (lf 1351717)) (node (lf 1974449) (lf 51133398294605) (lf 3277117) (lf 1974449))) (node (node (lf 270353) (lf 17248526497) (lf 1949862) (lf 15704342535)) (node (lf 981886983952629915) (lf 7315497029) (lf 1153054011731837104) (lf 136352864600136)) (node (lf 828759099600830600) (lf 9003002017000365523092) (lf 141304359002337) (lf 828759099600830600)) (node (lf 1515577) (lf 123709890928845) (lf 3539287) (lf 1515577)))) (node (node (node (lf 1122437) (lf 104466222637210) (lf 69825364418639) (lf 3187075)) (node (lf 117108257235091) (lf 13758931139) (lf 15906726093) (lf 14362484822)) (node (lf 4228112407) (lf 16040730831) (lf 140754200461496) (lf 138553095848026)) (node (lf 15906218155) (lf 123709622493385) (lf 3449251) (lf 15906218155))) (node (node (lf 7379382255801213173892) (lf 1135011022429847708) (lf 9371954918371161194702) (lf 12483338298)) (node (lf 7895918115861830975622) (lf 7896134315035445444742) (lf 69826572574767) (lf 116558433779736)) (node (lf 10625756950164884652048) (lf 132505178579145) (lf 68726792364093) (lf 10625756950164884652048)) (node (lf 11745452199) (lf 122610379350171) (lf 3490073) (lf 11745452199))) (node (node (lf 1302673) (lf 140200551866543) (lf 8302034753247350751392) (lf 10200743943)) (node (lf 7969822190145161576584) (lf 120410416455883) (lf 17114718383) (lf 138550679928886)) (node (lf 1368103) (lf 1744981) (lf 1720444884026638398) (lf 1368103)) (node (lf 169328817504276) (lf 53332555767837) (lf 3547567) (lf 169328817504276))) (node (node (lf 1319057) (lf 1153025970829459632) (lf 131407546245291) (lf 16644104312)) (node (lf 6241394717) (lf 15906480331) (lf 1153054011597390000) (lf 123159530176596)) (node (lf 101166882275464) (lf 188022327394326) (lf 17249067257) (lf 101166882275464)) (node (lf 8120639513) (lf 139103322218653) (lf 3440993) (lf 8120639513))))) (node (node (node (node (lf 1597573) (lf 16711622839) (lf 9298167940976408625308) (lf 3285391)) (node (lf 14161191059) (lf 4765294659) (lf 129758144315562) (lf 10200743953)) (node (lf 14832345243) (lf 15906480325) (lf 16712114389) (lf 139652204838996)) (node (lf 129205167038635) (lf 972895731106496662) (lf 141304224751841) (lf 129205167038635))) (node (node (lf 188423) (lf 8389107771) (lf 140202833862871) (lf 3359103)) (node (lf 1237015) (lf 7822338331541218279556) (lf 16175177933) (lf 15704342545)) (node (lf 10671579287) (lf 16040714439) (lf 1024107) (lf 139653010145376)) (node (lf 15906349229) (lf 136903762026649) (lf 3227913) (lf 15906349229))) (node (node (lf 1286289) (lf 11732696719070832476190) (lf 9371950412022486253726) (lf 15033475168)) (node (lf 18143619768341) (lf 12101532530700077023300) (lf 17114734831) (lf 138548666662936)) (node (lf 15100813469) (lf 8855446076609772716176) (lf 141304224653533) (lf 15100813469)) (node (lf 16040583343) (lf 999920078253867162) (lf 3375413) (lf 16040583343))) (node (node (lf 1695879) (lf 12819341473) (lf 16376496324) (lf 14228185172)) (node (lf 102814874558611) (lf 129206509461699) (lf 13577312605488510992432) (lf 128655343566906)) (node (lf 11745419427) (lf 121510599237843) (lf 140754603065566) (lf 11745419427)) (node (lf 105015777091751) (lf 139103322218715) (lf 3391829) (lf 105015777091751)))) (node (node (node (lf 1335443) (lf 16711622809) (lf 53332690034719) (lf 3252619)) (node (lf 945840594210685075) (lf 13624729795) (lf 68727060930637) (lf 12482723857)) (node (lf 14832345237) (lf 6376005711) (lf 2039929) (lf 136353804124246)) (node (lf 837765199746654370) (lf 119311441764505) (lf 17249050849) (lf 837765199746654370))) (node (node (lf 1237127) (lf 12685107373) (lf 122610245099727) (lf 1106053)) (node (lf 87421443301523) (lf 113812943986883) (lf 16980484301) (lf 16643981329)) (node (lf 14966579351) (lf 62128917192781) (lf 1040475) (lf 139653681234026)) (node (lf 7449485359) (lf 136903761928345) (lf 3293453) (lf 7449485359))) (node (node (lf 1679517) (lf 17114325179) (lf 1585320401457250336) (lf 16644087928)) (node (lf 10330428896601853558792) (lf 119311039013063) (lf 140203907735727) (lf 116560447045686)) (node (lf 11476967587) (lf 14295916691) (lf 1153060609204256988) (lf 11476967587)) (node (lf 1450159) (lf 1810525) (lf 3408183) (lf 1450159))) (node (node (lf 927837191354318982) (lf 12685090977) (lf 134156257886372) (lf 14630838362)) (node (lf 120409073901723) (lf 1053955576194228418) (lf 132507192107217) (lf 116561655005256)) (node (lf 12416589991) (lf 9003002018649834406084) (lf 140203706269886) (lf 12416589991)) (node (lf 101167352037526) (lf 121510733455517) (lf 3408215) (lf 101167352037526)))) (node (node (node (lf 73733) (lf 105015911211163) (lf 69825498701903) (lf 3449251)) (node (lf 5704491029) (lf 1613893) (lf 132507057873101) (lf 14227767313)) (node (lf 2214846487) (lf 14027448523) (lf 206716307046456) (lf 128657491050586)) (node (lf 4094009381) (lf 136903762043081) (lf 9482770506747171700960) (lf 4094009381))) (node (node (lf 9739988966106397196292) (lf 139100906021021) (lf 140202699612319) (lf 10201636888)) (node (lf 118209782161559) (lf 13893165251) (lf 69826572574827) (lf 17046683665)) (node (lf 53328528793625) (lf 132505178595529) (lf 745531) (lf 139654620758136)) (node (lf 11879702695) (lf 9150593986187843141784) (lf 3293455) (lf 11879702695))) (node (node (lf 385041) (lf 17114325167) (lf 123710025113761) (lf 17046741118)) (node (lf 7969714099905612644488) (lf 972891882211819656) (lf 140203773485263) (lf 128655075131446)) (node (lf 1351843) (lf 14698569923) (lf 1139544861982818492) (lf 1351843)) (node (lf 169328817668132) (lf 68725718605909) (lf 3211583) (lf 169328817668132))) (node (node (lf 401425) (lf 17248493745) (lf 1622182) (lf 15704580202)) (node (lf 1286173) (lf 14027432139) (lf 1085498367919390896) (lf 139651399532616)) (node (lf 101166882275492) (lf 1761367) (lf 17249067261) (lf 101166882275492)) (node (lf 3825655833) (lf 139103322218709) (lf 3318163) (lf 3825655833)))) (node (node (node (lf 1220741) (lf 855787295844155546) (lf 123710025195735) (lf 3219847)) (node (lf 117108525670547) (lf 14295802051) (lf 15906726061) (lf 14630469649)) (node (lf 10805829787) (lf 13893198023) (lf 1153058410180837560) (lf 139652607492186)) (node (lf 11879686309) (lf 136904298930389) (lf 3514795) (lf 11879686309))) (node (node (lf 237585) (lf 1564735) (lf 8265145767599913156766) (lf 14227767301)) (node (lf 7896026202252887867526) (lf 1646665) (lf 16175194347) (lf 119856968712216)) (node (lf 10805829789) (lf 132506252353741) (lf 1711436585126035516) (lf 10805829789)) (node (lf 12819226795) (lf 121510733373595) (lf 3178785) (lf 12819226795))) (node (node (lf 1433745) (lf 140200551866527) (lf 9445746397716005126304) (lf 10201653272)) (node (lf 7969822190145161560200) (lf 129206509478091) (lf 9372026984762365821102) (lf 139650191573046)) (node (lf 12282290339) (lf 186923151433796) (lf 141304358887647) (lf 12282290339)) (node (lf 1387141674337337364) (lf 68725987057693) (lf 3162439) (lf 1387141674337337364))) (node (node (lf 1450129) (lf 1153025970829459616) (lf 130307900137643) (lf 16912449543)) (node (lf 4093878293) (lf 14027432133) (lf 2007251) (lf 128657088397396)) (node (lf 101166882259080) (lf 1540282755446259734) (lf 141304358904033) (lf 101166882259080)) (node (lf 1515703) (lf 139103053717709) (lf 3473761) (lf 1515703))))) (node (node (node (node (lf 1204359) (lf 1515673) (lf 1826911) (lf 3441009)) (node (lf 10403111059) (lf 13356277955) (lf 130857655943338) (lf 10201735192)) (node (lf 10805813397) (lf 15906611405) (lf 2072821) (lf 119861129461846)) (node (lf 102816082649251) (lf 999917328870719638) (lf 17249050873) (lf 102816082649251))) (node (node (lf 319495) (lf 8389107757) (lf 123710025162911) (lf 3383707)) (node (lf 47832447000599) (lf 1630279) (lf 16175177901) (lf 15704662122)) (node (lf 12819095707) (lf 16040845519) (lf 1024091) (lf 131957099724906)) (node (lf 8707709976289488486564) (lf 136904298930377) (lf 3195149) (lf 8707709976289488486564))) (node (node (lf 1417361) (lf 12819325111) (lf 1843297) (lf 15704342533)) (node (lf 18143619768329) (lf 12101532530700077023240) (lf 16175194319) (lf 139648178307096)) (node (lf 15100813465) (lf 14430150867) (lf 141304224522429) (lf 15100813465)) (node (lf 8781505959783715651750) (lf 999920078253801626) (lf 3391797) (lf 8781505959783715651750))) (node (node (lf 1433759) (lf 17248542909) (lf 16376496292) (lf 14362001415)) (node (lf 120407060603027) (lf 129207314800843) (lf 13577312605488510795824) (lf 136351925076026)) (node (lf 12282290339) (lf 121510330785989) (lf 140754603065534) (lf 12282290339)) (node (lf 105015777091735) (lf 123709890977949) (lf 3424597) (lf 105015777091735)))) (node (node (node (lf 1597587) (lf 1531963) (lf 53332690001999) (lf 3375481)) (node (lf 1220629) (lf 14161600707) (lf 68727060930605) (lf 12483436602)) (node (lf 14832607389) (lf 7449747535) (lf 25233924200) (lf 138552827412566)) (node (lf 1053937981860438178) (lf 123709622509769) (lf 17249018097) (lf 1053937981860438178))) (node (node (lf 1368199) (lf 12685107357) (lf 140202699612375) (lf 1187845)) (node (lf 100615582834835) (lf 13490512067) (lf 16980484269) (lf 16644186232)) (node (lf 14966841503) (lf 62128917192777) (lf 1040443) (lf 138554572243056)) (node (lf 4228243495) (lf 9150593986187843240136) (lf 3162383) (lf 4228243495))) (node (node (lf 1679533) (lf 12819292335) (lf 1585320401323032608) (lf 16912449541)) (node (lf 10330428900450345598984) (lf 7969930299079227113608) (lf 17114718443) (lf 117659958689846)) (node (lf 11476983971) (lf 14698602707) (lf 1153060609204256956) (lf 11476983971)) (node (lf 16174686383) (lf 53332555817045) (lf 3506487) (lf 16174686383))) (node (node (lf 1187857) (lf 17248526521) (lf 16040648871) (lf 15033171975)) (node (lf 120409073868947) (lf 1053962173398221003) (lf 141303419363537) (lf 119860189937736)) (node (lf 12416589989) (lf 9003002018649834406036) (lf 141304359002361) (lf 12416589989)) (node (lf 855785096552431766) (lf 139103053766861) (lf 3424599) (lf 855785096552431766)))) (node (node (node (lf 172037) (lf 855787295844155546) (lf 69825498701855) (lf 3473785)) (node (lf 83418980732527781374738436) (lf 46734412161093) (lf 132507057873069) (lf 14228267092)) (node (lf 4228128799) (lf 14027448519) (lf 206716307046456) (lf 131956025983066)) (node (lf 11611234469) (lf 119311441666201) (lf 3219847) (lf 11611234469))) (node (node (lf 9740205138888510980100) (lf 16980091053) (lf 140202699579599) (lf 12214255621)) (node (lf 118208171532435) (lf 14430036163) (lf 62129856929839) (lf 17046839422)) (node (lf 53328528777241) (lf 132506252353743) (lf 2072701) (lf 139654889193596)) (node (lf 12819243183) (lf 1794139) (lf 3227925) (lf 12819243183))) (node (node (lf 647185) (lf 17114325151) (lf 141302345474265) (lf 1187847)) (node (lf 7969822190145161576596) (lf 972891882211803272) (lf 140203773485231) (lf 131953610063926)) (node (lf 11611185315) (lf 14698569875) (lf 2089087) (lf 11611185315)) (node (lf 169328817668116) (lf 53332555767885) (lf 3277119) (lf 169328817668116))) (node (node (lf 663569) (lf 17248428193) (lf 15973531814) (lf 16107044871)) (node (lf 2214830101) (lf 13758980293) (lf 9445818464107209818288) (lf 117661971955796)) (node (lf 96768164659336) (lf 188022797295686) (lf 141304358969585) (lf 96768164659336)) (node (lf 8120639543) (lf 123709890928797) (lf 3375457) (lf 8120639543)))) (node (node (node (lf 1351813) (lf 103366643761306) (lf 123710025195727) (lf 3391869)) (node (lf 117108525703317) (lf 13758963909) (lf 139104127639757) (lf 14630920282)) (node (lf 10805829783) (lf 14966972619) (lf 136905573990584) (lf 128657893703776)) (node (lf 15906250925) (lf 123709622493337) (lf 3383707) (lf 15906250925))) (node (node (lf 368657) (lf 69823216705591) (lf 9371954918371161194654) (lf 14228168788)) (node (lf 7896026205551489900678) (lf 44535120453701) (lf 140203907735787) (lf 128653061865496)) (node (lf 10805829785) (lf 8265082710607389065360) (lf 141304224719085) (lf 10805829785)) (node (lf 16040452267) (lf 122610245066907) (lf 3244321) (lf 16040452267))) (node (node (lf 1695889) (lf 9371806279240076607646) (lf 9445746397715736690848) (lf 12214255623)) (node (lf 87421711769747) (lf 120410282221763) (lf 1974385) (lf 116560715481146)) (node (lf 1368227) (lf 186923151433748) (lf 141304358887615) (lf 1368227)) (node (lf 1396149973103861798) (lf 68725718556749) (lf 3424585) (lf 1396149973103861798))) (node (node (lf 1712273) (lf 1153025970829394080) (lf 131407411765419) (lf 16912539772)) (node (lf 10805813403) (lf 14832771277) (lf 1999058) (lf 131955623329876)) (node (lf 102816082665643) (lf 122610110881991) (lf 17249067249) (lf 102816082665643)) (node (lf 12416639129) (lf 139103053717661) (lf 3490145) (lf 12416639129))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfe4256854c902b12842a6854f07f61e323fdc2b90ff5204e18182a49023132427c480f80f601fc34d86a30722117a406c80d095a12bc3a7805104721542406c54d0a9e08dc3a742cd87060b341c3480b823e04ac13f474f87e21d3a404c2530ad11ff610387fc900f0ac423842db89920b6a402c1d309f5200e2838550837305840bd81b908e520060e1817a8fff182c2f047fd828e036a3fdc4c708e11fe624484648fef0d2427f47f582b611da3f9c4c508e51fc63c286108fdf167c2f583768fdb140c28f45ef8c2a17ba3f5c75906ed1fa631385ea8fcf0e6428f47e5893215523ccc5b30c0a175a00bc799002d1f8e197844c8fc3080428f47df880e11323eec0ef04411f6e2528050882b10542ad47d9895213ea3ebc4a509f5005e2e38016895712a425547d58a0a0e8428f47d3848e07aa3e8c16308e5096612c821a8f9f10dc3e6c4d90ac91f2e15984708383070403647c98b3617ea3e3c6210b8d12ae25580508f8b18643e1c6010b751f0615983848f7f166c30947bd885e0f123ddc43700d91ee628085870a351ede0f5826f04351ed60e982808f6710b417383ca8f630e2c28c47af8412146a3d6c4c50acd1eae1fe854c8f5318443d3c6210c3d1e962c885188f4714141c5851e8f431d142e2479f8af6146a0f7c25303dd1e761a38389084a0e0a3cdc5e50f33166430885128f2f172c2cf860f0a251e5625984728f270ba41e5479183a605ea3c7c4a309f51e3611b80508b3b16742f4478b8a06146a3c4c1d90f0f17a430085c88f0b18842f246258c4e18923c1c6130c2a181a3c0c42f070d1dfe2f0860b0c2d1df628085870ef7080428d430980b20c2403640198aea153200bc019002e07623bcc2a105ad1dde24c854e8eeb0e8428c47738b1e146a3b8c2a708e91dbe26284f88e971d2c2e3476d856611d2112c22503a91dae246848f00850c162358467060a129c028474188d6119c18282a4830f0c940c3457789b60c9403642df8316121a16dc4c700d9061e0e2806c830315dc2b2417f81d203bc076817f002606040c3805105b601b20bfc0e901da0b7c171805102fe01b2109c2e90316004a108c2130e3e149429587230e4a08443a085750ac91d06109871f0a4a1c8c29587250d4614c438982110ce21d7412d876e8423084c38f85250e4614ac39282110ac619c435185310e261d740df855f84620862108c74104261c7c29587250a4a1c8c29887130d4619c43b5855f0ea20c841e183c709fa08442a8476b84261c7c29587250a4a1c8c3afc5750ad11d4612e825b00d91d06109871f0a4a1c8c298871307de1a8c32283f100a208cc29587250ce21d4410c821b033605fc076806d0e821daa3a8c2130e3e14ac3a8474d8a0e13fa3a5c6210c21084e3a587250d4619c43a681890eda01b412e875f0e46084c23f876f8aea159a3b6c75f0e461d2c392874d0426141c23e81850d46191416e8051046a1dae2ba854e8ed309342b6476784ba10e42b6474b8ebe1c8c109874d0312062c0c286a30ce21914296874b0e260ba417382e10eaa004c036805101de0fc43b14765811e07623afc2130e9a06240c581850d4619c432285230a4e1c9438982e905ce0b843aa801300da01443af80ef04ba043c10d4763843604bc1e2475f84261d340c4818b0d4619c432285230a4e1c9438982e90eba004c3abc0ef0789084e3a6818b0ce2191410987550e26149c39187570ebd1d8605381e08eb70de41af87598eb617aa3abc6450ce21d340c582130eaa1d62109c74d0312061435186710c8a084c3ab87250a4614b4391871301da03a4036849f00a212041f7832707851d5e109874d0312061435186710c8a1d5c39185270e2603b4074875d09ae01441e1830709011d5e3a68213042a133c27f87570acd084e10983cb0e26149c39184990902084c1e587598e2614b426787248eaf14fc240421384261d340c4818b030a1d5c389852d0a4e1c9439187590ebf126424047598ac6086a3abc6a30ce219141e4875d0e4a148c391875707e20142109c74d0312062c35186710c8a084c3ac872504621c8c29387130eaa0f2c3aec435086601b23adc59f0bc51d663a682130316061435186710c8a148c29687230e2608d4028875787de0f243aac35706aa004a3a7c3ef00a11d363a6821f0ce21a8c3a787250eae135c24384830e9a19143aa87230a4e1c4c173806d04b608823abc74f0e4a1d3412e82208eab08d424f474f8e9a1a8c32285230e461d3c10f874b8a461c8c11a874a8e9f121424f8235043d1d3635186710c8a1d3c081874d01da1d4c26b87250a461d2c391849f09091d4e2418487034a0bec028474d8e9a1d3a3a8c24d0e491d3e35186710c8a1d4c07680e904321d3c2418487093e0b9c391806d0a461d423a9c7130a5a1c9412682188ea3096c392474f824e1a8c3388645038a01b426a83210e4a1214291852d0e461c4c074849e8e9b1c4c29382310e451d2e35186450a4614b4391871304660b8402844d789ae135403645b18b621d2602185978b2e169a3a3c2e909091d1631385ca894312bc028449f8942127c02847438a121552156c4fd055a0b8c149474189fa14ac29887250e2610cc3a0832107960f0c10a85410ad11d0627e85650ada150410a83c48e7f0a24240473d86a20d4c009473b82be11d239cc16308e9) (q (ReplayFast.packedGroup 6 0x13fa28ec5070a8a1462065c8690d5612cc06280bb00fe01ec03c805d008a017c024851d0912151424c845f09ba1a8c20080cb0b320b5c34945998ae20cbc27186070c2a184c2cc8516819701ec03c83cd052a0a841b586930ae20cbc27186070c12185430585df0c2617f41648517089e032c0f980dd0d0d147634f851d0bfd1ede23c876f8a1e166e3f8835c8a3b141c2ba854f04461fe428986110c42171c0ea815308cd0e4e03f807d0fa5031605d80450092166c2238457018a1a6c40783890d5e100c22b83cd07121a5c1c7869307261a1c0fd876f0d5611e428e42bf88a20782062c2bf0d5e166c1ce83ab0d0e1a5c34f83cd018a1adc20c809306be178c31385eb10ce21aa062c59b057e1abc1d58687073a1a5c22b80bb079a15a411e80c50d1607d42e6c0a701260d7c0f087450bc50afe34f859b08ae02ec0228049079a0afc20c86b70f6e173420145e582b611d22e6c6970b9a0ea43fc86930ae201ec03c85150c22183c31086270bca172c1af808f0ad2114c11e868b03c21d8605287a88b9b1a5c28683750d0e0ecc0fd807f00fa01e441085690d161d8405385cd0ba218842ed85e50be60d7441a837a8f6f1a7c2cd83f50f6d1d8611e82530ec21a2a15fc69f0bfe166c15f84570ff307cc41842bf8b36115c05d83cd0a26184430b860f0c42182c31385e50c1217ac1bb887307ea1a5c1ae8295105a0ea43498571057e141c2b284b3098a1aac3fc84e2905b1a5c416868690e71a7c3dbc5270d651ea610380d28b370114024859b08011e3e2c1876f80fe01f43c745ff8a5a1ada2cfc4a309ed166e1b2836909fd16660fb84530d1515c623c85710d55114e2ba8808877718042ff42cf8f5214f212cc0a503c102ee43988770d6602ec12681e78a521a3a05dc87301761abc2bd807d00f6082414040c58af601f403d825304020a0205dc0c510ee1acc05d83e10a4e1a7a062c873079a21dc42186110b32114c309859b0bf6171c307859f0bd6079c34d876f0d56101c02f805b0d4610f442f844b07761a4c062868b03ce1a6c05d840700fe01ec03c837906ee219c05282a70d0e0e8c16780d4818b1acc294868f0f6e07fc343825904460de406281d68f6f094c03e807b008e011414087b704f1114e421860f0b3e17ac43b81e70d3621cc203807d00f6017c02d8047008a07cc0fb88310d16114c2b0843d04f20eec3dbc23b0f6e02941bc476f90e615fc3b788728bef1fa42fb476f80fe01f43b7487783ce02ec02f805b07d60fd421e487390e61acc43ac5230d6d079e05d850b03ce02ea439c0bb00be016c1f583f5088121c628484fe859f0dac167482580fa01ec2ba882490df1394436c4b30acd079e1a384fe8177012402280bb03ce1094217840090d7207c345486980fe01f425187d38b1613ea0f3c049008a1f4c20080bb069e1d340f34865852a1264232485f88f21fac222850e90ab024c0ec47eb865e11223e9c6b701761074296869e8f9307dc289479b8d2601fc03c82b305a91e1e049859d8f360d7a28ec0930b3a14520f3c0bb00920114202841d080502ee02f805b0176079c22140bb8092011405d84050842100a05dc507017613fa228c5f10c02173a101c3770eb20d720f3c4510d2e080c35781e7079a1474343882d0eb720fc289451d80f601e410380da888b1f24309420380be016c02480450406114c221856f0809080e34d869700f2079c03d820301b61a1c20383cd00fa011c022851d0a02024c1af85e30b3e17ac433868b05061f4c11d42038d361a5c20383cd0406083434343b98fd60d7a101c09306be178c2cf85eb10ce21520f3c0a50d2e1a6c20383cd00f601e43ad808f01261a1c10380dc81771a6c1e6805f00b6196402480450772100c22284010ae611440f387870112030405d807b00f2217c10180dc90b71fa4307478780f601e43c3868710be03523c3c69710721e1c42d807d00f609fa42dc5e30b3e17ac203856306f20ddc05382a70d16079423b478780fa01ec14141e787720124022840108a2100c02d805f088a15cc34b83cd00fa01ec0f3885b0d0e0a04111809306be1e1c4324867814e0de2432c1f303ad02ee02d8659011202ea42dc07b00f2016c32c885f01aa037404482030181079e27e86970d36101c42d868710be01ec03c805b0cb2035406e81e70112030242fc0450c660214051485b90be216c3574863814e21862cf85eb06f1217e11182530d1607e442ec0a701260de442b81d690b7098428e48598842117240fc07d00f2081440f48578fd2171242ac2010d1520fe03e807903e607e441f4853865e13aa428c32f09c5213e2e586270b7116c62d88058906301f403d81f710612136049836090970de434d457180fe01f42b8876e9093141c415484780fa01ec0f981f704f2091c3454845849a09fa421c07d00f2144c420c1f303ee20fe0bd81630d1520f6129881982c6206241dc3ad0d0e20e6049835e906f07ec2894835854e20ce14a82d090632094345482f8a1e20b6049859d8b3a1862415c6a710531494359459d8b3a0d7a413c59b0c26144a412c25305011ece1a787b290470d241e247ab8a12162c411878d09521eaa411c5090aa2153c1ff84aa8faf0cf43eb482183fa207e0b1817a8f1b08e43c6481d86020bf4232481b89920594239481983fa07a240ac815102f) (ReplayFast.packedGroup 6 0x21ec0a1813f00a201b414f887d86620ac4168487b84fa09dc111808f03ad1e8613d817d0446054c0ea47798462153a2ecc2311056154a187c097061e00e40a486650d2e18fc052887b0e0a225c1d4814701ba21f413e430f875a1482178c0830202028a13bc03901a509c60998278817f0f342aa4097817e20643668149012e074c13b827111021c0428786110c42171c187870505e21aec05385d5912e16d62c6889285e32064366870103ee21fc178430f90321b340a480bf012e07340e8827111021c0428786190c0216ec30786270b96185c30586090c2218842e381f703a61bfc13b81c9041e1a5431e86630aae15d42c087030df60bc435d80a703c607840d785a9006604dc09a82450baa176430e85f50b4e16d43b5805909ca0c3c27545a982b605e40aa8473099e16a2178c6650d2e18fc01c80d3011e07640a981790b6e0bc40078299055e028c1688471009a0c6c1a045b7829e08622d4c18f04310bc6443801281fb0a9c238409790321b340a48097044608c4381889f0ef102a60be817b02a6056c0ea87a103c5025e40c86cd017e052434a863d0d2e18fc13c813311021c040fb850f0c22184c30786190c42185431386010b8e17ec2e585bb006605f40bd815302b2056c0ea81d903c603f405380a90d76025c43f81430b6e1bec028860d05e216a402182270e0615d428384ad0e0a155420883cd089522062bd858711251de638081f70a1e184430786210c4e171c2e581d51102054c0ad817d03c600e405386ba806700cc01c86bb014e07e406740bf903205241ba8665017e09c43bc8899018102fe40c86cd014a05241ba866511361c040fb85110c22183c31086270b8e172c0f1815b02f6220401c8279023e02fa44dc66506ea226c381889f8af62276291870490fb020443e489b846209e43bc811f01812266092821a912f1c0437d841111132184287414990321b3433286970c7e1bdc159873d072a11d4380815b02c207dc3dd81490e0a144430786270b96078c0528889070d1eee33286970a22183c31385cb03c602941c387bb11121c123ddc55d0f751cf639d873c912b056c0f14801846222420a4c5670ad2052421b80390ea2073440048938e0a2246291870286730ce422d479980b21e64122488f81fe086a0a4c5670ad20c9c21c84250ea2073413d8281045e05223ddc7670f7615b2444c6650d2e2224296806d08621be2446c73d1117062c10c4889885a14b437c48878106086a442c1d30dfd0e561ca87ec9103088c13888809107122c37e488183aa054c0ba411d8cca1a5c29285270dfa1be426b842f0ad903fe08e80ff029121fe01c81470752036a43ec22f014521ee2b38569064e04b4036486190c2183a16ec2dd05ca0144009822f01cb039410d4879853e1192081c2210432040c3a94877836a06ec13c822f0ea51f6e25387da90e7199434b863f0a7a149c2948525079a1be436f86fd042603b426b4213878a0f1c1ab82130441177630d85dc90d7058c0f4486982ce07c2424c2b108e920ee053837a906b144c418c74b03a920b61ff83fd00a120ae1fc83fb00a120a6185837684cf09bc13381e88e831d04410c02108d5203e180833e8fef055423341c1805e070212dc4cd04b6159a3e9c34707160dba3a8c06d0ea210e42b44291878a0f1c14882ec8f1f186c2d745e985120bb22a4c5750ff10da62b7856483cb079428183690d46031406586330cb20f342f486b307d6126434b846508ce0a541ae85e30c4e17ac3c784cf0d6e10441bb82a70a9211d23c7c4730a93152427f45e98a060da40628045009214dc3fb84048bcf0e842cf43698176079406283690d6e17361f285d08b9318542f345798a0613fa1b4c5790bfd079635381e506d220a22a4c14b0ea90da628083690a310796415878f0d4e07941b4c56f0a561ada0f2c3cd0176032c06283e507d61a5c424851b03e60dd402e805f04161a1c1d88093107617a430085c906d211ac165847508e213742b4823d03ca1734345436982a60762065c3690d5e032c28080c50e9a1a6a065c0cb06d21abc34d804500920e2c1c88404819703141b486af0d360d3c065850509fd032e05d83690d5e01fc03d80450092032c20243698d360da42a445db80fa01e441045d18a461aca2a4c6b30fa621d212cc23d04b115062ed85d086d31a6c1b486ab018a0d3c03f807d09fe15042a484fa8fe302941c347d386d21aac26280bb06d21aac2fec57f0ac9115e129856c86d3031422b85fd06d21d323cdc09306c51d361a784fe88af03141a7874d0bfa02ec02280490d66101422b85250d4e17fc43a45fd8bfa02ec062834f070602e41c0879b0d6618cc32c82b70026059c29286a70a521a3c0c5815502a117f63cd86b30bfa02ec3e9850f0d16183c31385cb03ee149435380a50d1621d4267856d047a07823e9c0c5069e02ec1c1479b818a0d3c3a64779810e086a2ffc4cf0ac917f623c879a8bbf0354343459982be11ca28ec50b09fd032e2c8845e818b21cc06285750bfe1a7a062c51d0d5e032c062869f017601fc03d804500920f3422f86a308021664355859f0d26159435b840b10bd167e03f80790ef1166603f807d0b3d161630586088a3b141c0628045009214721b3c3670a0e1192065c507018a011402480cb0d5e147628e84650a321614200836786ce))) (q (q (ReplayFast.packedGroup 6 0x66c0c740a98e0a02fc40c86cd02761c040e382070d7620dc30786270bd602a437d827506121bda054c13b0e0200cc3768705038e081c35d88190d9a20dc30786270b96185c30586090c2218842e381f3017e21b433286970c7e00ec22380910dfe074c05486f7014e078c0ad830f044607540a98176815315a412d84370ea1024622386bb0d2a18f434b832f09c613a40e481930152072c2e1861d0b4e02443818231061d0246048876a838f02fc40c86cd02761c0401981f70a22184430b860f0c42182c31385c70c12172c0e386fb04ea1bdc0b981c903a2221434b863f10da13942448451097f176438144518cca1a5c24586fd0ace135c1bec42b0ad105ce33286970c7e09ec1408223028e075435d803b02a6029c44a817284eb10942b441c782761c0440c86cd03ee144430986150bf602fc01986ed038e08c4381827509120df437f81d3050204cc262856b09ee101c194844c86fb00cc376813b0e02206436680bf038e08c438181f70a22185c30586090b5e159a0e3c27b04fa07240e98133038e1bfa13ac0330dda04ec38088190d9a07dc28886130c2a17ec30b860b0c1202fc34b863f04ea1bfc0e9827b045e08b402885250a4e1bf437c84bf092a0b76170848084eb0cbc42984e3039212cc140856b02661f7a0e3c32f0a1e185c309860b0c2a18242fd84e9089a12cc203856a817f02fc0d9c6ff036315fc0d3c7050b16224208ec1b30362077a05fc8190d9a04ec05f82070d7604740d386f70bea029c44b41a7823a04ec01986ed017e081c35d88190d9a09bc13a85f5034d0246048822903ad069e2ab8701106e183c31385cb0c2618542fd86170c16178430484df0d2e18fc37d8595065e071c29684e30df2122428385550e9e05640d3818504e314ac37e41c7865e07cc332863f096612d437e888d02fe11cc238815b054e078c06382c6823b04ec38080330dda02fc10386bb10321b3441b860f0c4e17ac2e586130c2a17ec0f9820f0d2a198c38285810df60cbc08e86f7014e07840f181af038e104c2078798838f11341be813505521e6208ec0330dda160437d832f017e081c09d85750e061c0435d88370c2e182c304811d08a2138c2d0856c817f04ec38080330dda071c38280bf0dee143c30b86130c16185430485fb05ba17d438284df0df616541978411046213a422681c904e10b760e3870505ba17d62c6889085bb071c38284b50dfa12cc09d870100661bb405f86f70a1e184c30a85fb0c2e182c30484df0cca1a5c31f86fb0b2a0cbc2088231089a04cc13c81c903a213ac24482190902062c23882dd0be902fe0e3870502761c0401986ed0c3e1c0c118858d0df60cbc28786170c26182c30a86090bf61cf427484e30392122413c81330a0e02fc227473d8cca1a5c31f84b3096a1bf4238888d02fe11cc15c82b7026616dc43b8213842601b230fc1c71139109e0a68218816f199434b863f096611c423982b9056e05840af806d0026109c0a080eb016e04c20e3c13b0e0200cc37685750b021c0c37d850f0c2e182c30485af038d17d614682ba8427186c10d417f8cca1a5c31f844d089e101c20583cd0df20f0c109817f020516b602185f50b59186e07580128b5f0cbc2d741c782761c0401986ed0cca1a5c2b6840710be0f4437c875d039a05840e381890b77149437e45af8966138c2d0c48b099e1bf2228c407085e217c20ec3d10df10e3e104878a848713cc18084f88353048c1404171814e07d40f1845106f9022e009821b011613fa09dc20911021e2a01bc0a503c500ce01982090e02081c35d88190d9a05c415e81f303521c141c780a70a2a183c31385cb03c2198c31e86950c3218042dd824104862224208841b00b216cc2d786050c3617042d08037019a033c048813a871f00cc0f982090e02206436682070d7605c40d4870510021bdc159861f0baa0e3c20e461f82da11d22eac697061d165e3f881e28abb08c4255814504fd1076332863f0a5614b437e86f9111a10741c041a98352145430786270bd60c22187c88f04fd0c262b4840710cd06a633286970dee159c2b4843709b61d420b8c8190d9a00cc10482070d7606a405381710baa1c120b8c03303e6206436682090e02144430786270b96081c35d81a9014e078c2bf85750b021bfc38186fb0612144430786270b96029c0f081e3035e056c30b860b0c121844310861f08e61574267888302e10c260ad8794835300cc104870110321b340f986f70cca18fc159873d08ea056c0b087ba82e31a5431e8170823b12cc2ba8767023a1c0a0b8c4e509c621cc1968229044e05260e580430b2e170a054c1ab0352077a04bc189043100ce05481d30dfe07440e488190d9a0c3c35d81f5012e052434b863f0f161c0428a86170c1618241848171006604cc13e822f00a20a7c40084690e0a122443745a98a0e2052184c2bd0d2a198c31e830f0d76052404b878b0e02206436681f50a2a186430085bb014e184431085c70c1e189c2e581e302b605e40a981d5044609f409980cf006e168430d85af03c206bc05481d1039a199434b85a90e0a225c1218141061102a640c86cd061e1aec0fa8149014e025c13d8281044604cc05480330f161c02019c5150f8a00ca187c63f012e00e440c86cd0cca1a5c3c5870103ee145430886210b8e1e840e681d1061e) (ReplayFast.packedGroup 6 0xdda332c3cd0446154232ec5510a9e12bc3a74659829e0632328c3970f81190e0058007005d18f624e846c8c670c7c13a462d8a0e1dda313c0930f1220e2310c14d08d902d605a80d68bbb14242ee461f903a0bc230ec727065e1bc230dc7ef0c1d18560a9846a8c270c9415d460d86960a74149460b80ee01cc22645dd8bba0ffc1fe849f0c131e342a746058d3e002c0038009092d17762a685510472127a01ac5dd0069180609c85f5808617022f8c3cf06bd17ae2f585f10e26106438445f18816104438345eb8e4a1c44204871c8bd310dc21c800a8bc3062c08145d9865a0cac2d845d58e4a0f4438e4151837e070c0a8447782ca11da2e5c0910901171e29485250dc9170e29385250e2910fe00f8820887710fc034843a8b77019403084428b6b14a429186ea8b670d2c27f45af825a03022d5c64d0d5e01420f5c6bd014e1b4205cc0b903d516a629385290dc1157624b83d10ab9169e018802f08ed066e240819b090d16962c685a88027190400945a18c7e16822bbc6510aed1576322855c89cb193427244df8caa137a26bc64909ad12fe31a84be892f190c24b406d8c6601b223dc63308f500ae00d802a802b01c4011801480db18b4036400b801601b2004c00900d9001e003806c802719a400945a18cca004a2bbc67f00251576338801289cb19ec00944df8d06004a26bc675002512fe32e8012892f19b4009447b8cb2004a031c063002501860308012806300c4009402f805e004a032c065002500b6016801280b3181402c40438c0a010a228c60d0b490d1630085f080b316cc02c40438b56010a00bc1f7002d0aae0188576827301cc09c403580520aaa00ac015006904ee2c3813a868701fc40743418a0a1f4a19fc02110250c3e03f8342857700c415d430980fe0d12178c07f067d028e03f834081430074050403b803a028a015c02b0075061e0188186817b00b405e40c1805a0302152c021054903fe03d80fe85b70074178427585ee17a2138c03901b506ce15c8476806700cc12687050cca1a5c124824b00da06cc38186650d2e18fc295852d0dfa1be426882e70902121c16f849f042a1d541f883c8836700cc126889c8363050c14141a7864e0c6427c417389e60c6c27d413b8a021de2072c2e709a2120205fc03905a9022e09d87008067022c37680bf00660394380847904e21bfa072c38f01161bb405f803311021c0423c86ff098a069a045c0e50e0a200404540e5811608c438181b3017d022e0d880bf0cca1a5c31f81730116074c0e6816d02de09d442484dd0436039410c4275839a136403680a90ad1022e34b8665017e06c413f82750e0a05cc138863f0a46022c283870284eb136c13a4271898a12f4138870482e71a5c33280bf036209f413d81cd04ea074c0e886650d2e18fc0b9427589b201b40918568836302fc0d882310e06220416d82750afe227216dc1b10b02200438242758e0616540d9c4cf0b7506c60d882750b0216d20b9c1730436086407284dd031e057c42440e588f613440c5846900da0a6430d408b85b603940d984dd1092057c0b5808b053211aa0d9c49d08f6126c26881b304390b6e0df821882e705540b4817308e909d644086650d2e18fc13a87050b2a141c072849904e109d605f8575099e16ec381417f807203720a0c15902f90396232846701ca0a7c0ac8050817f00cc05f81410dda159c382838f0e0211e437f81d309e6128c4484141828205fa0d9c06d01c20142072c46508ce0a640aa80e5002502fe01988810e0202fc3768479036502fe05f8705100205fe31f86650d2e11cc0b0817e817f15d405f87028427054c41a41cb862e11c20bfc47308e216dc0b9c2b1055e084a0a0c2310e06227405fc6650d2e15b423981610eba149c37c40b7820a086a054c129043500ce05f86970c7e02dc10380330dfe074c0b98703046209fc187855d028202a42794145867a1172054c6650d2e0b6a048c495092e0142019c13b0e0200cc37680b7040e1aec40c86cd106e183c31385cb0c2e182c30486110c42171c0f980a9017e1a5c31f817f0a461c0c11880910df614ac37e81cb028a0fec13f85530392122427241cb893e154c4158185043105fe05b8207015202fc25984b50dfa05cc381817f02da11ca0bfc2310d2e18fc13f85d5028a127c2418553030a20aa05bc0bf10321b3409d87010066199434b863f02fe1bec05b86ff03a60a040a3803b03ee144430886210b8e1e8205bc17f0df604ec38080a9017e206436686970c7e07dc28886170c16182405b81cb0392074427284890a4612fa0e5c8190d9a04ec38081f70a22184431085c702fe1bec05f80330cca1a5c31f8281028e00ec3d040b782fe1bec05480bf0d2e18fc25a86fd016e07440b98703046220ac13e8553028a127a0b9c523015102de40c86cd02761c040fb85110c1e189c2e586110c42171c05f803302e602dc37b417f815202fc0bf86ff03a6072a12dc78f00b105fe09d870100661bb428786170c16182405480bf065e05fc27481c90397200413d417f82761c0401986ed0a1e185c3058609065e184c30a85fb088e02a405f86970c7e12cc25a86fd02fe07240e884eb0912120429187030462154c13e810905f21d3c200417f8cca1a5c31f827b050208c4117875302661c0c0c5844f02fe0f443aa86f8838f)) (q (ReplayFast.packedGroup 6 0x7cc3dd869701261a6c0a981dd103e1714431868a8f7711ac3a0828b09fd153606283e58a0e1532062c3e501891dae0fd876a8f570fac06247a180fe01e415082d08f3303bc10f4797844607723c6c0ef07911d9603e807b1089128634d842509410356140824d047502261ba876503e601ec03c805d00b6017c1ec859d011e035405280c106f209a40448087080e0f14302476580f601e402d87888ec313fc1a6847a8ea7090425d855a848b1fa412245cd8b9a17423a7c2bb08e117362e685df89321d9a2e6c5070b9a02943a785130c221f1c3c2846508ce0a540a985df0d2e1d9402e805b00be1c2429686048bbf01ec03c8361011e024c2ef474f80f601e43a745cd86ea01f403d807900b61d4c02e805b00be218420c84110ec218142e686a28f13037406d808101811d4e28981f3107e1d4c0bd8687001e058c06080da8ecf14ac353476180fe01ec203841108b61a8a3a9c07d00f601e402d81f3107e1a1c06d80dd0102030423d816702f51d3e0f980db107e1a1a0bbc15f02ed1a7e24d829b09020c94149468383a613ca32ec18b0909195611780e902211936183810f00a119262a8854d046a12aa322c16108e5190e12b85688c8315d431fc4db04aa159a31dc58b100918e61a487a1104512fe2b984be850b0a141bb463580ba016c02f834906ee10243024631899e11c2000c0010f1111b6000846c8c5700043cc45dd80021772304c0010c111856000865c8bdb000432145e180021782031c00100c516ee00085ba8b9700042e5406180020182016c001005901960008064805f00040174031800200c22ebc001105916be00087da8b57000441541038002040a048c001012112ae00084aa8b4f00043d545a5800220322d0c0010b491576000878c8a7300043a7430580020c12028c00100a1127e00087528767000424f42618f0a0d7c1b08295079a1f1c130869f097e1a8c1ec83b30d6512fe03f807b10b10ece28386830aa109861e682610d66141c2a882230c2a07720edc35b0092011c02285ab0176101c1ba83b30d0e024c0ed88670d1607f441241db80fe01e42f6878510660d8205dc05f00b60dd421e80bb080e1fe415383770bda0d143e386190a2a15c4349839b07520b2c28386970d0e11ac2a8809302a6088c0ed44b9821e041410e44978ece185a21fc0010b4d106e0cb818c820f041c13f440f83ee20c42884365882211221acc1fd048e21aa15fc3a70a310aa626987de84e7133c2b3426f8a721dba134c40906f109961ec835c803f0f0c00dc3270901000600f8001003607f40b1817884c30f541af424588360aa41bb41af819a036642781e280db16441c740138a26216c1bd40018002004c2918654800b0d241b940038456010c2e940018002000c00285770a0e10fa02cc5010b0e1eba00ec2090a41004e0028003000203642bb8013049a0992009c0010006001406c8577081e101c0098639087e159c2c0864504c210d421784330c8216bc0368059000a000c00081af003a006c002800300020f64122827304de034c3dd42458432062412240598002000c002805884cb14a431d42618002000c00285770a4e125a06cc63901b209840fb864d0aea1eba130c0050006000428081f709c9036628386390026103c25c8641000216bc2ba8407000a000c27f8567047a095412b806d08660d6406c84bf014e0afc43340d9803a006c130855106ca036413480d484c3007400d826504c2034a25cc5750f89103e009840e815702ac1bc440f80060004002856d0aca09342ba80598c7614a42bb4013800a000c00084b904ae016400984390ad215d42bb84cf048b149432440598c7212e400280030002157427281f70f2e001400180010aba139412b801d0036091431a813f00b215a409687a880b304fc0fb8557003a006c0028003000216042ba86450aee144c30787e900b21d841bc4059827e07dc089801d0036103c3b08058835f142c2d040598c6218ac0d7805903c1091600280030002157427281f704ae044c2ab86310c56029c0d781e10c7e15a42c085750a2619142bb860f0fd2219c207805980b2175c29482448c7f101c43383450c3220da2aec257000a000c000857b0ad2101c2158435087204b409186410fca12fc3f785010a0a15dc31f855d0eb11fbe2bd87ae8fcb007400d820b01a512e626d84d900d9105625c841487070e5c1c147df8312120a3e9c12f025208723e2c567087210dc12a806c8f8309342bd85688f7712fc3acc8670eb220e23d0c31f07911e6624e849b00a11e5610d819904411e3e27187830a211b8e10886e28f1313f41e283cb021e0be402841af83c206bc0f1477980720b4a3bbc4bd08e51dae04988370e971d2c0eb40b583fe02d21fdc3fb0aa11d9e2c284e28eab01dc03a84e8894301ec03f80cb08b911b625684a08043141c3aa8499003e0084236445f88be01ec03f80bb08c1117e03d807f08bd1d76014802506f51d5631682390b491d46150873d8a161192384c50906920fac1b746fd875a1fb2376c347069217aa2ecc0770bb11af62a283c28d07088c0eb45f58d060f0a196c44b0892045409c832d0be91aee19787eb01f61132341c129079119fe09c80590b8119ee0808083014119d62c586d68ce3141c3f2466d893211b220ec3d9083919a600484e4802f005c31b43118622) (ReplayFast.packedGroup 6 0x161c359405f806e0e9a022c04703e6011434980370dfa1aba024c2310aa1011e0228693006e1abc2f38697041201f403c817d02a6140c05d86a30f5e161c37e86b30d0e0f643134037808a1a4c0238049006e1a5c28582a10b3e1e841d1805f08d60a9c3438229044e054c0fd86a709621d6c3d586110c1e1f1c3f4852b07be1adc1b98575011e1e5c2a8403780fa01e442080370d66141c03e807900de0f3428986110f0a1f1c03d815302fa11ac1038295109a1a1a03dc50703aa088c2a886710aea079a037c311006e1acc283807d00f2144c308860f0f0a1d14037815302fa11ac10382950f361a1a037c7c7008a1a4c03e807b00de07640ea8687011e088c103827704b209e201bc0bb0d460114349807d00f601e406a83d90912210c308860f0f0a1f1c3a2808901421a2c0638687040e05f40bd815302b60764047803704ed031e049885506c6054c14a8468814314a4347807d00f207f41d5817d0446084a044c07d00f22102037c7c710a9017e02287510d25017611f81de80b709841ae404580b60af402e804700be012403785030112028415280450452089c25884dd0b0e1ec43a7404580b6012415e80a1054a01bc28184670a960794022847b06260e2c1a085d10fd9028602d828b0af201ba044c06f00ff15ec1c7406f8d5e01fc35980890d6e028406386ab00de0312063c3930d6501be35980890d6e028402d82bd00ba011c024876700de12cc241873f054a1eac3a1823102ee0632037c0bb0d4611e402d82950c2e1ffc19782c90c320eec30786250b0a1acc04486b70142195c03784e90196104412288610ab6113435d80c70356046c33f40cb8d661adc28380cb0aaa08c4297868e814302ec35184890452089c35586a7065e11e406284b5092d022628380bb0d46016c14a85710a92028400c822901121aac259832f0a2e185c3ff80fd058902861e687ab0a26166c34b408981761a8c24482290d560cbc3c7407f8d5e01fc03e80d5091221d40ff847901761a8c197805b052a035424586a71086185c3ff82c5054e18c202dc0890a0e1acc06a848900fe01f402d86ab09f615fc43a405b8112141c35980d509161a9c244805b01960af422e88748113016c34d846504521aac04486af08f202ec351832f091211ac06286170b0a138c25984730296117c27f408988ca089c3f781e680b70af41ba808908d6016c023804908ca08a411384b102a6017c40f868b02d60a9c15d800f051e028434b85150d0e024c0fa883b10ae07620b5c05d00be11d4238816b09ba15bc3c5431380be00440a582bb08e9016e05d86a30112119411486ab065e0dd415e86af08f2016c23584ff00be0d341a582bb08f6052c23a405b81761a8c11486ab0d5e011c0248227096212241ba805d00b6017c1d7850f0b9a185c30786b70b0a1fa427184b308e20a9c15d8377051e0a3420384090aca1af4302408981760dd415e807f00fa141c281850b0d661abc1d780d50b9a122435b808908f207fe35584c509e9022628386b301761a8c285869707b2140c3578049008a1014287882f0c1e1a1c3f4839103fe0222113c4890932089a114c4890946089e06a86b283cf1d9c35b40d581761a8c037805d00b60114317805f009214dc28f8697080a0f6406a84fd0a061abc2e285230d6e079c2fd86230a52149c29e868f0a4a18141118227045209343b285130b3a1a9c10d82190afe183c04983130d561fa417483c3080e10bc196884a83cf140c41386ae81ab079c06a85c58d5e171405d86a30a3e1a5c1ec85290a7a1a3c111884683cf079c1d3c6af01ab14dc29180d50d6d079e0f380bb0d46147c34b83d900ba016c02f85230a4a149c28986b70d4e181430887a70a7a088c126821903160e9c27f454d812607d40eb40d58af6082406a4515808a00ec03d807900b608341c8851501a5147e28585b30a9a147c28e417780fa01e40aa81768a3f017c1a683470a3d0286285805f03ca02841b9829d0a3f11ec15d873a8143142c022851f074a028228fc0450a3e174610680a08b8b188c3df88428a9b142c15087a108d60abc0aa87608a970d3427f45158732030225fc18b090507a61a7878081ab01f403d8047008a0354141415d82ba07a2250c00d0075117e1a9835108f5117602e804700be01242678483090211cc238828d02be196415d847b05d60d3c07787bc87bf02ec35183470c6a1a6a1d5c07d00f607f41238278874f0d5c1aa847a8627016c0228313001a062c078431380ba011c23d80ef031902ee05d83130d6d0e6e1ef829706b90e4603d8079008a037406d8081007502ee2c080bb0d66149435380bb0d66017402d805f099e159421085270c090c4e05d85d08623176c345430d86260c42177c3570ead098614a846483bb0c3418984e28177163405d41db85d20f0a062c4790a1d02ee05d86b70bbe153205dc0c5100615342a584a100be031425f81dd0d5e01fc03d845d080e117c024849905de076c1cf839b0d0e1a4c0fd857101761454306860f0fd2219c1bc868b014a094c434876083b7077435784a1018a12fc03f807b08ba101c22f869703b60ea4349857104c20d1430c85490a2909861bc8549014a15c403d80790a2a1844130808f0f51076e0ed869683bb01fc03d80c508ba101c22f850107220e741d383ab0d0e154411185010a36)))) (q (q (ReplayFast.packedGroup 6 0x1d8618384b08eb71b6c36286a383ea2152324c2090ee5160e034806701da0184324818f05f2087224fc6a3043d08ce2c18233093e0fc41ea40d1812603420f3c3cb03ce0f123abc093035d1d3e1f8839108da1d2e0ac84668e8f068404b473f849a15ec280823100920fbc2a446fd85ce17841e44609809a012c25844df8c12137a10ac4870bc20852332c795031d04de1ed8137089513e61748648857f14a429787368353140c15f41a78b1e08240e981a7088604bc0d4434389f20d0c2794089811219943ac43018602028a37dc1d102b20352371c29f00a11b3619d87d8874f141c2c683a7102e0e4a290c3ad0a41084e077821281ff073407f436b8a0e117a041c36b010516be00885ae83cb0f3c0f245f5885617d21d3c507074d0b6618382d8818f0fac063460d8a0e1832010c58d00411176283845c806f069401b40d5840e035204ac09507b60d7a365c4990a0e119a260c493098101e624c846500f2119a35ec3550e811aee27d817305e11ae617d84648d6f0c0c2324079854a18bc03c84848a43082c290464d85b6034a31ec14b005d12b625683ef07c90c4612a8257062117d62c086428337056431e412185ce066a06dc1210256036a2b0c3570c990a06103828081630ba42fa402d816200b210ac561042a0f2a359c0bb06f11abe0c286af0e8e137a357c1850f311aae0fb81e081ff08c412480ff04351a8e0de821a82bb08bc124827e818f0d2435140b983fa057405c80c68d4f01dc039844e8d4714241b6469f848e1a6e117867e8d2f081c0a382828d270b8432e42138c9a084c003468f8cba222c345c2e1045d147e18a851e8cff086c10c80e90cfd1a1e29786e28cff061402845898b12154a057c0af005919a60fb86ca8cb307dc366459f845e167a119c23307c9195e111840e8c9b03bc177879504360f2c18a8613021e0be420240018f2a000410d4311800e0c422edc35506ae018225cc4b90809130e26187de812f176c04b461387c6184a260c2e709821202171c2e30015070602781c08c930d5400580ed079506660cc8484843b08bc10e43ab8a020eaa31cc433086a13940054635883e108c00545f586aa17d400f862f0015172e076822080c7018c03280610bd9152e0c58220877f0efc11040838692189c2e5827500d2020a1fdc3fb0e6913a604f836e89c7027c2a5401f85ce007a00dc2e70035064e274819309c5041e085810681ff09ec13f820701fd11de02f8477087d18c63a5851081030204016462f890206fc242462b83ee07ec35c462787860f2409480828c2b06142424233872208cc22e43ab8b0e0eaa309c3e700a1182e034860a8c1b15d41d541b7838a06da305c06b04bd18261ab878c8bdb137402f42a585ee0a2415245e98e5a122c39845e783ee1b722f0c35506ae0192078c0f10a6714bc29586e481e31bac299872c8107020c07845c78b8e1ba4299872a8b9b173439945df86aa0d5c03141018bae04022edc1c5037a120a080c5db0e6d03c608080f08bbb0e4c2aa45db8a4614ac39545d78a46149439645d18e4a099438245cd8a4a1ca21fdc70d08221c82092c2310aa9021e09280870181076e1aa81da874f16341fd83a68b3700242cd45cb869218e413a83c88b8b10241bb456d899e15b22d7c1550e8116ae26d86448a2f10e421b80448033145c00c45a7879e20e22d2c0cb08e9168630c83bb0899167e123821a89ef07f40b1811b823620620dbc1b709ed166e003800b09bd15de193812f038a00222b8c2b70572157600380308a970e7c147836e8a93082413d827d03a20424028453984ae159a28fc34910460f0c07482e100a1145629985310dc1133628084fe873b0e743d244cb88e6184c23a437d8afe145426684cb0012095c1be45178aa208e423645158aca159c097842904aa0022272c4db0acd08be117822d00a108d611a823300a112d627e82a102aa11aa10ac215047d12ae39083cf0e3100de01b864c893f00dc3244001806e0002236c03708d9125e01b862a88f700dc2ee4021806e008222fc0370c11117601b8614885f00dc2f0441d806e172a004c0370011001e01b8006801700dc005441b806e175a1fbc0370b5d0f7e01b85aa820700dc0814091806e02421eac03709550ece01b85a6875700dc2d243a7806e16821c9c0370ab90e4601b8538855700dc1554305806e0c12015c0370055061e01b818680a300dc0284371806e127a1a0c03707650cb628385030e650c5601b83ed07d20142189c347071a0dc2188c037001619a2176c03705da10e421b800685db00dc21c8437001217a427242d9806e175c25842c5806e0ecc241411b806e07b423a811b08e502a609780a8851f00dc1f983f700a10a2e12282618e6e0966293871c848b148c296871a831b121424081bf031902f605e8130847f06f40c64229863a0a34175422789b615b2109c12b011907fe056806083e3057c0bc41e785f20bb20f2c4090891070602584048357107437d83d50e2505de18a82f5014505ae01b80090016001c2bb411b8256061a06ac03902f9032e0e18045806e0112063c02f005a07c205dc60b0659028616c869e811307d442e407d80e619fa03dc1bb0cb101e60a6841a80df201c02fc037000e002c004843e808f00dc0e04045801217b201bc0370d5e140c02380450d0e07d4345877b00be) (q (ReplayFast.packedGroup 6 0x79c168829f00a200bc0bd817904c601ac316824b02d6148c2cd402f808a02b401741e78216081c01c846f030e05ec0bc824b03a201aa085c7d10e7209440c3406b82a60354290803903c208f403282070372097c09f812b01a6023c030809900a2073411d828302d2089c2318473096602440c682e10bd6079c3c287c7021607640fb865900d61b4a0f3c6110c52156c0f34227853e1194106c4970b8d079e39a85e70a2503560328039040e06e4135817b01aa011406d8257075a0ea42ca8159039a02b431e81e1855e0a6416841cd8a0e0144236887882171c04255835e80cb00e410381b903a61e4406a804502b200e40e982070f220354032813f00a202b431e82af05320b440e68063050604ac08580d2839b13bc23840ad840e02640564065809a0cec14f83f700ca0b420e0c57504ae09f20d5c43d0002110a0d4c307080106060a1817e80d70d7c0d583cf0e35011e0358067039a05ec0238278815b02b409f8276824f14141ce411b84121fb208ac0ab0e2101ee08b811503c1000603d81a90001038e0ac830480030004210807b0ad217d40b2407b8b020002031c13f05010006106800100c6133c2bd856480c70004281874d00c600041138127023601bc155874080c708340008181024e0ad40008503044e018c03d835506ae0bda03dc2b5000201ec2818275041a0f0c1e581c10ec2038c35b8050824f15ec0d440638016018a03dc001041a15bc1b485690f9a133c03d81270a0211742568291006e0daa03dc07b000208342b787cd0e8101ee000820d06d2133c2b787cd0ad21404155807b024e14640f3835505760b2c0d183910521085614a836283d302cc1c1407b869e04ac09381e703d10006000821504660b9c26a8121090e01ec23942338002089c106856d099e0c9210ac20d0002089c2b684cf04ba159402f82e70466048410a40018c1a173441e860d0002171a0b3c1f70d9d00060b38413041a18343b484d9041a09342b082e3044e0ad410885250daa001c0fb80ed0a260004217861103821d843c28583084e09920dfc1f70dad001e005800682cf083430682270866202422b84d902d6171c12980ed06f606fc0b382668867104c30685c70db60ad40fb85130c221e1410682e3044e09343b4856109b205ac0768001085e0f340e0876106ba160c213c295084d10be0008290884f188411044138c1a0ad4381852900661b7a1bdc0ed04ba086a18ec029004a0dec33340ab882602aa113c227041b16ac2198435041a001e00385ca83cf079c1e5428d82b205d20f3c31d051a079a138c20704e104d609a85d8877f0abc149437f8aea11ea0a0c1d102810d0e23680510aaa0684233432584ae017a13ac6bd04ea11943048672844f095411342e3898a17f215ac3490a3906062628180841b10cc21a800a840b0e9410641bb8692189c1b741a988661f320d3c5050fdd05762828774823715ec21a864280c70aec3a0403182c6081408d4009803a002421a87c0801300742bd824d0e7e1f04272863904e610cc004800709ae14940b5401d80c6007421180310862069a0a7c81b00110076018858f00c60a6c3a0814f08860dfc00e414f8536053c00481ba829f13240e78811048611540ae403180c600c4076812f029e152c2ed8578829f018c018812f01da019c0df806700d213740a7403180c606a42bc835506ae0d3c01885bb0466110a018c41f02ca1d0423b841f006206ea0d4c063053617b40b281a9077e15e214dc323064e11c20dfc665044100c62698189090e1f7417480308377108c31a80070f2d06a60dd81bf08e501b62c881a880c701b403142878b221eba136c24b0b61019623784f480c7018c032815f064908ce17384d105bd019603186bd00c6178411983c30796070407480ef00a2019414d82b5052508ce2f084cc80c7018c109c24b02c9063e1aa83570f2d05963a08047030e11ca05ec49f042502460e284dc80c7018c05e834f0ff6024440d84ff001203b400040bd80c605942b080bd098e0c9423882b502be019205ec1650ac2163c048881b001203b4000821b0ef6146c105826d017902462c781650ac202443cb8355031e07042c1874100160abc0e784c90685063e1e183c501da1d0414680308123158427c8773097a024402f843f01d2177c3c941658a0208ca031c0590ac2018c0b2806b0382140c19282870ec2119c232814b0606063c25c428789a210bc23882b5087d05960318059038215840b287610a06119c23285a5050e0c0c018822f084d059602c877309361a6a031c2ef02ca1e04171806305c60bbc28183250d7a18f42db86b908d60a7c117416582ca1e3408041658af21e3417784f908ee0d540b24797805e00c423a478d8a02161c02442e380d601a41aa82e307851e0617784d103b610bc03247738ac213e4154800b0b9700240b2c03102c9169623a84710386137223bc42f09a600220b2c5a508ed053e2398165029e172c02f474188ea032c23842f785760bdc3a046bd86420c7423846b985de0f0c1aa863d0d790c96239832508e90bde31e847485230f1c14882f70d711d9e076812b000116c621184f887370e6c2d844c38926130a3b2c185092e1212339c1a308ca0bec02841a388d6068c23244f989f203b42b0854b00c113e6033806909f1083610687ec8c8f191c33986a50b61) (ReplayFast.packedGroup 6 0x36e285812108c90016106850b02420f3406d834906da041c37a83a30ea209ec0a682fb0a160d24002867b079106f628781978f0613aa083c20d0242036c39285950e6a1cc423c850f0c2e16141d884b3020e040413d82dc820f1cc439a850b079a053413d80b1020d053623281a3096104862ca87350e621c9409080db041a0a7415182a10dea11e428786170b0a0ec42598101020f11e428786170b0a214c0e4861907760d2428583cd04f6119c241801f029a065c0de8051020e039c41184070fc604cc32a827482430a5439b87350e62149c38e85b50bae0484382835d0f6e1e1437a8611053e144c34f85e682431cdc3988735083e188c2eb87250a4e1c7413d853d044616d430382a3054219fc37a8097049611e442f83b1000e101c25981210a3d107e14a87bf083e0a8406286f4883f17242e8441d8a4e1c742eb827b08c9104e0b181748803141c02443f98a521baa1fac01105d50fce14583d3801209d21b8c0590e6e0f4c2da432186e20aea175c483090a0c8417543d380120a2a1d8c73110a21c921c2c2090fa90d5e29c82cf853606aa15fc2bf093e0f141e4831f000d0afe0768762842f160431f82be838f071c10b423f8ca20e5c11f41cf886e0b3a0e5c57f0396073a0a7c281027603043fd814e851310c42168006839f0a0400381cf09e509461448385047f0e04059823e849f093c1288006839715fc26281cb09e109960a3859304c9097e10487b9069903c6078825e869b1ba413a80010b510d2e151839286570d0417085dc81571fa4055425b865e214427581dd035a096a185c7d70a0e128c1c984670aa605641ef40f1800203c215fc3390ad107ae00081ea856b000435740c787b2031a100c349076103be096876680770d2c01d40df81be1e5a075c0eb0f2d026604c87968137026c3cb40c181de1e5a042c0850f2d00ee1a68796801f003c01d400d801a03020c3c201030d0a161e982970edd083610687248173042c05c427b80021264001827481cf039c3cb4275857e16d437441d78c36144a001c003017b0ad40044003817a000c211841f092e03a4003849b045e127a001c0010006075c291873483af0ad400180010932124c05e84970936122401981d70a4609d431187bf0a26076e1ac85e683af00040eb81db0a46179a0ebc0e901ea167c11182bb03ae04bc13d86fd093e001a13dc12f0446101c00083cd093e001c3d985130c22183c30c87850fd20eec29187310e4a1b74388811510be1d6401a42758a4614f4106821083af088c10d407b8a9615dc16f40038932124c05e849709361cbc391873300060ad438140038cfa000439b864f080e03d40eb81db0db607dc28986110c1e18643e386250e8a0eec3a9807b079a0f5c358864f041e03d413a8195000509d636d81f70eb6076404783f280f7112c224807b065617640ca86a300f9076e074859e83af101c07481d70b3e1b6a0ebc67d00021cdc07a81f70ed6144c36286110c1e18643e386250e8a0eec0eb8753011e0fcc1e6844b089201ec195807c817b125c074849b017a08bc15d40bd892e03a4162849d0932076c13a8797006e04341ab80bc84eb076c2f082e7020b0f2c08280ef00a202843cb424184ea001a0cfc30704fa09ec084819f00a10476120811d0ab500d61bb835d089611241428139061600d42de43f3828619521d8c09f07da0dba1d6c12f02c90e56104839482d71b4c0b586ce82770adc238401d8276000408080f1003a1e3209dc25f00d60b2c280813a8597170c1d6872a827715bc024813b049a0c1c165406b80d61cb4298871c875b14c438d439d87f20e4a046c08d0f2d0e0e15387f484bf145437285350e29070e12f83e4836b070c0da84f28507051c2c9828286f7031422287e286d70cec2b3436987ea162209ac44b026a11221b0c58d0aa506a62a881a90a9d0d4e2c883b086a31adc1c9433988520ce219dc32703550ce6215800686470c8c0968006864b004426543178022003431e846685ef0bbc27f42f58a0e19b2178c483064212120d9c4d103650bbe1a983510f2d0b8e0978006859f10e400342cb845e161c2a4409d813a1e5a0edc1db05de1e5a162c3550f250aee0c5821e85570d341a584b50f2d047e08f845a85130d4c1a8873b0f2d08fe14d8740837b08fc0de824b000d004e24981d305760aac14486dd097a1cd427a8471054e0c5c17880650f961b1c38881f9014e004a15dc4bd009a125427a82f508390aae2c984bd09261a0a148c147075209c2144c1630eed0a0626484c7000d09d6268806e83db15f4212856a830f1f4405c81630e72061c09581ec84cf009401381e30cbd099610387b484c70f94232825f86060daa00ec3eb003909761a085548477012c0c282c484672184289422787e60ce2106c70507b21cda05cc739056e02e2063c2cf0a1d020e38e87090106031a0ccc037021e0c0c144819900a107ae05884de83cf1a7400086b482d7104420486dd00021b4206dc5d50e6d03560f58706815b109422c409188161faa035c52b0a5a1c52030c12d0355017e37d86e2805f00e410381b900be0e8c1cb83a9005d017e16a80db055e1572022c3610e0900be017825702c900be37d810b0072078410381b9005e017c125806100d602b402881cd053e0834234402f8df6042c01c81e101aa019410381b90122))) (q (q (ReplayFast.packedGroup 6 0x1a1405686990162029c06c4041807a00fc34a859303a61f5c02080538a461ac2020c4a307260da201fc0b50a2600f408d815b09ee1a2405a807100e6183c30c87450f86074c2c987d7007e0174346822f0d2e0344342403f807a079c1d385270d6100f6350803d0afe162c35a86b1019e1a5408086990236056c27b8689016a01cc03b8513020a183c30c840708161d141dd869d089e0f3402e868d104603b40a7403d80ae01540298041007a00fc09886b10196124c2928646819f02d41ec80cf0a25032e35081d302621ac40a081010d32046c0b98683036a13ec35d80cb029a052c27e831705dd053628b85230d69052e166880b045e14a4346414182021a6408d815b09ee1a2405a84a5048613ec17e846902aa144c08282ef0c1e101c23787450b2d04c625185070c76207422f412b83a60c2a090c5130c321f0c068411b82421a4405a807100ae01540298041007a01dc01f85130c2e1ffc3b882c708f2046c354412182421a843b6869902030404082412180ea015c02a8053008200f403b803f02421aa423984b3025601a403381310c8e137408486170b0a139c244848b0d6215cc2838262826311cc09584cf0d6a1db423a8699054e02d401086b103ae1064294869d04da1a32095c47302561a942698240825704843548473096601d403b812b09ce122c1d386b0825702d44138606824300fc02b804100aa00f4029811b8eee191c3f9852b0d69042e1488684821302d428940b189ee1a2405a807100e602c2082c0b500e601dc2d085128203102420881e6819f18641dd86a68163029c067402b80e201dc163877f0a2100161fc827b000a1a3c32e812104960b9c2cd40058a6e00740158101000900ae082818f0162184c060802b020f1a2c15f4105845a0ad2058c2e901621854309410180121304261802b0b360b84125869a805719740f5401d823600ac1b88505003a08243dc83a1071604042328467053a05a4265410184f60982015c37104120e841d2802b02fa05ec0a5803b0a3903e628583f7094e138a077c1f70da6099431540e58b02085c06384d9062103262fa8006815b15f4064838909da02b2071c37d007503262be81ed07121e74056812b066e0592063c5670aca095419c40bb85360eb205ac1f709ee1a22009c58d08f5002600080c7016a192400986c700120f3405d80b5018e0c541f680e2816b031c00080130d8e032405a83eb062a00141c282090056050205ac00100261b1c06380c9016a00041e98004819300241e6800107c203241438734819300043c38704818f000400986c700120f34285850301771c143c3873480270004009850b07d60c541f683e1040a031a009c207000202ec06485070e6e004c002861303a2056437d828d02c21494396827b01ca11a400383f9067e066407740138176000400980db80020402064c00101761d3c06486fb0c26036c00240c98176000437a80010e9e1c1406480db80260402064c0010e6a0f3439880050f6e184c14a81a2817700041b840098002002428181070e690026000800904f602ec00e87348177002400085e7060e00dc0f9874f0176184c18a80c881771d3c05d81a281931434002840503a60424085827880130004233815907220c5439b80090e6a02ec2324009800200241fc40bb8a1a07cc00085e701761c1418a83ed07c2031e0ac8305000902ee28680bb0c2605640e8841281770d6c18180010e6e001420281d3021e042413c824707f102d6283874e800b001424480c70ea2031c39b80050bd21cc439a80b50176184439b84890f0a0322016c02d0119032623282950ba102ee28981db07f102d639287350e0a083408280f9016a1e142fc861101b6112205ac737091e123439287350e0a083432986b5020a1b1c064814d0c1e18641af87450fd20eec04786b3089602ec38881330c020e5c05a81170d561b72082c09303f6167207cc40709fa1cdc24486c707f203e41458121000e0b9c00f86150cba0412090c2490c5e0466170869a81f3101c27e824b03d213e42f540db89c2143a064c0c90c220532064c7850129031e39b80050bd21cc439a86f508f2036c14a80c70a160482063c7350e4a1bd439880c50c2e1ffc1978479000a1cdc2f480db052a0b2430c83bb0c221e14247848d0d6a194c063853b10be113c08c80f90086170409c80c906c61c1437684fe818f1cc400287370bd2036c14a87350dea11e42448467018e04861378704818f1cdc00285e90e4a1cc439a86f5018a184414580db0c2e1ffc1978479052a0b2430c83bb0f8e1e14247848d09121ad4329829d0546048400a85a30e920f74063412182a605640aa805103f6089420780e70dd6167c36e40db8e6e123c246848901b61cf410640db8e4a1cd437a80c50c320eec3088785065e031e42f844f080e1cdc2da828b018e1c14285851f08ce06840ab82b4818f046435a865306be03dc02185c1012604e2002c7370e6a1cc439286b50ca61a04090800501b61c1409886f508f20cbc42f80c5018e06f430886170c3206443c2858507760ec40ee844f035a046407c839a82631cdc39a814d0c221e143d385270a7a107438e85b50bae088c27e827b012e20e436380ef000e006c17382ad0796197406040ef81de04fc076824b015204c20a6c513020f13dc2f340db8e6e096406d827b0201) (ReplayFast.packedGroup 6 0x9ec00d40d5800202e601887030e66023c2ce80b7806209d439981f706b21b6a03fc18f000209d408383c880a7014c07e4059800200d2018c07f00b200c2055c2130dfa0fa418a822f030a087a044c25f0dcd007600e87348093054c17a4035806a1c6c2e180350e36012429486e1051601ae126856c809300d438d85c300d6022438c80df00921c7421c85130c1e1fa43838407099e11c4153837680d700d4122404981ca01ac02485ab039d012607282ce806b012401a870700a61c74055852f0dc208c405440ab809200d4383805301ca01ae14d844080a719040e74035809203941ba843b0aea014c11e85670676044c3d6871701121c64389883d0da207dc28986190776183c3f486110f0a01ac03880190df20f3443380950069014e072804906ea10ec41e86d101121c640fb85130c1e1d1435580d50aea081c029856704e60cec09f81c1046203c2029c0e506ea10ec41e86d101121c640fb85130c1e1d140ef815b01f211ca024c4f7016e1c1c07e871d00d6022438c86d103ee14bc28986e10c1e1d140298049047a092c0eb81df05020e0a029c0fd0e3a14bc37082310e2e14ac38a80ab00d6022438c80e50e26033433880530ddd02ae03580890e3207dc289860f01fa1c7429587150c320eec05b870701ca1c4c05587e90c221e1429786e104621be443380950ce20f3401ac85f0069012607e871d01ca14bc02486e0816f03f438e80b90da214bc37080b70a561c52024c3b30a0e0122035c40701fa03ac03540fd8aea190407e40eb880e039407581050bd503ae2038105020203ac36841058aea17fa080c4070e3a02dc29786e081d7058c0d9824f103102de11880890e3202dc08082b9056e03aa080c88b05de07dc1c380a50a26183c3a285e503c503ae445821b043203ac0c48604816f084c26882b908e101262c58231035202dc02440718a0e15d403880198a0e15d400c40fd8ad2095c3e68006816b058c129857503de04b405a40e581ca031c38e40e58a46039207cc1c5025e0c9c00340a78b26051405340f38b2604aa072c3a70e35038e1cf8147007202cc11380b100a1037e044871903ee13dc36840d98c1e1fa430b8585061a0774414878e81a3081c04c80d2819f09f40b7827e819b0aac28e40cb82aa07c2064c12d023d031e0648581018d032626c84db019102f61b7836d013e0a8c1a140b586d6202204ec2070361026e09980d680ff01fc291801c812314ac38f406381d6086a018c07f051601fc39b852f017a1ba2016c25700c5004e1a3847b06fe004c1c680310122106c1fe83eb0a8e00b41a381850c2a0bac11482e5013a0e02048c47b068e00c42848125005900c62848090805b0d1c284802d0e860d2c1b6402d819614241ff80b5005a16cc04d402d840e0d1c189803101e60a7401640b3813e02ca065c50907d6080419581ba816b0ff420d83eb03060fd2059c207030102c60bc819d02f502261c7857b0b0e0a2a039c5750a9e154432080e5016601cc38680b108da0ffc38080b50db20d5c2b1819f040e022436140b584a607f40cf40b18f9a02c2059c7cf05da02c61888568815b126428586cb08ca0564151841b072619c2053c39306c1015602a8603092102763e9844081231514274834080770d1c01d815f064901f604f811080ef1ca40fb86d480eb063c06083c880e71c8438683fb0812000438c407187fa106c1c984af0a9d00ae01586008047008c015825a80db008c09a405d8056052202bc02300f9010e015804280ab00ac2d64053879a217a01fc03f069900c609f80b301ad00a609e809d01be0442013c47910a1008e011860f0e8a1fa401380b90639009e32f802704cd008e01186790a2613dc32f8027804607dc33c402585660e5c128402380a6008c3f4831c8047008c330806d0bc6008c330866f004a00042bd866b02ba198c2d385210cb5009602986670cde1a042088029004a0ddc2f9854107e61ee43be81f304cd009602986670cde1a0420880230cc2009c0148505074208143f0865b02e2197a011c023004a081432d4025804a1a040298667006210443378127004500c601480530cce009c0b880310cbd00960d380238046196c10585030f721e7c1f94023857a014c061802303e61fb41a9878a8047198c02986670046009404980cd0b721fa43ae4053830e014c02c867c80a7015c335865f00a607cc281807f0d02099c2e783bb00aa14642c786770b220e54337866107a2024202bc3ab0cfa14a405e825e80ab014c0f98027004600941c583990cc61d5c32d40538f46140c3f3865b0cc6024c0298027004600940fa81ae80a7061c32f4041831e039c046403f8b5214d438d403d827e07fc138402b807a014c01586ad0f7200ac10486ac807b1ad4015807f0d5900ae01e86a9007e1a4423c80b50a22185c2c28755096603f4015403f807e02d403880730ea21a5402081210d09010627b86890236057c0ad80b500821a6408081090d42183c3a281e3014a0a4201fc03d0d52046c0ad84f70d1202d403a8077091200fc23c86910a26185c30786190b0a1d143e184e703c612cc05287cb0d320404058810b0d41010617782b3047d00fe244803d0d5202d403a8077032e144201ec03d0b26010435a803f098a1a0a01fc03d00821ad401f869501c6046c0ad84f70d1202d425380f9051e)) (q (ReplayFast.packedGroup 6 0x1dc3f5844f050a101c20680950aca00ac2598192807b0e9c000402f8a5600c200ac001074e000428380050016006c23c81fb0da6031419786170c321ffc1dd802f10be1f8c1e680fb022e04e400c85bf00ea1144295801500622194164402f847a101c2ac875f0db9009605780f88023164c1c9823904620f541ce833d0c1606dc17180a6800b006c31580050df60004006c2390399001600d862b010a019c032806b003618ac01e86d3007207cc01280050df6017c06580cd00a221f40e6800d002200bc13e4067803618ac01c81f30196006c315803d0da601ec0328039004a001400681e1013203440338087022203ac0004065803618ac03284a30001019603281d300de13d2032c4c700c901ae00d862b00d602160a1813f007207cc37d805f00a206e4082406b80b2019c00086fb003204340e64067807a1b4c0f9817f07460e5c03b800502d60f3c0338000807b0094035847500720ea40f981470f1205e40aa82af007901ae0f9809b00720ea400d806b06660584003815f05a60a6401e406b8c5607cc042806b01370ea40a38039004a057c157803d0f1102161d48039028e03743fe8025037202c416a82d70f12021419180c901c604341818101017902162c683df08c101ae1d480be80cf019c00d862b00d60ca400684490bf617bc3df83770a1e0b04005806f866a0192035c067052a006c315807703e601a40df885f001600e416882a706ee0ee42f7808f0bf6112c0998277056206e406581e1020501a62c581d30c7612a41ea83930139019e00d862b00ee1dbc1ae82030bc61e1415387e90bf20de422480a506520b0c005803905a2006c315803903e6032c08d400f81ca00d2006c0770c56111c0f9832902ee0034034813f01460c3c02682ff007201ac096812901a61284007808500ce17ec08c40678c56111c006813f00d20c3c01c81f3065205dc05182ff00d604b403380770b920302035c0770c560dd403780a5010e01ac0f285f704d101be03b81f301a6048404782db0bf601ac2e485f0801b111c0bb832900ee06fc31581f306ea003408f831900de01040058309018a0bfc30c83bb03ca0164035807505b6104404d837a824301dc0f981e500b201d42088365089a0f34099864d00d5047e223830f00df01bc03b400d86ea003408f406f888e05dc194862b007207cc065811f023601ba08fc375088e029404381f702d60de42f785fb03ca112405583cd0069046e01c829901a2017a037c0390372111c08d84fd08ca01bc180411b8072032c0dc844702ee0ca437d83bf01a2014417f8331000e030409f878501a617e416d811983ca00d2037c069063601ba060c44702ee001c051813f05fe207406984fd011e0b6c1af83cf006902f605e80c100a1031e0638006800707d4001411388ca15d40e140d182860342087c4010a9e035411a410b8a5e022200fc52b003d041e07581068213028427f410781aa0142063c0df043502de06380b7000d041643e8006820707fc0034101876e100a01ac3c9006903e61e1803481db0f1401a40e781ce00d2075c3f1006903a61de803481cb03a401a40df81da00d206dc3eb006903561f78034818f10c401a40c187ce00d205ec3e3006902e61738034816f10b401a40b385d200d2057c2e1006902ae0c7803481430d3c01a408d869200d2041c509017901e6283807880ff0164041407b874602ca01fc037033d005e00b803e800b059c002400b8cd2002a03bc659011501d62f3801c80e70a643bc406b878e00d2018c03100ed01860188072808300c41d7403f8062192a00fc0310e51006e01886d8802300c42ca400b80621bca004c03107690016018870c800700c436140018002036c165400180020a2c26787d100020a2c01a8527007e01ac06382110c8a00c436d8733039e11c438782a70b8a0d1430c87c88003000413a8005001203040c58003090e040c17382128007001400082750012030407680e90082000c32e83c10d26007c02880070e8e0542004c00104ea01fc002c0050022148c1aa82e900120f22002c00104ea018400282bb031e0afc055800a800b006c29180010009006e030800104ea08bc17082df00350186000827500c20b9c23f821304410186000827500c20f2c1e3818f0316121401b82ba80c3000413a80a1064e01ec0c78075079a184c18a80f9044206241448061011a02e4055c523000902860c2821f034a1212020c00104ea010403f80c080830ef40008275031609ec242400b8022000413a800b01820ef416f400b800209d400880a1021e04341f682bb00160102050c00104ea006c0c583208023004400d800104ea01fe07680e906aa0ba400187650c5e014405080068037000413a807f003602ac005401b831e1bf41e482130231002e0188703014a063c00082750e66002c0578213048e0b9c3d986db07961c3c203801a815f00c40008275014a063c399821b04421a6c111818905f21dac1e586c5080e0a24057870f0db6006e0fb82328017000413a82e9058a006c096821301be002a03fc00104ea01fc05580d5016d02ae18a80ab0f2903561e680d4816f063c05b808c81bf06243178307043902de00082750036084c16280b70442062414440b7806201fc0c7870f000209d4399808d05d20b14203801b0426086c0cc8293054e02dc0eb401b858a) (ReplayFast.packedGroup 6 0x1000603cc00184a30c76141c2c581d3000e1b3422f40038006141c002801d0032008c1a88060800b000c00f8021000614bc044852d0009001e2c584a302e6141c30f400380120e9c0058003001203f4203807100a6190400c83cd0a0e15d405d829b000e048c006803f006e09fc067816d08d611d414a82a70a26184430787850fd20d741bb86f6801b141c089400b83fa114c02980b4801313dc004820700360054283800b0df600e40e6800d020e032c0a185550156009c01580f1001e0c7c012400b8006002c1d380170a26183c3f486110f0a1c1400d8009002a1cb436e85070e4a1cc437a847900b61c4408a809500221d2c233810702a6195c2aa401188f2000c28986190776030c2838489095e004c06c8107096e004402b84070fc5005e00482070036141c00583a70e4a1cc406d808d019a1bd423c832f00aa122423681bd0472050c04f81c900fa0dcc01e829d01cd002600586c7106e18443e387850dba141c00487050d46054c3638705012611ac14a80448013006c00a80cd011a036c283800b074e01542368017001200d403f401b80160054298872c802f002c06686f5074e1c943988489095e11b416c8013047212cc2388645027616640148570802b005c24c800b0006141c1d38725015a1c1428986110f8e005400d86fb0092013200dc031015a01e200ac5130c221e1400a401780161b7436388370c221e143e3801b015a1c12005c4f7005a00ec01685330a5a002c00b86fb020e00e4103802d0006141c1188063024a11b4289814301ca184402381110f8e023c0ec815302fa05e413585b7038d005e01680170a650046103801101da03e416d82a50ce6050c02c8041010e035a00bc52d0a0e018c00b81070a8a1d2a00bc02f006608c410780030a2618443c28017009600b4296800b0a0e14dc092848908da14ac07a814301ca1bc430e811108f2004c0de808f0c6212ec0c8805d00860a5c1b1404b874e0244016c52d005e002c1d3802c8093088c1c981d5053e0122018c499006100b602586fb0059013608386708097001403c402f819a14b405683a7001614cc06d808d0a0e0494041846d071a00d2016c1070059002e27b800b005e00ee2958726805f013c00586d70d8207e428986110f8e1e1437f801b8126153435182230ce2054c1e6821505e9002e1d3801b005e00ec343800b0822013201dc02f003614cc0668507074e015401d84af08da0b642968034805f0e9c05684990a0e1d2c2968005020e01e4016c00d0ce10096118850701da00b42aa400b8006144c30c83bb0c1e1d1431286110f8e002a00dc0250036000c02785130c22183c30c87c70c4a1d141dd805b0816002e299852f001600ca012c3a70122006e24c8507005d001611880048017005c00185370a561b5435f811d0ed6215409b8195008601b2002c00b00be014427e8097003602dc054833b004a08ec002401b803603b406f8006804b014427e82310096039400780250172019202fc00b00a213f429f834101fe019c00780b9000d0146118806904ba017c055400b81d603541a08051030a002a034c2310aaa097400780b908fa084c2af40678462092c2a9821b01c20d02032c0a90355009601280ed01d60142012c0d50049018e2838401021e03ac23640058682001202fc0e50575016e283810880b316bc17b403581ca00d41b9836d013e002201ac0350c6603b202ac50908ca1d2c151841b07261d0a027c52d011a21c2026c52b0e1500b6072846c803702e407c4015879e016a001c0030001002e1788058800700b41c9800b0006006c00a8537065a1bec030805100ea013429680ea809b14dc1968554805b013c02681cd002b015403a800b0002006c00a808b0a12017c000800b002a00b4045401580aa01d400580010a6e006c296801501d60354028832d0e9501660c28615042603a410e40158002006c00a805907c9005602a801480bf0494085405986b600c43388393046e150c05785af031900c611880310552134410980c680870f6c1eb822b0086174a02ac001003615d429b800b065a098a01ec15502be05d2018c2a9097e120405c80b3015e084c003822f00c500be3fb82f6800b0014240402d8a12006c1b34005815e0142001c0050c56000a015c039075206e40658301000e07840ff80d0804f00e40bf82710196020415780728037001400d81f70002008e283846d0472018200dc0150932000200ac02f00e9004e0628783004d004627e85af0155002e0fb8005803618ac00586d703a6001436e80590afe00b40e584a30a4e1b6a002c0010aae002c36b81d3000a006c31581f30cea141c251806902e6004c36980ef028e00441414013888e187a005c0050016006c01e86d3005601d429580310a461b6c28384990026217c29783cd024a1b22009c01b03f600140058015007a1b4c01580750a461b6c28380c50c1e189429580310a5a18641dd86170b0a18443c2832f0c5618dc203816b0142004c03b8055079a03ac06a844f0046014407b82150335015633880f9015e0e4a011c417082a14ac1978479089e04e402b85bd0976008c0c9805505e61eda015c00100b2006c002800b007a1b4c06286190776185c2c286110f0a0cbc23c81fb0c6e00640388575079a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h44 h58 h59 h61 h64 h84 h89 h96 h114 h115 h123
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1408 96),Z2377,Z3763⟩,⟨(R u65 Z396 65),(R u96 Z1638 96),(R (R Z2747 u113 113) u125 125),Z3977⟩,⟨(R u70 Z664 70),(R u70 Z1947 70),(R u121 Z2973 121),Z4120⟩,⟨Z1035,(R Z2217 u123 123),(R u96 Z3300 96),Z1035⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1480 u89 89) u125 125),Z2411,Z3875⟩,⟨(R Z468 u90 90),(R u114 Z1733 114),Z2788,Z3999⟩,⟨(R u71 Z720 71),(R u71 Z2000 71),(R (R Z3103 u116 116) u123 123),Z4144⟩,⟨(R u70 Z1100 70),Z2263,Z3351,(R u70 Z1100 70)⟩⟩,⟨⟨(R u6 Z257 6),Z1552,Z2432,Z3920⟩,⟨Z526,Z1802,Z2835,Z4028⟩,⟨(R u96 Z775 96),Z2061,Z3196,(R u96 Z775 96)⟩,⟨(R u71 Z1153 71),Z2320,Z3472,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1614 96),Z2487,Z3955⟩,⟨Z609,Z1886,Z2871,Z4081⟩,⟨(R u115 (R u84 Z931 84) 115),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3247,(R u115 (R u84 Z931 84) 115)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2356,Z3656,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 (R u84 Z1419 84) 96),Z2383,Z3829⟩,⟨(R u65 Z409 65),(R u65 Z1673 65),Z2753,Z3985⟩,⟨(R u70 Z674 70),Z1958,(R u121 Z2978 121),Z4124⟩,⟨Z1045,Z2250,Z3304,Z1045⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u26 Z1500 26),Z2416,Z3882⟩,⟨Z490,Z1751,Z2793,Z4007⟩,⟨(R u71 Z727 71),Z2011,(R u61 (R u57 Z3112 57) 61),Z4159⟩,⟨(R u7 Z1116 7),Z2267,Z3375,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1562 96),(R (R Z2456 u44 44) u64 64),Z3930⟩,⟨Z538,(R Z1825 u44 44),(R u115 Z2839 115),Z4063⟩,⟨Z787,(R u121 Z2096 121),Z3201,Z787⟩,⟨Z1163,(R Z2327 u125 125),Z3569,Z1163⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1619 96),(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3960⟩,⟨Z616,Z1895,(R Z2884 u64 64),Z4088⟩,⟨(R u84 Z978 84),Z2155,(R (R Z3260 u123 123) u125 125),(R u84 Z978 84)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2360,Z3713,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1457,Z2388,Z3859⟩,⟨(R u26 Z433 26),(R u65 Z1684 65),(R Z2778 u50 50),Z3991⟩,⟨Z682,(R u7 Z1977 7),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4131⟩,⟨(R u6 Z1071 6),Z2255,(R u96 Z3309 96),(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1511 96),Z2421,Z3901⟩,⟨Z504,(R u115 Z1778 115),Z2803,Z4011⟩,⟨Z735,Z2038,(R u61 (R u57 Z3122 57) 61),Z4164⟩,⟨(R u7 Z1129 7),Z2271,Z3384,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z1566 96),Z2462,Z3936⟩,⟨(R Z553 u44 44),(R Z1848 u116 116),(R u115 Z2844 115),Z4068⟩,⟨(R (R Z840 u89 89) u113 113),(R u121 Z2104 121),(R Z3207 u125 125),(R (R Z840 u89 89) u113 113)⟩,⟨(R u96 (R u84 Z1200 84) 96),Z2332,Z3579,(R u96 (R u84 Z1200 84) 96)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z1628 96),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3964⟩,⟨(R Z627 u69 69),Z1905,(R Z2906 u116 116),Z4108⟩,⟨(R u84 Z989 84),Z2167,Z3292,(R u84 Z989 84)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2365,Z3722,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1476 u89 89) u125 125),Z2394,Z3863⟩,⟨Z448,(R u114 Z1722 114),(R u114 Z2784 114),Z3995⟩,⟨(R u7 Z695 7),(R u71 Z1993 71),(R (R Z3099 u116 116) u123 123),Z4137⟩,⟨(R u70 Z1091 70),Z2259,Z3331,(R u70 Z1091 70)⟩⟩,⟨⟨(R u84 Z187 84),(R u96 Z1523 96),Z2427,Z3910⟩,⟨Z516,(R u115 Z1789 115),Z2814,Z4017⟩,⟨(R Z760 u32 32),Z2048,(R u61 Z3166 61),(R Z760 u32 32)⟩,⟨(R u71 Z1146 71),Z2303,Z3432,(R u71 Z1146 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1573,Z2482,Z3942⟩,⟨Z577,Z1879,(R u115 Z2849 115),Z4074⟩,⟨(R u114 (R u84 Z884 84) 114),Z2112,(R u61 Z3227 61),(R u114 (R u84 Z884 84) 114)⟩,⟨(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2341,Z3611,(R (R u26 (R Z1293 u25 25) 26) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1634 96),Z2664,Z3973⟩,⟨(R u6 Z647 6),(R u70 Z1940 70),(R Z2910 u116 116),Z4114⟩,⟨(R (R u84 Z1001 84) u116 116),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3296,(R (R u84 Z1001 84) u116 116)⟩,⟨Z1385,Z2369,Z3759,Z1385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u84 Z1409 84),Z2380,Z3816⟩,⟨(R u65 Z399 65),(R u96 Z1639 96),(R (R Z2748 u113 113) u125 125),Z3978⟩,⟨(R u70 Z667 70),(R u70 Z1949 70),(R u121 (R u114 Z2974 114) 121),Z4121⟩,⟨Z1037,(R Z2219 u123 123),Z3301,Z1037⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1481,Z2412,Z3876⟩,⟨(R Z472 u90 90),(R u114 Z1736 114),(R u114 Z2790 114),Z4000⟩,⟨(R u71 Z721 71),(R u71 Z2002 71),(R u61 (R u57 Z3106 57) 61),Z4145⟩,⟨(R u70 Z1102 70),Z2264,Z3352,(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1553,Z2433,Z3922⟩,⟨Z527,Z1805,Z2836,Z4029⟩,⟨(R u96 Z777 96),Z2062,Z3197,(R u96 Z777 96)⟩,⟨(R u71 Z1155 71),(R Z2323 u125 125),Z3546,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z309 71),(R u96 Z1615 96),(R u114 Z2585 114),Z3957⟩,⟨Z610,Z1889,(R Z2880 u64 64),Z4082⟩,⟨(R u115 (R u84 Z933 84) 115),(R (R Z2143 u44 44) u58 58),Z3257,(R u115 (R u84 Z933 84) 115)⟩,⟨(R (R Z1346 u25 25) u59 59),Z2357,Z3707,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1420 96),Z2385,Z3830⟩,⟨(R u65 Z412 65),(R u65 Z1675 65),Z2755,Z3986⟩,⟨(R u70 Z676 70),(R u7 Z1965 7),(R u121 (R u114 Z2980 114) 121),Z4127⟩,⟨Z1048,Z2252,(R u96 Z3305 96),Z1048⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1505 u32 32),Z2418,Z3897⟩,⟨Z493,(R Z1769 u51 51),Z2794,Z4008⟩,⟨(R u71 Z729 71),Z2019,(R u61 (R u57 Z3116 57) 61),Z4160⟩,⟨(R u7 Z1118 7),Z2268,Z3376,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z277 70),(R u96 Z1563 96),(R (R Z2458 u44 44) u64 64),Z3933⟩,⟨Z544,Z1827,Z2840,Z4065⟩,⟨(R u65 Z821 65),(R u121 Z2098 121),Z3202,(R u65 Z821 65)⟩,⟨(R (R Z1184 u20 20) u32 32),(R Z2328 u125 125),Z3572,(R (R Z1184 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1622 96),(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3961⟩,⟨Z618,(R Z1900 u69 69),(R Z2885 u64 64),Z4089⟩,⟨(R u84 Z979 84),Z2161,(R Z3262 u123 123),(R u84 Z979 84)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2361,Z3716,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1462,Z2389,Z3860⟩,⟨(R u26 Z437 26),(R Z1687 u113 113),(R u114 Z2780 114),Z3992⟩,⟨Z686,(R u7 Z1978 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4132⟩,⟨(R u6 Z1073 6),Z2256,(R u96 Z3310 96),(R u6 Z1073 6)⟩⟩,⟨⟨Z141,Z1516,Z2422,Z3902⟩,⟨Z507,(R u115 Z1780 115),Z2806,Z4012⟩,⟨Z739,Z2042,(R u61 (R u57 Z3123 57) 61),Z4165⟩,⟨(R u7 Z1130 7),Z2273,Z3386,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 Z285 7),(R u96 Z1567 96),Z2464,Z3937⟩,⟨Z574,(R Z1849 u116 116),(R u115 Z2845 115),Z4069⟩,⟨Z845,(R u121 Z2106 121),(R Z3208 u125 125),Z845⟩,⟨(R u96 (R u84 Z1207 84) 96),Z2334,Z3602,(R u96 (R u84 Z1207 84) 96)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1629 96),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3969⟩,⟨(R Z630 u69 69),(R u6 Z1924 6),(R Z2907 u116 116),Z4110⟩,⟨(R u84 Z998 84),Z2168,Z3293,(R u84 Z998 84)⟩,⟨Z1375,Z2366,Z3724,Z1375⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1477 u89 89) u125 125),Z2399,Z3866⟩,⟨Z451,(R u114 Z1725 114),(R u114 Z2785 114),Z3996⟩,⟨(R u7 Z703 7),(R u71 Z1994 71),(R (R Z3100 u116 116) u123 123),Z4138⟩,⟨(R u70 Z1093 70),Z2260,Z3333,(R u70 Z1093 70)⟩⟩,⟨⟨Z189,(R Z1532 u90 90),Z2429,Z3912⟩,⟨Z522,Z1794,Z2815,Z4021⟩,⟨(R Z763 u32 32),Z2049,Z3178,(R Z763 u32 32)⟩,⟨(R u71 Z1148 71),Z2306,Z3437,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z301 71),Z1575,Z2483,Z3943⟩,⟨Z578,Z1880,(R u115 Z2850 115),Z4075⟩,⟨Z898,Z2117,(R (R Z3236 u59 59) u64 64),Z898⟩,⟨(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2342,Z3620,(R (R u26 (R Z1294 u25 25) 26) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1635 96),Z2730,Z3974⟩,⟨(R u6 Z648 6),(R u70 Z1941 70),(R Z2911 u116 116),Z4115⟩,⟨(R (R u84 Z1002 84) u116 116),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u96 Z3297 96),(R (R u84 Z1002 84) u116 116)⟩,⟨(R u26 Z1391 26),Z2371,Z3760,(R u26 Z1391 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u84 Z1410 84),Z2381,Z3823⟩,⟨(R u65 Z403 65),(R u1 Z1644 1),(R (R Z2751 u113 113) u125 125),Z3979⟩,⟨(R u70 Z668 70),(R u70 Z1950 70),(R u121 Z2975 121),Z4122⟩,⟨Z1039,(R Z2220 u123 123),Z3302,Z1039⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u26 Z1488 26),Z2414,Z3880⟩,⟨Z474,Z1741,(R u114 Z2791 114),Z4005⟩,⟨(R u71 Z723 71),(R u71 Z2003 71),(R u61 (R u57 Z3110 57) 61),Z4146⟩,⟨(R u70 Z1103 70),Z2265,Z3353,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z271 70),(R Z1558 u32 32),Z2434,Z3924⟩,⟨Z528,(R Z1820 u44 44),(R u115 Z2837 115),Z4030⟩,⟨(R u96 Z781 96),Z2063,Z3198,(R u96 Z781 96)⟩,⟨(R u71 Z1156 71),(R Z2325 u125 125),Z3563,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1616 96),(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3958⟩,⟨Z612,Z1890,(R Z2881 u64 64),Z4085⟩,⟨(R u115 Z937 115),Z2144,(R (R Z3258 u123 123) u125 125),(R u115 Z937 115)⟩,⟨Z1353,Z2358,Z3708,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1421 84),Z2386,Z3854⟩,⟨(R Z417 u89 89),(R u65 Z1679 65),Z2767,Z3987⟩,⟨(R u70 Z677 70),(R u7 Z1967 7),Z3052,Z4129⟩,⟨(R Z1051 u69 69),Z2253,(R u96 Z3306 96),(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1509 96),Z2419,Z3898⟩,⟨Z501,Z1773,(R u114 Z2796 114),Z4009⟩,⟨(R u71 Z730 71),Z2025,(R u61 (R u57 Z3117 57) 61),Z4161⟩,⟨(R u7 Z1120 7),Z2269,Z3378,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z278 70),(R u96 Z1564 96),(R (R Z2460 u44 44) u64 64),Z3934⟩,⟨(R Z551 u44 44),Z1830,Z2841,Z4066⟩,⟨(R u65 Z824 65),(R u121 Z2100 121),(R Z3205 u125 125),(R u65 Z824 65)⟩,⟨(R u96 (R u84 Z1194 84) 96),Z2329,Z3574,(R u96 (R u84 Z1194 84) 96)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1625 96),(R u114 (R Z2592 u113 113) 114),Z3962⟩,⟨Z622,(R Z1901 u69 69),Z2888,Z4102⟩,⟨(R u84 Z982 84),Z2164,(R (R Z3263 u123 123) u125 125),(R u84 Z982 84)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2362,Z3718,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1468,Z2390,Z3861⟩,⟨(R u26 Z440 26),Z1693,Z2782,Z3993⟩,⟨(R u7 Z691 7),(R u71 Z1988 71),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4135⟩,⟨(R u6 Z1074 6),Z2257,Z3311,(R u6 Z1074 6)⟩⟩,⟨⟨(R Z162 u20 20),Z1517,Z2424,Z3904⟩,⟨Z510,(R u115 Z1784 115),Z2808,Z4013⟩,⟨Z746,Z2043,(R u61 (R u57 Z3124 57) 61),Z4166⟩,⟨(R u71 Z1142 71),Z2274,Z3388,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 Z286 7),(R u96 Z1569 96),Z2470,Z3938⟩,⟨Z575,(R Z1850 u116 116),Z2846,Z4072⟩,⟨(R u114 (R u84 Z875 84) 114),(R u121 Z2107 121),(R Z3209 u125 125),(R u114 (R u84 Z875 84) 114)⟩,⟨(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2335,Z3608,(R (R u26 (R Z1291 u25 25) 26) u58 58)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1631 96),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3970⟩,⟨Z633,(R u70 Z1935 70),(R Z2908 u116 116),Z4112⟩,⟨(R (R u84 Z999 84) u116 116),Z2170,(R u96 Z3294 96),(R (R u84 Z999 84) u116 116)⟩,⟨(R u26 Z1378 26),Z2367,Z3756,(R u26 Z1378 26)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1478 u125 125),Z2409,Z3868⟩,⟨Z454,(R u114 Z1727 114),(R u114 Z2786 114),Z3997⟩,⟨(R u71 Z714 71),(R u71 Z1997 71),(R Z3101 u123 123),Z4139⟩,⟨(R u70 Z1095 70),Z2261,Z3337,(R u70 Z1095 70)⟩⟩,⟨⟨(R u6 Z255 6),Z1534,Z2430,Z3917⟩,⟨Z524,Z1799,(R u115 Z2833 115),Z4023⟩,⟨(R u96 Z768 96),Z2051,(R (R Z3184 u58 58) u64 64),(R u96 Z768 96)⟩,⟨(R u71 Z1150 71),Z2311,Z3469,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z302 71),Z1576,Z2485,Z3944⟩,⟨Z579,Z1881,Z2856,Z4076⟩,⟨(R u84 Z926 84),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3245,(R u84 Z926 84)⟩,⟨(R (R u26 Z1295 26) u58 58),Z2345,Z3642,(R (R u26 Z1295 26) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1636 96),Z2736,Z3975⟩,⟨(R u6 Z650 6),(R u70 Z1944 70),(R u121 Z2933 121),Z4118⟩,⟨(R (R u84 Z1003 84) u116 116),(R (R Z2195 u44 44) u59 59),Z3298,(R (R u84 Z1003 84) u116 116)⟩,⟨(R u96 (R u84 Z1406 84) 96),Z2372,Z3761,(R u96 (R u84 Z1406 84) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u84 Z1418 84) 96),Z2382,Z3828⟩,⟨(R u65 Z405 65),(R u65 Z1670 65),(R (R Z2752 u113 113) u125 125),Z3980⟩,⟨(R u70 Z670 70),(R u70 Z1951 70),(R u121 (R u114 Z2977 114) 121),Z4123⟩,⟨Z1041,(R Z2222 u123 123),(R u96 Z3303 96),Z1041⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u26 Z1499 26),Z2415,Z3881⟩,⟨Z484,Z1746,(R u114 Z2792 114),Z4006⟩,⟨(R u71 Z726 71),(R u71 Z2004 71),(R u61 (R u57 Z3111 57) 61),Z4158⟩,⟨Z1105,Z2266,Z3373,Z1105⟩⟩,⟨⟨(R u70 Z272 70),(R u96 Z1561 96),Z2435,Z3929⟩,⟨Z532,(R Z1824 u44 44),(R u115 Z2838 115),Z4031⟩,⟨(R u96 Z784 96),(R u121 Z2093 121),Z3200,(R u96 Z784 96)⟩,⟨Z1158,(R Z2326 u125 125),Z3564,Z1158⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1617 96),(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3959⟩,⟨Z613,Z1892,(R Z2883 u64 64),Z4087⟩,⟨(R u115 Z939 115),Z2148,(R (R Z3259 u123 123) u125 125),(R u115 Z939 115)⟩,⟨Z1354,Z2359,Z3710,Z1354⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1428,Z2387,Z3858⟩,⟨Z421,(R u65 Z1681 65),Z2768,Z3988⟩,⟨(R u70 Z679 70),(R u7 Z1968 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4130⟩,⟨(R Z1053 u69 69),Z2254,(R u96 Z3308 96),(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1510 96),Z2420,Z3900⟩,⟨Z503,(R u115 Z1775 115),(R u114 Z2797 114),Z4010⟩,⟨(R u71 Z732 71),Z2028,(R u61 (R u57 Z3118 57) 61),Z4163⟩,⟨(R u7 Z1127 7),Z2270,Z3382,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z279 70),(R u96 Z1565 96),(R (R Z2461 u44 44) u64 64),Z3935⟩,⟨(R Z552 u44 44),Z1847,(R u115 Z2843 115),Z4067⟩,⟨(R u65 Z830 65),(R u121 Z2102 121),(R Z3206 u125 125),(R u65 Z830 65)⟩,⟨(R u96 Z1198 96),Z2330,Z3578,(R u96 Z1198 96)⟩⟩,⟨⟨Z315,(R u96 Z1626 96),(R u115 Z2639 115),Z3963⟩,⟨Z625,(R Z1902 u69 69),Z2893,Z4104⟩,⟨(R u84 Z988 84),Z2166,Z3291,(R u84 Z988 84)⟩,⟨(R Z1373 u123 123),Z2363,Z3719,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1475 u89 89),Z2392,Z3862⟩,⟨Z443,Z1704,Z2783,Z3994⟩,⟨(R u7 Z694 7),(R u71 Z1991 71),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4136⟩,⟨(R u70 Z1089 70),Z2258,Z3320,(R u70 Z1089 70)⟩⟩,⟨⟨(R Z164 u20 20),(R u96 Z1522 96),Z2425,Z3909⟩,⟨Z513,(R u115 Z1786 115),Z2810,Z4014⟩,⟨Z752,Z2045,Z3158,Z4167⟩,⟨(R u71 Z1144 71),Z2276,Z3415,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 Z287 7),(R u96 Z1570 96),Z2473,Z3940⟩,⟨Z576,(R Z1851 u116 116),Z2847,Z4073⟩,⟨(R u114 Z878 114),(R u121 Z2109 121),Z3211,(R u114 Z878 114)⟩,⟨(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2340,Z3610,(R (R u26 (R Z1292 u25 25) 26) u58 58)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z1633 96),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3971⟩,⟨(R u6 Z644 6),(R u70 Z1938 70),Z2909,Z4113⟩,⟨(R (R u84 Z1000 84) u116 116),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3295,(R (R u84 Z1000 84) u116 116)⟩,⟨(R u26 Z1379 26),Z2368,Z3758,(R u26 Z1379 26)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1479 u89 89) u125 125),Z2410,Z3874⟩,⟨Z460,(R u114 Z1731 114),Z2787,Z3998⟩,⟨(R u71 Z717 71),(R u71 Z1999 71),(R (R Z3102 u116 116) u123 123),Z4142⟩,⟨(R u70 Z1099 70),Z2262,Z3341,(R u70 Z1099 70)⟩⟩,⟨⟨(R u6 Z256 6),Z1547,Z2431,Z3918⟩,⟨Z525,Z1800,Z2834,Z4027⟩,⟨(R u96 Z771 96),Z2059,Z3195,(R u96 Z771 96)⟩,⟨(R u71 Z1152 71),Z2315,Z3471,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z303 71),Z1586,Z2486,Z3949⟩,⟨Z607,Z1883,Z2859,Z4079⟩,⟨(R u115 (R u84 Z928 84) 115),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3246,(R u115 (R u84 Z928 84) 115)⟩,⟨(R (R Z1344 u25 25) u59 59),Z2346,Z3654,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1637 96),Z2742,Z3976⟩,⟨(R u70 Z661 70),(R u70 Z1946 70),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123) u125 125),Z4119⟩,⟨Z1032,Z2201,(R u96 Z3299 96),Z1032⟩,⟨(R u96 Z1407 96),Z2374,Z3762,(R u96 Z1407 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
