import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1821860 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407411994831) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 3342701) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196298398) (lf 105181121517887267174711324)) (node (node (lf 117110136316053) (lf 15571026104) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 12101532535097922191368) (lf 15101321433)) (node (node (lf 102815008792731) (lf 3211535) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388627) (lf 126458467762266) (lf 12282388627) (lf 12282388627)) (lf 14966972615) (lf 108203214782563847118798886)) (node (node (lf 123705863954589) (lf 3227973) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399019) (lf 122060287959238) (lf 1062978719843958954))) (node (node (node (lf 1417373) (lf 13577312605488510992464) (lf 1417373) (lf 1417373)) (node (lf 31339370061833) (lf 3252619) (lf 31339370061833) (lf 31339370061833)) (lf 15235375299) (lf 8265136760400524181660)) (node (node (lf 10256632915856673923090) (lf 14020088513050138345532) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (lf 129207314784459) (lf 7181492323)) (node (node (lf 4093878299) (lf 3195163) (lf 4093878299) (lf 4093878299)) (node (lf 99517816152213) (lf 128658296356966) (lf 99517816152213) (lf 99517816152213)) (lf 1080987069898670284) (lf 1044962122311188646)) (node (node (lf 11208532131) (lf 3178833) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 14564384981) (lf 68727060930605))) (node (node (node (lf 5570207763) (lf 958547) (lf 5570207763) (lf 5570207763)) (node (lf 8560081976655523119240) (lf 3506559) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 116561924366530) (lf 69825364451359)) (node (node (lf 1253401) (lf 17114718399) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 1876069)) (node (node (lf 12684861589) (lf 3457321) (lf 12684861589) (lf 12684861589)) (lf 93696104730988573316399126) (lf 51133264076821) (lf 128108608659625)) (node (node (lf 55528894308389) (lf 3490139) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 51133398212635) (lf 139104127590605))) (node (node (node (lf 46730922074131) (lf 8389566549) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (lf 127008023044291) (lf 140202699579551)) (node (node (lf 119307280490633) (lf 3260675) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (lf 5436465223) (lf 130307766132933)) (node (node (lf 10805829783) (lf 3359031) (lf 10805829783) (lf 10805829783)) (lf 31339772813337) (lf 990910679573102740) (lf 109412288176133265261609034)) (node (node (lf 1026919682362613922) (lf 3391845) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823216705591) (lf 53332555817045) (lf 69826572574767)))) (node (node (node (node (lf 1597587) (lf 140203773452495) (lf 1597587) (lf 1597587)) (node (lf 819750800968704162) (lf 3408241) (lf 819750800968704162) (lf 819750800968704162)) (lf 1597507) (lf 123709890977949)) (node (node (lf 954862087250813074) (lf 8389615675) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 58829174317131) (lf 15101305049)) (node (node (lf 120409073885339) (lf 3326223) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 131407277777123)) (node (node (lf 123156108132508) (lf 3408201) (lf 123156108132508) (lf 123156108132508)) (lf 34638576115739) (lf 1777753) (lf 68727060930667))) (node (node (node (lf 385055) (lf 13577312604388730732592) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3375485) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6778560579) (lf 1826911)) (node (node (lf 100615985504407) (lf 16980484285) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243499) (lf 128655075131446) (lf 4228243499) (lf 4228243499)) (lf 129207314768067) (lf 7181459491)) (node (node (lf 6241394717) (lf 3178785) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 131957099724906) (lf 103915996881045) (lf 103915996881045)) (lf 6107603027) (lf 62129454243941)) (node (node (lf 11476983971) (lf 3473749) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 14564384921) (lf 132507057873125))) (node (node (node (lf 3422773267) (lf 974931) (lf 3422773267) (lf 3422773267)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (lf 125358554316997) (lf 123710025195735)) (node (node (lf 48929945329673) (lf 2089213) (lf 48929945329673) (lf 48929945329673)) (node (lf 1450033) (lf 1753174) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 107598678076773038304280644)) (node (node (lf 1302559) (lf 3244331) (lf 1302559) (lf 1302559)) (lf 105015777091735) (lf 102762974726248130400632852) (lf 16175145189)) (node (node (lf 10773348927599370608674) (lf 3318163) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 103916399665309) (lf 104576584816600607743361050) (lf 8855504637150434525356))) (node (node (node (lf 29139004497941) (lf 7852433461) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167022243) (lf 1376296) (lf 129205167022243) (lf 129205167022243)) (lf 126458200121538) (lf 9371954918371161129118)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 138552693194836) (lf 3959873587) (lf 3959873587)) (lf 7449731147) (lf 1062977070778040516)) (node (node (lf 12819095707) (lf 3506487) (lf 12819095707) (lf 12819095707)) (lf 101717107974297) (lf 52232641470487) (lf 131407546245323)) (node (node (lf 56627600613411) (lf 3539301) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 68725718605909) (lf 69826438291535)))) (node (node (node (node (lf 2751668233) (lf 8855513644349823500462) (lf 2751668233) (lf 2751668233)) (node (lf 1035927981531652258) (lf 3506545) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 30238247673875) (lf 8255266907) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 58829979607107) (lf 15101272273)) (node (node (lf 120409073868947) (lf 3277077) (lf 120409073868947) (lf 120409073868947)) (node (lf 93091568025198314593337364) (lf 131956428636256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510223437) (lf 131407277777063)) (node (node (lf 2617548835) (lf 3539273) (lf 2617548835) (lf 2617548835)) (lf 94905178115550791936065562) (lf 6510288983) (lf 59930565189709))) (node (node (node (lf 1433759) (lf 16175177961) (lf 1433759) (lf 1433759)) (node (lf 101716168335525) (lf 3473789) (lf 101716168335525) (lf 101716168335525)) (lf 6778626117) (lf 53332690034719)) (node (node (lf 118208171532435) (lf 69826438225983) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449600047) (lf 1523770) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 15369789635)) (node (node (lf 85837127663781805736280084) (lf 3178789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846776247694688404) (lf 139654083887216) (lf 846776247694688404) (lf 846776247694688404)) (lf 5839151171) (lf 62129454243881)) (node (node (lf 15235113123) (lf 3408215) (lf 15235113123) (lf 15235113123)) (lf 855786745484361882) (lf 15101272217) (lf 130307900350669))) (node (node (node (lf 10403094675) (lf 1007667) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 117657945423896) (lf 58827831894059) (lf 58827831894059)) (lf 5839118407) (lf 123710025162959)) (node (node (lf 84628054252200188107210760) (lf 2072801) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1369155862660497452) (lf 1884262) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 14832771277) (lf 107598678076771388835266596)) (node (node (lf 6375612447) (lf 3211569) (lf 6375612447) (lf 6375612447)) (lf 105015642742935) (lf 121510599237829) (lf 1080992019110461608)) (node (node (lf 125905692565667) (lf 3440993) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 121510733373595) (lf 62129856929895))) (node (node (node (lf 10182836931263069331474) (lf 8523800631) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053944579064422562) (lf 123156577386536) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7047012421) (lf 53332689952801)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 125358687682646) (lf 3959840787) (lf 3959840787)) (lf 100949364644900102929465414) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 3440955) (lf 14966841503) (lf 14966841503)) (lf 12416639129) (lf 103366625961301253300994070) (lf 130307900137643)) (node (node (lf 56628540203047) (lf 3457383) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 68725987057749) (lf 140203907735787)))) (node (node (node (node (lf 368669) (lf 62129856946281) (lf 368669) (lf 368669)) (node (lf 31339370061861) (lf 3473779) (lf 31339370061861) (lf 31339370061861)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 47832447000599) (lf 68727732019261) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 102266795671606) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 6913040483)) (node (node (lf 981886983952621714) (lf 3424537) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973740197) (lf 128658162139236) (lf 101716973740197) (lf 101716973740197)) (lf 12396716473473078771788) (lf 127008828350631)) (node (node (lf 3422871587) (lf 3342667) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 53332287332377) (lf 68727060930661))) (node (node (node (lf 1204243) (lf 8892402629997261095088) (lf 1204243) (lf 1204243)) (node (lf 128104447402121) (lf 3383707) (lf 128104447402121) (lf 128104447402121)) (lf 117111747289283) (lf 69825498701903)) (node (node (lf 963857191877664914) (lf 14093884496544365527102) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040468655) (lf 123157785346106) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 15504007331)) (node (node (lf 14832345243) (lf 3227943) (lf 14832345243) (lf 14832345243)) (lf 93696104730989123407855654) (lf 1744981) (lf 7047258153)) (node (node (lf 55528088969251) (lf 3539287) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860085) (lf 52233044189259) (lf 132507057823949))) (node (node (node (lf 12013756563) (lf 111830139851395718072385586) (lf 12013756563) (lf 12013756563)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 101715631349911) (lf 3187075) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030833321) (lf 2080894) (lf 132503030833321) (lf 132503030833321)) (lf 15906611405) (lf 128108474425509)) (node (node (lf 4228112407) (lf 3424565) (lf 4228112407) (lf 4228112407)) (lf 855785096552431766) (lf 120960776315076) (lf 59930565173291)) (node (node (lf 125906229469349) (lf 3162467) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429913244) (lf 999920078253801626) (lf 69826572574823))) (node (node (node (lf 117108525670547) (lf 1908953) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315234859) (lf 131952670539816) (lf 7315234859) (lf 7315234859)) (lf 5436383241) (lf 12986944728738600452128)) (node (node (lf 50031738740763) (lf 3260685) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170915) (lf 138552827412566) (lf 12148170915) (lf 12148170915)) (lf 16040730831) (lf 61029808365639)) (node (node (lf 53328528777241) (lf 3277119) (lf 53328528777241) (lf 53328528777241)) (lf 12416524441) (lf 103367511432038389123694614) (lf 129207851638955)) (node (node (lf 127004935774371) (lf 3391851) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 68725718556749) (lf 132507192058063))))) (node (node (node (node (node (lf 548883) (lf 131407411994799) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 3285391) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196232862) (lf 123709890978005)) (node (node (lf 117110136348821) (lf 8523849851) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234853) (lf 1474612) (lf 7315234853) (lf 7315234853)) (lf 12101532535098593296392) (lf 15101321425)) (node (node (lf 120407194837147) (lf 3244303) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 128657491050586) (lf 12550824099) (lf 12550824099)) (lf 16040714439) (lf 108203214755541699262988326)) (node (node (lf 123705863954585) (lf 3227975) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399003) (lf 122060287959190) (lf 1071985919098699946))) (node (node (node (lf 1679517) (lf 13577312605488510992432) (lf 1679517) (lf 1679517)) (node (lf 57728186064937) (lf 3449251) (lf 57728186064937) (lf 57728186064937)) (lf 1017924579749298371) (lf 9298167940976811344028)) (node (node (lf 87421443301523) (lf 114852565098911132447113276) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (lf 120410416439491) (lf 6913024067)) (node (node (lf 6241361947) (lf 3244315) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447589) (lf 131956831289446) (lf 103916265447589) (lf 103916265447589)) (lf 131956429430990) (lf 1071984270166769830)) (node (node (lf 11476967587) (lf 3375445) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 119311441764505) (lf 68726792429645))) (node (node (node (lf 1812127763) (lf 958515) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 3539327) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125358017388738) (lf 69825364418639)) (node (node (lf 18143619768341) (lf 17114587327) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 59930162520133)) (node (node (lf 14832345237) (lf 3522857) (lf 14832345237) (lf 14832345237)) (lf 101717107957927) (lf 51132995510293) (lf 16175145191)) (node (node (lf 55528894341157) (lf 3539291) (lf 55528894341157) (lf 55528894341157)) (lf 11658617006051033448476) (lf 104576584825608357357961290) (lf 139104127590573))) (node (node (node (lf 29139004465171) (lf 8389566517) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816082649251) (lf 98967321215016) (lf 102816082649251) (lf 102816082649251)) (lf 127008023109831) (lf 9371954918371161194702)) (node (node (lf 119307817394313) (lf 3326211) (lf 119307817394313) (lf 119307817394313)) (node (lf 3691421747) (lf 126458065109076) (lf 3691421747) (lf 3691421747)) (lf 6376005711) (lf 130307766132901)) (node (node (lf 12819112095) (lf 3408183) (lf 12819112095) (lf 12819112095)) (lf 31339772715033) (lf 1761367) (lf 109412288176133265261609002)) (node (node (lf 1026919682631049378) (lf 3424613) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823216705583) (lf 53332555817037) (lf 69826438324327)))) (node (node (node (node (lf 1597603) (lf 140203773452463) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487970) (lf 3441009) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 954862087519248530) (lf 8523833451) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992683) (lf 123157382692916) (lf 12684992683) (lf 12684992683)) (lf 50032947060803) (lf 123709890961569)) (node (node (lf 102815008776339) (lf 3522835) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 125359358771296) (lf 33538661720085) (lf 33538661720085)) (lf 6510223439) (lf 128108608643271)) (node (node (lf 123156108132504) (lf 3424585) (lf 123156108132504) (lf 123156108132504)) (lf 94905178124558541550665770) (lf 53332287348821) (lf 62129722712141))) (node (node (node (lf 647199) (lf 16175194349) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3391869) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734412128323) (lf 53332690034775)) (node (node (lf 118208171548823) (lf 16980353213) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468971) (lf 131953610063926) (lf 7449468971) (lf 7449468971)) (lf 981897982156300482) (lf 106993846205060452603936802)) (node (node (lf 4093878293) (lf 3211553) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571364) (lf 138554169589866) (lf 846777897163571364) (lf 846777897163571364)) (lf 5704933443) (lf 7047274597)) (node (node (lf 12013854883) (lf 3490133) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 15101272277) (lf 132507057873101))) (node (node (node (lf 5570256915) (lf 974899) (lf 5570256915) (lf 5570256915)) (node (lf 32438747504683) (lf 102264782405656) (lf 32438747504683) (lf 32438747504683)) (lf 1630279) (lf 123710025195727)) (node (node (lf 31338296188937) (lf 2089201) (lf 31338296188937) (lf 31338296188937)) (node (lf 62125695688745) (lf 1785946) (lf 62125695688745) (lf 62125695688745)) (lf 14832738507) (lf 107598678076773038304280612)) (node (node (lf 2214846491) (lf 3260715) (lf 2214846491) (lf 2214846491)) (lf 101717107859607) (lf 102762974708232082422267924) (lf 132506789388457)) (node (node (lf 99517145063587) (lf 3342687) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 104576584825607806998102042) (lf 9298240007368015970476))) (node (node (node (lf 46731190542357) (lf 13724936101521842143284) (lf 46731190542357) (lf 46731190542357)) (node (lf 837765199746654370) (lf 116559507521576) (lf 837765199746654370) (lf 837765199746654370)) (lf 126458200178887) (lf 9371954918370892693662)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 139652204838996) (lf 3691405347) (lf 3691405347)) (lf 6375989319) (lf 1062977070778040484)) (node (node (lf 14966579355) (lf 3522871) (lf 14966579355) (lf 14966579355)) (lf 12416639157) (lf 47834326425623) (lf 131407546245291)) (node (node (lf 56628003282983) (lf 3359079) (lf 56628003282983) (lf 56628003282983)) (lf 11732412989545260630046) (lf 68725718605901) (lf 69826438291503)))) (node (node (node (node (lf 11275534473) (lf 9372026984762365821102) (lf 11275534473) (lf 11275534473)) (node (lf 1384489) (lf 3359091) (lf 1384489) (lf 1384489)) (lf 6644359235) (lf 139103053766813)) (node (node (lf 47830433718291) (lf 8255266875) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 131953475846196) (lf 15906250925) (lf 15906250925)) (lf 12175256455500821782594) (lf 15101272225)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568007182266614972436) (lf 138553498501216) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 7583965261) (lf 128108608413863)) (node (node (lf 2885984291) (lf 3162443) (lf 2885984291) (lf 2885984291)) (lf 94905178124557991190806554) (lf 53332287348761) (lf 59930565189677))) (node (node (node (lf 1695903) (lf 16175177937) (lf 1695903) (lf 1695903)) (node (lf 92919941079177) (lf 3506557) (lf 92919941079177) (lf 92919941079177)) (lf 6778691653) (lf 53332690001999)) (node (node (lf 118209782145171) (lf 14093884496544902529118) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 15369789603)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 139654889193596) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839151123) (lf 7047274537)) (node (node (lf 8338730055520019054755) (lf 3424599) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548349) (lf 1008925627905638552) (lf 130307900350637))) (node (node (node (lf 12013707411) (lf 811091) (lf 12013707411) (lf 12013707411)) (node (lf 58827831861283) (lf 119856968712216) (lf 58827831861283) (lf 58827831861283)) (lf 6912860231) (lf 123710025162911)) (node (node (lf 84628054252200188107194376) (lf 1974497) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 97318524526761) (lf 1917034) (lf 97318524526761) (lf 97318524526761)) (lf 15906513101) (lf 107598678076773038304034852)) (node (node (lf 2080595991) (lf 3277107) (lf 2080595991) (lf 2080595991)) (lf 855785096552530086) (lf 121510599237781) (lf 1925227)) (node (node (lf 125906229436579) (lf 3473761) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 122610245001371) (lf 69826572574827))) (node (node (node (lf 10182981046451145187346) (lf 7986798679) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1417261) (lf 125355600674856) (lf 1417261) (lf 1417261)) (lf 5973352519) (lf 53332555735073)) (node (node (lf 50029859676187) (lf 3178765) (lf 50029859676187) (lf 50029859676187)) (node (lf 92484965266054652776169490) (lf 126458199326806) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027448523) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3522875) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101716973658265) (lf 103367511432038939215151126) (lf 131407411962059)) (node (node (lf 10846928735012546469922) (lf 3506535) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200551866551) (lf 53332555767837) (lf 132507192090831)))) (node (node (node (node (lf 630813) (lf 62129856946225) (lf 630813) (lf 630813)) (node (lf 26940786647049) (lf 3506547) (lf 26940786647049) (lf 26940786647049)) (lf 15235326147) (lf 139103053717709)) (node (node (lf 47830836371475) (lf 14020088513050675347548) (lf 47830836371475) (lf 47830836371475)) (node (lf 8707709976289488486564) (lf 1490998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 7181475939)) (node (node (lf 1286173) (lf 3490073) (lf 1286173) (lf 1286173)) (node (lf 101716973740181) (lf 131956697071716) (lf 101716973740181) (lf 101716973740181)) (lf 132505178595533) (lf 131407143297191)) (node (node (lf 3422904355) (lf 3457357) (lf 3422904355) (lf 3422904355)) (lf 103916399648939) (lf 5973385241) (lf 62129722662989))) (node (node (node (lf 1543675923) (lf 974965) (lf 1543675923) (lf 1543675923)) (node (lf 128104447385737) (lf 3408255) (lf 128104447385737) (lf 128104447385737)) (lf 125907840311491) (lf 69825498701855)) (node (node (lf 963870386017198226) (lf 14093884494345342271550) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 15772442819)) (node (node (lf 10805813397) (lf 3375401) (lf 10805813397) (lf 10805813397)) (lf 93696104730989123407855638) (lf 51133264076883) (lf 7584161833)) (node (node (lf 55528894275619) (lf 3359067) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860077) (lf 52233044189211) (lf 132507057823917))) (node (node (node (lf 801725406134829203) (lf 1859763) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129204361732267) (lf 128653061865496) (lf 129204361732267) (lf 129204361732267)) (lf 12027736550504854511682) (lf 140202699612367)) (node (node (lf 119307280507017) (lf 3195139) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318457409704) (lf 117661971955796) (lf 97318457409704) (lf 97318457409704)) (lf 8707854109071898132676) (lf 130307497681093)) (node (node (lf 6375596055) (lf 3473717) (lf 6375596055) (lf 6375596055)) (lf 855784546461073558) (lf 120960776315028) (lf 61030076801099)) (node (node (lf 125906229502117) (lf 3195235) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022429847708) (lf 120960977551514) (lf 62129856897103))) (node (node (node (lf 117110136283283) (lf 1908921) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 5973352457) (lf 12986944728738332016672)) (node (node (lf 50031738707987) (lf 3293453) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (lf 13893198023) (lf 61029808365607)) (node (node (lf 1297054836638056472) (lf 3350935) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 833265998702641304) (lf 122610110881991) (lf 1071986469458690250)) (node (node (lf 100617059377319) (lf 3441003) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 68725718556701) (lf 132507192058031))))) (node (node (node (node (node (lf 141841429446674) (lf 140203773485263) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005875298467) (lf 3309935) (lf 127005875298467) (lf 127005875298467)) (lf 1144019320927797406) (lf 123709890977997)) (node (node (lf 810733705035423890) (lf 8389615723) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 12101532535098593280008) (lf 15101321377)) (node (node (lf 102814874558611) (lf 3260687) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (lf 16040845519) (lf 108203214782563847118569510)) (node (node (lf 123705863938201) (lf 3342663) (lf 123705863938201) (lf 123705863938201)) (lf 33539064487979) (lf 118761685827734) (lf 1941613))) (node (node (node (lf 1679533) (lf 13577312605488510795824) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 3187075) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 100615582834835) (lf 14020088509751603462204) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (lf 129206509461699) (lf 6913024035)) (node (node (lf 2214830101) (lf 3277083) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447573) (lf 138553901154406) (lf 103916265447573) (lf 103916265447573)) (lf 131956429430988) (lf 1071983720075411622)) (node (node (lf 12013838499) (lf 3391829) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 15101272279) (lf 68726792429613))) (node (node (node (lf 3422740499) (lf 1007735) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 92369177608216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125358554259650) (lf 69825364418591)) (node (node (lf 13745439023113) (lf 140203773386943) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 100344827939109294114947140) (lf 59930162520101)) (node (node (lf 14832607389) (lf 3162411) (lf 14832607389) (lf 14832607389)) (lf 101717107957911) (lf 102762974726248130400632900) (lf 132506789404841)) (node (node (lf 10773132750418941878306) (lf 3277149) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 11658900734477227884572) (lf 104576584825608357357961242) (lf 9298240007368016167116))) (node (node (node (lf 46731190509587) (lf 7852564565) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204361715875) (lf 100066832859176) (lf 129204361715875) (lf 129204361715875)) (lf 117661570228418) (lf 8265145767599913156766)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 128657088397396) (lf 3959857203) (lf 3959857203)) (lf 7449747535) (lf 128108474179749)) (node (node (lf 14966595743) (lf 3424567) (lf 14966595743) (lf 14966595743)) (lf 31339638497305) (lf 52232775721043) (lf 109412288176132714901618730)) (node (node (lf 1026919682631073957) (lf 3457381) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823216705567) (lf 68725987057755) (lf 69826438324303)))) (node (node (node (node (lf 13020446866) (lf 9372026984762366017742) (lf 13020446866) (lf 13020446866)) (node (lf 1035927981128999074) (lf 3457393) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 5570601027) (lf 139103053766869)) (node (node (lf 954862087519273109) (lf 8523833435) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15906218155) (lf 125356405981236) (lf 15906218155) (lf 15906218155)) (lf 58829979623499) (lf 123709890896033)) (node (node (lf 120407194820755) (lf 3195157) (lf 120407194820755) (lf 120407194820755)) (node (lf 93089501971846011145191444) (lf 126458870415456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7583965263) (lf 128108608643239)) (node (node (lf 123156108116120) (lf 3457353) (lf 123156108116120) (lf 123156108116120)) (lf 94905178124558541550665754) (lf 5973401685) (lf 62129722712109))) (node (node (node (lf 647215) (lf 16175194345) (lf 647215) (lf 647215)) (node (lf 89464347826477860678565896) (lf 3416479) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 118209782161559) (lf 139104060407996) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243495) (lf 138550679928886) (lf 4228243495) (lf 4228243495)) (lf 1053955576194228418) (lf 15504023779)) (node (node (lf 6241361941) (lf 3277089) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571348) (lf 139653681234026) (lf 846777897163571348) (lf 846777897163571348)) (lf 5704933395) (lf 57731273498665)) (node (node (lf 15235080355) (lf 3539285) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 123709622493337) (lf 132507057873069))) (node (node (node (lf 82814444134824463330082835) (lf 1007715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827831877675) (lf 1245208) (lf 58827831877675) (lf 58827831877675)) (lf 5839052867) (lf 140202833862875)) (node (node (lf 84628054252200188107210772) (lf 2089185) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62125695672361) (lf 1835104) (lf 62125695672361) (lf 62125695672361)) (lf 15906480331) (lf 107598382910851810972958756)) (node (node (lf 2214846487) (lf 3309867) (lf 2214846487) (lf 2214846487)) (lf 105015642841239) (lf 102762974726246480931749908) (lf 15638241449)) (node (node (lf 125905424130211) (lf 3375457) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 122610379350219) (lf 9298240007367613317292))) (node (node (node (lf 46732801155093) (lf 8523800679) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053937981860438178) (lf 117659019165736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436399685) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 119861129461846) (lf 3691405331) (lf 3691405331)) (lf 7449731143) (lf 1044961022799544484)) (node (node (lf 12819095703) (lf 3359035) (lf 12819095703) (lf 12819095703)) (lf 101717107875993) (lf 52232641372183) (lf 130307900334283)) (node (node (lf 56628540153895) (lf 3408231) (lf 56628540153895) (lf 56628540153895)) (lf 11732696719070832476190) (lf 68725718605853) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1245321) (lf 9372026984762097385646) (lf 1245321) (lf 1245321)) (node (lf 26940786663461) (lf 3391859) (lf 26940786663461) (lf 26940786663461)) (lf 6644392003) (lf 123709890928845)) (node (node (lf 30238650343447) (lf 8255135803) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025196665124454420) (lf 139653010145376) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 62128917192781) (lf 131407143526599)) (node (node (lf 6644080675) (lf 3195211) (lf 6644080675) (lf 6644080675)) (lf 105016045559987) (lf 5973401625) (lf 68726792478797))) (node (node (node (lf 1695919) (lf 16175145169) (lf 1695919) (lf 1695919)) (node (lf 128104447402149) (lf 3539325) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 69825498701911)) (node (node (lf 118209782210711) (lf 14093884496544902529086) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 15772475619)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (lf 1499191) (lf 6107586627) (lf 7584161893)) (node (node (lf 1351717) (lf 3473751) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 1794139) (lf 139104127639757))) (node (node (node (lf 10403111059) (lf 811059) (lf 10403111059) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 123155503644696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6912925767) (lf 122610245099727)) (node (node (lf 101715094462613) (lf 139654890127584) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 1966192) (lf 132503030849709) (lf 132503030849709)) (lf 14832738501) (lf 130307766132963)) (node (node (lf 4228112411) (lf 3375413) (lf 4228112411) (lf 4228112411)) (lf 855785096552530070) (lf 119311307415701) (lf 61030211084363)) (node (node (lf 99517413531813) (lf 3490145) (lf 99517413531813) (lf 99517413531813)) (lf 851282596235411612) (lf 122060556427466) (lf 62129856929871))) (node (node (node (lf 99516071190675) (lf 7986798647) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 126455112319016) (lf 3288703019) (lf 3288703019)) (lf 5973352517) (lf 12986944728738600517712)) (node (node (lf 32437539397651) (lf 3195149) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282405043) (lf 128657222615126) (lf 12282405043) (lf 12282405043)) (lf 14027448519) (lf 61029942616163)) (node (node (lf 1318945) (lf 3178813) (lf 1318945) (lf 1318945)) (lf 12416622761) (lf 103367511405016791359471638) (lf 131407411962027)) (node (node (lf 10847144912193109418018) (lf 3539303) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 140200551866543) (lf 68725987057741) (lf 132507192090799)))) (node (node (node (node (lf 630829) (lf 62129722695761) (lf 630829) (lf 630829)) (node (lf 57727649128485) (lf 3539315) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 47832446984211) (lf 14020088513050675347516) (lf 47832446984211) (lf 47832446984211)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 2214830107) (lf 3522841) (lf 2214830107) (lf 2214830107)) (node (lf 103915996995749) (lf 138553766936676) (lf 103915996995749) (lf 103915996995749)) (lf 123159329751244) (lf 1071984270166999238)) (node (node (lf 6644129827) (lf 3440975) (lf 6644129827) (lf 6644129827)) (lf 103916399648923) (lf 6510288921) (lf 62129722662957))) (node (node (node (lf 1812111379) (lf 1007733) (lf 1812111379) (lf 1812111379)) (node (lf 6789194545579406164104) (lf 3441023) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377182403) (lf 69825364451415)) (node (node (lf 963870386419859607) (lf 115457101795695841518534718) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 15772442787)) (node (node (lf 12684894365) (lf 3408169) (lf 12684894365) (lf 12684894365)) (lf 93696104703966975552176150) (lf 51132995625029) (lf 132506789404901)) (node (node (lf 29140078370853) (lf 3391835) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860061) (lf 51133398278219) (lf 139104396091597))) (node (node (node (lf 1220629) (lf 1851570) (lf 1220629) (lf 1220629)) (node (lf 102815948431523) (lf 131951596797976) (lf 102815948431523) (lf 102815948431523)) (lf 118211393151171) (lf 140202699612319)) (node (node (lf 119309428007063) (lf 3219847) (lf 119309428007063) (lf 119309428007063)) (node (lf 131953275027628) (lf 119860995244116) (lf 131953275027628) (lf 131953275027628)) (lf 1695823) (lf 130307497681061)) (node (node (lf 6375858207) (lf 3506485) (lf 6375858207) (lf 6375858207)) (lf 1515577) (lf 118761551593620) (lf 61030076801067)) (node (node (lf 810742502202319010) (lf 3228003) (lf 810742502202319010) (lf 810742502202319010)) (lf 1135011022027194524) (lf 122060489179290) (lf 62129856897071))) (node (node (node (lf 99516339658901) (lf 1777849) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 12101532535098593296452) (lf 12986944727638820388896)) (node (node (lf 10404224882845128286226) (lf 3326221) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550856883) (lf 123159932829786) (lf 12550856883) (lf 12550856883)) (lf 14966972619) (lf 56631493189671)) (node (node (lf 1297089471455674396) (lf 3547567) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 1531963) (lf 122610110881943) (lf 1071986469458690218)) (node (node (lf 127005338443943) (lf 3457387) (lf 127005338443943) (lf 127005338443943)) (lf 860289795624386718) (lf 105180088500219139439820828) (lf 140203907735727))))) (node (node (node (node (node (lf 1335443) (lf 140203773485231) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 3375473) (lf 127005875364007) (lf 127005875364007)) (lf 9371806279240076607646) (lf 139103322218715)) (node (node (lf 954848893111279762) (lf 8389615707) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 123709890961617)) (node (node (lf 120407060603027) (lf 3293455) (lf 120407060603027) (lf 120407060603027)) (node (lf 6863008549520194945170) (lf 138553095848026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8781650092566125297862) (lf 108203214782563297027211302)) (node (node (lf 88521290514584) (lf 3375433) (lf 88521290514584) (lf 88521290514584)) (lf 33539064487963) (lf 122060220711062) (lf 62129722712165))) (node (node (node (lf 13691617436) (lf 13577312605488242360368) (lf 13691617436) (lf 13691617436)) (node (lf 89464347790445215167578120) (lf 3219847) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5704818755) (lf 9298167940976408625308)) (node (node (lf 118207768879251) (lf 16980484317) (lf 118207768879251) (lf 118207768879251)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (lf 129207314800843) (lf 7181459523)) (node (node (lf 4093911069) (lf 3490077) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 139653412798566) (lf 101716973625493) (lf 101716973625493)) (lf 5839167571) (lf 1908841)) (node (node (lf 15235063971) (lf 3424597) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 123709622509721) (lf 110016382146554406048989228))) (node (node (node (lf 5570224147) (lf 974947) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034107016) (lf 98966247473176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026937276964839618) (lf 105784551419033653416149022)) (node (node (lf 31338296188951) (lf 140203706269886) (lf 31338296188951) (lf 31338296188951)) (node (lf 8781505959783715651750) (lf 1736788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 59930430971973)) (node (node (lf 8117414157133615939732) (lf 3195179) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015777091751) (lf 102762089264516544363790356) (lf 15638257833)) (node (node (lf 10773348923201055662114) (lf 3342685) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665325) (lf 104576584825608357357895706) (lf 9298240007368016167084))) (node (node (node (lf 46732801122323) (lf 7852564533) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (lf 126457663250626) (lf 9371954918371161194654)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 131955623329876) (lf 3557187619) (lf 3557187619)) (lf 5302214727) (lf 130307497435301)) (node (node (lf 10671579287) (lf 3473719) (lf 10671579287) (lf 10671579287)) (lf 101717107974313) (lf 52232641470535) (lf 131407546245347)) (node (node (lf 1368103) (lf 3506533) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 53332555816989) (lf 69826438324271)))) (node (node (node (node (lf 1122313) (lf 9372026984762366017710) (lf 1122313) (lf 1122313)) (node (lf 1035927981531660455) (lf 3482023) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 6644342851) (lf 121510733455517)) (node (node (lf 1237015) (lf 8523833403) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 50033081278531) (lf 15101304993)) (node (node (lf 120409073901723) (lf 3227925) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593337380) (lf 128657893703776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 62128917192783) (lf 131407277777095)) (node (node (lf 1335331) (lf 3490121) (lf 1335331) (lf 1335331)) (lf 94905178124558541550600218) (lf 48934106603545) (lf 68726792478821))) (node (node (node (lf 148439304618014) (lf 16175194289) (lf 148439304618014) (lf 148439304618014)) (node (lf 97318121824421) (lf 3441021) (lf 97318121824421) (lf 97318121824421)) (lf 5704884293) (lf 69825498701915)) (node (node (lf 100615985488019) (lf 2089087) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468967) (lf 139650191573046) (lf 7449468967) (lf 7449468967)) (lf 1053962173398221003) (lf 15772459235)) (node (node (lf 6241624093) (lf 3391779) (lf 6241624093) (lf 6241624093)) (node (lf 828761849185206420) (lf 138554572243056) (lf 828761849185206420) (lf 828761849185206420)) (lf 6107619411) (lf 7584161895)) (node (node (lf 12013887651) (lf 3359063) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 14564368537) (lf 139104127639781))) (node (node (node (lf 10134659219) (lf 1007699) (lf 10134659219) (lf 10134659219)) (node (lf 32438747488291) (lf 116558433779736) (lf 32438747488291) (lf 32438747488291)) (lf 6912794691) (lf 123710025195679)) (node (node (lf 84628054252196339615170568) (lf 2072817) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1369121227842879528) (lf 1867876) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14027432133) (lf 107598678058756990325784612)) (node (node (lf 4228128799) (lf 3178801) (lf 4228128799) (lf 4228128799)) (lf 100617327796375) (lf 102762974726248130400518164) (lf 16175145129)) (node (node (lf 99517413499043) (lf 3408225) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 122610379350171) (lf 1957999))) (node (node (node (lf 46732801187861) (lf 8523800663) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944578930204834) (lf 119858042454056) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5973270597) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 123159664394326) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 1062975421309026468)) (node (node (lf 14966579351) (lf 3391803) (lf 14966579351) (lf 14966579351)) (lf 12416639145) (lf 103367511432038939215151174) (lf 130307900334251)) (node (node (lf 56628540137507) (lf 3424615) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 53332555767885) (lf 132507192090855)))) (node (node (node (node (lf 1376393) (lf 1974385) (lf 1376393) (lf 1376393)) (node (lf 31338833174565) (lf 3424627) (lf 31338833174565) (lf 31338833174565)) (lf 13356277955) (lf 139103322218709)) (node (node (lf 47830836387863) (lf 2072701) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 139650057355316) (lf 15906218149) (lf 15906218149)) (lf 113813212455107) (lf 1859683)) (node (node (lf 981886983818403986) (lf 3408153) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593222676) (lf 126459138850916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7584096337) (lf 131407143526567)) (node (node (lf 2886000675) (lf 3244363) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 6510288981) (lf 68726792478765))) (node (node (node (lf 13825851550) (lf 16175145137) (lf 13825851550) (lf 13825851550)) (node (lf 101716705222823) (lf 3359103) (lf 101716705222823) (lf 101716705222823)) (lf 11953940565911115702338) (lf 53332690001951)) (node (node (lf 819742003801809042) (lf 14093884496544902398014) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 15504007363)) (node (node (lf 12684861595) (lf 3211559) (lf 12684861595) (lf 12684861595)) (lf 34638307680295) (lf 6107586579) (lf 62129454227497)) (node (node (lf 29139809902627) (lf 3490135) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 52233044189267) (lf 139104127639725))) (node (node (node (lf 12013723795) (lf 679987) (lf 12013723795) (lf 12013723795)) (node (lf 10994736874783114616866) (lf 125354526933016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 119307280507029) (lf 3162371) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 2064508) (lf 132503030849705) (lf 132503030849705)) (lf 15906480325) (lf 128108474425541)) (node (node (lf 6375596059) (lf 3391797) (lf 6375596059) (lf 6375596059)) (lf 828762948696850582) (lf 121510330671253) (lf 59930565173323)) (node (node (lf 125905692598437) (lf 3514795) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022429913260) (lf 122060556427418) (lf 62129856929839))) (node (node (node (lf 117108257235091) (lf 7986667575) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020251173) (lf 128654135607336) (lf 3020251173) (lf 3020251173)) (lf 7047094341) (lf 12986944728738600517664)) (node (node (lf 50031738724379) (lf 3244301) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 131955757547606) (lf 12550840499) (lf 12550840499)) (lf 14966989007) (lf 61029942616135)) (node (node (lf 53328528793625) (lf 3277117) (lf 53328528793625) (lf 53328528793625)) (lf 12416622745) (lf 103367511432038939215052822) (lf 131407411765419)) (node (node (lf 100616656707747) (lf 3359083) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 68725987057693) (lf 140203907735783)))) (node (node (node (node (lf 147339658756124) (lf 62129722499121) (lf 147339658756124) (lf 147339658756124)) (node (lf 57728185999397) (lf 3228021) (lf 57728185999397) (lf 57728185999397)) (lf 15235342531) (lf 9298167940976811344076)) (node (node (lf 47832447049751) (lf 14020088513050675216444) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719403) (lf 117659958689846) (lf 3288719403) (lf 3288719403)) (lf 129206375243971) (lf 6778806307)) (node (node (lf 1946378261) (lf 3162395) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995733) (lf 139653278580836) (lf 103915996995733) (lf 103915996995733)) (lf 131955422773452) (lf 1071984270166999206)) (node (node (lf 87650737709102135901454371) (lf 3457359) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399583387) (lf 123709622509781) (lf 68727060930637))) (node (node (node (lf 3422724115) (lf 958563) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123428) (lf 3473791) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 963870386419851410) (lf 17114718431) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 8634112179769926238370)) (node (node (lf 14832378013) (lf 3424553) (lf 14832378013) (lf 14832378013)) (lf 93696104730989123407757334) (lf 51132995624981) (lf 15638257893)) (node (node (lf 55528357437477) (lf 3440987) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 51133398278171) (lf 139104396091565))) (node (node (node (lf 29138736029715) (lf 8389566565) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204227498147) (lf 138548666662936) (lf 129204227498147) (lf 129204227498147)) (lf 127007486173379) (lf 140202699579599)) (node (node (lf 119307817394325) (lf 3227907) (lf 119307817394325) (lf 119307817394325)) (node (lf 131953275027624) (lf 123159530176596) (lf 131953275027624) (lf 131953275027624)) (lf 5436465227) (lf 125909316706469)) (node (node (lf 10805829787) (lf 3522869) (lf 10805829787) (lf 10805829787)) (lf 31339772813353) (lf 120960574849172) (lf 61030076604459)) (node (node (lf 1026915284316102818) (lf 3375461) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1564735) (lf 1810525) (lf 69826572574799))) (node (node (node (lf 117108525703317) (lf 15638143161) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315267629) (lf 100067638165556) (lf 7315267629) (lf 7315267629)) (lf 12101460473105837752328) (lf 15101321437)) (node (node (lf 10404368998033204142098) (lf 3162383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282388643) (lf 125358956118106) (lf 12282388643) (lf 12282388643)) (lf 16040714443) (lf 108203214782563847118798918)) (node (node (lf 88521357631641) (lf 3195205) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399027) (lf 122609976533143) (lf 1071986469458493610)) (node (node (lf 127005875314855) (lf 3309933) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196298414) (lf 105181121531399715726917660) (lf 140203773485287))))))
set_option maxRecDepth 524288 in
private def p1821860 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x342e5208bf90a89342635a877a9a0f01742a64d05815a03b2681c9b713ae25a2680c00700121afa67fc9b1145a285267ec8730a4e1154219856f17061512186c1c1061926be43b89ae99f70ddc0774cf990d232da4d7c0990ae523c64d18877013223c44d7857299e333c41884cf78866151267ac5270a8933ce1b78ca499e331844aa4cef8fa622ca676c36f06ad33ae293854899d308143924ce7895a1752672c4ad0bb9338e35f885c99c312b42ed4cdf88aa33763f186fe99b718d445948a38a4e17c42a48c3f1145336628b882891d323a44f14cd786d60bd41954cd58a2e2082669c4550e0533463f18700999f10c43644ccd885211342404ccb8f0a22b2664c78f1139331e0f68702998b17cc661c52b0a5a2d6a3c8c69b0f2210d43644cc180ba0cba65fc89305d2216246dca2711b52dae5b5802e997b026419e4b5788aa145c4108a07147221cc5ab4cbb8eca1d8c25b8492997301a41884c1580da3052479c8f3003d32de2938cb580da1522659c4330d9123665fb86c891af236446b4cb188aa15ba657c06d062132b62198a058d9227942a247ed805e1fb448389c91409124612682530b8a170c07b80fb092212345ad4993944a264a1ecc4190992111a1ebc3d900420f5a655c1a106960cba654c883113e28a44788a371699329e02b80b6994b07fc12244d389a6133c3744ca38ff6080c38f4c8188c63202650c4d50881327e2308c9b0e3a161c3fd87f9193b02d401b4c9b8016118464cc71d192f1c843fd8208992b13542234c8b99161cec39a8a7299272bc43948af29917322c58d4c918d5a1bb2647c3650022034a646cafb0b422baa645c73914f13226395873914e92dfe3098b7e98d3202401b495798d2255a643c5a30b0932160f3822899070a5c013498d941e2632640c7f90e3931fe3c286e898fb079c3924c7b8d0a03b263cc44b0e4931de1f08c3498eb0a540134c738d6a1c72638c1e706ad31be44d8c6d97ca28a2635c6e9114e1562634ca2d1279319e31a8c3518cb2f6c2b74c63944626ca630ca39135d317e5e889de87d700bc1f58979920a280c4bc4c5d88aa1bfa62dc6af10b9316603d811100b5139627184e49213272c472c02f11ca242262bc3b9071931564f58a39130d314e42d877c98a3309424249a5934a28b44e74c4f882e119a626c86d0fd222ca625c36b1101312608883b092871ee401348ef91de250a49fca23127d311e5f289de988b0b042014c439882227a3dfcbf7179d1ef63de87be988323a44ac4c3f91d2269a61ec7d918771a6437f46d38d321c0a366c6cd107e1b4a61cc1ff0e3d30de17e83f3075530d631a8c3390de22da618c8b3185f2f944e64c2d9852245a615c2c1006d23b64d5889f11da28ca4bac5e50ced139627288b2878b25d41e24c29945a255a613c6490b0530964c489e1945a27823dfc7bf004d308e4b0893a9237275c48d4c218fc61c1a48fca25123d153e45b84ef1169151e2a388410a9d307e01780ff120224865138920983b12a42ed4c1b87960eaa60cc3290ddd305e21f8026982b149c2a54c1385ea0dac1aa494192b608a4475c8eb1281304632a8c0f894e1772606c7c3004d28ae5168a2a981716844404c0992c22552473c8e713d9301e3148582980b19642c34c038f9e1c7a600c4a90bb92ffe30185d697fb0c4c4afc8ef12bd2fee17a836706ad2fe647689aa97ef152c4f2c9e5141e26a25fac31317e726ac5f8c9d712b92fbe4c48bed945a26925f5cbe5130d2fa61ba888097cf2e3c4ad4be5947228da5f1c85b06552f8632b85869273179444f4317944224e2186c30d10860c5a5efc38b12db23c44b6498f91da263a5eec4590ade13bc37f4bdb9366288c51e4983920628844c14bd987f60fe401b4bd785ea0dac1ab494b924a280c4a54bd585ca0ee41874bd385c60d7c0f683130e0625545e8ca3913d52f3e43284330d9d2f3634c86ca9797051431284cb09b21e025e4c07b0ab52f1e2d0858284ab0a7c12a4bc58dda1bac26b87bb004d2f0e37686eb09ae11025e0c50317692efe2818036977b09a43c14bbb8d361e1c3b14bb983f21d1c3904bb78d361e3c3b049f7947227da5dac2c5006d2ece3e88b0c976313342ed4baf873a175a5d6c25907592eae1fb83f5006d2ea6359885c974f027c04e8ba2974b259c4f8ca0f13e12e8e0f781f1168f2d1c0024ba180ba15225cfc1b50ddd2e761fb8661118d2e6e0c68172973305141d54b9787562e560b885d6972704442eb4b9189fa00da5c7c8eb13c92e3604c833a971707b419c4b83970626ba5c4c65d170f196c01b4b858d6a21725c1c8f113452e0637786e90e9a07725acc00503862d625bfc611004d2df61e78b5496f70f3c5bcc3cd004d2dde1818b75860a00325b9c77d0f060a645b8c4cd004d2dbe250802696db201c402803696d724045b4c01f11bb237447a4b678fa21c0246bc8d700092d9635d84a90f012d8e35d8b618d7a00325afc06716bb01bc5adc00516b3007c46b8a2511e5258651c896096af27ac37f4b558f6e1ed40134b53894e2d4632d85d4969f216c59e4b4d90e20f8445a4b4b90e61bfa5a4c4a308452d1e01788db144e24025a2c901005d23a64748a2e9687106c20c877a968307e43904b3f815a161259ec1ff0e412cee21e855c967302042ae4b3783b21bb259ac135004d) (ReplayFast.packedGroup 6 0x2414017401f91fa007a47bc8f7003d238e47c801e800b238c00248e191c2001246fc8df00092ef635e8bbc8923224c2484db590ca36d26cdc7291b352f4e43a8bd287db1f641f64d4590de3512709c8731c25343639c8d0c9b431e646d04d598d6e35626e3c8671b8d36e64328db89b871a646e14cad8e5632b26abc6b71aad228e43088a297bb21cc5ee485190962142693c0591a4d36263978d8899fb219467e406990c601a272cc8711cb137de4388df69cbf218c72f4e318d5e39aa6f9c8771be536be4378dae987b21b461e4cab85fe32aa664c85f199131de4478c7698431a846104e098e5238226fec2ff1bf935364318d4c98370bdc60d4d258e5a3492651c6b919451e46432879097ab218c5ea4b4d911e2d325dcc6b917712ede4428bb684eb0a24718425584ea09526e2c4c91b893a263a688809d0f072c0ea826c9d0b0a1c16e4e8385fa381a740c1450c4e39fe01283dc9cfb129c2ea4e7b88c61c9273cc4a70ef539de23688209ceb129c35a88010ef539ce25385069ce3105c39049fd941e27f2737cbe5116539b65f28cee9cbb1dc42ed4959944625624fcc52f18c9240651689f891eb220c72f87e5005e240451388f51cba1e5c3ca801e9cd71ec43bd84c90dd139a60b583aa9ccf1eac3d680269ccb09841d448ff91fe00ba731c28d04d934be22a8d2e9cc3120c242840b086d397e2fb83c1113d397644e889b07820efc2fa801e9cb70ac415783389cb30fa472bc63b116d01a603483c106213956096831091f7007c4e488fa9ca718f4297856e9ca3214c3644e4f910a39363c4889c9c97179456e4d458a2e35146d74a0d941a283c4e94e4985c621dc04c8361067a340c2bb4e47945626c24c5ca231316120a707ce0f104139166778e4398da357a720c08f067938fe441889c9c7b1a6457048db91b6001271dc2cf11bb007c46e895098a7314c1d449819442260271cc3b3075138de02e831092ff289c4bf49b3944626cc2b94e358f0e2b92719c051026a022a718c1a303c538be0d581a9075128de51b88229c5b221c715c5e5113538a62ef86769c4f02645274e2597b626ba711c289075138861d6830304d925e643a81ef0d4a1c021f6c7db0fba00bc4bc83ec9c3f1f8c4594e1d84d20ea26c3c3051b0d386e32b88c69c33079c11e4e139c261bfa6a1c82113d7350c4f54e17894a108a70ac52f15b9384e42985749c23208c707c89d1c1b28ac504494387620ea409b8b728f8f1eec4a147c58f8a00943e34e0b910a2eea704c69910da1f643804e0783fe0d4a702c2e907c20e32701cb4d15353806700887110ee2bea700ca9f10de2aba6ffcb2710de2bca6fec20506b537ee01180210f9110060b68171178d0ffe200803107fd37e651789d10bee227c09386769bef0fa432288b69beb35145a64df3813216542ba485190a221546f8cd97116937be23284f50a0620e26f6c2bf04d937ae30e861b004d37a6011802507a9379e0b884029bcb145c3e8872f0f1220826f1c58b19e93786197832b0282021a656c6991959281629485971409285650a88589bbf1d245674ddd8a8a2fbc2404ddb8e562b426ecc6610cbe00da6ebc5970a5233da6eac7490de1374e09b80269ba30b941718a989b9f21a44338ae09b8f07046e38d249b9b05b42c34dcb8012002c6bf4dc98d321a6c5904cff826e176a65fc877197e33fc4d748ff944a23fa6e3cbe7061d371620c84ac9b871bfc62f86c89b83216467f856e9b7f16842ad4dbd805e02844828a03122936ee172830e9b7315144f286ce9b0721cc6c14db79b0215ba6dac729086611f45f785449b670b8c5c64db1910a1e3c44d4daf9106336a6d6c883113536ae39486c89b5328cc5fc8cea9b4f21843cc84331b4b226c61f8544934f288c4d3456d8ada120a6d1c2fd10b9368642f8735113623a436549e39446278a48cca231231365e6cb8a3e9b3f0dec4404d9d8ef217726cdc8830f3230f46a3889a9b33288c4c5496b92fa25aa6cbc9f10dfd3396004805519c9365644588b49b271de41d84d9180b2044a6c7c6ad1b1536360048461016e161a6c5c2f510b9362634c87991965361e02a83aa9b0b07041894d838ade1bfc6c0c9f1136935fe183885c9afb1ca44368c3d1a1e22da6bdc5911a2935e668788b29aef1cfc38f4d75947e209c6b9ca0f141935c62c88d6f88aa35b628b847c9ad70bec42e4bf18d5a07643a086ec935726ac5f883109ad31e1c6b14d678fb211546b2cc651165358e34d86ca9207240c0174d618e7a1ba24eac9d713a9357e442878911353576004811119c9356e2548b65074e17726acc43d1aaf1ba438784229aab352c33b4d538f0a1baa6a8c39b0f01353e1d9889e9a9b22241dc889e9a9731844e64d499a1e1c126a3cbd1145135164108a37946e350e51c8a069a8320543bd4d3f85ee0eaa69ec08101dd34ee636889e9a7331b44594d378cee227c69aca2b139d34ce1b880ec9a631f44697c6a10dfd34a602e8d289a5b01ec1984d2b815a321a694c4250ab9349e680885c9a4b219c0e08bcc9a471dd41d84cef911633ba690c2151045347e3c286c89a3b2f444d14983930600ba68dc06d062534660f687009a2f165c68ac5170ce9239e0f688590e02239c50a4d138672344651e896594462592687ca3d13df288c4f74d0d90ca07041878be7179d)) (q (ReplayFast.packedGroup 6 0x1ef45aa8fd09fab1f645684f3f9e7e2b4a79dcacf1eda1d2479d4fd396361f4c58c4fd195a61f4c56a4fcf8866151a7e6c3b5037a36ea10ec821043a20927e5c82310420b2c7724fc98a561a9c4974fc796aa3f1635e825f0ef93f0e29385729f8302645224fbf8a4e24ba7dec2e5076e01bc1884fbb8622047c1c647658ec612dc3b24c7d98fa08a27dcc921128e095c1c8803d01fd3ede35787b30ddd3ed600884849f671ab439e86ea9f631e6c28a88209f5f05ec33c4fad8f5e37127d5c1c10d99180600f89c70c01307e1558c1e924700f44914fa989fa37127d3cfa107193e963f7871c9f471f4c5a64fa192e6290a7cfcb0d0fb22c427cec5f30bde2da27cdc7d916993e660db81bd19853e5e2c2858308c21174334803104150e0e2f0852905ca0d940368f91134626b44be895f0b8a0e0c1884bf580da2fd47c84f958a5614b446b4f6d9eda2b3a7c9c5170b3a19d27c8c59919693e3e29b88de9f1b18bc565440b8816116a7c5c7871e3b145c3e9882088df11bc78e4f8993c230a43678d2906253e1e2d18f85815a160a7c1c17b0cf93e060f581e9168d3dfe2f185118a2219d27bec4251ef71bb4374829703b93de605683549eef08b4115819103e93dd633a85e31cc13dce5658f718c5e2b327b7c1ed19a103e629b853501f22d1a7b6c73f15a13dae33a8f698a2e2b527b3c51716513d9679e88b29ec726942a24f618fb230c468b4f5f9e8a2b4a48ac8e112293d761048f5b801606845e14f598ade3d5e6a58d7a9eab16442c68ade9ea7149c6b34f5197b622ca7a7cea907c20d7c0f68d111de13d3622a8d829e971d243754f498b222b22491c0ff00e6243c4914f4787c20cea7a2c6a10fc626dc7a1ca3b11653d0628184649e7f33bc56a4f3d95a23cee3ec8ad49e731ab439f871c9e6f10f42114f358d5a1ba2799c3e507c62daa798c85b06a9237646e82d09e5f16445454f2d8b222b32795c8df1292095a794c0fb16b53c9e1fd80369e4b249c4d18cf69e4716345644f2188da15122a1c54306293c7e17289b69e3b11b433a4f1b829a010c08e80fc9e332c7c4378af09e2f2b244378ad89e2b223c44a8b089b7b0f8c6de4f1385fe082a788cac91e1f162c5664f0d9d523c2e4db8a3a9e1305ec783c8e312593c162f784350a893c0e544862b150d3bf634e8efc9e0324a40bd4eff8a52178433a867709ca23e4496817b023a04942e28549134e26fa77ec69f168d3bee7608ef9911e223455b4ef7911e3b02779cef31dea2bf431e8aee9deb18bc31a8aec9de72c5457d862b16113bc617483389ddf096c3bf4eed8aba105c2c24eeb801a107c2c24ee994d21cdc56a4ee784d2250a772c5150a1e2daa771c84f110a15cc52d809915513b8657a8af715e622143e887629dbf02642bb4edd95521e3c5524edb82d6045276ccb150bca2c2276bc2bf058606ca76ac2030e493b4e733877a9da300d427e8ecf8f0628541354ecd9112221455f4ecb8a0213f42114ec994ba379452c4ec782de02f2762c4f70a453346350886d19a13b0e58785e516053b0675e8ab09d7f0f8454d4ebd9d522a6a758ceb11d772cb43c78b1e9d733aa45558cef15513ade5968b31164e3ad63e887609d6705ac0894eb1965a3aac58f4eaf9b923ab63c786c89d571a6c3644e8f9d1e2ca43c78b1a9d1b1abc5108e8c9d5321c41f088b69d4f145c0088482998f2c7c53e8b27155e1a6443a8cc69d4b198c2828669006205bc40a870f0b093a8e28288151d4300c43354e9f8d7a199e17c885c8cc7199c01986629d3b22244418ac49d371aec42e4e9982de02e274bc16f017d3a5635b871c97672ecc5874e9385f221740d3832a9d230cb419982f903bd3a3e3c4879916313a36357843d0952157c3bd8a150bb61ec459a4e8b9616179457f4e85954a289c53f4e6b94a602645504dc7801606bc25587829b133324312855899fb10f40064cc98aba050c2ac4a218c162882656c0b306a9327e4438889156d326e04080e8987b106421c8a2c943f001c17d8a1e98430ee44448799144e310444e4a398046044a2b5c56b067928b63bd8a150f99284e0d18a12944f07045ea4a258e5229d2511caa506e2295a510c5cd0c1e28540134a1f80f62876197832d052a077a50dc4a909421734221855894330bfc180800c942f12a42114a158ef60a343c14a1385120772507c1bf1799280e3968dc693bb219465649db8d6e327a451c58b1145276635b8c9a93af21846c449c98b1a33f24e0c729187926f64428cc8937721b4610497b85663a1200fc97b003d00164bd8004805f272401748f9940623e2471ca0311c5238650188e090d7288443549059442241246fca2111bd24ce510893292272884489490f9442243a355ca270d5526565138994928f289c4a3490d944e2432483ca25120d25165128944925f288c49749b7945a28520cfca2d033d267e51689bc92df28b44b749279472249a4beca39137501364be804c92e725f44b9491d92fa2472098c9d7026126764eb89c09337275c4db44f1941e13c2262ca0f098921ae50f886a90b3287442c495394362162497ca1710b1249e50988589217286442c46ab93b61aaa483c9d90d5524164ee86aa89e3267c27848fd933a13c2262c99b09890bce4a982f2833f24bc0cf4131924e04c2026c90b009900be483802e91f3) (ReplayFast.packedGroup 6 0x3b0456a837119de41ee3ec8ad320f62b42851c88f06fa030484f86290c6a2b5c564860d214336fc83685d6a13f427c3068ad6a13f22cc3e78ad71d82233c56a8cef213b1f645698ad10d6a420c42e830105fe003476884a90bb605ac8368dbf0cd541e683c85d4a1371ea437450998dde425e50987809f331a5c380453d9f3214f428a8674a12b151c2a585ef1f31424e180885ca10b179c842509186ca14e452089d5147a36644ac80110a2e3dfc7da867511ee10942ef89810abe398402e8d84a11f1404334508d8b22422e28b8d7b025219ea300c4c30c011e2e289878b1041422617f90878d7a2172842c0f70b89417e24a85caa0bb223c45b83e507c622cc3ef88f9125a05ec2979053132a24346778ea905ca417c82e801d076a06f418a8073000603ec81e84951362267c2e549c385ca046c2f383b701ee2d542e2877d138609244b98390a0bf14bc1f283e311f224b4829888f20be2da44e889cf0bc6318c4cf85c50ae603ec6de507b8d6a183482b908310ba0c0417f907b0019420e35a860d20ef217483b85d498f3079c63c50818022120283fc16b00b541f683685daa0f73b44254866b20f305ac2ed4faf9dca3eba7cbc5a31f2d41de18082ff20eb12a40065073840e1c92838c4251f6941be1008352a0db04d40288084a0d704d42af440b8022120c2058484a0d318342ac855b0bae175402e813500a2044c20c84c9062200cc1d984ad20cf2d544564e5585ca3952832ca9b149a418e7c38ac8983f0b94188838d0716019c0ab8c1e9dff14a477f89d1139e269c497899f0a8a170c20784b5092941863d788ac9cab0edc72a505f82f63b9433d505d92ba275428b867aa0b72d144a3825699730b941db8cb8a0b3251c49082e5038206dc12b8c8f1fe60e4c4d180ff124e000c3555005911e0b945f68c2920123f348028312a0af02b41aa83591bfa0c04103800d1fce11846024f839dca3e0a82ac3bb113a09e41c5505387ca0f8c5a2505189ca13b4241504f8f4a283a7a3c2e91e8d413645b83e307ca227c44d86751fba0eec25e8b6a9dfb28bc514897d0b8a170c07d838909d23bf4497451d898e1472825c48b0b853e5e056835906aa0bfc1808f970019392e2f88e4a985b25bc61650498bca2b2a206c8f713021032363c59d0d8d411e7ee86771e0323fc0928f008d8f18bc7ee8675168a2da446d84b30a6a170a21bc5e50c5e353463688b682a705ec47f89288087054c02180fe881b411c5a2850b08a211fc2b784830d8e103421b447f8a16114423f504782ba18cc5a2504582aa4082616c03d00820e444db82a90eb12f7e17283b91a9a22742618bdf0bfa048c096838d062225644b849c585ca0ee46a6889d0986255c2fe8129025a01a461680d28bfb17f447189c492af06f47e6827f12ae08b24ffc95b131a11f2487cfbb05ca0ee46a6889d0bbe17d45ef89ff116e28f451d891912b225bc188838d00ba00f42ad858911ee408448781530296411403949ff93fe3eee17283b91f75411600880d09f77397c5178a2912b225b47dd50439cbe310403450418c7218ec17283b913fe28bc514895912da2f94188838d071622d402f8c1e93ff18e431d82e50772353444e85f517be2da447d8b4513fe410445a8a3d147625644b790210719410617283b90fce0aac3f0838b0f4e25c44ac8a2697bf0b945ef50378b4640da023c5770ade011c050503f91d2227281ec03b0a6615ca3aec8f90eba24440008072a07706f418a503992562d140bd850b0cf540de0568355190e0bfc1808559206b105c00645118bea1442819cac71b7e2b22818c5a10b5e29423acc75904ad40be42d871ea05b0f8c1f288f9168a24946a685f50772227472f83e307ca0b945b488f5037a09e43d2827f072203fc02580010006249c35586f50df60892815ca2f20511d7647c8b4512223ee40398041007a24bc3ae8390a05328f44b88d4d0bea397c1f183e505ca0ee46dd8fcd204206dc5b488fb07222d144a6863904ae23d445950279b763f34812c1b716b5408e21e8558a0430b947e6831111c600f480fc92501fd40760a78676a0370b945178a2912b224bc4b6838d071606743ae8257003206f407f901980ce0c52806c2e5077240542a78a3d14762564515896f1f7a3f346a6838d0bf2403480bc91f11e5405617283b911f223fc49290151a9a22742fc85fb11e62f7e7e6827917be255280ac2e5145e28a44ac896d201a0e32809d00f159140460378314a01f16a47c25005836e4012806c2e51f7a0c4403380fea0170c542a481b7191d402629680670a91401e4f8890a98cb190c6328c4ca00b10ac7eec6391fb910ae47f842b1689400e34d8a90a0032a4c3ec8a8e9fff2a443e98a92885723cc21588da9ffb1a7c34e88da9ff718d47e14bb397662c427fcc6ad0d5e2c347fbc7e3161d3fd658887d3161d3fce7ce8f91191f14ac29688da8ce7257448d8bf912b626345c7806d0b3200442198fdf191e19cc2424ff18d5e1baa7f7c6ad1e7211845e14fed835209aa6dec3e51b79301e4b18a3b067622dc0478c069fd7149c57d4fe981fe0e327f3cfe30b0e3f9632a80369fc7118c01b4fe19206244c05080670866152a7efc4330e7215144298bce855f0a941578224885714ac21585449fbb139433a4fdb939e345a7ecc6b50ef93f5e21986cc8f7b))) (q (q (ReplayFast.packedGroup 6 0x255e1dc8d4d1cbe22742fa87a511e5244e39f88808c03223c4b88a2f2052256c4aa88eb131a41448164047808e29a22a1c0eb01da04ec0c440478c02011c56b453d8a4e15ba110c0af06a9011e467804715aa2b1c565862f0bc2088422dca410707275468b42218bc218bc44782e5116e22cc67783e507c60e0c3ef8b45132a165c77f404788b6011c56a8a3d12ca0b945638a4d044218a431a8ac9201e16a42c18ebf1536023c1af833a844329044ea8a3f1ae628f46318d9912b20b9429e891306ba0d7c54d89570b2e145c39d8d17104e20842ef822104321e1445684850766150a4abca4d0fbe1f8400b85970a2e345c33d85f302ea054c0a68fc3159202b42d480ec922729044ea8a3f1ae628ec4b78a3d18c625944ac888f05ca3f347de89130b2e145c39d8d170cf6209c41085df1f3a0b2c3c29039115a052c1d9838c922729343ef87e11226005c2cb85170cf605d40a68fc306762b2454d8929815a16a4699453d949a0f7c1f283e31d7e0dc429e85170b2e1cec68b88270be60b34494453d949a1f7c3ec88f915a224b482b8ac90b1614f2494cf9d2071244e5a288f91f3a24b47d7404795aa011c314863b0c7218d444782e5158e2934564900f0b523afc7018a9b0b061f841af808f11fe2d14603833b125230a44b485971f9a3ef44ea8f9d1f05011e44782e506fa3aa445b88b31d8233bc1ef83e507c61f7c3ec8ac7149a2b4447f890306e2165c82b892912262b24293853d13a2269c631892f1f86011c050841300023f84482453d8a2e19ec845817a88b7223c172836515aa116c51e8a3f1482269c4ac8d7313aa3f3465c8ac700da0c4c0db8ff30a7a18ec31c8b450fc20b2c28b873b104d14f6036836512b2269c2cc8313212a10940e08acf036a0c441d9853d125e3e4434b85df0dda41847af8f6c88b70d942da888f12ae22dc61a88b50a9e18ec3f087d30fb2116c4ac8d991f9a32e4563859911fe23cc772873b12fd116e4478971158e16644728b450022145c39d89851386256c4c68fb50906109c22d49c380da0d941728fbd1f9a4164189495787ca0f8c56385990a2e1cec4ab86391162414c4e1873b0a2e1664036836513a2282c41382cd1f3a19f40bc900516d226244bf49578e76145c008859906ca223c45987df20a6255c4e1c9591b321ef44bfc42f1f69255e39d851713a2282c68b8f9d059a255c4144679a1260032300c6010cf22b5a3dec36519723f345b4467992fe270c29c88cf147a256456a8a4113aa28fc6b98965111e0b945658a4d0c5e16bc3de8ebf15360d7c19d83391e9e3f340f38ad1002e145c39d8679038208547b68ccb104d19e604782e5062636ec02e803b076e039c0398175122219e42f188e299971f3c3e9871f0d6a2b4a3dec5af0c5e27bc4ac837111021c9c3de80170a2e209c4108f490f0a01747ba83150766332c2ef88ac9997145c6654f758e4e070410a8f6d0e0a11542258b3f15911ef62d7837111023cec0e080170a2e3d2402e807f062a1ef41d988ad0bbe332e6bd867919962b227a4c0ef01d605d40568f490cf5270e4678ad512fe14e4447837d1596293431788b711663b0467783df0f9e1f641b88ad315a23e5c35a8ac90a5e16444e1905c92ff233c4bf8acb0c5e2b541b28a3d12b23f3465c82e50b3a1cec8484c7d82ee2daa4bfc97f111e3e3445b497f86ca233c29c888f07ca0f8c5658ad50c5e33bc4598ad30f9e1f7c3ec905315a225fc35a859d00221cec7bf851712b62574475898d13aa120c7ba844b038231f27bfc73b002216743ec8ad10f9e18bc1b28cb91f9a2da47728f7f13a236647da84830862112c79d871c9a0b1ad443d871f06862172300c60115ad332e0ba8d0498f3145c7da46019f96223c17288cf0c1a31e445a8a3d147e29044f1895912ca35cc4ea8ad50e76180452685af0ab6156402e8fad15360d7c19c8313062208541d98ccb10453eb621285af06e2220485290a9062a0ecc45687850dc23eac56746018e7616d429c82e506fa0d9465c8fcd1f5a168456486350a2e35ec30088209f5b0d94060860d0ab61564834805d20da0c4c18885db03820ecc27e8acf1f5a22b263cc60d119e223c172837d0f9e31e483d8fc7147a25645268a9b0b5e0d7c2ad805d00fe0c443de83b311593f1e30688b7186a18a481885d50bae156c2ac84c9083241b403f8077166a044c019800d1f8e371283dc60d06fa2b5483d87d30fb216bc1b88ad315a2156c44090830e7e01fc03b8a1b213b3acc2ed4c798f9e1834467888f05ca0df4060836515aa1cec83d87d30fb22a6c5698ad10d6a16740088517213a28f44b28d99067231e4241509d916e30d431490a1159141ee84e8ad49f97427c51e8a3f12b235cc8518ad706ca0d741f283df05ca0df4467860d1d7e293456a873b0b5e156c02e907b207642a418a83b3076e22b43c28fcaa1530864853c517104d40ee17283b5207541ee3e787d320f5428e84f8a3f1ae628f46cc895915ae0f8c1f282e5119e183475f8ad5214629342d783710ab61564440805d214b0c4418983b3038222b43708acea147183439d8fcd05ca0df40608cb91dca42747e58785115a0ecc188805d0ab6157c2c49070a13b18343e787d32139427e1ef888f06fa428c84f86290c6a22c4831c88f149a418c701509fa13e2b5c45987cf119e) (ReplayFast.packedGroup 6 0xf941dc888f05ca01cc5178a2912b225b44be8be517aa0c447e688b319de06dc3ef8b45128e095c1c8811f007a2da47dc88db0bd603e48254073911e0ee444e87890f3e35342ef8fe107c20f8c17282ab1e66238c47b88fb0fbe244418b894d116628f451d8a3f127e2564631896f17aa0c4430081b700ba30b42f488df00e614d4247892f08261a8c27881f5103a207c11580c9018a15d4819481987723534447889d1fc21e24155879f07c642b421b87df0c023e8445942ab87c60f9444782e51caa048c4ad895511d625b45f2839111661f7c40d881920b606dc0cb8224849f0aac29383b9111e0b946a6889d1fc217ec2fc87990f12238c47b8b69124a2d148238a3d1476318c497896f07160e3412780ff0086000c2ba8455120942de0378f32a16b190431f83b9111e0b946a68fe10b7617ac2f6838d16d225cc5a28a43208d3e9e1dc888f05ca40348108fa7208d40561dc888f05ca25b45f2838d208e153c0ab90149e933ccc808821f1e9142ce82982e51e6601bc2c6900a80372484172801b097215340338fb901fe06741c842239042088c41250b18f32208281dc0431f8536f629389b3147a28ec6318a2b0ade114485749b3886e149c1f0888f116633bc3ec87df207642bc0338a2f1b7a26ca857c88f1a9a3f84856503ba0a60ee444782e520760c540db81c1215a353451789a7125e153420786aaa15b17ec2fc8f32a15717ac2f68f32a15328a44be85c2a14b25cc51a50a381f603dc039509f97f2254a84acac9212318f4565508b882e110a7e3c88f168a414c7e350838c06156a83dc7371ad124264848646a0df3dfc834c8d115ad32e6008852700da0d9417289a712322564497854b019e0c4c65c8fcd085e103c0499024a05327bc6318595205135a60e08d68a0cb2fcc2a5505d916633bc3ec8b20a0b3194c3288036a0af0e0445a5051971e242a823c88f07c61f8445a4c0d8f823032822c98f12b9410e217847ca083282441050398d4226da808c2e5076e4042818ca3b19dd40b63c386c8925b3e1454d456d8942147a0beccb900223f3444786450c8640b445a87e111f22d1449687bd02fa144c2b680d0a05b22c47998513104213047da502b8b2240a622a90278dfe214c2b7501b8e862202205c59d08153f1e3f082cb1f8d40667f0901311e617d43cf889aa02717dc1de889ea00b0bfc8374c7d8a2e16747c985110cf617dc63e4ff393a237e428888f29fc30eec7e5c7a11139030e63189a71f86030c6754d219c121e646908bcc9eef23fc481894f062e3ddc168827f077622727bfcf7f15053f1e6ba88b49f7707b477841e98d4a07a43804faf88323eb626484429f3b41b42af4f978e9223527c1c44d0add3dfe0238ad89eeb115423e4f5f824a11f26cbc5290a8934a607883909a0b168c2ad4caf8c1a156a023c04715991d660ce8758944f17e42fd8f330e763bfa491c1c120323ff2300c8fb129a0ee41728600886f0ee4447895512be2f9451a88b31a9a22743ef85f90bf61e84799440d8d5e156c2ac885d00ee0bfc67e404794d2011c1dc888f05ca10344918437158e17c46a68a2912da2f941c688b70a9e22d40ab802e855728a45f288b5005f0b94514896d07160aac1c68a2f12b200bc47c8b45129a249480d852d191e03fc0db901092ff1104377495798823532491c3b9111e0b941f283e3158e3afc2f88d4d145e28a451989a712b22f944ea890f149a165c7ee90532016411c31486352025243e1b28cae8d8f3104188460197aa41144bf440d808e0ee444b888f05ca14e446a840d0c5218bc31d86350c021b1c4ab8fbb121e28bc514895912da0c44491838c92af0d7c83246c7911e0b941b290430c5e4102300cebf15962b242d08f870b022f1c52690a101660d942ef860f1a9a0214517855d12b2105c5138bd5001a2b3c0da86b30e922f12206c5390772223c172840d0c0210dc45b8a3d147625645158a4d1a9a16bc2ef890f0ab60d7402e83150382377c44046018772223c17283e507c63afc52685af06e2220439387490e862b3c56881c10d3211fc47f8957145e278c4ac86cf1a520c5223fc7e908a6365c626440d8a72223c1b2840d086e22dc51d8a2b121d103644782e506ca410c1dc83e507c6103456585e51a9a28bc5148a3312b225f45f289d506222f547e6805f036e1b1a206c3650a720ee444782e50b6a341423f88b3147a28ec4ac8a2b0622353402e85df0ab636fc2c4840d159111fe44782e506ca410c29c83b91ebe22042c485a1159211fc5178a3312b2318c4ea83111f9a144402f8f33204e13b4298856e88ff00441f183e506ca0ee4447889d11ea1e14569840d12b625544ac88eb131a25b45f2902d189a180423f8ad10e72109435a86e9159d10366a685f5111e0ee444e801107c60f941728365208640ac7e687bd1b32318c2064f5f87720b943a18f3b15a2280c3d287e90f463cca682c3b9111e0b9443e887b1a0a0c445ea8a2700ba06d4567855b0bbe183c6a68bc514521ab43578be51e9f2b4470f8ad29a0b223c4aa8e6f0f9e16d475f83e307ca223c4ad895512be23ac4b68be5146a23d48168ad3189a34145684001800200f481d82569e9308644134eff859a1e844114d338e4e22024e1c5e5130b353469a8674824b31844c3401980320b94092811d062a25fe1c881b704ad)) (q (ReplayFast.packedGroup 6 0x29344968ac880570ee444782e50cda00b451d9047116a153c01581c10e6e1e6444e8a2f1452278c4ac896d0d960c541c5838d033a1a740ab803d168d00b61dc888f05ca28ac4b78d4d113a3f8485a838d0f3e048c2fe402b9e76220200ec01d0772223c172802b00e600740628955005903166a685e9202900b600e8d4d0bf6223c61085f9077222743c285e905ca2f5418881b50a7e3e9c4478157071a25c44b9892f14861a5c45a8acf1e761baa015c88f005600b431f900c80c706d46a9401d8772223c172866d003a018c039ca2f145225644b68be517aa3f341c5838d208e22d40db81570fa6416a031c88f216a2f7a00ec88f0c7e153c6368bde80332b5400083b905ca19b445880190b1216c42d585a500c60d94527805f215e414c39d8a2f146228a44d389591ae62f945138eff003a402c3cf90b680c70b941dc85890036017c031895f146a42ba031c3e307ca0ee41728fbd17aa0c447e681b700ce42b48578c3f0855017e2c4864309d6138c528873b0022243c82284828037223c5278adb0c7a1cec00889c5145e28c4514891912b236646b98be502f900660008ad500be01cc51789e300321cdc3cc84331f5500661dc8073145e25645148be512da28c46b98a33018a0f8c447801d0f3e1e843c48063003618fc8298f33128e01bc00c80f70261006e33680c500e628bc5188d73145225b45f2801d0f421e7c4ac8365116218a4066864300363d22066ca4d1d7e3e1456440638c52177c2f48062803b0ee44ac88b1111e088c27290530a261cec7088eff043240445b4401b87ca0f8c47289cb12060b941dc89591162289c82989a7111e191c293892f003a12e400d854d1f921aa403388de803b0ee4513873b1dfe42ca00dc01d003501ce1dc888f113a1e6403940c591620f8c4478c2100e628bc5188a2912b235cc4b68be51f7a2f547e680c5043a1e7c3c48f330c7e1802062c88f09ca144c79940738c520ee44478d4d113a177c2f4878900c72b3c75f8ad315961abc83b405f95aa000402f88b10772223c172807303821cdc3cc889d1c2228bc5188a29059a278c4ac8d7317ca1b2c7d583150446139425c905316d2018c7fe407386ca0d7445886290772223c1728a4d158e34cc0628a2f145225645f290630c7a2b2c841860300ba0c5410c80731c21031656383b9111e353444e85df00e71e245678ebf081a2b4a02fc00111622b5431483b9111e0b943368c21158e03145178a31145225646b98be517aa0c440db805d210601cc565863f0c7a414c83187bd0f3e017c46d848b0a6a24bc2078513098901ce7e68bd511623954039879f09760872062cac707c618a41dc888f05ca19b46a6889d1fc2177c3cf878900e6046c72a812d0252048c4aa895d12da246c1c880c50c86414c4a38257031e067449385650ad2156c2ac80cd149a01dc67e8ace818b2b246df8bc7009e02147c38ebe80e717f431f8f3280030ee444782e5000216242d885ab0b4a01cc06288b7147a28ec4ac8c63145625bc6a6889d1fc20e2c1c6879f0f12048c471892505560d945278a510bd240ea155c2e50772048c47d894d11ee2f5418881b7007a095c014902111be17a42df8f8315b503160628365149e36f452840c585ca0ee40628a2f145225645f28ac7121e26cc52840c5911e0ee444e87890f3e3f846a68c21055603146a685e91031032648e89b8818b223c52788f71e661cec00889810fbe14344598beb1cc101ce1dc888f05ca29745738af706ca243c0368527197200444ad895512ba249c5178a3d11d631845fc88b71d5222cc2b7854b07ca0f8c37c84ed08e23dda000c3b9111e0b9456a8073116e28f451d89a712b227bc515896f1a9a22747f0838b071a1e143cf87990f12048c47188fb16d223cc0648925129a03142f48001043e095c7ca80290fc20a9c49780ff0006019c48387310e0a3f1c23684730a95087e4ac81b7033a0c5429f892e800300ac016800101fd031609188f313de223c172866d018a17f439887d903d2087a064c95905ca0ee41888bd5036e06d4091893f111e238c47d8911129a095c01482cb054e40842f485bf214624bc34b80c90e4e004411540c98dd62b3a039cad5019210dc4478a2917ca22cc3ef82e5077228bc4ac89e307c60f945a2807303821cdc3cc89230d9501ce064888f14522f9445987d9018a01ca21bc88f14522f9445987df0fb233bc039836507c60f841f283b9018a1e6451789e30e6e0704365869d10a63eac4ac82e5062a28a44be896d146235cc5a28437121a265477e90a3097e417a21bc9e30e6e0704365869f1f5625641728315127e2d144818ffd062e018c0fa875d059a20a423c8226819301cc1ae83e30772223c1728d4d113a3f843cf87990f1203242f690ab11f623cc3ef894d116634cc0628a3d147627bc4b781e904ae0e4410fc0fb0b7e235c351892e8193223c1dc889d0f321e243cf8fe11a9a01cc1f183e5019217ec856843711c623ec492894d111e1f7c4598a3f1ae628ec4b78a3d13de0d741728d33018a07a412b839101fe019c18a821704321c14270882681930d7444782e50cda17f409681231a6603143ec88b3147a28ec4ac89ef12de0c540f483910192416a062c35d0189032610c8217043e0d7444787df116628f451f89ef1ae6209c2708705018b3db4440407387c6) (ReplayFast.packedGroup 6 0x43665498a870e5e11546c187d115213eee7dd887706720cec0f6809914b13eee5798ab510ea3eea86bc14502720eb21f6c35f07d9435626b8442a1a7223431e88b2a1a3133425650cf899212aa699c28b1a65433614882dca19704dc08950c98f322f32863c28904d5431609c8114843f138c10f50c38d6a1c92860c32d06620dd40ef4a0f8c6a19d221bc435085a10da0dccbcd141e06e2157c1eb055e1c0285fc1bf037306e45ad50bd83760b9c1894bf780da2fda4abc95717a942ee35a88031a4942e60b380b8985b18f46774bf790ce1ce42198bf7185942de32c8582a16b02d41ad50af8a5e42ba616c1c1185a21545e750b3811e31c2857c63d0ae542b6446863d116d42ae297862b0ae5428e2f88cf49ff721bc7fd42198e8e0862837c5d50a0a1dea832c8050cb6231a0a8c14f02a222da831c2b705b920b641688c6a0bf169c613505b90da3dfa828c2c10415412e444889ca08b221444f503b85da14b44db5033884e2d6a812c3cb066138e61368e38a043221481c501d8b1e26ba80ac8610bd2221c44f50118a5217a42a4500d8e8a1c7a805c8c907b93f3e13383b09f9b099c3c14fcb858a10127e4c26707ea0ec27e3c26d075d3ee60de90249f4f05d40734fa58fa636527d0c161017d3e0e3a388809eef10b446f4cb78b363f3a478c52910d2163c65b863d11e119ce03688690ce536860e08da08a9f07b42a74f4983da3bf622a8e48985b070439c8c2c9d9f218c363889c9cef08243924e6390e20fa419d815b116d398615d826c9caf0efc7e54e5590e20fa404a833a9b7b18bc44688b70b8a0f7c07883aa9b3717e444d4d6992d60cf26b2c637203925de04f85728787238c4bb83c289cb1cdc2724d638fa2239e35088e69ac3223c1f28e56897718ac6bd44b9897212ec67a4d538f9e22ea699c39b04d5006632180189a4b099c3be46c39456226c5f689b70d861512690c17102d60eb2678c08f02ea03920e2cf951262071265cc0ab03111a7634e869f11ad19ce0e08673062532c61218247056a0b72616c43310d22f3c189885320c92fce653803308cd032606480ce97d721e434a490788aa1a844834bdf90d2149c2c7806d19e226ba5b3c87717192d6607780eb02c206225a5c527121a352c68b4a43985e35ea513c433038236e24e5cd7b13a2273c6318a2b0ade213c44d49c58e06025c7c049b3924e28a24d5c58b0a4e26bc5c18f90930306240af891b0bad25c63508d8292b720040be492d89fa176a491c16907f9246e0b28188921b21cc65849078fa22d2a482c59f0ab523960e18d62903f1ecc3d88026903b0ddc40dc0810659206643985750f7b3604381475d88aa16540088df3024a120a355c45708b22d1a323c3d107a6009a300c96b10b117f626b80268b7f04242ed45bb8a4e163c03689ab0a9515962c986331dbd153e4f687008a7f0eac14583b087db0b8c39486991a4a07b44ef8bd112c21c0419e833902b20fb2289cd3f075e0af4731450d83b21baa02fc69700be1b22278c9e114111396433869b20a235a2270c9e312b21b2c262c855061d12fe841860320da175c50d85da891f0fcc1d4448b90ca10cc294847ba0a21b2223cc4cb004d1146173892e886f06ec5ac440d8d6a3e92151c85f077e1e9444e42238d3e0b9c4db412f91061e6442f86990e5221b43ec840d116a22cc0ae82a304461bfc6e18d9b13da27bc25f89e11456282c5e6889d104204bc14088f309ca23fa215c36b06a510363ec87290d32220c3cc885f147a28ec51f89e313de28ac6b98bcd0d923824690889b113a208c14084bf054204bc71d42238fb221b4394869911061e6442f8223116628f451f89e31ae639dc3644223881a1f6443687290d32220c3cc885f1416282450389e314562f945e686c91136227445a8281086204bc1518b69044510363ec886d0e521a64441879910be2084411851308da1b244ef8b8f17ca28c445a889b113a0a8c111812f04fa2da2151c7d90e521e6415682a31c1227ac411431790d20ee42f482ab86222fcc2a442a782ce02da127c6b7044f1ae4006422389d6087e0ae8b44843b14c42268574843307fc1b7824283eb156c2ae8145182d06563508b6682fb216c76741298c7e3132091c7ef0e3d03362c28501189d03162818c4e80bf10942ac402f887e3582016c63d15e100ae29485c4803b013c0424001800229a200dc19304ee095a00cc7df08a23592001c195038d00068378f7f0cda000456a8019000616c42d585a505ca0ee42c4888f00360d945278a5100be191431e824e80370b941dc8589111e006c02f801d145e28a44ac896d17ca243c1c688b514a2055c31e802e803b0ee41728d4d018a17a42fc85fb12aa243c52886451f4d000e00e835d00560ee444782e50006070439b8799113a28bc51489e312b225b45f286cb071a411c2a7815712462d12001c01d06ba0d7c01583b9111e0b940018a2f146228a44d3893f1ae625b45f2838b071a411c45a854f02ae1f4c3ec802f168a240c2dd8529128e0c5c497819d0d56095c0fa840f037a1e8416685450e76089c23d8828800700741af835d06ca00ac31483b9111e0b946a6889d1fc242d42fc85fb0f12238c5b488f3124a00b432286430a4e2d143f09047147a28ec4f7892f12de0e2c1c6821f054e03fc00189070e6201ce22a8704805b)))) (q (q (q (ReplayFast.packedGroup 6 0x18ac33a51e395a22b3456a8acf158e2b2434c85f10f32478629391df9366226a8eecac11576299c55e83ed1531476e55d81c114cd3a167428a64a3b305b41fe51d78bba175409c8112a3ab008431351d38f322b528e8cac10f322aea8e7c055022547363cc8acea3971cd421985971ad947265498a8513ae2a3a8e3c6991b55392e7258adf0bd22bf25aec52b03762d72290c6371f01131e26385dd0baa04e42688626898f13cc2638520a38b0f642ee85d50272135431351c3a00e34c28e0c1fb06a546fe0a083dca37b0dbc1d881a9041546ee2c585270e52115421985171ebe24328d5c7850ef63a3a8cbc2b70489461e0b68bc0a25f0b0c01b512b816a160a894ce4b11353c864298f2087db1e641f650c98e5644a283dc865225d358e3988d62a033222480c4fef8e5644aa339c3650ce50c5e2948316800322bc00040478612011a7a2c86d1e89125e35d849697bf0b8c5ef4eaf8e7e3fba6d9c7531d5d33761b08db291cb1ca486447938f262392656c86720f5203e4368cdc901b0c046564623901a00d4407461f8c3e008c3114f21907e3c827c4c8671f111b0e43286c2a2531a64894512f8e6a44ba6b1c8751ac52f9e4338be69b4b22146d2512790be449a8a6c735230d19ce39c8672a05721cc815431785ca0c5a061c58f018500061848000a0ab222482a4bf590d22fd2023c8af008d3f7e4328fde9e8b222c7a24ee3908a3b8a75cc88f1d71443e3e8914c892f125c8874e5190ca3942270c86709c140a643990288b7721a42dd49ab90d226aa5efc36117bd30f620d8c3c9b8f216c6e34eaf90be3aba77bc37d1ded380e4478e02a2af21bc8d5510b8d36442a88fc86f22ad346e4348d1a9b6721dc6d94e5790c6395a864c85f2191404e4449012805f1ee4017456590ee15927f0c8891fc1239643388e48447219c1114f9190d23e42842c8952109243e434890e9da314147684edf90ee3b7a66ec6a119b9441e4449196a09f1cb48274db190be36c2483c72f120d43ce34d90f2a20b1f8c88350eb8ff643aa856c86f215940464309010a15f21bc85750bd90ce42f2094c88d0251402643490089f7b21a47de4ed58d723b52754c88f1d5138164478e04a1871af488247598ffe430a247c2fd091d09e613c87589e6f1ac479b4fed85763fb2863c4fb22cd1b6e36d911e9a6706bc69950b98346431a153c055054d26b602a90b8923b24744d651b987c23bc28dbc5f11bc546d600381d31bc146ce181885ca36318bc2f28674a35f2fb46f151ad83421c828d5c63519dd46a617e83f306a5469e2bb8bdb1869469617a80ad06d20d5a8d1c0070109250643480111282346a8d0c2f51bc2452c00390509e3b1cec78e519f96d2087a767c88907723b3a8cec06d06c20c428cdc08123330dcc1974b4188ca2d028cbc863077222728cacdbf009e2f1a8c9c1ab041115ae2b589aea32335a44fa512b8d3244aa5f3c35f03823eac5f38dbaa31f068c0ef518d879622b2728cbed13c239428c5c1f706a539467288544a3130b8c19e518790be10cc2f89126a30b002c2325183884a1b22611c33d184608a28c0c009010945fe68788baa2fb34ec45a517b8be236b28bcc87d06a945de2d7901aa2eb21bc31a85270be215bc7238daca2e71a64380517185ea10aa7fdc58b1ff545be42f878f0d3626f436583b322db06d4195516b8342077a8b4c247048a06840f15167883a119a5c6c8710c6a164c5c68d031dbd45961718310a2c714bc31e890c987b10f461e4e1388aa384a8b0c0070225457e2fd889ea2bb21842fc842f0a89456e1b888809e270d547898358938b11544e28986a2b3023c6095157812e19142b95155884a1ba28a9c861147a28ec4d38a2b0a8a454644d8c7f884a31fa271c4e309de20828a7c4a90ba92cf63a08b3ca29b1cbc35090f4a2970cbc0278de0a29305dc33b5147883e119a8a2c7d10f0e370a8a1c111075d45063c786caa24f1e6489386c89b4b1e244308da4a27f27bc37f513d93e228fc6d7513b8a4e3d3289cc87d048944de2f88d5ea1e7219439a90f2a26b04442ed513390c237942f88a09226328ac6af512f8a2e10cc410912d89e21b22895c5f10b2e44a6219885f13ba1b244279127971e28c444d51258836110a1f6c87507d9448e1af8a02a24327844d8511f8836435288ec9b712c62e3288dc52f1e1642b288cce2f0411445e02b885ca22b213c45942f391c20bca889c0ef01da013c05f51118102156a887c7b108761dec2818422a21b0f2c17b83a8a2171e1c3b0456b90ee215c2b54fad96863eb2884ca99158a3dbc55f505186ae41441aa510790da3652882c2690f0143f6197832b028243f2881c2f7065644061e383c9004d43fe17c86b3065e0cac37586ed0282135c87ec299004d43ee3a38be8a04f226c44f879f077a23ca4e2cbd118c2409c2b785770fd2214c29885331389409e5e88c61204d43e6084814699f3163c67c50f7933a290287ac5951e9943ce3c38cb2a1e316842ac50ef89b205140134f8f8a6a3e3a876c2f71035308642f8c20898b278c4ac84c50d9d43ae3a290e983fa1c7a667c85f0f46333a827c85f209d439e28886750cee142c0938b6aa1cb1ac4359800ca1c705bc05b50e185f2437e17d800ca1bb007c50087a6925b24b42eb45158a2a17bc50750db82820212262c83f0989) (ReplayFast.packedGroup 6 0x294299fcaef15b62bdc57a85f11b494cf699e887710ea2bca99eca9f10e62a9a99dcaab15522a9c6f28aa2a6733a3c6e789e114564cdc42688850d922c6299bc89b266b2b1c999c5f115994cc617b906ca65f04240a083aea65b484c34a532b89b21dea994c02709423b4a993c2f70efa1eac7339209a2024822992c16d02ce0ec2991c2c108094c860b38055017d47de43891f6a63f183c6df531d8f0e4c6e34d847aa6332c942f48b00a62f1154293847d131e254a98ac0ef1d12005a989c30507614c4648089eca61f1ab4986c5850b0614048a340d182ee19dc0ad80d0a3871a848e14b5d979e40242a38b5d0a89409617b902491b3219446c456b9362258c2b5530b925a37142ed5309925a176c6e2855ea60f33d42a2852915d9251e0e58946a60b0bc449353038ffe231a980d0e110b939a628b8e68a5ff017407752fd90b60cba97dc06d14fd4be6356874125ef07345e152f585f60be49674c7f9ae626344108c7f08f9168e2d192ef0102156c26a8deb0c8e4bce0ea8332a5e316042c18463015600da977c08124c14bb635687410e3d3ca607b8f28a5d70b0410452e9a59e1c7267bc849107633da973c0a700b54b2e0b582fd07620abc145826ca593198432f92e5040e4b2c42d82ff25914b2e103835b259615fc76a52e5860200dc103921aa5c70ee488390a507194b862f08f90a5bf106c2ac52dd8aba332404252db9bb207ec1ac52d98abe035c2ac52d78d0219fc2ac52d5a472156c9548084a53700dc22e929aa5a70fec968c0a906b140363fb900c862f01b4558831715ad4b3e230800ca59b02d48f752cba16a486c8f7824f25934b0c00650b587f642d2963c36d002e039a962c3ef07e200da59ec6ad16794b0e2308724a58302cc1274bb58a0a05c45da52bf8166161a95ec803100200da95dc7f90ff600da499c93311ed4ae633080b50e36161a95bc4a924593b9677283a8a56b0bd41b38e06a5670bd41b39292a563081c7f18586a55f0914121828f05b94ab617a836723814aae013843f0ab14aa6011813b0a3e1a52953c6b700194a966f080870042077a951c5ad2472156a950c20707f20d4a8f7c80923dd4a7e00b80eca53b076c87e86eea53737642c3469381d60394099869303114a661f988c681eb193c07a529783560694120529585f20032821c52710de370225cc4b920854a4e0ff83568b9317a42e45291906e20c414d45fd9b7e43c40a085fc96df175c2ea810916dd4a3e2d085809ccb0f3473251e59126224455b4f638bc210cc7b191e4a51b0fe490a438f87260e3c17782f1077a0eec5ad4d798fc635e4668528b8f621cfc79c871f243a06a43c1528983960caa7a0c71f1e821c821c2ca3d1476240449783850ec509961328036a50f1994463528588ca1c92941c3af02d20452940cb7b115949fe08a802702d20f3493ec25d075135b62198d6ca4f7217c4318a8ca4f3141401b5277874a48a293ac7f30fea00da49cc5b5193e24e2939c285078549c61d783a9218b05a4862526f8a5614b45d1526d87520eac130926b8212009a934cb07215a2cca933c8751c02118459352658c1e182c01352638a5e18ac48652618b46157292fc08124bb04fc2ad51418d36450292dc29503c549663c790c8a4af37ac3e5525589ae13642af525383b21434376925189ae43f2927c87517a2258491088550679493655181ed161937c641f883b107a1f643978df0a497218c0005249852a491e0a283daa48b0a6414b8332a48717c46d8524196aa1df291fc86122f5461e1ab8721230e1c7a734c7891abe3836706882092bf04e48e744ed8b060f1602780b6855f05c4734427d86be07b443a872d0d32219c0e086cf13be27a45e8896111de257c8b9870306720cf41578225061e0c4c276815904fa04ac47f83c4a47b216c3908e9524770b0c1044f5f9ebe15d291cc6150c32009a91bc301000e2f5c1b5804f143948d62c8890ca46721b445d8d0f22e545fe43687d922fe3822918c60b0bb548be9178b33110e2c22917c883111a2c1a916c7810ef60afc135522b8ef61dfc35e9229857a09aa913c2f506d60cb2912c143065944564f88a3f13e6266c3ec886f0b2218d488a890ca44718d46b3522183da1ccc381521f88aa165443989071b0336042bb507f90b605bc83f521d89f6107425540f58942009c30481030bad01963a3871e809b2da446d806501ea013290dc0b306b53b5e0e68ed6a4330c0c0065217801202e290ac80b118d473e0b391cea42704ec0c352118f122a42905c1712415483e39e871ea41b17a46d6520b82d2175a904c109075d481e3f18a90a40b02c40065203806e328c006520182da016a8ffc0a7015600348fec203006d47ee2f891f98c6a27228fbc3e105d20d028fac5270b1a369a8f9c8831b5a21c469c51eb825e2a4a772c2490ec5251e0fc8242917b16942c04791886647aa338c2070e3d0a7e4db8a3b117909de4428d391b6104c62f88db1146227f47058bb7145225f46b98a2f13c628cc3c7869b110a449c3c886cb1042208c216819304ee143c14f8ee5168a251c4ca8c8f11b6095424980fb00ca42141de8671026147c632580368fdb2f944be88b71166170c15884e90fd947be40580369d5b1a6c7564e519ca226228f6c43308aa47ae3958dc2a3d32a041748a7ea3cf132c25651e58b16)) (q (ReplayFast.packedGroup 6 0x2a52a11c5830b0200dca0cc0b3282f1174006540da81a0f64905941911aa16aca0b855aa84301ec006541f81660032a0cc3d9241650342019415006a234ca0c541d95a6506e3f18ad0a83319ac6df9417a7564c2aa0ac0351b8a1752a09c41708c9504602a80b8a81f2cac3f18b24a81b230ca0353f39d1e372456a940b10be1b244ef8ac915a64fcc568540b954a2c6458b8af1243e295aa04c3730659501e7d785d4a80b078414d540397ca318445b884f159a222ca00cb21246a2bd273bc7471ced4ffe2cb8aeea7fb176c9fdc11100194fe61d1885ca7cf07b40ca43d9a7ce0f6422385db27ef04441d1800d083621729facb2d16624d6c57d8b2713be4fce5e88906a7cf4f9c1ec93b308060f649f8cb51006d4d6658e8b2b0d364d629f7c84910de4cfa9f6cb1f15d62cb45998b31162a1a6c8a653eb88aa410a9f4d3e9111e222c55f53e9958a224c59653ab80a24eaa9f3c3d927bb4f742ed53e5958e4f8e2938ac8a7c33b34561889316554f7e2938d62a7bb00c451c53db80aa02e49d580eea6af37249a193c9116e28f451d89e3145640b47479356a05b2c74595902d165d4f5e747889ca79b3dfc55853cb909621b45718a75162e2a3c586867314b14f2658f8aeb16662c9c75d8fef16294d6e7588b3294731114224800914714b8e011802507b5111e223920b006e4b8c9e493cd26b54f2635986e527914d6e9718447241600dc1fa930b073222b46e285d50c520c0c1be83ef07be10949b5935b276237249a9872727961d3c9eb8b1d16662cac5978a95116e1e1c433934ca7b3278c36453d79d1e49ec56c88b7147a4f464f186c9159d4f2e9d8935304fa2b6445b93c3147a278c9c753b1a7722abc43a8b26a6b721ec74952e3888e4d6c9058037057a0b14615800b07be4f2c35986e50efa06cc9e88dc505c20be417f930b0baa16249d880f1026e18a445693d31daa1d243a685af0b424b8c9eacb2b164a2be45978a5f243e2ab2971cecd15063d24569878925c62ac27a4cb2314f22aac52e8f4915ed487e04c921ea7a715ec23253d1800e4c2c9d5855aa79f21b456853c59d1e4f1458e4c518b3a31428a0c85f22814f2e9e593cd8d7a4ef29e5c0310016001c9858113276b008c221535b888e002c9da935b0d661b949e48037021e05c42ec8dc5094211029e4c30305824f1e13181b2a78b2cac3c38b2ea78729cc58b8b19154a44149ddcd0f1edd4d4e9a993baa7833a744478ac2a77f22dc45a936f0fb24dc29dec2c5057a1df29ddd38316654ee64368871154d4d0e9a18b1d10ca2ba29dbc2e915354ed60058441004613249d8d3b1276705c40b485d8a763001c08985daa75f00cc9d6c03508054eae09a8112a7534d4439387490e9a4d9c9d388631efe2b1455a8abd157e2ae45608455222a203a9d3ca8f150e2a2c54b8a93222a4e729d2d35115f6334c5934cdf96662cac6bc8b24888f111c66f8033000e24b408981352745315e1728c5697cf0ee45f353a390f2156a9d0c907273f27ac6f2539d951e2a1c4838a90a68b1c940d5885c888f002c22386b30dca4d1424c897ea73703ac076813b01154e663508700a72f2b9c2938af6a72b2b943508ae2a49b4934538534599be00d4019934508054e4e55a852715654d1622386e50d66337c019800b000e4d14089802312fd111e66f80350066002c003844707b2008c089934508054d5e364889b268f4d1c57053458cb6176266fc30317524d14181800b084a110c2648b5126ae337a9c8ca7d165a2ccc58f8afb164e2abc53084551b6607b404c8363249e277a66fc5d50caa192c31490c3125a0e644568303236606b466f538793c627bc9c7938c99bf1d0c9a88dc90e9e00d401983df0e4e101443d83570656023c9c39383116e28f44f189ef271a4e3c57c8b2b19be2c929c7cdc924f64e2a9c6cb1915e22c5c22a880ea7171b3c6d993899522070453b5387a6a22ccc57d8b27162a115493d8eb10b2244842bb5351a6a237fc57d53839106222c595537796321f8c58b534586062ea4181936b125a0e644569345084a4ddc314865509fa192c8619382a70b07b46bc53838e4e1d449b3938125130dd49445367a6ce2cba9c0cdc91d1e4d4c9bc937b1bfe417451e89e313de49ec3648b1926ff2bc44838b16a6fb0dd4195537b963e217c58a8b2d164e3ac42788de4a6f33a3c5988b2316522c6c57b935f1bfe1f8c42f8dc2a6ef002c2ea8499088509f658e8b2514f62ab454a82e304f94dd65998af90c6a2c4a9b9d371025e4d269a48af0a6e32c3431a8af287db29f458f8b27152e0fb4557536f96622bdc31a8b10a6db0b7c14d536b8d7221729b4c45515e94d769ae8afaa6cf2ccc57c8b2b16262c9488a8906a6cb2bdc9b1cb3116462ca49af87e312e14d865988b231af22ca2764cec914b54d7e22a8b22a6bb2cc45968b27221e2982107c20f03654d6e00584449bff21b46ff5359965e2ccc57c8b2b163a2ba4589878710ca1b2462391569b93372458c86a1162d4d5e0d3885ca6ab2c54575858b15f546de8db8afaa6a7220c4428b2ca36f2c548db8aeaa6a321cc6ff534f8d6646ca9a6cc470d914d2e3e98d44a69318d458553478be22c2a9a2c3031752196c18185d510ba1264892534390be21845705341a6824d0c527859315bd4d0e2c5858f14a94d065778adb0b32) (ReplayFast.packedGroup 6 0x231442e54cf95ea18d458754cd880a52360b8948ca9972ddc42e54c986060782a63c85b0d7a524aa62c03724ea129c3bf54c395f22a545568cdd14bd39ce32d88051ce552e632b8580a9070bdca415487a77a09843be8781094e2052a42c16d006d4fc65548789155523161d083950535101e1ec94850dae101c9de88c527e2526c1ff4efd95722a645338ac515022af455a8a4b03da18d42c88efca7e3002c9f88b52a87b517457d53ad8b9a1dec2828814a14b154465048c5880e521436b93bd0dca0f6426a85df118a2d4c3a4874d12fe1834932885d05c231e41ef83d705be0a6c1248a8315622b5c4449495214a3532462c5cd118a1dea86fc32b06660bec0434c7990ba3a7c86f4b53801212a45a94407a90a1b5c1ec8425287a101c20b843d297231e433f8171275931e63a6874927d218a436085df07be1924a4383ff0b1216a46c58727297a511445b8a3d148236644ea8c7915be2b9ca60cf93149d31e656a94bf1efe21a45318a8b18f2291aa5fcd17157151165628aeb288a2a5aa5ecad910da3db2a5dc609004d52860b88655185600dc1628724a9032bbc57a8af322662bda203d43d02e20f64a4286e50dae528430185570aa21834a5c873f290219ac9d4840706d650c2a40c65510ba119ca408584a973230ca1e549195d2149c57c543d87b25244a1e54b795662bac0008a84a96b2b9c56d8aeb15c637c622a8df0a9572b94a558aeaa9673534a58ca931abe2a42a57c58d19e952b6198832b06d2021aa55d10515c552a60a181450661101e0198406a94f0d9ca18543d87b2528430794850dae5234a4d885d1b2250f42ee539da73a2a4aa52cb2b15f22c944838b2ea94736442ee54a1a90a1b9436b83d909aa25faa4fc1b3001952761b49430a937286442e54998c6a47caa4bcd6b00194296852838aa92b0ee4541549380b60032223c4d508923ebc221860f0bba0024223548587b2522c3019495292605c49d683d909aa422ca4585510b0a52548929484880f00d420354959186524a9e8d3c527c2226c9e88a2ea9270f64a479491801210645a9548f87b213542214bb5a78a2ed25a9cb530bb9523601981691b8a1772a45c3d92913135422453ada75a19aaa43c585290b2174a40c34d07fd51fe3238d7e976b2784515889b20592d4e09c844782d2044a1ecc44707b22d4ca3f86d7277a2ed421e920b2902511a7d6d061079a0f3c1cb802709921e025dacfad16a60f64a308bb4a9074404198547f96a63eb4a3f83d8a90351dc006547f9f5e2ed21f6c3ed1661511e5c9800c9f5b111c1ec8b531cfb2e4c8a7800c976b2ed43bf83a50bb52d4e90583d916a61b5c9de84471f5a4ef473e53f182e23eb676880369cfb39f401b4b539f5a482c5a98402a45744949164b5387b2482c7d68b53006d3eb61ec82c51f5a14ee1628eef24550f6622383d90a764fc421e9415a7f64c2a9f8c44707b21b9429d9415288e1b5ca3093f128fb368c202547b9a1e4412a3ccb93281a1752a0ac035057a0adc6e291350bb600341cc810908765052a3bc03709fa44d2696c2fb1a59420653b8b2115ea420452d545ba72e149ca2d547596562ab45928f6f14f551ce44f85f115ca39345735471965a2ccc5758b31164e44cc58a546fa8de2ba44348a94a8df218c4308a84a8db161c2c085a9054d51ae54b9455220d51a619993ab0bb5442655e910914cd519e2928506a8cb517c575546395862ccc0008a949fff3ffc54b54618992106422054198b0650642c05439957a1f64560467996222c345878aa327ce29c229dd44707b21b5ca1c83ff080600d46e2853b115a176c09b9093022514eea1c844707fe0f6436b853b087a19e2a2cc07b00f20f5ca0ac29b004d14eea0a8629288e50e420182c107fe0f6437283df084a1c9c3a4873f0e9a516429d8ad726a22b1ca30935127d2360c45b945d147a149c631856f08aa2b42a30d45f0b1a517655a924b150d14ee9a893e917ae0dac17a808f28620cac02e83b30a762ba45998af9165e2c94293858d1acd14ee9a893e9158e2184a2e945f116e28f451d8c631456227c44e853b28c21e242c68af4a8c32bdc9af8578a8bf163457d545da6a221846c188b7147a28ec4d38c631456152c7e1889d272e516e3c48af49b072cb45988afb164e115429386a10fa2360aa2cc64911a9420622a9080a8af0bd48a58356a82b511ca1c9415080551565968789166150e64619438a8a7513ca28cae515b62a745718a4f243e2b9aa27cad315a2513656a944ba2662b32a24cac915a2241c56a5447806637149d95441a8822b0c5748a95288b21a47bf5441a882510c9258ab3157e2af456091331571510e5498a8f15162a448998a84a8832bac56288611efd50fe599886d164950f66e2943b806a0ff2a1cc3d90dae111ca1bc85d0bae175402c940ca7ef07549be43d987b2111c9fb930aa81b106400643d987b2482ca06930b275621e4657537b96664dec59854359076211c43886c9154950ce9678584a8630bd4197542f9efe509693d9424a3b7476c540542d8d9a508e58c8a7316163c7458d4c519076508c4378af114da2be457b8af515de29440088e8f1d56145c628542395f62c545308b3114fa4d6c28b8591184b30947da459f8b3e508aa15d4290bb1481e9038a8ea8534eac2ad542788aa370aa12cb1d10ce))) (q (q (ReplayFast.packedGroup 6 0xc1c0d7877d0f9e205415c829b004e01fc56b93b11d3a50f456c8ec1147a565455e9029149556569258a82ab23492c56c5437ab061cfc3a486d713fe50dc6a09590ab27147c01984f728555646372930b20f253dca8895430ab621fc1994d41aa4e41bc6a0543793fe1b5c37287492b0631e46e2803309fa13cca1b95910aaa21fc19755918ab6444404181870d2a2352a88c6d710b94e8e5928b2f14f62cac57c8ae927be2ab29b6c527290127fe46489ff0e7e3ebc221844509aa53dc9d151dda3ba2a025f3c79917cd27fe56b89ff11964db42128ab115a22b54a12872715062b3c34c87992a21546647486c8a6db3ebc22187510046135497183752af653dc196529585ea0daca18885d034e287290fce9f284142965888af7152616447a449ffab161b5c42e874d0e921b941ec88cd252a0f5c4ff90a50c1e155c932936d15aa55cc1eb8a19002e5644183805900ae1774314865d0cb6246c01b80e72a32487aac8c017000e06bc12f829b05be00c415c80bf0312231c0738629243d4db62e688c72a02201c3bb936c93ff562c36b87490e9a21741ec88cd252a1094393887913fd487e5688a9b1592293490f8ad293ff55cc2ad8ab115ae2b544ff8ad0ab1f201c01b49ffa92a27fcac6c863150527fe02e8acd05c228645418ac914d22a6c22a85170b220d7c4ff8310a52b35ac94a558bab061112ac4c5270b1636e2ac3cacd2b0b17c456b55838dae3284a3086e512fe008cabd885caa734ffc5618ab9157a2acc560953915694ffe7aa93ff15b55606a948ae2aa5f54bc57c557f965e17c45885529aa522c92abec33106560ddc043557b8bb641e46c855799d3a227aabbce9d2aeb55c444f5573a972386c28184669adf2c9457c8b2f1ade2c4aab8d495156155be9f094dd294955b60548036a9bb226ca6e8ad2aad719242ea5569911e3d92a75d4751a1e53aaab3cd0f169955565628b2d164e29f45578feb05d207b435095551215559617a8f792341558e2d69110aac32cac57a8b0f21462b92aafc5832abb1404233554d8f12208aa1bc2f9286d3ae675c954d157d556e56080011525556655f80011521555e02a800ca4234844549546ba8d62b12aaac9f12749554e5618ab90be22acaaa7c16f2a9d55466d78ab8aa9f059c2ec4feb9fd62baaa92d525116555366778ac0aa9704cc6c8554980fe156a837c4a720dd527e132949eaa8f18d455a54f5a9ea4eaaaa2c2f506ce0caaaa1c1371b215506253864b0ba9527e3be912f293d54fe5638ad7159a428c564536996423d9c9b4847caa7b175c2ed865b1b8954ee3e88f4c982b2bcc4d78a5884ff209c13f882087232b7c5778a8b182a2952154c391071a0aa412b55398a2e11548518bef08f93dd65518a9f0a2e3dd2a9bc9f1244154d64868aa69eeb3dd4553553381322952a98cae315b648d456f552daa5a2aca5c1cb831f8554be57785f115b554b61dc8a84aa571af4a7d55298be22c32a81cae12a062ba2a93c77b057e1e02a92d5250fb22aac7548ac0aa4b2af47548aa6aa471dfc01a826aaa43201c777551fa9f20032a8ecaf915d22a5460a8a5ea9eb00c440a94f4aa3700c440a51d1914a227c44491d0aa33201c12d877caa2f043400655158f32441aa89d3030d6a39d432e88bf0eb21df415d8036a823504401b55118d92543e4749106a82307ec1a9835b06da5042a86c1d50655542e3248580aa132a940978aaaaa0f2b44a82cacf15ae3b760978ad4988f311c76e550395ce04bc57154f1a80e4c2ca78855aaa0313fc6e251f18c9e47c2a7fd4072616156c32e93aaa9fb1614a7dc04f001953e635e82650ef9097e35e825f0f0153d6081810d29ea009a66dcad915922b349e08cda96c3161442e80b316c153de2ea94f10bb553d67e2800ca3d32be44868b249ba337448f454f386a600341008036a9e305ac9d554ef840e0d6aa76c6550cb2203401b9005001953a656183e115593b7676e83e129d13e860778a1f1f4203aa9adcb1f165a2ccc9ad88e91b6153ae5618b2516562ab43f18b4ca9d353a455d4edd9dba2a92a74cead157d3b765548edd1d55476e55d8abf23b61a6c36754e58bb21a540af942aa9a73ebc22184d50ba9523e0e08a94992b183464a53f98c06325241bc6bf036200dc0d687fd106e0b1a93ccacf080f36c456943d98e4e0f6426a8407291e106420d9279291a4fe4372843d0e921cfc3a68da3170e5394a698404a9cf539c3ec87d31641539e59187e3165153969d885df07be2dfc0139353021218242ee94710c5222dca6aca3d13de19e452089d5158e522e68b8ad4a7f3101ca479279291a106c20c83d92916180c30693f9170e23529fcc407291e106c1ec948b1b46499493c948d119610143a782b710ba53244624b87970e4fe2a47c40707b21354a7094d5291e1b5c372873f0e9a25fc93294d1290d538e1f78036a9ab0f6426a94e1080e523c36b86e50e9a25fc932948d29a2368ca6a84049fcb3f9494754d587b21354a4786d70dca25fca6a9264a9a30fd416f94d0a9930bdca6454e18e92110aa6fc2bd056e0a6aa6ec78915a93f1e1f782fd1f8d536e2ee81390c4d49e620d84190f024ef45a183a50bba05c493c54d98d922e3c4f08a311412208c5978db116512e1e1fa8b86a7f34fe42ee54d784c21e02a6ac6e50dae101ca69c2b729a3) (ReplayFast.packedGroup 6 0xe741cf957f119221ec46788d110ba544434b800d26d606b43118353228a195401b82c7059254ec41e8acd15a6222c5938b1f1662145c896553ba76235d4a9d8b27152e2c5458f8b310a2e219c896c7870fa244b4413553ba76235d4a7388b3147e35cc56a94f3104e1e1c28b8b0a9aeb2cb45878f671652539c6ba88b2a28b1c9c9d88425274e56bc568959b10ce4514427888b159a2bec59885912a75566e5788b1b163e4e3488a8b0aa28b566c57d8b1f166211548a2559ba9ce22cc51e89e313de4e344078eab0f0e566aad7cb21165a2bd45878b2929ce445462e557f992a2ff4a4f8fa90bb60e7408488372a2239fc221527da84a40b69a98dc92afe539c81688b3287e21b459095b9162d40b651e8a3b13c628ac9eb902c99bf4d4c66f420f9b46083a5fed49f192a0f645fe947924d60c0c93e4bfd9f524ff418183a9036306c442e49e993d20b8c1af8bfca49b4ec45878b15249a35e2a4fcc952b6a56bc5c985d50bae2dbc5d7810f052a129c00686bd293d56be1ec8c952b5e4ff41ec8c952b5e364cae3cb7510b956d664a83d91c3a56d4a2355c5902a1cfc7d755c3874e1e02adac3d9192a3874ada93fcab6f1e041d3885cab6b174c5ba83aaab5f430c2e989c49b27216c2e98d929c3b0c0c70e49c586062712abfcb1f165a56e4599538f964a4e3c58b556ba9ce22ca935c5d50bae1324935551d821e0ec2a79ccef0fa628da9e3c5010a0a1c928fec3030d7247f49e3522385c62aac6568a649a3b51bca528d1d2a3942065949223161d2fbe9ff908117de5582a47cd6f18aa5292a26c7490d823db4a268ac6a8034e543508b232b5e2c929c2c235058d388ea478a7a9c2355fc57349c584d20ec241bcc9507b20bdcadb883709aa155c93291011c46520a41bd5b7192a0bdcada88370aaa21fc7d7832f10ba44d40d3800c906f3254adb82f70ab601ecab195b70ab601ec8888c952b6a0bdc1ec8faf0886534c91889c5106e00324e2c65508ce53cc1538584906f109464a95b7231a56d4708911107b2156ca6986291f5e20dc86188d50e9e4d4c03d82f70e4e4d44ad58c13272256cc0d883a907662b3c56489c52b7229ec5929385155927165878a5b0b3a2c8452d8a77138a420241bc62920f2156c03d911105ee55cc32d885d29e600348c682f70e4e430c0d8883707524f549e283b32816217c02f89df171e318451893d7137a213ca008acca817502c58d4e11992a56dc17b85ab210601ec7089563a6d60032708d5b70b56420c03d83d9119a558c64a95b5084a3ebca6990792ad618a432595ab1826003400a918d05ee1c9c861803726a6098c1d483b306520c94469885d0ea24f549e281ad047a4de4164940b10be4fd4a738e10ab832b3cadfc78f15a556deadb8444ab7b2b342f88ae4ab7706d436655b99b6623a44de55b7992a56d617b9510ab670bdc42e55b196462b8c59095afaa523692ad0cad72a9f218456354f398260dacaa794f2ab17543ca73935326a252d445a8861147a27bca52550f9666218457553c7a78e00da9fcd0c300194dee3bd9527102932564c0937b192a22b49fc8de908854fe69bd8981192a21e445686470992562ca7b8caea6f727fc9fc95ad26f550d6ad08871286a2ab453f950f153156b63a188d4a85b28f451d8a3f13c628ac6b9942d036a0cac1d9889d10be508aad5d54f017156a642f8aceab4f568c56655a59d562b4aad1c63515914dee9fc958b130227fc9bd94e11f5e008c01284d5221216842ea85db20f23acc33580071a4e00d43f995a2a70350949e64ea1806a3a8277ed3511dfa336c5698ec10fc64dc29bdd3f92b1626044ff8faf0886008c01284d52b494dce9bd936726f24dcc9c055a5a21216842ea85db20f23a8c759866b000e548c69355a384d61dfa884d4f70ab53bf6a758a3d13c627bc8848ad31b663bf2ad0ceb92ab228f44f191db1d560004546559f840e0d4a9fcd58b0b56420c4c093f92b073ebca7b4be7963e2b145998b3114fa2a5c5f38aaea78753ec8284fc5947a3b0277ecaa507c24f0a4c0c9ff0d821b5c3a680171dfa560c30688ad087e217443c887b11a2191c2ad95970282014c0138981001a021407682ff1f8a023c56c87cf1562380c51e8965153647dc7b6959d83da29a2acccd9913de19e49b4880f19a25664acdd35f15ed56666cc8f7503da11545364d839b062baa77ec6d713fe560c77e93012b3153d66e88ac3164a2cbc53d8a95155a53a40f687d9169a0d7c6894f2fa4962a4c5478a63148e29fc0f687d906c60f846898b4c9be34ec4a1b8f2f15862c945978af929d237c47bf4f2fa76250f47978a6715722af45608a9908aa44540f687d90e093cbea1e924b1e5e53d24f5c83f1076218c5498a8f15162a446f289eb0dfd56663a486030e9a1cfca4d93b1150650dc558924b15ad542eac68ad6a86f50dc59954f59efe210441e943d24962a4c547922315153d2657b8a9314ba16547a45437958a53d454b4efda86e560c21f874d0e7e1d2437286d713fe1c9c77e950b2b3253ac5995599a7622b64aca8ab0ab2f53dc9858dc500664eaaa85c6d729354cb69e78ad8a05356347bf44f3806613cc9964efda0de119c77e85a12a16235277ed49b276240a42d785ab1dfa2a0c56b94f590c63dfa814d49b20de0f5c393855b29ea175c314885d00a6)) (q (ReplayFast.packedGroup 6 0x54f47598023089221e4a7f4be78cba54f400490cb119a106432b86290836002c21287270dca10f439f951127fe523c5f38c519b161c9c39f946f2a724ffca47944307724fdc623d3e128e62c3c9f094dd1c9a38425f3c30728d20ddca29437f9aea0b54314820f0832106c6c18417001600241ec837f006a00c4628931f0cd64da421287270892008cabd8be70e8e51d49f093ed26fe4d0c9d89357188e55aa5f3d3e127da4dfc012802326864f14393875103be4b8cabe8be72bba4f3410388470e4a1f3c45c8ad31d5a277c5c789f714621d8cabb93d70702554a9bfd3c5293e2cba9b4c4250e4e1b9439f874d26964d641b59564a6b351c49d894eb1d7228f451f89ef1ae619e45698ad51bca2b429a5c73f28e21d34a20946f271621244368b0d15c6165cad8531f98a20dfc20c931f27b94cfe6e495e4a63f314432486290e4e1cfc41b93e126375784816ca3d1c1727bc71c4c5188361064004843d1c1631425f3d425278a50d45f34e0b887a16aca78437fa7c218a4212872723e244b498d9339263e4d649a1927d0e8e4fb49ff8dc929ce4d44af09379205a54e4ad7935714760dfc1c089011c164faa93ec727263e002c0049529268610949ac93c527c211249f693ff24fa008c01293ef05ea0dac0ef94ad285a0ecc44e8a2f13c6269cab08cef1d562c6a99cc6550cb200da98fc00b0e9a1cfc105952922e24ea298dd1f108361064004843d18a149f6a1293c524fa50dc7bf945d2ab2556c9a58ab8a4fb211c78c86c9171e28c4a35886f156a441c543512d8a0a204a628c629084a1c9c2ed907929ee53c475990cb263e16bc43f802110ba31443a3937326ce0bd49f94c519d2231449c04ee38c9e00da6bad5e3041e10642ed810920f20b54314841b1b060f642128727123635d432d8657006e44b493e8ee30e8e4ffca47933926360bf4a085339ab66510a98dd33d27fe523c99c898914124cec171931b159a22149b4531ba7fe523c99c89ed1b924d0c9e2931b266e28bc4f189a70d924dfcab04ee3a4fa106c20b8425278a1c9c9ff8751002e202c392887910f62174103911305c20bdc5419449267250044d8884f1dc64cfaa24cae914f62c74589867314bd50069a1933727ef28bc4d3953ea4fb106c21287270e7e1d34a888da327fe4cf400b82e105ee523ca37887910f6444ca288bef17fa520444287890a4e4cdc4d9d401136544b620d8417087a10e442e8027073a575416988bf225938e6a248ad29aeb578c10784190bb6042416a86290836360c1ec8e3924fa35d49fb8747289a0bf4a3ac36f238151369a993ed26864f1456a8ad1293e04bcaf353f78c52106c9a984250e4e4fb49a193c526a6368c42e82f72bba2b3c79f95cb10e22e3c5568a31266d35d69a9841b00161c9c39f874d2a22368c3119471041a0e9c9d882c71e7e0b2451e8d7513de5134a3a4e398832176c08490790c52002c2128727006e141432a93f72bd64d0caef874708924dcc816802505ee38e2aefc629083241e401b85050caa176c08493f72bd6106c21287272bbd57ae20d874d1b4654a29fbc41b082e002c2128727087a10e46d180271cee4dcc3a882f722024fdaaf4caa30be22a72a4fcb2b15d22c74a4f8b12abcf2c649a38aa50fa647caa94c41b082e002c73b94711c024d4caf08a3d1482275439389ef0cf210949ff959916462b8ca948d16a6372ca49cb931b1635578e107841920f2192c01b841b1b060f6446693530c92176c08482d50c521094393927d2bc61d343a393c5268637249a888372ad628f4af2c9e313de1b249c655e3883241e43258037119a19242ed81090c52106c21287272bb2577aaf0d3512ad5577e9a186291b46380442e82f72bba3cfc56c55dda78a28f44f195db959e572eae58eab1521576620d800b0e4e1cfc21d8da30c464d4441b820d004e3cfca738259147a28fc16389ef1ae60b24a528ad51046575e3c48ad2a4fb106c20b84250e4e10f421c80272baa1d1c1698623225a0ecc880927cabab09643a8885d073a532414d95d385720ad439255cb9d563eac53b509d94ee2bd45488ae514b6149c2c68bf685ab083c20c82d50e920024ae58449004642728edcf4f1efe28f44f191daab9721e4ae555cda7c22b6477e8c132499572e10784190836360c16a874929e14e2e561943f1efd493656c93e11bfe572c56b42d5919e1d2416a820f0832232c20d8d8311a61d0c3a78629084a368c9a1837d158e56cc3938acf26a6372413e8ad1271649345c785f11462101a16ac20f0832176c0848439004e106c6d190791196360c3a78749082e109416a95cd15b10b567f2885d05aa09641ce94c9053557361be87430e9e1d2431487272b664e0e9dc93832b9957462c6859b14a1573e570859b14ad4fae5708af127d62c5aae6c27d2b974e1c51e8f4eab931f8c56955b58d362caa756cacf1d5a2b5aabfc8350d2932f654e8cbd149d54ee3c3949f8d361f4c83d4b79915a10e45bc5465856a0a6a9c2d101075149ae293890ca28b2a3454a95b9152144b612c9385053541be4f78c5c9b0741e48379527006d2ff65498b1115ee2b9c7088aab1356297241bd4651b05083e64a949f17fa20dc2ea85d728f249ac5d78dc5073e4dac14a803529a61b5c3a6820e906f2ff4a4f8c95106e0f6421287270c523ea489a85db20f2) (ReplayFast.packedGroup 6 0xccc11e942503ce22645898af9164a2c7443985911dc231546b74899959e2b4434c8899108a21cc8938af691331a648b989ed13c228ac36491d1113255d25dac4c5041e135486c908b251e32541ec88c70f9e20b430692650aae177c39392c7284a10947d791250bba56dc6d193c5267a476c5da8af9164a509c58e4bb5a84a22145da51db96322c84a138af4976b37245da8ea393da38e267dc1d5065d3256262820f09aa4364845928f0c063a8c306860f0bbe10943938cfb192a002420c841b0bba044c019937b1b924d4c9b39379224e476a67dc4c5041e135486c908b251e180c751860d24ca155c1ec84250e4e4b1c9b9926519f609845b250d9841e499426283d9087a325416a8111001a0c0ca884efd8a0e00da751c4c5041e13543a4908b251e1d3c8928faf0c06183493285570c1e15442ef83d9084a1c9c2ee90d926a649348e78ad91dfa304ca0e8ea2a49b005c1be8da3021e4c840c480e7258e49349c852c7a9060bdc1449384a49b2b3c564827d270e4e0c51786351b622c3a86cc7491f5e131410784d521164a3c89294e10c06183493287271686535c3e790d8a28b4d2456c50d9a6a2336c51e89ef15922b445678ee18d323172751d351284a4e2c74e957518da336a67dd26519f6216c35e93fb0a7d33eea6b85d122890b562ee82d50a7e0c14a064c9b8e7e1122628c87318a12fbe3a4844893670a2c3c044c597de26cc32c86550cae1924262820f0b9e173431484d50bbe0f64212872708921b0436b873f0e9a544401b937b002e33ec5bf8613175a246c9f48c9b1b1624a4a5e94452ad629044ea8e9727d63a8c4348a8b1f26291a751d4c115bd3a5e5738a9310d2556a64dcad927d2326a6c0d3b114f22c8c55581ed26c133ee3a6873f0e4e33ec9a58d8b26b133ee9a994710bbe1c9c17e8c9ba7625354ab54bef841e18344d986570c924e3a5c1cb2f10be2c6a4f9ca79165e2c6c5608a9314ba07041b28956936733ec46489b292e34e2458c4391a7fe0e4441f884112e254c443490d9151d25c64da89f11c710e469ff8727159225c45f78c9b10e62e0c047835910fe4b1c4398d2f13da27cc5f689d51af60e4264dcb0d15c6345c4d28cf497074ffc4b88bef170631445714b83970633d2628cd2f08aa36025f7cb0f16422d2c572497196522c8c9cb935f12e126ce10784d51936112410784d519f6233464d8627028a050c32e865b098a173431485df084a1c9c36b86e50e7e1d34a88897f0012002c01b95271d2e31449f093ff291e0b8499e830706660ddca288861290253745f7852713653a5e39393ff291e005c09f81430c52177c17b82fd28de3a5c43c80e717de51445fe936d1b49326e67d865b282619741ec88cd098a083c2e7862909aa177c2128727249a326c3a39513224a4f1401b885d10161c9415d8ea327c22b3c56b885f2b4a279c5c789d51462226c9c04ea3a78a0bdc1d694250766576c4f38b8f13aa28c445293809937131467d924d041e49942ab860f0aa2197432d83d9119a173c2e686290bbe109439393ef13fe0024005841b006e21743a8952105a63b841ba81d5294e0ccc74b891b0766326c9ea940b10be3a8a770d3e1278a37243149425060e2ed40fd89cf13da5294ab788bf145e28c416389e313fa09243648ee1161635ec58d53ef8a7e216ca6b853f060a0bf474b82f7284a18a421287270ea200dc12c83ad0766246c751837901d13a8e9e28dc927aa502ca8c88a499f7083c26a8cfb0c1a3a8c22453dda79a373e6e78a8510ca2a329c4d3891b713a8e1078cfb0c0e2dfc751841b1d42183426286290e4e1cfc9a893ad106e539c9ee93e9205a22ca9f5d4b71efe52fa9eec20f19f61834262873f0c521c9c3038b7f1d46106c75093ad106e4ffc3a6801726a2002430985cf07b2109429f8c1b05fa022c74b887910f603ac56890a52b3228f4af08cef109a56ba67dccfb271f131446a538196262be46bd8b2ea4fb2b3c8e9d1d31135476eacd8b169d47083c2e783d923b533ee67d820f09aa180c2244cfb898a083c2e6862909aa0f6436b873f0e9a33ec7518ea10ef6493422095eb24f9493610785cf07b210f493291db992a451616a8b750a7d33ee39f86d7098a083c2e6862909aa177c1ec87270c061824325864f08824dec01b883726a6578451e8a3b13de28aca528cfb2a9e55ba67dc74d2bb1131610785cf0b9a18a426a85df07b2109439387490e9e1d0ca70908b224a112400b80090aa2183c2ab92650c1a180c465924d0cb23f94776885d2a4e13148a29295016e246c67d5145a6a650949c5935b2aee476c517886d13c64e3a262d35306fa368c12c82f704fa0eb4a1283b3159e227cadc9145145e29dc554835f03821312926c20f0e92135422486030c1a49942ab94e100121d3c89287430b9e18a41ec84250e4e4e049ee924d252a3a5cae653dd8c52177c1be8da30a7e0bdca12938326b54e06107874909aa1124301860d24ca53843a186290e4e2d0c5b287cf04c24d4466d8a3d18c627bc5648acd20562b429b4c2bf05761c929abc2bb28c92eb61e68baca63f27546bd42d5860609741d8420f841e002420c841b06fe0b542ea50cb957244cc5594eada8922a526bac5af22212f9e2d5957e86ff22b42ed907910ba0e7486542d585aa083c20c841b1b0600246ba837f17ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x318c4f7892f1d562f7488f8cd105e210b47c052e780ba33aa19fc96b067d462e12c83a8a03f001c0434fe99a02387e182885c998b0b940dd94eb198a26da47cc88b1c3d23865bf85cd0b9e0c2e1e6826129ae216c1d74041911e1a6445a8a3d1476278c4d389ef12de1b3c2a3854522e6010442b852b11f20644470830b00de24947f44ccf85fe462a458c9e11456333c4584d1f83f600da5aecccf10a64572458d01f29591e4e3c988e905450e3e03b92e682af10cc34c8597297a17c47f787a5071e4d5c5178a2913c6269c4f7896d02ad0e3e2198699147a28ec4f189a713de25bc0abcbcf0a8a220c0e2852b0322064c8b988b109de0e3c0ab88f8855b10cc34c86390c76165ca5e85f11fde0ab43d28a2f13c6269c5ae42ad91061a641518d1f11e623fc3f594eb13da28ec8b982ad116953ae21989e117da2d72661c5470a8a01bc66154738f5a51ca9abc8830c7218ec80994ad11e64d5c45a54e1878e075417b832aa03f1e941dd8e3e91f3215c29681c50322064c8b988b10fd60e4c1c588f90242407a95bc00b0d764adaa6dc433158d536635d84a914294e0e9b68b6ea18712848615201860a4e0c9008036a9ab04242ee520985ee48240135473878e0b6413081d5053540ee3c788830d323dbc4f689e1145640ec6d994731b6210b42fd81b8a99f14fc9f554c982220c149c18c110762530632c94bf84ce00da773c6bd06063b9a8bdc3052705413e82787a522f552f63d1947322f723a48bd54bba4ca2dbaa5bc647115952b68098f32a93f0ef47994a178d76285aa47c1eb0fd645caa3ac60509b5457e25084da9a3f0f048af42878e4e109468f8286a31f0a248c75473886a1e8c364516f93c228ac8b7413382be04cc0c35385838245029bcc901145636c49c28bb6870b28ec1c29378a53b009494e546980f6157aa32d46528d151ae2138520a8d3076c5bf9060a8cb0a543d786af03a6191c250922ca8bb2ca45878f671041514e5608b4d1555513632785d6a89327f451f5443ab4e3d3aa20c5fb0bf223caa1bc6af09524e3c8a794358bba04e440f4381945624041c08e4ca85b029400653c385ea1bbc19786b10d664f0aa11c6e30f6243f2a0ec07d0665504635186fe89c7138c2758a0b13de203a5cfcc291456441c5ea8785173d502e9f592651f394e2604193888ecb0ee4172838a87030eec1de83810eca3ccaa01c2f51b161ac435986d927864bf2a00c6e1050d4fde7b293f391062b5a9f7d26512594fae93285d6a7bf12b489a53d1884600328e8d1d116a14e8e5f2940326e24414a675143860a450a9c8d18d03b62dfa9c7c4a908461dec281937a98df31bc45a5389a4ca157a64ac2f7022232545c953878bae1754084849d004d4e162ef84870ba94e0e0888b930a7e0eac2ee926526da05149c0c4cb0c4d4de65158e4c87b3284c1ec81dc9a4b1fd4692537387ce23fa9b6c60529754d9e8638586a6c3129c3f9877aa6b30efc44f53578fd623fa9a5c1db290549363059482a3b714fc93251d591fe253c16851d18946003286cc4a3006d429601291d4992b1774265910117df34fc1d782bd04d9131614a83dc87b30a541d6420f841e1354143873f098a326c30687430bbe0f64212872717de325498193e1214a20fc5c18ad7224e2b3a852cad727a2382e569869b159d3256143820f09aa326c301860d2b592fbe143820f09aa326c39f912510ba3ebc26285dd0886002c301860d24ca155c84587470e86177c1ec84250e4e56dc6d195d5258e53241ce83a7278a39dc4c0942505361f3c40482c926a64d6c5f7889b16562c7434d94d897df28bc51889e31ae6572ca114981806e043c2ee43918b02169c6c64287850e083c26a839108911a1e4328ac68b77541c56c4391992a23241078c950c0e0a1c3438981098a105c30984190bba473c2c384d517de1d34004811300620b7c005820b02be00cc5bf86e50dae177c1ec842526f609c414d83b30c8e022c9a893a7288a539ca88947f1e260b841c8835d06e216ec4348adf0c6a2b6a2ddcf7f296e2ad42dd8a4a992b1a1c4c08419050e131410784d5192a2334a6d4d6fa6ae082a64ac20f09aa131414386e50d0e260420c841717de32543a6800b00121b5c2ef87270bba04e48e78113004e00cc018937b041609c49f482df05360f5c5eb8ad929d62264a6e958b10c2347675f8ab2992b22f4a6d4c559d7e2b625daca6d15e62bd454f81ed27311a1e14384c5041e135434388cd28c22324a6d497f8a2e2b7a343c7490dca1b5c14384c5041e13541ec84250e4e1d344bf801728c2002420b8da30bba4ec409c810f004e535c34686870c0e062443c887b10ba51b488982e127fe4e9c56889ff15922b6464a8c55176a21a456f4c95909a222cad74bb5a7fe2ed462ad3b12b3218d451e8f3e976b2b7c5388b0f27be2a8a4ffd36f21491a1e09c80270c4e22f499086868d1b440417b957c8d0f4d4c311800b041a00242ef808b28de1a1c283803704b20b1c14883a905c227fc9d14687a8de005c2ef86870d1a039c4ff8ae91a3a163457c49ffa6a6537444cce0b145d20b653581ed15390a1e262820f09aa177c1ec84250e4e1544307855724ca18343018c95105a231c43d87cf21b2422c9478bb513fe002420c85dd0ea2473c08980330062057c40880e916ca005414582870512) (ReplayFast.packedGroup 6 0x2b228e9caf715ce228c588454f94f22aacaff854e97cf4d0c0cb872723c62f9c5598abb086654e25f3cacf06ea4d0c8e98be71c85474e57b8aef15b61e647f74be791124d0c5638be726863844588843323a630fc6f151e39562065c9a188311c874cf444493b723c52f9e566899b8be2162c8e98a2f13c6269c4728ceb036a0174a1848b196362c64585934715e2390c8ab419795a2232c56c8ad7032e232c3a4899b17ce377c56793c10e9e1d243938ab110da005ca1788311f422b2453484551d7e29342ca88b115360d8c5c68acc9f4302041bb85af1f41377e2d08dc29163115434c885f10da215c1748c65154618d46339535116226c219fcdf301320d8c19f89b89337234c6ef49539336254a3dfc433065a0cac02e81b50f7d3ac60d0800c9bbf377c75891f91599319e436845518cd47e656391fb159146de5388aef15be2a8c22a85272ca13ac63a4934310da065c465874f1b8621fc9e68db39d3e20c46d990c70bba175409c90a51cce0f6c0ef8be32459370eb2c858290630dac4184db9a09e1a64a5e886d0866165c15694eb179e36e423f89cf13da28ec4f188570cee523c45b8df90ce6053c0a94db39d3e47142c3946d142e257c2eb94fb0942429431381451d2127de9ab904c90633a7c17a929510ba414435d94fa832f2b4456b8831041e234c43c88cb0e921c9c0cb85590bbe2b6443689f724f228a45f28cd195a61f8c66d49f7a51e112c93c8a2f13de203c56949e590da2ad462e89f1147e55424c7c7e305ea4de44f68a3b19a244140f383df0855146692188e91d55065e3a488cb27922b1c9a18dc927c21d3c40b872713ca2b3c4368ad308661e3c3f18db30f22277c4f38b8f0896114c2278bd113ee263c518858119a22edc3b1923f0b1216a40cb8a711572146452a49e5a6864f846e193ff1b92279458f8af126ee4d2489d49e5a6a24d0c21989e51d622bd458795bd23f13ac69a1878f0fc64cfca138a2f2a5e36b24f2d1b713ca3ac26e1d3511b922b7c56d8ab315c22bacb2a86351b5e11fc51d88b1295504b65f6812d19e9331e5178e3e93432b3c569843327621e3c6d98dc313be1f8c5e88cc68a333ed498284b3134214625ffc009016d2f9e3018bff0b562f9cb07855aacbb20642ba81e713620d4c17089b6825b04b42a5565b8b4a309cb2cc581218e257aa55c56326a2372462e89ed13e2278451f88b5295610cc7585657a40e2a5a9bbd377163d595657287e315d5594e569890b976e2b3a42cc90b13e231722ffc2e90d32149c485885908f627c421a842d0dfe1c044bc845903e22e9c0268b44825b04b42ff5643ac861572b28c2e9200f401c910495f8baa257c2ee564f93de1c12b26d14f2a2e175a033c06f00cd592e411964993ee281a8f0c5f123c1591e3e181d10ddd59165bf88a703b61bbab21d3ab0bb959065638a831a362932b1fc4ff095930662af9389181a3064456563d95ea2d9c52d54a783b2529a6bfc00b0d6235fab1dcdfb115950ee019943aac7300cc00484a302261772b1bd0610bae374e14a8dd29297252c07f563595462a7453f8f91149158ce5bf88ab03aa55129e8c50309fe4f42408c0330062204273cc8051cf158c635094acac4b177c70895812b7a17543c4962499cb015467285dd0996175ab17c6af10ba2864b16d14f214a50d2b15d4350f663edcb14c28916c950d6254914f286a4adab13c1d71f6d58962438eb4ac473844a979581120e56f275ac6a11d6958863079265103e3edc144877cac3f129c50a5605903e5812b0ec4a71459586e22b8ba6ac33058c0b680ecabff4e5caff8aaaa65712849955607a80e581ab0bc90115a61d843e88ad4ac2b13642ea561387ee58468bd800ca6c31abc9b0560f82be4eaab06c13707b5582e26585dc8ecb22243b256098bae157c0b493aaac0f175c9d5855eac0b1abc9de877d21721bba89fd13f145d556e253955aa5230f1c948512385d20ee48914447888e501ab01c5330c6e2e8ab00ce6726c152b644994acabff0ba44db51db8b9e476aafed0a5192957ee2af8a1d065e073c93255bdab7a2caaafccb1715c249ac57855f7957a2ad49c9890cabeb2b8c7708adaabe74d9c2ee55f1a4f24d1cade8ac72bdf490c56655ed87ea3b9c006504ba92a412aaf5c2612bbd360e35d84a91b05579e58e8bcf15d157965ea8a82abc721746cec1111b3a450aaefc77d10b60ec29c4c0212711576e18d8e9aabb30dcc077823b0665575633b8accab9b029c0065277918649dc2ee443793e235cc3ee91730542208a033c067086d56e6a7b855e8cdf0b944478f431e3e249c50489a3104219bc7c855b18a4e3d0aad6c55b2b4a1562ad3d06d0ab55696836930aab3309848a1558b857606a41084f43911e3d0c78fc88f1e3d0a4614a8291047955fe2508b7aaadf01fc84155658f6e25ec16992410f0213fc40a4e5d8212397490450df83aa437aaa3d54715995026456940900fa2d52ab0c2f51f0a46947bc86550cb230aaaadca1529750e3e0888305071d55669229264aa7f5384932553d825e2c424e3c80d199e00322ffc01f138e17faa94c2690365548609d813d06595466573812f15d1544e57b812f15f14c167ca930511ad430e3d590c2a52309740e79290a70317740a19380a9ff0c0c1d754f1857a0eaaa56c2e5124d3e06293869913c6)) (q (ReplayFast.packedGroup 6 0x65c3a8804d284a1c9c0f98ab515de412c28b8a2f1462278c6b982871bca208457a87cf118e21e41fc83fb0aba00dc9d58c0e83e70dbc19a8799236e1c9c43981f31572145c2238d431dc1111e3e787d1118e2afc43c83f907f600dc22384a72c8507ce43987990d32084c444904b145e28c44f189ef086e239438182e5037624bc298853311b624dc0f98cd28e0728bc4f188e5036a28c46b989ef1b3221cc3cc86991516164428b8cd908aa120c1648703001e38625f3d06f009a50940cb8be7165e2c745998af90d3211544e089ed222a2784589828707092f9e83781970e4e46dc5f38b1b163e2bc49a48e11161636bc88a8a3d18c640aa8dbc603070a581c7d79078a0df01340cb935720dd448e43991eca19721cc564506f95ae2b3ca128ac715aa2ac43cc904b111228bc56488730d32149c49782e51505415e2eb85d5218e51b2829d14f0baa217486386bd257e0032751c35f18413a5e4368ad89d273a5c5984e43a60a2c7a096cb2f163a2be4721812c9c9b0b041084e43965e1f645994e1196361f6458f4d2f8b621a3c0744cfb8bba285402c811318a300cca8d414d829a2b3a5eec6bd12be161c8a385032a4527968e48a8c8dab13643e6453b8f32448a098cd6f0a760d6a026c04d0daa50044f2887b009a499436a940103b63edc9f08ddf0cce4e243a68131032e1c9c428807b001a1ac4b1c86ef08d61e1479b848715aa2b4c99e86a11d6a1f444fd8bb593de41bc5da46678d66199a428c1db25fa491437746d5809a065c72183750daa21444f2c8790ab121460cb804d0262390c1ba86d510a24f149f0867927124d5c932887916720054484800d2c7211ac4f2885b0846121c6e496171d452796484885d2a1a108414885dd042200c4089490985f23a4c42e81ad0521214674f837526ae4e2433c864300191b567d794d3041e175421c87cd0aae491233cd46905f601ec67d92648c87285cb1c846a89c7539c3e88b2c826301341b582f5026250043a6938908564a74932802721e251a42ac85af07b60cac0e99051001a1274ad5442b8db21b549e1413185ea0dac026819702624d5c42e84e30f8a340410793890a9e1afc0d681a717ae10aca1883fb010202e22a7c2f510ba58e42108bd912be304a271c2f51d3e3a6ca69887928421572098c1310f8a083c46a83858c0616ac2ac413185ea0dac74f88311d36534c006946900f649940ea9430809b2b5c0268131070a4d5c466874d032e1c9c0ad438187022b921c2c04d119a0e1225cc4550a4e07b419f438582621abcb168c7882b7056c569944b07032b7c9d08ada82b74ffc9f08ac115ee2ca4573939714f238449af8b1110e61a8443094dd145e269c63189ef125e428c4868bdd0e060bc4a35404d95ae0134a1b81310e9a065c393838115b24ec4a73815b117a112c1c28ad31a6227c451f84939c062ac20add3b129ce0e149f0815b21961e24a7383bd22662a8cab38678877b2a744bf8df482b70e1455f8a7715ca56f45878aa910c232a42cb8f6707c20ba45a681ed077a28f451f8a4112ca27bc6b989d506823bc438288271a2e19f40ad836308a60b2c0a94385965229e455593bb28a50e06098874d06d6500a026cad726a250dc9f081310e9a50040cb87270b6a01341c083852a1e55521c2d4ab26a22ac4a7383850cda575c2498af5176a343c27144939a5e2b4a1c2cac116522b9c35088610a9d0e069a893e128e24ffc9b194e7295653ac350878913ca46dc697913315b5013656c93e126a20e0462894e706d60134aa7866d09722ad456d8a6d15ea1a842718a3d147628fc1c289ef120235cc296852b101e07a475a878b11be114c4cb849289c722cc45a904709c60f9448444b986d6115425c8abf15664e4c350858d2386474c1ef885089731154321808f1a5e2b942c684b89a5f1a8448389ed13e228ac4808a3f1c9a415c3b144b995ca149c00c8575136226d46318bed1456263451e84b91fc238fca4f88b48c87190c569404da9ce0bd43c287a10f121e7c9e18abf14ee2b9457a81d328b611542c6801920a2023c2ba89b51372318c4f88a3d03d2317445a88550d4601348294c51a9ce0dac57b8b2915ce4e5c9af858d1a5e1a8443091d313da0f7c42889b687034d449f0947127fe4d8ca758643011e1e2435094e727c227941c0886115be351456d464397ae304c0f383df28f606521c0c78929ce4ffc1c08d5f1c1a28bc28b8c6313de384c57743818d42539c9ff952f2c4631444f689f10c860e0451f9104a9d74d44ad78af510a642029b1d3ff15ee4e5c9b79362a36b0be48da54b586ee16c403e8185262950de0988197286d52ae4308d1d296950de3579401286e31e2a13c6af0dde4e3c0e99496a7eb27bc6318adf15b618d481553cd8d5e362a098c13126af21e46e1533fa9f62872098c13115ad04b6293887308661634770942713da1e743cd812ca60b4d0c575843327e904c65678131119a2f9a8f1c19715a9474e609808f2cb9390e0cb87509c1b383444d4be7832e266e56a814d825e2b62098cad72686065c3938be727c24f144cd8ac1157e2ad4559939315762ae4aa987d1026221cc2c5889b0c6e28bc5198c6313aa15cc0a6867693372b3c0cb8be7278a37249f093430e4e57c451789e30d9606d4721836b05ea50c4195805d0766474c5638acd1336) (ReplayFast.packedGroup 6 0xdac1ba8377158e2ac456c89a19d7e17c45678a9b149a29a434c8599209e1cb40f694bd1de2258c4b489651456275451e901313ed01365668ad7134201340078ac711024d0c2f885a91b6526865688ad7009a4d449a18ac70be247e2026cad1134247b4026536395ae2b3c56393578be24c5e92c8ad29ba73af4196832f25c6374a8f6c00f110216a48f69056a60b334456c51ed85ea175c42e8ebd25fa0cb494a81d52c1945b62f88ac69d7b014409a808693434d0c2ef90a5248e2684422884926a250fc9d8900f191255d451789a715a221b45758b1514c23e4454b4c8986d64c124d0cad1159a01344d08dc297bb322456749a1809a429492385df2686162443e85a913422acc5618abb24b23fbc55f878517ba47b45404bdda56e3a7c00682fb065a2174a7d936717b9268602685a90bbe4d0c4d08db3959e47b454149a195b22b3c56b90a5248e013443e85a9260a4f0456385890bbe4d0c4d0821302ad2e86170885717420cb20abc699061216d439592591fde055c56987851d7a3a7c95b8a3d001a278c17d916d179d2686852924710fa16a498293431b661cac74889a10286021c225804f0b0d4c1617a832d0286021c00492bf016620342338bd7058200cc20151f995622b3c34c8ad927822a0c172894b15ad14b62da8ab1158e0d749a1942f06de2b3c34c852ca3db2b1c56b8e9d2aea28bc4d391b7949a01b465b494baaea28bc9f1892e8a5b2b649e08ad71d7e3744abb9495145e28a44ac892f17ca25b429691051ac222d41c5838d150657943f5801b1f7a252a792c6991e49437e8fc8ace809b2b1c56b8ad9159247ec567400f809a003c30688790ab6175c2ac8135041e2d54acb400f809a23240074f5f951a1e1c5484f2b801258fc2ee400f809a2344026800f26ae3862749c0b320a138663a4874d26a238647498f2b15c62a3c43491ec9e57511455893ff1efe3cac543886915b53cae420888f1ace18d45664e19a7fe1d243a694010e4e24dc6da8ad915a22ed6a7393e926a253ac3508bb5147a3cfc70195469b6b1ebca134937a80224da007c04d11a24d5c00747bf952e29f43398a60801f1efc00787271c321d3c5688dd11ada4ffc6da8abb163e2b845858af1154a223c1f091b69b6b4ec48378ad89adb2b045988b2315ce2c6c447869910ca3caa3dfc04d11a24d5c3df4c7180da29323dfcacf1c320dbc86f800f15a21efc9ff93510e4e1a648378ac5152e2bec7f58aeb162a0b9422a84330a2e35b46da93171ebe261c2ef93e9011e2f448a793a5143231c294ecadb15be4454afa51ed9efe2af286fce190e9e2b52795cb110b2e2cc457b936f26be410a678d09f0a89289e54b8a7d1fd6289a3dfc86710ca2a12007c04d0e4e23443df8f2b1c320dd486f93ff1f022af45718b27162e2c345538af3111e21949b883e10866145c2938c35147a29044d38d9918c627542a58485182a3fec33d805d001e33c27c0c2131ea53cae3df804d119e2b045918ae716363864432869921be3caa3dfc7bf15a13d4e8f693b1061223449ff8f8115762c7c9a48ae115e2223c7a94f81a7622b643ec929d156a3e0455c529d8fb21a649ff888f1c0628f44f795f50e0221946cc89e308662f3c7ba86c90506064417481c5125d47b64678ac115ce2c6c43286991e55437e1ba804d20ae370c308861316fe16a432390de9e57233c598888f15ce4ec4aff8af71362163493588d126dd1efe02688cf0e4e4d5c79587bf11a2138c6e493512b3656bc3c3906f15d641ec58a47bf9e5638649ab87bf159d46de2938c668f7f0134b1983750e4e46dc3df51bb8c6a46ea3dfc69911a24ffc17a8feb15d621943df91e38c8e472625085d4a36f23449a8906ea2b3457ca5b506f8fb22b245668f81a22a3b82795ce1926ae0dd402688cf16361a6402688cf15ce219417a8727272e2bdc2c687bf0c8e18442ea84a111a24d8a70cc04d119e1d420cbc297248a065c1954e1195ca2bd47fd8b0e9be32ac49a0935127d22b645678ac9158e29a45698a4d288621943c38f8114792f9e56c8acf15922a6c5348f3d1d7e18d40f69232926f1d341b5842b1b15070eac994e4832f014c043404d809a2b420adc3df22b1013656b804d038650040ad819717ce24da669ca9315164e749cf8a9097cf070c5f3804d2802056c357885d10f2303e2ac855d24ca014c7db81d1060d2f9e56b81c32802056c0cb804d088e24de9f08a8310c64d5c43c85590bbe07ce44c957482b707cc466815a921f0d7c1b28a4882b72b5c0cb81c302b601346e8946f0e9a2b545418ab107724d5c9ff8acd158e17c46a68a2f1466269c4ac89d50a2e19f40ba8a69121e293400b887b10f203bc02e8ceb06220d7c54f415b95ae065c0e1874d26ae1c9c0ad962f038507ce0f98ddf03861d34026819728de24dca1f9462926f01340e1874d032e2ac456c886d2b291c0e540905b152d07ce0e1874d280201340cb872703e60e149d48df1088f1abcb15949a83e74d440e1874d009a065ca379463032e01340e18a8315624d443a6959083874d5c56b8acf23c641bc5f381970ea20134a1281f3267a2b2455888891ba21e6434c91b70e4e412c5178a3113de24bc21b85310a663b8451789e311ca1c9c514896d0f9e1f44463887b07be1c0c3b281bb03863caa0f9d1e30f321a648378be7236e))) (q (q (ReplayFast.packedGroup 6 0xf8ea378ad1159a2b6443693e10be255dc5188a29146627f45f289d51fba3d3c569863b0d421f8c5418ab117ca3654a5683e30a562d144ca8c8f04a632ea810cad711962b1c810944f2c5e0132810c043009a003c4658ac728de22042d490570bbe41dc5588dd111125254aba8a2f146225646b98a8320422b3283bc00f0d5e58b442e8bc3034a0c1c02c80571822119c5f05021a67647e4188806d1d910cfe9a88ab315c62b6c5758a4f153a3474535882d013211548fb833f12ce214ca9b4f2b83a643fa783c7d90e5e4fd272bc4d50dd1334e6a68c3f19f109e613c8abe92972d3455142798c6a3d120f9c96319b9010e0218ad6814307cc4a540438142003c021827906d60bd44a2888119a3374c34485d684f32ac4007804d0142010c46688d32a9e4d445688ad5158e2b2454d8ad91e7a149c1748b4d147a28ec4f7902115a609e4534873103da01ca25ccad1158e2b2454d8a4d097229a2623c1d906ea43fc123824305ae0842021cab128de33449a8800f0142010c5648c471d3a2b4456a8ac715062b6479e852705ca492c1b788810d12115439791c310b22b4c34b9076928b16c48ad4043988e3344a378ab126a23a742da949515a22b545638ac915362a0c56c8f3d0a4e3afc7018ca9147a28ec2fd85f9145625bc72b910711e6247c4a2804299a323340504c4791a602824a5c6af0f52245637486eb28c2425a050c0a115ad09e6357943481432b4405088d504f202849a893ff009a003c63f891515722ad4562863519a22f6cafb4915801e013413c8c7f01424d4448a836b05ea22042d98ac7159a2b242f8886126a23a749ff800f188e1ac435991ed19a6227c4a5800c99a717c44308e9d145e3cac4d38ba1214633ac9718137084a01744288026988f149c2f893511d3a4ffc8a99304922b31fc9ff8ac710c2311c5778aa30a4e0ba448a4c7f8d5e1ea437486eb28c2076c0e9922c988f3a74a1385f110c23a7442d86af0d621acc9e19403113e00341bb894b876601d4196427981422354050894b009a003c13c494ba8de4ffc55c9553156a2b14abb8635145e318cafb4279a6a24ffc56382791599245658a8cd1161e408451d4279a8de17c4abb8a2917ca09e434b86af19a22cb47f594ad152d09e656485f12aee28a45f28a2f134e149c85184250dd21ea46688b2d2c622a5a0f9c6af0f521ba4375946103ae073491640a1809a003c13c88cb01420dac17a88810b66362c35793a523da4eaca4e832d03b65832050cab1159a2224026827911962b1c43085f12aea28bc4a580c101421a5c357948119a621cc29382e5125d028644488610be255d451989d5145e318c4d38a31066a4ffc00781f3159217c443090a3084a1ba43c2881f0236028422a8c7f24d50286293887310c2428c2f8888915264d7c172900924d6109c2ba91e10c6e0284352891483e7222443085f103e5252e02682791196252c563427995622b1c4658279159a03049ff8ac90be2222499e886115aa2a6c22a8b4b0a2e1cbc17486330c6e311c4e88a2f0cfa226c8098fe102f61e7c7834c478a4e269c63189ef125e33ac2ba86a30d4a00ec5d388db0e0a1f745a24279959a003c13c85b317d2232c5638ad51592293454d8a690a4e145c397875c84f32ac4563804d001e09e406088cb188e1abc9ff8acd1592222443085f12aea28bc4d38a3313aa28c485184250dd2207c08d8ad51af6115463fc5170e5e18cc31b867d18fe1f740a94c47a92a218444c8c4684f32b1c02688cb04f152ae0e98bc2a86b07642868bc30f6650d2a4fc6e928e35184a35d52721721e02a2dc58b284d50de17a8dd323db47b42eb54278be22b2454d8ad90a4e454c63b540390c229349a08ac90a4e2b4c54d8ad90d4218d465f53c394523cac5f282e919a22aba795ca2f14522f946688feb165a1a84497494bac5e5254a378889188e28bc51889a713fa5894541888905ca3cac5288a5b10e61a844a553a9a876231a6c8c6671b221abcb1694969b23199c00793a52786374c42d82fb1b22008c01081390f964ea42ea53c38bae177485284cb0c4e491c3e58143065a216c17d93a9a81a1ba29d2c0331022231c0b4948d0bae177485284cb0f9612b49d0c6b10dd1243e4878a68946b24bc1c6c6a115a509e6a4a8889071a0f7c4638279146a29349d090652b1d4e864308c47145e28c44d389fd15065894795ccf9159128d6007881102060434357962d103e003442e8973834a1baa13cc3df118e175c2ee84cb0c4e13fc09f82790d5e201c42e803702e6015c05d438d92e63744a4a8889071a03c4795497390c222244b98a35273f4cccaba4f2b90c222242eb85df2aea28bc4d38a83159235fe67c8a4c93371abc44485d70bba177c3b495750dd628bc0da89592bc909e62eb85dd099612b47958d7e809b2b5c5678ad1009a4e7c4cd404392ca0ba4702892f0716010c13c81f123ed266e466899aa73f234c026522582c2061a5fbc36517ed47e61b08a4c809b2b5c5678acd15a2013455851ed8bba42942659247244a189a026c699158e0134444914d15a9413e8658ad0809b232c0264bb795c22edc572404d809a16ea7dfcfbf14793a5e5898b0b161a54f458a4db3a29a214c6d349f796662be49ba95b08a5b5464570404d95a22b3474b8ad7009a27dc56385f10a5927de74e835d2686) (ReplayFast.packedGroup 6 0x2b349d88e2518aa2b1c82b85df1b8616245688acf0fb2380c52089d5147e35cc51e89ef1b32278c13985b510ca1a6439489c10866145c5e78d1708a61214413863b043601024e3d15b15a91e6e17a88312c66414a0c8cab115a206448ad80430226003c46890ff05e2389456a8c89159e373c4368f7f158e0dbc56686990fb2370c2c4907b0f0a1e6c66183df138d330e2878a828f371aec8a784a9256e21743098cfa8a1f1f6434c907b0f361e74394886d111e22d451e8a3b13c633145e74191a2b6010c089800f11a243fc1788dc31c4a2b546448acf1b9e16249d890571efe177c5bf821304e62b446e8888f0fb21a643948e03147a278c4d389ef125e38245638433179e1b240c8879b19860712178cad122b6010c08990ff1c4a2b540078c891ada447c178850f286e0bd441891e32811143e56a911f0fb24ffc9a88e03147a36644f7872f1e0e3d4c5678699086634647ba42f1a2b6010c08990ff1c4a2b540078c891ada143c178511f95662ae455a91bb157535b69a88d6d15a2324e6498dcf27fe1f648378ae126922a342938d67157621347a14d6d9ada2a4a644c6af0f5e1ba4337d4710dd50bc69a09351111e315417893bf15c62bcc9b88aa7147a149c6318c148a1f003c021811304f20dac17a88312c66175c2ea8ebd0942191c19642f1958e2b243ec8e03147a318c52682f115350e365668ac90c6a56c213cc6af0f5e51943754113822609e42d48dc284f3044c287804311a2456c87f800f04f20dc456c94e7071a32246e4866f222b2c5c5718b0d1646470c5904c8985ea3cac64481d920a202945dad0e51b1519be56a8acd1592445471c427995a219bc007804321fe456c468811304f22b641bb850f27fe32240ec8c8f176932262ea94610dda1bc442d87c121f919be021915b21fe234464482798086234487f8dd115b219bc5598a8110d209e2337cad1159243fc9a8915b15b2539c7018a3d1ba22b1c9f4852715a61a84982892e8227143c02190ff22b6188c9f481130cde175c2ea9057090e4d9c8e78055016a008409b90e5115a21743c282ff069a0d3c50c826f21b20b1c1648ad915aa539c5688ad31d6a1cbcb25466f80862344007866f1f7e0e361c68ab09f7f0dac78fc5b311010e36564804311a2389487f8ac71e3e0e345684f1fa6a2149c9f49443150628ec4348f1e9c4b43fc56c466f808623448ad90ff1c4a19bc5624e25959243fc8ad804311a24fa49a88c5515b24efc51e8ac71536318c4688a4d05e302647fd8acc8227143c08982f10bae175475e905706d60bd494a943110ba072c21086be85e3044c28782f106d60bd42eb85d510ba3af421086bf034e0cba178c04311a243fc8ad8ad905e219ba5f1cb1b10ca57fa337d34115722ad49c98ac114962a6455f86351c4a455a178d15b21fe4fa40218dc926a22b64a7388d12682380c51e8a3f18c62b545638ac90a4e2b3c1789371086f305455342f193de2704394886518c6149c22c8457125e0ba417782f114922aa446d911f0f0e10dc5a241138a1e010c8ad866f0bae17546938be30042473c08985870066459a337d0ff008623445678dcf1b92143c9f4915b26a24f7456c94e71f7e0dbc2eb85d51a4e2f8c01091cf022605a41aa82e104f22b543378abd8f0e2b4a13ccabd15722ad49c982788cdf4d4456c8ac715aa2b445668a4d15062b2439485270cdd2f8e5f188ad026e0f527dfcad91ba22ac45638fbf1c052f8e26687c88a1f010c468915b21fe003c5bf88ab114e4cec2878377286e500ca1381db17c61baaa13d427156150de1bb88ab16fe58cc17a888106560cb40e780d720a1509e56c94e726a237249f48e03147a2b1c6448b1715e62a9c432852705d224ba644cac71e222b646448ad49be321946754c898e5e3e045da450fa676010c4538b7f0c22003c28781db284d143e99d80431156456c87f850f19122ac456c94e715aa2b1c7018a3d197f278c2ffcacf21e62b4a287c8ab0c26177c46885ff141e2ac4a73934115aa143c5634a0f86d60bd442e832d1a02021a287d3511592380c52089d5147a27bc6318acd0a4e18d47fd8a0f0ade143c65f89af153532fe52c8a4914ae1ca4b0d91728bff23449a093511b922dfc13993e9163e2bec5758b27158a29845968b151fd62cc427187290f0e17fc55796331be117fe43285ff0c6e32fa99dd4370086229c5bf88d121fe003c99d81d729032b649facab1279e4fd2837c72920dd324e5798c9320de2bc26b6cac105ca35b2a1bd0ff00862344567915b15b2539c56a8dc9158e50d656691c315a53efe7df8ac8a84f1bac37886b10881500e2d48880a6774cec37553f5a60a3dfa9e1d3dd27962b6299dc6f10d623282982cac710d22a0a94ecae315d65954570872b25392f9e3948be6a3db2c6c5498a5d0ce629e23dfc7bf163d470e3c3907aa2b7233c02150ff9192010a83bcb191a1a29da713ce2715b5364656c93b129ce2ac47018a3d12ca3d1c54d404da1ca2172021c0432cb60134021887d1b8532ee56b83e387c62b1a647c7330e5e29e2026cab115a2003c0268043110216a46478cbb11aa31fc6c89437204300546238ad31d7e21b435087e3220a28f454d8a6913de1ccc68c4d9195b232ee6478043009a003c44085a911963642647c04d001e22042c485b5158e408446a80a115ae)) (q (ReplayFast.packedGroup 6 0x324c54188d5159e386413c8b2d1e9e28d451e4c9397c62324020862915922b1c5668ad715aa17c45a54be38d321a5c02088cb1d42379c54188cf158e2b3c3a48ac917c60dac17a91711e56494c1054be38d322b3c3a48697109a2b34a2d8ad6832b2b44558838d158e2f8c5648c93032a01047508de71506304c566808f0a4e4d44314858b0ae6318c51e956915b12f8e5668f81071a01045638c93032a2a0c6a793510c522f8c70c827927d22b5456c8f65147a27bc840cad317cf29a49108a9a97c73e041c68041158e324c0ca8629159e2f9c5f14f81871a2b1c64981951506353c7c0837500823a8470c81d91e56084411f90cd05ba0cac149885b0a193e061c68041158e324c0ca8a831a9e18a45f1872f1f012f8e9a88b31111e3d945f18a3a9a9f06549a880410c524f020cac8c90082197432d8c930c5242046a78af916262a5401b8b2f10e6149c2c583f9255a45c46098a7b03ce023c3988573136a27c40ca91d31655353e02086291926420456480410cba196c31488731506353c56651d3a79a20c26a7c36b0a4e218444485f10b1600dc1fc8c13011e15cc4d88ba197da28ac4db8d4f1741420656b933d27fe420456450df9a6a345a840c8611112149c84082e915462aacaf48b4a9927010446588cf1d42379c9a88a8319262b5c609917106d64d4444488611592149c9ff845523a61c9c395888121be16cc79580d704160764a4e4c938c52324c56b5155a2aa2c7a649c8611592149c4448ad91dee324c51e53c198aa4f0457c8b131666149c4478c66a78322244308ac9276e4f02a3bc2e912a626ba999c8892666226a649d3b7125d15069568830871b01041c68c930a822ac2a38c69910a621345788b1b0b1a359a2a0c8d10a81467658f87af1659150656886290c9a4d44563885510a620fc34b884d0c960c2434c86a1233a2b64ab48001159e28f43a68c630a8243fc57c4541a6a255a451d8a2b147a256418483b91a9a412c3c286e90dd651840da937b062a2ca457a85411acd4676567874928ed324e5688c9315613c863ec8f2099270e344688c92a10311546e04f218e5e478a649c041071a1934314830928de2b1c564852705ca4d4456b888923390e36020838d15a22ac45649471061220fc423947f1efe213442986a10d323c849ff8c930e9a32248408b2c99272c7c6498b1a9e432b1c3148f20a8ff51c43508699108e20fc46783091efe1d3c86f947781422b4a86fcb1d163e437c585547191922b1c3148ab115923c8656b8acd10a6211c41f884d0612162c2f89575130a28bc4d38c631e4215baa21c699159d0e361c68ad0a7a733e453050cb98da3aa2821ca61135e2aba1c6d0cb1562410c56393d310d22b6456a87d90719509e3e891c2a7a701049e993ed91922b5a821cab1008218a41728ac710d2232c56493ff15b211544479042a7cf233c56b53db8012002c18353d39562222417288630c522b1c56493c18a4e46764db89b121fd14c629884571b812096434919c8deb20a437a882480df21a403785f30a9113be43484ee83731cb40dc48f58fce23d2813cfe1204d41be436906ea68b22bc9a24f638b163d8a9dfd4ed0b013eb63d78faca4ff001c93f517590c245d288dc88d223531964398c649d27001c749442b8dae10aa60cd64518314b261fc92c8a55305c49544d79911635e2185c7b706153b863958ee0a4cf21b4933523d88c248f2910c7312441428e2c590a2a4371aeca6345a386e6168a2e4c5290b91138e40b84e28bfb0bc42fe4f078602486a60fc3351e0d13be2778c1e8fdb22343f649f790d227da9d1d4252bb91a4e9d58692980f21c4603537196f651fa797d3b91e5d409e4449026939716444e5485990e621628f0c86123c1397672e8026a40304449005361a77253d29a4c79b27454d169a893be99b722bc66d4f638a4e3d8a945c6b92515359e4378d669743210c5d04c678b22319a99dc8af2bc14cde9a993ec9d9b3b34a6e4b8787ee2e1a93fd27f022d4be6431933692830d944a0511b90de446a00cc86f00312d2e2cb8b4a98cb1164632447f90da11fa6fac88f1be93a4e1808e9288571ab4215407390e601ca1c8c46107214b8627f95c497df0bdc5f752cb82ce4f6a964c80b25914b1e35c9344a55300c4965528982864aa26bcc86d1af11e464328790a49f07b492745158b1614523aec7330eb9144e17b8512822721bc089512390ca448a3c9c8850f2549ae35796209dc321cc7704d1990ea3462933c72d291d3c164328f04a4c7009496352578aae565a91ec6b72941488643a93e6a14721848514bf78b362fda906c00b25f1478e4398c5c8b93221c2e451bb90ea48828b3c8612419456e005923c9d9f0b947674fe7840e3f9a2d6c5ad2add447e1b4956091f321b447c50ff8b1a49aa877c8072bd9138e37984e2a19f51dc5c94b5396a6453a62bc88918ad3fc617c92888bfb0a642fe4f758a524b82674c6b919d13d4e26c92569daf1acc76b4f478b22498a783c87124cd38964388f469bff081c7f14dc38d66591a6b6c60d0ab133ee28093d2805f1ab40174cc5873a550a661c8af2781271e0af954a8f3722bc6ff44858832433a178c29921dd086e3d78ff08323333c0fb83f9255d044e31a88f880871ea49b040419562010c87f8113001e23440c8827905e21e6c82b8b7f138e) (ReplayFast.packedGroup 6 0x16a3ddc4a91a824e3ca9393ad23890e0674d800c84c7098c4658263032a010c5ca87bb1cc23c7c35886b31ece4ffc1c090e52276439435982f725fa0cac02e807507660f1c5de8c950c524f549f88ec91cf22c42764c8610a4e17c467589a3135231846b9901d1d913d9e7b38ac6a2770ddc9aa8025214a44d45c984fd09593d9e78f86b31cc2065402182630f762e548728acd0b16076c99e819505ee044464a8bef0c520ecc194805b011e3f0c4d889b518c628ac4f889d1294a588c33a8861208a3d9a78fc1952b66010a6d4c0231e3d2ef65668bbd20de21842f88da9114941be59791fb16553c7e01087ca9cc3065402182630f760bdc1b583f32352304c78f86b10d664394a7d811124c639841d84f1f9b4606521c0cae315ce0e045744bbd96422c94451c88511451eee5ca8bbc84c706540218b9505ee4e44a66874920de44ec78f82630d66439408893550a7e1eec0ed90a5078e482ca6f90cea6ab0bdc64a81111d8e2fbc192805a84c70bdca8993550016074c5e2802329520f2408492091a7e098c2028033095a4eca9aad51326aa4fe2a89c02103b62f129fcd101004e04245f74f1fa27653343a48f1ea6ab1ee4a89513b958e53340ca8043233a1ee43a483771e564e448378b9526a64d44293913b164e2c545999355165a2abc2f886a1174227b49fc86f103b229f422a91baa27753340ca8043233a1ee43a483771e564e4483782f72a261a5c44085892a322b3489d8ad0aa372e8451d513b8c6a2b4c89d8a68974321845d0513b8fc61ccc89d55198e92076462380e12331544e37493f989924fe2837c749032a0dac44085b30e920dac7958da30d620bdca8981d920de4142a89c74906d63caca4e94f580ea0032a66c19500862e5446a53f9887613549fe53918086065493bc2f718b546761bb8c1a892f1abc3d884a12a4e4dec6a093ad092e177408893f8a2a31d341ba925298370bdc8809103065a076c03e8026972b0bdc1e588c922a246745ca88a70c22184c5bf93912afa440c088914310f6306c12c94cd0de12e561e5918d181a1f043e181092412306c2898263172a10128ced15107960bdc1b589371e560cac9c88c0d0212144a8a8c6af0f5e4e44853c6ef041e1baa021c04315911aae5bf826129ae521c290c5d10759019e39790a680872b44566819500ce14848ce946f158e2b5c541804311962ef456a87d115a5010e2c587cf10e6149c3608ad90c6a1fac44187e31e7a3cec56986af0f52010c51a8d250ef61df470c8037084a26c40a49151214615bc01c89a30df21aac1738926a33b1f3c46788c9233a2cc4a7386af0f5e49da8cec8c90f9e1b043e887d909c6467435792778ef61df4a30826104d22e02290cac700ce06542908a2f147a2a0c566886929ea2b5c2f88daf15b22ef456988cb1abe2b525dec6af2a122eac402961f094e2ef493b8782aa133f2483292f9006d53d6566858b10e6233c4648ad515b218d4459884d0e5e44eaa6ac53f04d9384e17e83528a432b1c0ca89a718c627bc7098520a8231ccc5344e13959a1cbc87f8ad50c6a2e9e4658ad88a432b34293852115b218d491a4521a8222b342c58a8310e6232456b85f119f240245268ba714d2115487f87050c6614825d3d4110b1621cc1bc845521fe384c382863303ce2e9c8d48a9aa82321cc22b94109d4f11547534e798f0a1e2458786af1f9239e4a7a506f814a43927ccc36f2352368c0f38f98946b1d2451a4067959e2b44a6a8ad500ce41bc56c55058be605e60bc8676aa070bf467651fb8fa2145c483872f1a85019e4648a8329aa019c8fd8ad680cf019c56b54f5806e0fdc97c406780ce2b3a877d4e517564be401b8fc9a1de0c140888fc8a5f3043c4e28daa80cf373ca6a8ac7032a2b4456a879900ce28bc97c8acd110a17c445283b315a653945d58e1d1b5600dc133914321dd36ae018865d29da584a033c7990d32278c4d388e51b562b24566858b0be2019c67554ed89522602877c80704ce43bc35d94eb89521e0aa72c65b20ca129c4028b510bba429436a83a50efd47ee74b8ad92a062b3c56891fb2a25537685286d4a9ab233c56b8ac911962b645638acf159a47ec56854c7860a0abc29f91bf00b546f617e8355237a0d6aa5ec35506b60dbc10554ad916e22cc1ef87cf1dcd528625394d52c01523e9a98aeb162a3fac5998aaf1d7617c417191dea8ff00c408785d70bba132c74090a50c4e0ebc0a1920122a212b4005826ca2a312a4134800c9f03544c5784f21aa122ab2296c52d15d519365588a8322a2234456880410c9a4d443148f811e421a844699569147a318ca3f948f21fe4f3457a548fa79a4e52a3fcf2111a601047c0864d26a22b1c564864d15ae31543149569147625bc5158a3d18c6259442a883f20aa1a94351883f15362b54a3f809d11ae237c81385f90bf623daa3fc8530af21bf48fb4f219f02010432693510c52234cab48a3d18c627bc79090ff15913c8656d8f2115cd516e3a6850ca2a32b444689150a78322244478b32a2a3234ca828f80a1373b745674f818082193456c4f0d911e0ba47864e198be22fb451591512145353e0ec8f2b1927091c12182b504212f8e5bf88ab03aa0cac123824305f20b4c1084a358d5e426a0cacad115620654350869910aa214c423883f109a0104314838d17c6)))) (q (q (q (ReplayFast.packedGroup 6 0x99c3c182c5131e0ea417e86f715b1263e14c83dc91c30a645d846f7a762225c91f8a2917ca4fda363c4d708910bce02182f315ad1aae17e900f06e23de432a92c485e70bcc42d8b6302221aac60883af29823672355c8ab16f6128489a42f385e62172290c2fd1b460dbc74d86bd001a203408880b307e2304422bcc2b06ad0bce1818305001a12a41798b55114e16fa179cd8311c2356a176c5a9201e02b46d18655228e1612131cac7159a0bb40218c5b060a0c0c56c8ad1110617c4131946f0d5e125c56a87d9001a12a4397851702b638343138785021230449bd42ed84c62b5a0adc6af1a82056c2ed4263892e1abc3d78b7b0d5622b2117c52129ad06e668988b483371b1c44f4195a13e3e420c7ce87231d056e084881e8087010c56440a383b24df2022c9a7125e151417682eb1eed010e563822f1196115c1318043045e233c9a180a3032a0bdc0228ad115ae4d4c9a885271b922b342c5819b06ee2b3c2f895bf23c2226c5178a2913c6269c5f290a31e0a33ac216803f02b629f4530806b0371056e0898ad2808b010c11788cf01464d4c9a8852708ae098c9a18dc9032a0bdc1be836b008a2c345938b252b02162c0ad4045a6a20dac37b8335008a2c545878b1314e21cb44c7916f0c5228ec47c4045a6a21bdc9a98dc90612162c70880450be2478444d8a2f134e428c675842d00ba00fc50e818f05e51bde585858b1a01115e11788cb158e2b44021822f119e028c22b837504c64d0c0ca82f7159a066e9a9933d0a4e37242c58d010dee2b5c2f88ba1113628ec51789e3134e33ac02e819b065d1bde2c58e1088af149c117874f00860dd44678263014637245f488cb0b124d449a98457161a2c9c592958102b72e844d88a3b1ff6056c61a44578086098c051822f119e0dd4465874f17d216249a88d011c22115c58a8b0f0fc6448a22bc19506fa010c13180a3045e233c9a18375066a232c3a78be90b1238449a88d0126a6149c6e48309008a17c45d0889b147628bc4f189a719d60174a18819b836a1b2c56c91750dee36ba022d35326a2149c59993751656503c7a28113147a28ec63189011ff615bc3b1804508ae066c1794e11a6a23404adf8ad69a034d4c2938dc916162c7c58e93770be2546c6d74bbd95a6357c51789ef17cd283e0d6885c91472c2c58e88a3163108be1178ac693930fcc66747f39646453459246238c462c6a117cacd0146098c11788c9278a2b3cac38ad10b164c5c8374623962e2c2c58e9133163108be051826326a2188c117819500860bdc1e589c90fe62b624e4c0070c262dfc0e7957c8fe7098c1178043032a0f2c566863501462b1c2c58acf000e4d446e482f7231a1e146fd957d036a068c88683df141e28f44f18c630fe508be9a880a304c608bc311d343278a3a5c296935315ae17c444d8a2917ca188a476c329075d188e56c863527ed08be9a880a304c6065402182f707963c7c68088ed045e0424abe918f03be443414b83df231a177c5638f0f0c462b3c56688651392287402e8ceb13462f945e88a0f164e2cc45968aaf244229f2507c6350d1927269a883770971188e13180a311da065402182f71e3e34041e5822f021255f48c7910d07be2b1c0ef8297231a173c2ef81b5021e1afc20f84210c460dac8289295141e0fbc047803700ba50dc28387270a124d4478789c926de2ef44329144977b4d4467589a313522e3c5de8b27163e2cb43c38bcc977b31845f294e71b2a38424e4c5271f8626c46318bed13a2152433a8865161523b605182631e3e1afc0ca804307964d446e482f726fa06d40ea8b7f231a4e1c3c286291d423a1c9ff8ad9221a539c1ef88bb269228f44ef8c632bf21fcc94e8ae68fe7149c432856f0d961cd49af468da9ce22ea117c2f717de0ebc0128021231e1a32051c195008639e411788cb014508be17b86bd04d23b2499387f3006e043c1d790c32201028e021819505ee3c7c1c085411d4239e40ca804305ee098c4678f1f045e20c41c09343014649d42a086290222101401b90cf0a7e0eac27b85df05e20b6c1d98839158e21ec9ff913b143a017456c8ceb110623b2051c5410c52044417b80a3055e05c483f93410766364c02e91350bbe410a2a0c1111b3a32542ee422f808639e40ca82f728e60e04088822f1d42099c2ee84a1241108be0ca804305ee098c73c88cf1e3e08bc1c0811106ea1d3c440858926a24d0c2a08405219e45ec1d585df0c520ecc56389c919264bf45de805d1ecd272634b832900b6023c2938fc3136244ec5d08883164e272458f513b964a272458e50efa7e622ca2a0c19500860bdc73c838102220dd43a78881014616ca117c6bb032a003411783ef0a8108be877927506ea1aec17b8037219e129c117937d25fa0bc4a7d877f072e304a117d0ef006e044425385dd09ee49d43a783750d760bdc89d9143065a1dbca7d8839045e2f5a89dd0ef006e044425385dd09ee433c93a874f05e2531441c8397045e45c2877c3f1015e304a821cac71ecf149c67589a3134e31845178ad72086220c44f40a380ea028c02d4ec98fea099c9934e799cf2065413188c921dd39e60ca80431e3e1aec35e8e5d11a939868c781df052a450a72ec3cb1cba56640064e5d96fe46343da8e5c8a5b14b45714c95894244025d8c7cd0daa2ec25dec07501b6) (ReplayFast.packedGroup 6 0x18a414381ef20de098c020862907da0a1c0e281ef002a3b142878e9f06ea21e45f18c93036a2b645678ac715a2219439583bd13be2f94367cef715610ef634c8bcd0d9e1e14212915883df0ef40f7468d8e9a0dd46a741c5850e0fb413180410c5207140f7c213159a2b549d88ad9158e3ae452089d5147e35cca738ad1149a1664a828ad30e5e145c3c580671af209fc1508e3a838b2b3413183bd0082084c1f693b10c52143c5f48ad9158e2b4456a872706121f6456788650d322ac454d8ef71d7e3c3483d8a3d22fe1e744f181ef038a2f3a1dec74d19110a1e13180411d8a0fb431480430b520de4a018e890e4e0a1c9f4868d29ce3f0c1de493796162c448798b0e877b2b845738ae515661e1c1de428784264ec428783091d3e24dc5938aeb162a2cc458f869910ca48cc4e889e31b320a1c8e5844b0b0a285cae652338a2e165c68b867b0bbe05d49198b55115201f4aec5233841e456249bcacd0e4e2ac45638ad115aa2a6c79e8acf1dee3afc2198517246637d434c8865147a07bc3ce8f0d13c60714367450f95b22b346e78ab1158e2b4456a8acf15063afc2cb850e87db23541f6804304c6010432c8655126e15f4a409209a53a2f5a49bc3ed04c652041b589370ea2220249bc36b126e220282dcadf151621a482d5145a23e02b41b88e9327350fb61b783ed0086098c02086590caa45142d4857d002a48243a6906e97f72fec94ecc2b1825482601b81fb232e0d628a2c36f07da3a24837505b9572416c58643ed84c6010c1f6914510621d449e183712805451602182630082196432a836f228a347e2be8d1f06ae0d6442d82ff0602100c15e82c529d600328a2c36f0086098c1f680410c524ce444081fb228a3a7c17a8bfb1d36507a8a2cdcf159e2b6456a8ab115a2223c43687270fb21a644598a3d13c627bc14386ff0896285c2c28b61069a4efa1f6c0410caa4f3435787af191221749bd940105fe17343778b81052a4182131c26307da45128f3cc8f16461cec53a51c1808657f482b5145959a2b1c5688ad515ae44ce8998ad2a2771ac40064e21854e439405b885d006205b4710512384da0eb288ac5dd23ce175a87ccdc922291a363468aeaa1a32b1ca1a8ad49e3f3c7c54e50c38baa141c3088524a0df2b647e18ac6a0872b446bc8ad29f87539c6e48f0e9dcb1e144548ee49eef0bf41f791c09ebf51ec40743ed87da2b1a78fcdc91e3e2aa21f6c26307da372434694e71e1d3c7e5528aa71546509c5554f0f95aa50d45674b959ebe2a4a346cdc9164e2c7c58a8b31284e2cb21f6c68d07da1acc358885b172a098c02185a9001a3c3c308861316fe32845bd8c0d228621e414486f09e1f04445c991350caa15f4256805b00460232743c1d70de11a361f686b30d62216c5ca826300860034088868d0c52195432c80371d0e3c1478f837b1e1e22027b3c2e3148d3c7e35886b3001a029c9874f0582221aac05983ef00b60eac0a0808c9d0f010c13183ed0d621acc00681110d1a195432c80370c522e543a68e8906ba0dbc1bc8f05226a43447434f0596fe22ac12c91429d0f44d46e286f1036a2b644a08a3d118a2a6c5d0c2e31505250637b8ad0918b2564b2046f791f22b4a346c5810b06339427d85dc87db2b1c021885d060a0c0c1708da3172a098c5d083ed0b520224462865903162ddc99c86f70c524ec41bf88790bbe2dfc2e786eb175a06d41ef868d152e2c9c5578a7d14c2323c4a0468d8d1a3c145208c8f13aa2c3468b8b22918b415c30888791ef6503422085dd082e51b21f6cba10086368c42e830506060b845ca826307da18a432a93391e3e184c5bf85cf181a2eb474382b7118a0dec0da88810e4e3c1454b8b27155e29f4530894183da2502743c04304c62e845ca8da310ba0c0c18283ed0c5219547438f1f90ba0c14181800d1b462e541bf8c0d0212176c6e28f7b1e1f1c9c56c8f0595363b265688a6915a607b46bc4e879742005c021885d060a0c0c5ca8da307da4ce431482e104c6177c308861316fe4dc42e7808b123609641d6931501ce0f7c1ae808f159a4ec4743868d15b13a1e51e8a4112ca275419d8d1715550dfe1bf88ad093a2dea1f6c00d0b02160c1f68417083a02ac7bd85d50bba184c719818910f64c525d0c04310ba0c146d18b950e9a2e842d4808916ee367482b8659031639e460683cf21f139e637488ad08762dea6cec61316fe30345d8c1d70dd52e863a6885d060a0c0c6d18e89001a0de404483ed0cb2062c05b8585082e1ba437bcc0d1152229c87c43ed8b02160c20e82f3854e1772131c04304c60bdc74f8c5b10ba3a6c72e800d299204442a08c110cb24b1401b8fcb04ce450c88083c709422ec43bf4263958e098c6e7837d00860bcc44b8e970be22e8437b86bb0d7a0034a64811118224b141f68e791b3a3a045c94e7982223044314865916c600dc1d982672285384614a81e49a8346cc0064d13852e0792680c581218e17525d0c2f3112e098c74b80430dee216c35d86bd0a4200340888c11228e2e842d48d010cb215f401b805b04ce4cbc0464d018086415c7408d9c9743044460885210be2373c2c086290cb200dc133914307662b645b1d3b1112e220c69d93f68def0bcc13180430dee532a3ddc2b904891bde44b8e9709521eec3c294dd229e176c31493390212)) (q (ReplayFast.packedGroup 6 0x13643e548eda4b60ea21f1cb1d165e1a6483d41c5a87e337a0abc0ad06e2115c7bc40a185ae07ec1224067838a010431480670086028446783e302ae26843a488ed17c62fec5684c95ab3a2a6a63fcd111d812fee5588ad90e9240824d0d3b12686005c56c8ad1134216a41bb8cc31d8229044ea8a3d134e2b5c5668ac70be2165c56795d5086605d497f854693432b1c6618ad715622b3454d8a4d14d20d8c4d048ed8e9231fa0abc3e300ce02844678043038a0104314874f17d217cc1ba8589002a353c56c8cc31d82055c51d86ab945657c456b4157958e00546a7934319864ec47608a3d13c63a7c64981d5036a1aac5688acd1d8228ec51582130be22ac456795790766055a355cb25163a1a6484343e380ce02844678043038a010432c86550c520dac1f186ab27d223b46e48bfb234206d4904857d11021c9c64a8ad1279221b47a74c95947a28ec4f18a2b2be2579a5fdc5a9223d23b617a836b0e923cac440857d20a11aae0218067038a010432a865923a60f8e3a78be90afa2fea050c1c5008218a403380a1119e0f8a2f9c74f03dd0f8ea378ad915ae330c5668ec1147628ac8b6957681430714020862900ce16d40508dcf07c61aac2f9938b2be2456456c45f38e9e0dbc2f988808d57233c03343e38086071402080672902196432a874f06de347c44040a1838a019c2da88cf01421aac0e2946f2716010c2da801711da2b641f18db520b523b62d491448d570dbc74485f38b1232ea050c749014111c6a7883ae84fb43946a042638d7612a499c87f51f99071656c8067119e11c42f98043038a09f41f682f710ba2b5c3558fe911da195432c9147016e16142c48ac715a2098c56648ed80863fa41f682f710ba0bcc47686bf034e21f46f048ed8842107c86446ab8a8218a45688a9b14d21ccc76445418d6647048724471808609f417b8067119e11c46928e9b0a82195432c8ad7158e2b445668acf001a00dc7f7927504ce1e148a18c950efd17ce02181c504fa0fb403388cf0b520ddc44087270e924d0c2f98ad727922b1c56793b115a22a6c534903b15a517ce17b8d251d3653d450e43ed85ee2174355836b1d2646840d3800d0d624a548c78ebd11d909f656c827d0be636e45668ac7038a019c5688a9b14d22b4c71087330e924eec1f64db98be609f403388cf1b462b1c0218ad1159a2b5c5698db50be2496456786b10d6600346dc8111016657ca2f9c27d038a010c2d486ab27622b4454d8a6915a62a0c3f186a105c61ccc1af81ed1a323b244fa862912d639042c1427d838a019c13e8ac7008611c446785f31d5b2b34710ca9b149a29a45678a8305c619ca2f9c04305fa3a6c69285f31b73196432a82fd006e3c1400645f380860bf474d90531d023882156cae914be3ab454a8b1d14f6215c5fb427d80ce233c02184711b9e07141be86ab04fa2b3456388830be22b445348acf15061cac0e08db884fb2ba458e843304f9071656c80670e9e233c0e280430be60ab417b837503de217483793531fd237840ea81cb27f21afc0118421083e021c19683b315ae4324314910522b328a45f28940a20b4d0c44f8e3f2b7a1e3c9a350c9a8da1772837c01505ee217474f8e9b20dd421e3958bce8a830bdc74d8e9f10ba1504006506f801a5324088854118221964615803705ae0912156c5f32762071415680669fe72b4c9218ace855b2b4456380430e9e07bc4678acd1b6a4d0c56b85f1055a28f44d38acf236e2a0a7e1d1b7159d38866928b772bc60032156c88315362b3c5418e590e5643248db82ad0f4a269c45b8c4d26e63fca692c303210d311e623836f05fa540c2c3936706aa07dc2ee83f118560444a0b45f395a217cc5664c4786de3ddc99c45f38086019c3a7836f110214840e28589119e4d8a131d357159d071656c8ad10086019c3a781ef119e07149d88015188e2b346da847104c60fb451e8a3b1482269c4ac8a2b13aa349431485f29b6b165c2ce8a4e8be727bc4d385f3159934961ae88cf28de415c2ef82f30b122b1c54d8ad7149a2a0c6d682e300da1e1468d8547036a10946ea43ed80ce010c23883ec85e716042c190c705e511c63578a350f52518469295b726721772131cacd00ce233c02181c504c63a242c4874f03de005462393b107da28f452089a713de275423890570c5217ce36795c90be51b3eac28ac688e34ec4ae485df0be618ec31c8ac7153629345698a831f221a84036926f0e021c1c23885468be719dc33a8ac7153629345698a830a163e440bb86a100da49bc2a3846d0e0d0fb637b862900ce233c0219057214a3a041f683df22f64394710885d0b0e4d9c181800d0bba105c08487c70dd10fb68828ad284c71d3c0f780150d5e28d43d48c5b28c23494181877b042208564178244838b0bf41b78da31eee1ac4359800d022202cc406805b07e24b1486786552701019e56c81c507da36d45668263008218a43678a3d147e29044f18d7313aa2b5456887d91af22ac475f8acf22fe1ca47d886990a2e019c68b8bcf04fe0a842f982151c7536d656c8ad51b6a2b42762c8210a2e2b326dac26307da071402086290d9e28f49fa89ef1d8a2354a008db521013b1646a8279210135e668e8ae1105a45fa5f1c3772805143e54d83bd9c4a2ac2143c8c5147907be1bc9402838b23541f682630082) (ReplayFast.packedGroup 6 0x2d8e900800c93cb289c58f49d795f22ba458e8a9514f6297c2938bf69133220c8be4837852e078a326d36d270d0e3604c8a4c830300c401a82bf225e0ec41d48241021213120adc00b1ef504b6021812d071a1932096c0430302193c32586290cda16d40ad85df0b9e181c9b68837006e4d0c296812d13ae22645b189e507660bdc238489985fa4b1429f48378086056c303936d030218242e6862917f611163578261103e1e020adc1810c524d4441b81810c52056c623804311a216d433693430a5a04b44eb89e50972149c0c1935127ee28f4631901d04fa0ddc2d882f70c9e3a6c22286830d0a2204889875104764df488183b322be1e1444c49d7964e2bec7f5945f16622c7c486912113ad27960c1852d26864d449fb84b9110628f429389e313ca0b8c497947115a1311e0c0862926a2311c41bc83718be4d4c5e64c5f91a2010a623c2fd008606043258e9b258a368c6c986bd27f92fee5fd8837964e2cc4397883697f74d4c98d4899a6a24fdc51e8a3b18c628ac71f8af915d243fc592415b808623440c086291132056c9a99351179a3fac9ae4bcda05a55aa5b8c6af1b45226602181810c5216c40ad854123ce20dc816894082b7316c692815b060a41d2412c3e316e21ba23f9c025099a2e022b6c88318dd12e67c08af285db0b8c412427d94b229740978a568303010c468866d0b6a06049a1852d025a09f40c384b884fb16d433693430a5a04b4692827d05da2e4a13ec00d0d7612a48a78605089228b450b93d108d5061e84d8ad08303010c0c3860504fa06042b68899080a00d46ae936d0bbe23449a7800d0d62217417b83a30fe617743a6946107c522662b683df0086234413e935326a24d3c6d186970d62003408885dd090e40b442c8b2715f62cc45968b3328aa3adc988890690b3539c45a456d8086061c9b685df04fa23448bd934f001a1ac442e82e105ee1fcc3a681d707c61bac21287850ada2bac7f5945f16622cb46d28b328adb51bc9a994e715a22b5456986a10ada2be457485270e5e21623f9cad923ce51bc56b8ad10d161154564468b95a22b545698cbb1abd128ea73902d1169061e5c98623269e51e42eb81090baa2e4c0c08043017e003435884a3093a4e1c42e851f07c60bdc3a68beb1c66005c0c385b110f603aa311d34f2276368a13ec04311a21abc13e860926da207ca6b9487269e12a4b08427da29e2e4c13e456d9132226a1f1c6ed052e1ba20c0c04311a2043c33685b503024d0c296812d07c63a3c25c88991b5a177c2eb44b9964e390c3958b1e892f043ca2643e3806600c402188d10f22125c1f186050c124db46928261001a450c90091010119125e02188d1176616d43368181268614b409685b1092e0bb62ef82ec892f058c01993b30ada1a52096cb25163a1cac09642ed8a5a2b2456c8ad5159e220c8fa4183955e3c84553412d825a2c920c0c04311a20bb49a881830302125c34583df0972043c019874d07c618149b681d70c451a2e087917b017605cc34585d6892f010c46882ed0306125c3c884410fe62ecc1ef935109712ece3c8810f22f6271400647f38f221abc3a68bc32c4e07349b694468f2300c401994ec8303010c176818326a206043c887f307be12e23f9c8d105da043c8bd80bb02e61a3c2eb4791821e00cc3a683e30d1e18149b68d5d03ae02ec0b986238bba523425686b10dd90f8e08785d6830300cc0188815021e125c1f1818102c6207caf58026830700cc02185b103060f8c2a080170c4658640b6837701ce4a240458b930c0a3572311c0430306043c468917b21ca16c42a080170bae177442e934f0c12518417b808b1ef621ec077454186f23a221f1c0330062205408786af092e147c34a860926da207c13094872bbd0bb608782fd07e214fc9b6944c8087019c465804300ce195c02082ed11920fb41f1854129ca3fa46e48f1f0c461fcc9e28bb30b5202dc3c88be097671fcca5c879188961e423f9c84510ea2b8c3f98b0c8f232b1c5688bcd0f223fbc5d94bcd96262cbca138b2a87c7010c0338657008223241f682ed20ae150401b83f51f92386c9e28dc91e3e188c3e782bf21f2435c43a872b0c4e132c864844b0dfe27b44f78a0b159a51749bc83e315d10fb60198b9d07ee4be440842ed8086019c32b80411192150417e92991b461f3c34b82ed07da14845e694e521a2188a5e6c657253244bc8a391a910fa52e2290c03328fd0bb602180670cae0104176801525321f3c46483f322f615049a1836f188e14846678f77016a00dc9e290f923a250642ef90a510f20b7412381b50c461cac5e68bfb171e2114518889b15d20f8c58946238c462b825fdc72b179a317c7cc45418086019c32b804111924d3c7829057214a408481d854120a636ac01b45418086019c32b80411192415c852903b134209b45fd90e50a823a048a1505398b641941d18c10a077232432b83f51f9245ec4d090e517f5408602180670cae0104782934f11921d340f782f3002a408481d8035042221f4957503b806e0fd470d912f057244e2810d34f006636ac9d24f05a69e232432b83f31b4645ec89d4e21951e2a5c54a91eb151936e61b081b89a3f008c01087cc838b2c9453d8aad03da071266fd65515c51efe55782e30f7d32ee6a3880e97f74d3c42e82f703ba1baca008b809343))) (q (q (ReplayFast.packedGroup 6 0x2e4c2ee84cb1aba44668528e798c4e09b40a291429abb14846898f770d721adc00681110bba13ec27f86ad1726132c2ef86b510b61a5c01a803305aa2dfc5bd91430512101495f89e50e8e1c3443d923712e30d5c052897115b12f3e4378ac892e34ffc4b88ac71e1e31c47ff49e58e460d441a381ff00b60cac4408ac700ba162464589e512e32b1c9f18c8b1b9e2b1c2a489a9171e3c3c7ff8fd3179e10cc0e095cb12e21e1c53c4d4189fe13ec674425d84ba0eba689c2d50a4200d4019947c8a433ddc29086b51cf244640888ce7ac163572290cd411eee46cc39f87470a42344c181800b1eee56cc5b191fd03ca00948528ce69a273ddc8d9873f0e8e14846a083031eee56cc5b1803723fa344c85d51b385aa14841818d411eee39468d08b63ab6651fa290cd411eee148439f8b630f8a4f1416a8d950e8e56cc0f091b3021e04441cc803718560034a6f8725270e112c96785df27fe2b3472890c8a3673ddcad982d50a422d8c6ca8d410bba175c26590a51d0212b47e3841d22fa317a5b1cf770e7e350416a8b6302220e94006914f29ba2d925b1cf770e7e350416a85dd0bae132c25494dd0c4e4ef40a18b628a43350416a8f77234244848a2810f2b6614842ee841d16ed44860879120a34341ec6158bc10e3d4486ad985d70bba3a0426584a90c4e00340a1830508e248026a0cf7722420b547bb90c31a81365616288129ab7222c3b094491b29350670f8d4110ba368c1d185d70bba184c6ad800d083a317c162917d85821c926adcd5b00193506006885d20a60e8c30985dd1ab610748a242d59eee0b543a188cf22f635041278c81218645f26a0c2d5119e45ec7bb8743049e46843fc871d08be3502451c8a315e146867bb874322fa002c1818ca3006e043c1d881a908ca1c825cdc0bb173545f6467917b1eee1d0c8be800d20a6457c20e89810bba1fec084871f0c4e0ad426c84d11071414e2ea85d7021e414c83d517da2f62ecc733800d021230028afc8cf214a3ddc3a187210e3a1fec897826d021e56cc88fce810759421e5878b2923962c625a4c45f169139e61278f769b0f2c3c57a8b2b2b7a526455444e595ca2c3c57a917516550b567bb8e7909ca45f416a917b29ba471412790871cea361a861c30326d5421e7bb84e505aa45ec1278e79238a45f4a6e8bb31b0f46cc852800d259e108c265862721ae4da413642d59eee13948be8e790c222dec16a84630b0e361c12790c285ab184416a86b5223d0b565bf8611045e368c42e8d5d06062ddc8af92cf05aa421c8a2517d9726175c127915f90ba368c18192cf28d913967bb84e510b61adc35c800d022245ec5c9853f16fd13962728e791eee457c861917b22fa117c0068b7726d545f673c90c3006a00cca6590d9238a108a861cf77006a00cc308844910ba0c0c1828b7727a2117c86c90c2a2bf1394a658035006643642ea515995d62a5c53e8a6117ee2c7a5d9cbb3217600da8a2c7210e3a0b0c40944e589ca235289dc74703fa1c8289cc803006d13967bb84e522431ad488c8611223f357412751199eee2e4c127509ba3da2c42843cb7f045e108c2e88bad18bf204c73b44e5a10e08bc42e8e7921360b846d1861116f6317c2724e519ca22b9c57591058fa62b927facff5162939467ff8c8b1ca22bdc53c8b1b1652070434d84332b11394672887d3144f2c7c34d8a269ca32c642198e51239513967008ac715922b645348a83159e2b5456985271116139287cc71f040606a4a8e8036a10f426c73c801717263ddc6d1885d0bae421c17b887902124c8443d808b01d63ab4563422f8c222dec5bf861316aa09841174bdf958e2b245668ad915062a6c526863517bd421e42e85d50bae421c5bb4e8386de3a0a84dcf7721361ad41278d5d0c222e4a84dcf770e8e39e484d861310ba0c0c182800d1ab643e45bf841d0ba21c745d68812a1f33ddc3a3898103fa434638f87cf21932b1c787cacf15a61a6c7874d5b96aa356a84dc7471726416c2ea85d7210f1074087907b8e4244bc38e505b88ca2ee40064e799eee1ab439f8e791b464d3c42e8305001a4b3c390871d2192456c0fe84ff0952204a73cce7911a9414e20e800c9cf33ddc39f86ad1cf2415c83780350d5a414c82d85d4a0df13fc27d871ca0b718445bd8da32231415e38f85030e4139e67bb873f20ae39e47bb873f0d5a18445bf8da310ba0f8c220941322b539e63568b930bae042460686eb0dd239e4a098eb10e41415e7bb873f20a71ab49068d9d172600349c387c31cf13dde02188cd00812dbe0e78036888b26b41aa41cf86de3dda096c0250c0a2dba020c043025a192402088bd11a6111417b885d083e010c324804105ee22f42d28d01218e1814304936d0bba4404088957d039e0032222c12d0086192402088d128de11142dd468b883e0032222d34f0c92234445e844b0b4a340486385df0c124db422285dd02220034872841707c61c9c56b868b15b140ee238914324313b7676e8ad0a043259466e8a829e43318c7904fef830e2b627f4ca3d1f33318c7c0cac71e432b2454d8a4d1e3f149c80e4f059b52263a75bc64f176532ee9b684ad197531261828c489c871f640dc4daba19a091a65dc39f0bb504b609688d30085317e17b8d3f07520424088918f2af9311e44188b718da38fa5fdc9ad0761) (ReplayFast.packedGroup 6 0x3ddc8618f770302387c16a808b0c5256cc6d1837f0062193c32c810f02e20034700822f102639e473b87270e8e1cfc225841d27fe41e42ef861116f63484124812515d6289c596422f845e307273cc1811b46022c16a837f0cb238043278f771c3e003401886291026451438f844b083a08249ff90791b3a177c3088b7b1a4209240928afb1fd62c547ac8b30824b4ffc73c884f11162bd467381250add39e69ff8f3f159e28f451d8d9918c624042e98ce70fa62eea673d08715c923865988735163d174e57b93970add0dfe7bb808b1c3e2384006803711a219ac967923d26d20dfc5d683ad16fe339c5bd437f9eee387c2e785d306fe108c64dc4d71935339e24e85da91c3234482f41819eee430c7bb95b305aa022c0c0873f1dc6339c4708037021e3f4c00684a920f253743bd820f0e1e285a673cee31eee060439f87470e4e56cca37808b0c524d4c9e287c5266e083c9bf8e790cb24aa46734e799eee1cfc16a808b0cd600dc73c8461299539e67bb82d5011618a49b491211892003421185d3075a0ec41d982fd113a39e48bec87115353b8e7bb81810e7e0b54045917d1dc6238685d880304ce1e0c2e984a911c240ea8bec08b0c923ddc0c0873f0e8e1c9cad986291b46339e7008acf158e2b646738f3ea24336548be510595ae39e444e41818302235282fc66b259e41ea7e9c16f02e2531a476cb770c4753541d841819eee56cc16a808b0c92193c83d91a11dc61a0c69781811892188c006885d082e0b847bd86ed036a23b27aac5b10a8123b631486811c023a242a0835d11d91a0e40182670f06312483a41819eee0b54045864f234241ecad9946f006e34bc624800d082e107475b818103c2368c3e293c526a6022c32486291c0239e456b889b27ae177c1d985db05360424013868309b50606045864f05aa00dc0e781809d6f0ae415a871e9cf328bc51489e317ca3cfc5758b31165a43cc58f4d2f85760afc38f418181161f147bb864f05aa00dc8d0907b2b6607f403282b9057e31240068417083a0604170867f0bb604241ce86491c0218a43408683110251d41ae8379004e0a6c0da88ed95b20a1c79f4181857e23b40c042d581163ddc01a93c70a02141438e874710ba368c8c9408b85aa234c7bb808b0d6a34bc5b1824e9a5f0b544688f7701161ad435686b90d6e00cc01a812d001a04448bd8b930bba0f7c20284ff09f639e439387470e1a48dc6974e798e460d1c344888081170b54469808a99bb2a345788aa519ba295a728cafb152e2abc66e8a6098bf317c5494d2f95b22b1c7e88ac926a62b6443788b5159e339e21993a2997b47d45674c5f95ce4e5c5d7cb1b14ba2fdc53c4605a20a2b9a045c259011504b623188bc81173ddc04582d5175e2344096873f0f8a083c5a494ca825b0b544688f77011656cc5d780350066415c83785d50bba18149b681111c660034096845f0846317c6d1820898bf10942ef81e728de4d4c0ff80bf1c02217467382e115ae005422481d70dd61e14149889b048e28bc1ae89a712ca317ca578ac898bf32f456d4bb395d64f4c57d4baf894e2004b0f936d0ba927f608791148117022c46982d4918b09843d6877c8c133f4456c408b81160966181823fa6d63dda096d2cf1179022e16a88d11eee04b45b1800d01161d1c39f95b303c21f149e293430e4e4d4c11f885d05fa2b5c12c810f074e00dc30485df26da0a6c1648ad5113628c46b98a2f13c62ecc4114609a70e175414d841d2ba509665b1800d0e8e1cfcad981e111a21f142ee85d7083a4db462f825929be0eb211fc2d511a23ddcad9812d0e7e4f149a187470e4e4d4c1d9885d073a2ebc2ee85df090e2b5c44f8a2f1462278c4fe8bb32ca5022e09682d511a23ddc8a295b316c64b3c0069053082e1074304936d130217740458031234239441f182d511a21f149e28f770e3e0ae49b682590bbe56cca379353047e0ea414d82e105fa06d40f0932119ce0054122835d15ae226c4628a2e99cf0de4697423f8062339a0c0c2b9030208fc1bc80149ca3096401895b3056a07f47bd87c503c20a6c673ccc510b92ece5b994db2b952dce7e98b1e825b3ddc861812c8a433bfc1e1412d9eee148439f82d511a204b49c18b7317662e4cacc803705e242ea5d9d139001a12a45164b738f22571a290c2d511a23ddc09693832b6600845b980310f223adc006920102da023482f852096e746848bd8bb3001a1ecc2548037100628b2290cf7705aa234409695b3270600842908e0128de09843c88eb7001a482c1ef95990bbe0ecc5b987cf15ae226456c452185fa14848d08bb3131e49b2290c3f11d6d0b567bb8521119e0b5435c86b5049e04445c98b630bba429401a84991cf12d8e0888ce717250b567bb85210e860b545b18ca31ca200cc82b8205080939467bb85210e862d8c18188cf1ca20b5273fce810bad344e0118e7e96c73ddc290874316c61fe4837871d0bba117c9fd4b638a42233c16a8f770e8646840b683f1021e344c9a983df2b662d8ca4685dd0bae0b8418285df001a107438e8c050f9e38045638d5d22862b247aa9120a2873804a378a97165a2c7c34d948ea24351bc45a8ac9159e28f451d8527125e1b0cada4d5d8e8620ac3744d13919e3ddc3a194a11eee44848d045219eee148401a8d130d6e1ae435a800d0222)) (q (ReplayFast.packedGroup 6 0x2ac428b8591130a177c2ac855b2212106403b807f24ae3ebc73f800c84b7096c16982c69cff207ca7c4b9f80ee157259cc5af222202041bb95590b5e0ddc59c820f1101032e32b8629119623244668f2122461abc00a8ad115aa2ac45268acd15922b5c54d85930e5e145c22a8edf136226d4631898d13a239fc23e84830cf629a421280cb0d1a2e7c541512395a22b545588a4d159a2b2456b8a9b159e1a6442f87990e5231f2890d1830ab915ae5178a2b18c615ac76f4f21919a23244658f20a23f0054346511995a61f4456851058f32383a87ccab11d9e2a0a874cfaf203a1dfa843d469001940767d786db0f053ffe1ba94e09fe72b445268ac914d239e454d4fd38db6083a76acad51daa2b4a7acc43d1ef621fc96e4f218cae18a49ea8ee395aa2b4c3c48ed595a22b348fd8ac88337218c0cd4c7d8b2611545ab8edf0fba1f6c4d88c63145627447f08c7c9d4f1f141074e819cf211544298df29cff164c3988ea689e313c44104e7988aa21cc0f68363013246448dd4d9f900643a26adc8012c39339e232907a99c32f0c7bd81dd004a110264dc1ff06de461c7034c49a0de107483d4c1d8e8e07fc1b78065001a1c845e0841d06b223b44af4a999eee326c10749e5a54a28724ebcad3159e3f4434d8d5a92e32ad455993931532407452548ed8d022202451c7850dd24f1216dc8030f0509667bb808d04b219741fb9303119a2324861810f07ee1974018862305ee175c73f90a52245096604688cb011a3ddc16d825905fa0fcc4b888a30012044467083ab0cb600dc46492a11f920dac47649718d7208148f791a910f61c7a451c08d04b20bf47bb88a319ce196c01b887b2541228e12c808d1eee25c432d80371016003410386b70e3d09660468f7705b6096431486570cb627943a3873f17fa275c0048305022200dc73084711f920ecc464887b11da0cbc02e8075158e4f144518ad7183a2b4a5fec00b006e11944058ed493af023412c8657017e3ddc4f28747002e1cfc32d862905b600dc7e4800d0d6e232443c887b2b664e6c5fe89d715a62b1c513cacf21e62e3c51895ee93cb023412c865b0cae3ddc51389e5001200dc40583f518920aec6aec4650e4530764de8f21145d289e35c8303006e2eac40590f893cb023446482db011a096432b80bf0cb63ddc01b880b07ea003474a86b7083a1c7c69795b303fa005c60e8a2713c9307688f85da944f04247198a271236307212cc2db1eee338412c90c319cd34eea90818899cf3ddc39f82db19c2093c16d8ce11eee023465d8ce7006d343634d91c299cf02347bb800d169223248e24ce19eee023465d800702222e4c01b85dd094e1264464911899770fd490a425984b225c2651c8851b4d307643e80e4944f0424719818901cd27962d98d9e92e302347bb824f0f7f003427b91a1242a00da27bc80908be1c7216dc8cd011b3ddc04581250d6e1ae435a808d021e05c41bf408d8f7e25c404688cf1eee1d0c09286b50d721adc42d808b05b61954127803707de4b9216dc66b1d42003428084f70a0a044486787230c4642940ff82db1f8e0bc441c49718f7e02344678f770e86049435a86b90d6e216c045824f02222dcc01a87fb1d4211c447689710e4630ac51349718afe15ec02d8325110123b66898e8127bd1efe469808d9eee0494045808d0e1a093c3df88ed0caa538c78348ed9eee049404689e5049e1efc0458ea1219e049442d8f770d6a1ab412785df0e8e1c3491b869710f625c23dfcf77011a04944f2824f02221ad435c885b01162dcc75084710f7e45f456c47bf87663ddc09286ad049e1c2c3a386b5011618a447683cb10f216140538bb715d62c543df8a96976f3f448644b73880a188a4f2cf77024a023438687470d5a1ad435b885b0116192c4f2824f022200dc2388111006e48dc46883ef1a26312429f8cba93cb022c3258f77024a216c1278111006e11c404586491c023ddc09286ad0d6a18a41d988d111db4d4c9a193c5220902367bb81250d5a1ad435c86b710b61a5c0458629176e23b42258501001a00dc33581110afe15ec238805b11020ecc02e832502820d74046815706f22b1c56c8c1d1b9e3cfc51e8f0f1ffe27945b94c1d909645f45758a9714fa343458f49e593c625646cc83112446339a476cbb71eee049435686b50d721adc42d8697011623b401a86550a0a00343918111219e188c2ef840503fe398446a88ab13c92ede7bb81250d6a1ae435b808b0c92192c23288ed91da30ac6ca872291db23b401b8723001a289e15d8c4891db44b415f8c4900190dfe01888ec85ab328c01b42af910634ec459422f9fd64562092c08b1eee04943a188cf030208bc0058303194600dc327810f02e20abc4e295b31d02344c670422f9eee022c09287430302233cad9822f0fde1034462844b2652042416a864f0cb23f4c00684a90ef64ffc3c28ad906fe2b1a341c89b15ad0dfe56b8acd22ea2b2216ad1a10d0600da117cf77024a56cc467808b045e00c4327810f1fa6003416a841d20f24294740826d1a410b567bb808b024a08bc08781710cb24aa470088cf0e8656cc32781810c521c748af87cf0bb6121c7d48d5d228643bc51d8a2b12022b5c5db8ff3159908be3a18181234208bc00680371a5e3122117c74303020024469905e83031404282871c824b) (q (ReplayFast.packedGroup 6 0x5412d854f019623341f680cb218604c4a0588c90e1a23243e2802103c211f495394d088fb32ec463880908fa00da2a7c0cb197623343a388c911964abc0fc870d001a153c35b84f70c1e414a386c009060a0444b0980bd1726154c02d454f801a1adc3df83f708fb043c5cd425b85a6032c80d8f831102096c1f6d5b305e7287c127425b8ab2177c6b680cb0de64b74182885d15aa2b5c34b8f6d15a62a0c12d8a6885a7032c37985af1672406c7c188811ada15642ef8ad715aa3db4138cad3150629a434d825b910a3682098c0cb0e1204c435a87ff2126368c00684a9142a232c93288c9187a56e2098c0cb0e1204c41b8836f06d6096c35690931eb2003212dc1310196096c7d7827105a6196ca0982f30c160d0e43e910885e744945c4880b20e50b4e60794d30d6e21741a1887b0e4109c67d780cb0e12368c35b91250c164ff212dc36b06de0dc412d887d01961c240f08d6d0ab2157496e860b20da0c0402782710cb6197401b83f929dd09c60049115006a232c13882df0f8a516212dc36b06e20fcc17e887d1ada156496e91db22f504c606587090262005412d86ad0e7e363c849800d087a3dec17983ec84b7032c098825b05a63ebc92b847d0aa24c2c2ea907916a226b443c941320f6230c798447da03622046578ea685a7032c098825b002a0b4c23e865b0cba21e446188bf006e081c817959e88fb032c384928d10f2232446587c50c860b7c23e9389143e153c006447d87ae19e4a0542d3819622042ae847d05a6196c32e8e9924124b72098c0cb0b5e244c098470985fe4daa33cc2712809111e22391d68c8707fc957447d81962204664855d05a64b7417a854f2ac50b4e1809093009e1c341ab425b87e6368c17e86b906aa4a844d686228263233406585af1672406c44088c90f8a083c2ac855d00ee04c412d86290cb6197445f82d284b74a3412d88c707f6475c01b8447a1b23504006425ba51a202438892d3006d04c606583f31b460bf48ed8709118d032e0988657251e16840658ddf07e6368c20f9572844326b41ad419185fa476a098c8c915ae04c40658b570d5e424c8448191117e3a3400641918d5e217406588c908fa111c21e8a188263032c5ab9089119211f40c8835d06de21f41b581e107ae088432d865d117e286c88492650c16288442d86bb224a00342ae803700ba013c098878521f1088646480cb06d65094844836f03c2232c8f3887d04b611f4466822129a630f48a787cf0bbe27cc5588acd1ed22b3c4449495220908863ae88c9019611f41eb88cb0aba4b7483690930bba1dcc3b68779118e0a6c1fc82de83232d5c12d80cb2112232423e88cb13d622042c481910c52196c46188bf05e611ac41882211f5e154461e85db001a26b4180905084430f5ca1281e1142e0034180905106a6023c027855f24ca35bc3c282210a4b412c5584221945e318c5688ac910e611542bb41919196032c4648b5708fa096c4f588812112233411081911062502c01280210a4a190c2348e73001a0c04849905112be02bc3b9803707030fe446341919196032c464847d04b627ac44082212112064417a867907010886a698551229d064606588cb119211f412d89eb002a0644466940b004a0084292864308d239cc5ec8d271432088400649eb8ea20bcc007425b9192032c23e88cb0b5e0dc44408751001e196c32e88c3117e286c01b910903f6096c932447d87e654221f6d40b03ae091c14986f0871f0bfc5d442f38cb61974461803703f60d641a983011d31032e4648ad7019611f432b88c911960fb4707928f0896168446682f31a02431c59c838f0bbe31f42a090e523ce2e1c70d87cf13d62b545668e6915a531f69478bc7181e498406a8c7d0e4e500a707cfc91a4a14ec01b4c7da84a4f145688ad5159a2b4c28b88850fa23832607c41729a52d5e46588cd1dc5261e2d7854091cb01742ef855a8c67278c472405f93c228ac02f85df1b6111f606588cb119223347718d252a12230c460847d175514ee32d880508fb129caad85dd0d764fea0dbc18902764972065c0cb1bbe18cc065800f0b5e22041bc88cd1196232459c8a8315ae218c1ae8dd10a76479c5688ad515622b345648a9b14d2525422a85910a2e3b8c357885d181e109423e8989130e28ac6148bd1249e40641878311237600ec0db86a311ad14ee8ee8ad515a22a6c567853b14d118ce0658ddf0c65266e3cc8aa492e71cdc8934633919218cc56b475da7d64994ad346338196003c46588cd002a2b4456a8ab1159a2a6c44482e90e5e145c3198acf0eba1a348978a83292a231c43191f90f9e383c3c48ad30d5e4194403899b10ba25cc01b475d95362b245268ad114d23fcc429875c8c67232c56a8ad10e5e2ac454d82e9159223345668a4d002a032c34c885f0f323fcc63e8b570c6e18cc3e787dd11fe231c80c83df1e424084517512fa87644bc0b493eb03ae457c35787b30dd5457e0b4948d222a1ac41f1512fa8760ff46158e7f056e21f412081d727d64994a1449738d5e040c086881f12e60c1a891c00900160c1c74d4d27918e003c3dd906509fe177469391d68f7700dc89787ba9e43003c1ba8e7f006205a495793eb1212084273fd43b07fa30ac8cb40cb9196232446686290cae196c32e88bf019616bc59c82d395ae2b545668ac91506) (ReplayFast.packedGroup 6 0x107488a4f31902205a44634f218d5a2172771c7891d9d1eb6595869b163915965488a931c9e2a5228ec5dd27d614743d682d91071116622c85649d671abc1f14ea79f3a175a751caef1dc22c2a298c6a30a6139ce7d784430efe133c7394e8d83ce1b4a739c2b3107139a61b483549c37386c59047d18a2e1f444104e2385b207541234e1b95ea3b8458c4e0f802e0392031d04b00c62f526efc6b303a21baa6b7cc0d004e22b414a86ea9abb0dcc9294d27ac922082223c657006a118c4f592bf088d32ee086911498fb1ab48378dc50dd236a44124c0f918e27ac60786b72341303e46383fd13d60b046ae4b89918e2e241fc81ff006e13ec3914b8987fa27ac4c04b41849e2d040064b638dc2083a510d27915ad260640587bf83fa1c7c3df8722910b1adc5a480368acf1ab429dc43d269e571a1f6c6b709ed0d36306855e84b743e456b4131a6161562065c0cb0de604c432b8bc7251e118c23088c91196096c1a186b50ffe2e1498190e108020d3461591a100ca2b5c56a8ab115363db45348ea315050d0e4af84ad222a008c8e7425b8196195c947846108c6430c12d81f396c60032098c0cb026207cc35a87ff04b60fb432d865d068600dca0993691e7240743be43ed8ffe1ad498189eb16a611943ac871d258e0b0473b434383e6096c0658b850ffe1ad432d865d14422ff42af94f700a641d212dc0cb170a34947e483050a7600345c494ec83e704c4065825b03e61ab439f885d06860fb421e847d13d64454a098ce700b21c84018905b232511f632d865d19cd0fb61f186ed24ca0c640d2855f00a60c1a1a1c0cb0d5a217439f90c3119256cc182800d087a0f8c37686e91ef6499411889870abe40346d4808483e7232c23e81f304b604c4065887b0686303ca69800900161adc42e915b06ea0c1a1a1c25b03e611f47d780cb0cb61974a0983ed068511f646581f31f5e096c065887b08fa32eca6986b709ee260223ec25b03e621ec06590c31f5e196c32e941307da44d4953907a87db182c30691250f8a083c83d41f3919607cc12d81310196159c6b685590aba1f1493283ed16720de403b83d708fa4dac0d781a505360b7c01a803117f90fb62b3855d03e6096c09880cb07da27ac44292dd20da002488a488586361dce03d875d90ba4dac95343ed8ace15642ef8d6d070a18a43b9427183fa1c8a0f9c8cb04b6159c6b685590bbe07cc59c837915ae2b541388ace83e70fb42b3855d1ada4f1412d813101961d741ba92dd284a0c148bd885d07be2b5c56a8ac915362b3c5698a4d15061cd402f81f28ebb0decad9870d80f6093a2b3c87d04b50fb61c2825b026221f46b685590aba01741f68b3906f2322ca1285cf0bbe4f1432e865b0c52096c1ae80cb10f6230c8ed803710b60b8469783ad0766159c56688a5165e2be45958b1d152a388c6bd869b1f12273a2b3ca2f12b20c4454143ed8ab2173c932855d07da0dd496e88c3060a476a1f6c37b06360f1c2388b8885a70bdca4183c705120eba12dc0cb04b60b4c356873f122610f442e85512616016400681ab20ae504c39042d384b6032c46581311f5e159c2d785510aaa41e416985d50cb6504c46583ed17fa18a42c488c910f222fc9e2907b0e46216c0f38a1d284a1c32169c25b1f5e032c46585670aa2430ca3c8b5128260b4a2b3c88111923a9a169c0cb21863ebc2a891351712202c00688791d29096e06588cb04b60b4c356873f07c61ba493288c90abe1f2c26694f685a7096c06588cb119a04c416980150eba27ac2b387471f0622144648031278a2b549578b570f9e1c5c42e8ad718fa177c2af85d720da0c8412382c9159e1cd44118a0926f22b4a63ed279146235cc5cdcacd159e2e1e39a8cd496af231c0b491150bba1db620e8e948acf232c169825b119a04c4645876d1ada15649e28ad50bbe2b3456485910acd286e01888c702d244542ee800b0d6e107473b476d9196322c3ae825b119a1db4b0488c711921f3c9e28ad515ae2b345678ad30a2e4de4820476d84b6232c2c48c8b02620b4c46685df0c1a4f1456a85678eda4f845588acd15922b5c54d8acf15a62934534887724f20ba434d885f0a2e00448ef8a2f0ace262a4f9c4650e3922160658131110a27ae40493a8910b00dc4059215058221e439191a10f7f1adc232475d8c5223343ae8d6d0ab2177c3b9cad50edb2b5c93c8a33159a4c7c564475d81960b4c32d865d07da2ff4314825b119a1d749c48a1f1d66003446480cb026221e49e286b720f6312422585db0bbe2b545668ac915ae2a6c567887710be272a3aec0cb0cb619745fe8629026211f4004803708ca032c40585890262232443c9425278a1c8c0f3870d95622b2456b8a9b149a2a0c82583610ad511f618383f5801a1adc42e425b8196430c12d86ad0e7e244c42e95b307c616bc1828f7b24ca502c45f92ed23a219740fe803684b7232c169825b08fa032c32d865d07da430c46683f52b66287c95343f582623b1c32e865b0e1a0c14088803700b611c41fa80790a7e402a386c0cb2186078432e86291712003446488790d6e31246978eb70e1a41f42af470da84a1f149e285df24ca0a6c1d98ad7114a28cc2a7c9d515aa2b347c98a4c88fb156446191db060a0bdc96e43ed8e8e3e0c45f803703fa019439186b719f5096e465813105a6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bea6cdc0830046191c43e832c9ab7020c1bb85af24be03ba6a0c0670d5a1cfc648964503a621746b58d8f21c2456c20e8b490baa41e482f4d278a522c22641c2f7065a440c0418c828cb71ab439f90570cb5334e35787af1912334c281870f102a431ca934cd38d5e1dec3be841d218e51843a086ef2602284a651c1af10b6371c3be84cd0f0531a67608c6d2aed303e0d5885b20ae1c7c401876920f200da5abc8bf118205ca5a8c05b0f0606bc0be9229006a00c49434a1b8b02161432f866100ae003401b88071b8d27ae40287ff08cd11e6357881f0dde076c0e984792459185e3068617156e18bc55c49a1ac524ada4afc05b0caa15ec8a2489395d610cc58f47f78d361e1c9a68cee80b7233402d460195362b3c52682e90c011a4e12c8ab08933076c3754381900e0e0223dc7410a19111e6d486ea87fb28ac76643ed83ae2f12156c79f1b35032e356930080b7032c23d86931eee0964464805b26061ffc35a8b5307fa0fb4607892323b20ab475793010bae160c0da85df0b522b5c5588a9b150647e44ab42ad81963ddc02d87ff07fa3ce412c847b26062d4c156846487fb11ec0658f7700b61ffc35a93031196232412c8693088e248c8ec83fd0bae160c24c88790e3d0ff6065869308f63ddc02d88c91196111c1fe4499a14a53747f6877c888f1ad460784a71cea58546ad43fd819611ec7bb805b0ffe09649818b530d6a1a4c15691d907fa11940b187590e3a1d1c43c887b1cee464c00b80ed000e06845638de11d59016e02d847b1196111c1f6c0cb1eee1ab439f83ed20ae0ab45e190931d61111e349803701963ddc464805b0e7e31f4356847b0baa177485289a10206395c01342ad819609644f58f7680b723240658f7708f6016c22387f7278a1f3c12c849901963ddc23d805b088e1fdc46493c5055919e6174869b23bd1746a54957c898f107423244998bbe41e42438892855b1f3c12c93e11e1e4d0c5748ae715c241941564447918e0fec01980cb1eee286c5ab405b819609647bb869300b6111c01b405b819609643498c6907fa230446588c91eee11ec8e2888500b6177c2ea86791a822f6202dc0cb00b62b1a156c7351c19016e0658f770d26232423d91c5110a232c26393ff04b231a41fe88c112be33a433c90a5248e00dc50c8507001a12642e886270286430402d8351014a1c8c56a874715920ab42938ad319462b3a33cc7c5019609642eb85d5275600dc0068499020e009c5a8929507ae19e25a8c0cb04b23ddc3a38b508cf30b7c33c495f8196096446493e111964ffc6938f770d2611ec8e2888518d20ff42328f5909f628649d591d70baa257c00390a5248e4304793837106de3c4452b82ad15e2334c5464f2781963ddc1ab871921253c469ff835d06e20dbc84e8c5f055a328c29391049a4f4e4c5608abb1b4e2b0a634c0cb1eee1a4c23d8c69118d224e7878ae515662b9c570906511261cd4693910a8c032b24569887716ce1a6c30044478066111a39ec6ad0e7a1c7273fcacd1e222b52734cfe12882409a5f0c7dd17c1315e0d48208981f3c9c9814bfd95520ba455f4b898d7228725a8c8c707f62e245a84be183e245ca4c0c2f51301289e0ff92ec930302a473449778d7207e482b442f885e2daa361cadf08662c2a349c47b01963ddc12c921510160af446588c90d261b0c35a9041277a1e0c39f887929ba13343e685830bae00848e746c388f61a4c0658f770062202c12c921505821b0c46488cb07f20f7c01a8343222a2f842c180f12756112c43c85a910fa468400a885b0d5a1ae473f8a1d055a2b54af88a2f145236644b6897718ae2a0a349c47b0062032c7bb880b04b2485416086c3006a1a4c23287588d2700d40658f77101611ec90a82c1006209643618343222a00c49d5803510164854160865b1192232c1fc8bfd1302303c006801710f601643498a1d15aa2b1c1568a2715a53f264f886d29f3b1ab49074f11a3962b3a4bbcab31572472c55d46378c6e25da361c0090d6e1c9432ec41d23ad196e356928488f7197432d847b006d195e39f86ad20f511ee32b847b21fe3e7478886c29f3b032c7bb88c911961ad44038fc90cba196c32b820720e61c7c39f887b08ca424c95084a929b23e74a9386d52af51b0e32b8ac927da032c314847b1f92201c7bb86b5119643fc558888910c21bcc2938acd15aa2a6c2f8887705d2457c225853d13621b0c7b68e19159d457e79c8cbc9b9f21e494f447d8d6a1d1c6cf447b9196032c23e847b0cae196c7bb8981191511ee23e8ad515a6032c7bb865704b243fc6e790d915622b244498527159e2a6c21988650d361e1c174887708f5373e9ff86291b9d44fe6568acea20b2a1c5788a6d18422be26e7c8c9278a373c5589105171e28c4897d04b15ad44168798937151a2c7428b9347130943fe0658ac688fb032c7bb880b04b2197432d86570e7e1ab479c847d2826312437483e3119221746d489a12af543661b582f5254126063a389808ae3023c2b85075961e2c2c5458cad14e1174e23785d2a0cb25fc573505b961a2b7c87f8aeea0a743cc5784937926e2b7a820c031006a4c0c35a91a0a05f06dc073502182d23d667ac85dca01b09b4247420187f2080417f835aa0171e6434c913f11353e760118021145a1f34254951e9ed3014c0064f5989f6) (ReplayFast.packedGroup 6 0x18bc550425f8a1e302412f44f189e228ba271c8830b42138c02e855b0bbe31a2034c5a100d214762ad855d09aa110c00484171dda02dc16bc16f0b0101a62d080690c524a3c5e3804f25ba021420b93b480d302c456b806912b228bc4ae89d512aa25845f28c2915b241b405894250b4222041ae8a8311062a6c16b82e3180d0b5e54d83e711062b3c1518a4d15362b341718e630b3a1c64131d0e7113d01a605885a111020d74a12805d0a9e41b446a801515b22a0c56b8a4d15362b3c566888310e20b8c85e8313062201a40da82810e320b5c4e889cf139a28ac5f28dad116e22ccae087a30d8a0f7c3e788f7125e098c7c78aca84c73494608851d2992098c00642d78b3a02c456b85110cee23cc0bb82d707ce439a38cc5df0bca43c45658faf0bb50b5e43885a1110202c456b888306ba22dc51e896506760ce4047809103ce2f1c2c2869d11ae0904280892f05ae14d401b86591595153e56c84e399863b0451e895915ae097e6e88a8306220ee455840b18b42233c46488d104be22040f78be906de02c427187190bbe186c30689090d6a1adc35c91250aba53ec5e3862915b239c42a78a409213168442e8909030219a40b7858508c2110c2ae805325b924262d0928f178e118402b844325b91c66271825f03de23242d0888106de2344058801517d2233c8788dbf1f5e41f44848bb1082e118c2218023004a02148ca80530cd200c416e82410e322172738d17d1e7d2ec62c2858102de46ca484c2310b46110c8928e708b47008c0128085000e078a271c25f03de23242d0888106de2344058801517d2233c2d186ad087e10f44848dbf09c62f1c2c285011762075c0e6802700f301e40064bb1887a1ab410d86eb1f5230343e1907d00f23c84334800d252e00c416e49099bd6229c5d844e3a9f60f140e6897703f200c410d881325d902c62d0825f11020dbc1ae81ef1192233c27185a3087a03340588dbf0c2f470c1e240b1854e023c6f588ab114e075c6ef86eb0436003442d80b11b2211c45b945a384be43c46f588a71d0d138e12f81ef0b422fa4440836f09c513c64b2850e89c716848e5425f91a2232446785a10e9a21ec3a386170b46097c0568f871a5603342808cc91ada246c3348929080208e41ac425f8e4e2344464825f1bd643c46df842500fe01dc01384d70872083c0068f5f12122cc458a8b1f164e2a5c596851709c6219c3c384f1238d3d7e6928edb9bd222b2484c90915a9350e37f8ad09213539c9d88acd1afa281c5f291ce84bf23249d8872711a2168412f85850b02029c05586291212350ca738941147e35cc56a8acd1afb2b3c55e8cd49a872cc458a8b1f164e2a5c4338d42921300845aa8909041e35b2484c02116aa3b6c33484fd061624226a1c6990a2e2cb427187871042282c50889e313de275475586ff084a11bc345c5df21e1097e01288c927621c9c46885a10896431c8458b9f21e235b44538d7d04be37247af8b31162a2c7c5938b2d0a2e138c37f87871a85097e12f868b29ad3d7e9d88dc929ce2b3c7af91cf9ffe4716445888d16053ffe7b988b29ebf28f451f89ef1ae61bfc5918b0d1642145c3c3882084bb0c0c12e4d7d804a422c87888a7218e112c464872715b224245588ad31ebe2b42484d12304be003230bc74710f61d3439388d11192233c2d091c521e2465c6b685df1bd622ac4538fff03aa5434aa2885b2762185c5e385850c523a9422590c70ef637249f4890915b2539c8e7490994c2296452b8a5d149631546be4617a38a43c46f587470b42465c43d88ab2a1a216c0ea9545002a24247ff8d6d19921d3439388d11192233c653803102de0844947823d089655946e4861714c229645258a5b1ebf31547af4617a7d24ec42ef8ad929ce473c30b8e03147a27bc37f8b010c5e2c328e7cec1147a29044f789d50dfe2c8c7c98b0ca38b1d1c43d874d019a47148e782f523ae37ac455950ca3af1684464874d10f61d1c06680b3016a475c2c082f511a236fc04191d90c8e543401351d989ae10e4107918d001a19a466780351bcd475e8458417189e003430d84d7006a333c8c68402a39f1d1c066874d238a02cc8e7928f2116008c30d80851b7d473e2d0874d1f5e41f43a380cd238a02d4212887b0e4e234446488cf0c523a943348035239e156c2ef861b114e110c5a191d716622c5458f8b2714c22a5c5968f9310ce1e1c4e889e3238d475e5698ad1159e2b54541886d10ce1fda8e8c8670621473e0598015010a008c0108443224a0b7400581e3047a0d3c42e507d995e183483e40cd8b4203328e5d197238a03360668bc6a38b16848d991c3806605bc8e0cc4f251d46ce1e280b70ab6002430d8442a32f157496e804f001246465e3955d0b09461e04c88770b2642aa5cfc5af173d460e0d08f4088a721e4374444f889e114c5a341798bce05e2725ce4b160e2c4c2f08ae8a2e736d42cd8a5485cf230c96d422384460b9c3d386a9136d441617a8371010216bc8cd8881046a08ec1a9910501dd457e35a8747193544567c181ff25261d1c06d92aea20b586469d51038b6a16242d78ae7086621942f09306a1ff1074852d06f095942760b78664a04f28f445b4f2790b6108a332c66500b619aa72bcf111cae1522788c5290a4e2bb2756caff161642ac5784e579c9617845834de18972)) (q (ReplayFast.packedGroup 6 0x22c0ef836b05ea15f46198a1f0eb9242e56c85a1179e336c51d890115a6242c56b4ed9ab564ecc6094ec395963ab65668c598bca2b5a619c1df06d615f48bb80150e86312c2d088cf1196162417a85df11a6022c95a8c9b03fe4a4c0508e23128e0f7c0b686b5049e023c02a840304da4aec9a990cf075e1c8c77986630766112c6e98ec31d3231646198ed898b331645774e99947a28ec6318a2b137a3c647564dd396662be4934886f17b615da2bec1df06d6233c46582f50e86312c2ef88d30116392c2be8dd319364a4c1a08055049d374e725825905ea0dac625929501ae0d5c6098dd3040e05a42014dd39c96096417a836b0bbe0d5c60982071bce175a2bec8d303be0dac4678e4b04b2232c17a87431896177c0458dd3068240d474c857d0cb23f9c1ab503591a6177c0ef836b05ea233c72582591ba6175a763ca1d009e279274cc2f506d63a846f391711826081499f80091d310d0694985d70bb615f427e909c83bf234c3a181df17d20d042d0933527cd3266206846116b90d064678ad711a62b340ef874317d20d042d7916c86830d0454d47e785ee217412794691f5e44d21a0c8d3119e2b341a087e70bbe2b5c2f28acb17260a5a62cc5df15f217945769387288d1f9e46981df159a1d0c5f4858906ea232c00a8215949a2b645648ab10c6a026463b8a3d12ca318c10a91f686831d0c46981df11960dd44678acd1c022fa42c486291d8e2b5c5268ad9159217c44418099158e00544a387e71ebe3b045588a3d05d225946318341042b3b7c0f3844b042a1c8a3f3c66305ee217435b8c590019077e46988cf03be2b5c566805b2091077e2ef87e703be1d0c2ad85590f7201ec0068a218d6e288218ec07b2ac5077e46987e7119e0c740ef8ad7159a2b6469685a10b5e220c5268a9b14d22b241b180990c6a0a5c7608ab1189f28f44b28e24852f0bdc3ae41df8fce16843a185df0116077c00586b71932105c2af832110b9077e2ef82970d72077c0128443210d0a5e7a0916b03420a3c14b8def19310c763f385a101161d0c43e8c4f06520c7414a8a1d171245ac0058f40989f1f9c045887d143e093c3a185df0fce21f40458a1f189e0c7c42e4dddab462b62627c32f25fa0be42af90351931288620b8c9893b3412456b47e7919614aa3f2cac70d9f1784565452b919e0112278c69b15a501162788c4f0a5648bc56b8ad911a6392c04593430e862f8c5268acf153629a45638acb10e2166431785290d9e1034569869b248609dc3f38a2f14521f940228be51cb2240a367c44b00221ce42198ddc8a57313c3a1808b09e22f8c4ec82590d9e2d742958a2f144114ae56b852b15612d7635a8c788a572b649a18ac712ca269c4f18f5f149a2b3c54d8a690b3221c417483630676024439c8433196e3f7c5ae854500d614ac85f46cf8d9e313a851cadf0d8645cc2a244f191a62b348ca82590116233c4698ef306122b5c5678a9b15b22b1c5648acb0866428c4d189a717ca13c28cecc63147a13c28cad3e523291a1e3438ace9fd318d47f48c34a32b234c0458743119e2b6456493ff1c022b3466193431ebe18d461a8a3d1476318c515856f0896103454d95f10f5a3c3456150378c7a14f27f5cd2f0f053c467f5805b1c2b38547888ada9ebf31545584ebb9d762cca743caff160e1e3c5814d2b9cd62bb264bc43316391ee617c936a8cbb17a49ad408b8cce022a191c0830ab5022e3568743206e234c8eb808b18960dac17a8c9b06463ce47ce8461082e117c10385b3002e1ba401b8f5f0f8d0c8e469903710563a1a045d0370f72118481b87b9082e2fc435687430dd220ac7ce82090062079c3e387851922233c4658a3526a6112c8eb88d30cba406c1ae837706460c9c750818b192e022c6278ad915ae2b1c91f8a9b232a28ba64bd3ff1c02187c56c814701e2473a3dcc6ad0e861cf46958c968cbb234c3a1903723ae16cc43e93ff1196233c00486ad17e228d43748c97002e4d4c3c287c70f7220ac03e919d1f3a08240188ea1017e03940ba865d1c963bcc5668677139e27345158be51d822ccca878aeb26662b1270acf111c29475e46988cb119e40dc35687432a2600bc21e8027146a1ba4664808327122b649a9882b0b12168443e85af0abe3bcc79c82f10896320c19682f51c023b0451e8c63159215bc2bb852f1cd5473e5648acb0c7a14bc2b789b1133e17148e5cad7236717a456351959c0225946318ef114962ad49c98df29de331547784c978d5a325c39e507d86ee34ec70746578e7a1fe432b50378d5a525a776c493147a25948fb8ab0923b194c2d2858281a724740694e878fde1ab43a186e92a021fec3fc850d2a26105c21d80370e42005c013820918960dac17a95211dda3a1c4ed80b502e2304a776c0a91dd93d7e054817f1ddb01f40724e879ab216ca695c82b0a19313e4698acc98131d3c5f4495d86ea3fc4a10832c9213033462780330789115e1b88f87206e02b469582ff0a02100422b47199d9e2ac22a7c53f237e0eaa278ca2f137e2a0c19a888310e23b044598ea90bca14bc2e285c301e2138c430885f158e2b3c79d84f107664404450843f0f0a1d5437486af15a513c619a88711d820bdc45b83df0755138e4418dad113e12dc090927284bf138c3148bc7011e13c4abb85df1b7e017412f450f9546) (ReplayFast.packedGroup 6 0x2aa48798aa48dc71b8ca0e4e0b90be1e64716423997c625748d28239002d377671a8ae09ba71e5c1df8e3e89d731343f484eb0e0936de44890389b2f1ebc35790988e831d0435687209acb0a4c16e4d3b9fba054c33b4d0d8bc214a45fa4ceb90e636dc3824ccd90de42bc31e8f50998f14bc446863d1acd32e60e08f8899570b8c4a94c9d83da0d7c17180991d0232666819188991b0dd40614c8591021d3c46a4c338aba13546df4c2595d617c45994ba785ea494a5b1c0ab014e480a5aec57f02de41ea500c2051d8d27963178d168a57030c1b5852a8b3310cc39c85990a2e309487942d785ea0be465392cf05ad26ce2d083771ab602040758cb901dd25761bb82f512523de40b18d3a8a33219439a84330f0e343428c87d3160e232458449118e8e0bd495992c119351e9e3568f390b9348ec39044c1967a11840ff87410d5a415c5138f07001a0bfc6fe8ed71939088e26a83312952155c310412b86de3a22038c2f1028a1aec26a84191366009a01fc43d0abe0bc4377401f94562fb44438529202a226c2a282850256130447988e3003e24445008bed0a5215142608887133e10cc21387a7044601c401f803d136e1d5c2e4422397da151426090090446235a485cdbf0aba10fc31248e99ad6199cad9800d087a11e481147e796c60e123d1d13d23c51b4626a86248afb36b44748faa89c3218c2708cc68a233ce423086ad0e7e3abc0d0823119c110362d59082808b01145d341df804218920bcce9b292d01164698acd0116077c061836b06ea225c457804502f210341bb8511061201ec25e8a4d159e2b2c44b862f15a629a4ae08e0b1b62167439c8a2f0afa2b244f185a12241144614b817889c7461c52b440dab661adc17b936b001a1f9c03d8e61249905e6061837506d6225c457804511060d744698acd081a05e4558440d83be022c3a1889b24f21e1420686b50fde2d7420e877a82f322bc7af8883145228ac5f28c35276e22bc7af888315922a6c2d08c06818f3e3456c40c391962b644678ad7119e05e466180c30f461d0c0ef80c701164d0c80d8be3002a2b1c2c49279145e28a44f189a717ca29345678ad3086633dc65b869b0f1e3aac02e86d10e7214440da8a690f9e4bf4197894709c51e8e3a18c988a23124c45a82f507be304c703917119563b1a271c2fb25d1030e46588d30186377456641798186031c3a188cf1196406c0ef88d301160bdc12c8ef30ac62f8c25e84e3162605e456f44e3a45e4d0c2c484e30a22226c51789e3134e1e8c3178c8d1126365a3d1cadd15fe294c5818cb708661a6c02e86d1036a0cba288cb330c5e2c1a271cebb0c5e3a1a061c0c701862b1a0bcc74317c6234c0458b0b119e031c9a181df04b212f457e8b0f0a5236c461f90a28187232c56c87430116077c46780c315ae05e44d38a2f1592326493c44bd8d6a56ca10ad21d0ef505e60618ac90e86022c0ef901b119e031c56b8883268616240c7854702f2017451d8a2b113e0ecc19682f905f649e4967840c831f10cc567417997c615142a388490a52017445b83df02f23b0417a8c131c0e45c44068cab13c905e612c8aca8187233c56b88cb15b2022c46981df2036162406388cf2686030c56680c1110621bc0bc8a2f145228cc4d38be513aa3f746d78c3505622b1c6b286771e0233aa0bcc86f0e86022c46981df2036162406388cf26862b3493c840d08962b3c563853d086646bc4d840c391a62b3404588d303be232c467901b0b12031c0bc8ad726860c245268acf15362b64563888310de063c33b9505018628bc51e8dad113e41343d19272831f27345f289cf14560bd4441889f186a0ecc1ef832b1c0e45c460981a11d8d05e656b83350ac60c245668ad91f0215f4565888318c609647e240c791a62b3480d85a11196377446788cb15ae2b643a181df1196233c80d858922ee16840bc8ac91c0200540638e2301160c24441818f0cee19d42718a3d1476318c5158511113e226c09384bd153608541be92728a23210442f857314ae026455244e386123b042be8acb24ca1f9a0c7c88303be022c4e789cd14562f947608acf05ee217c6d8889f15a60ecc74d895c82f3031c8bb8015203616843a18589119e232c469808b05ea4ad464d81ff2526028410c83df0d6a1adc122808f135a05b40c79353105e100c1d787230766112c67d8f591de6374c0bc8ad91592101e43791a682f32c545778afd161e3a6485640c791a62b3480d85a115920c2404588d303be406c46588cf22ee1684203890b05ea3bcc917858915ae29345678a6915b22b2c42f801110de30cc39c85110a5e19dc0bc84e3127e36646318ccd215e023c04980c706ae42fc64244e3937e28bc51e85c30b8a41342714c3390de27444e68c6317ca22dc1ef8c13011e42bc565490b95b22b342c48acb15923bcc2bec52f15ae293454d919d135d101e80d85a122ee1d0c46788cb03be234c045857d12161f3c3f7935318661adc42e82f705ea3d7c5678e0115b222d451d8a2b080e2b5a619ca1f13e5242e50f890b13e71ee4006490b8b42002c35b8e950e3e105c22f93891216199442e82f72945242e50f85a10062082417a8ed90aa657ea2bec08b143e406c2d087430afa1db4113906f13e515f604584872036233c46588d30f9e1fbc4858faf05ee57ec2a987e683bf))) (q (q (ReplayFast.packedGroup 6 0x82250fd0ad17b642ba4fcc88f112a260656c88bb80b62b2a426cfed0f051f0656b8ac7239614a485491668983289c26081ff167a2f040b683570eaf118450c464d8bca214c41f884d1456267c6d687570b8517460958589115e1d340ff8b3d144e1ab464d905708961f3c17e830105fe28642e892cf082e10744158ac907c621bc3268acb21a618f44fc464d8c42229c9b688d48c43175483c868120bd1746095858910b6362c5418a1905fe2ac4447874d05c21bac37481d7084a105c21e8419245a2cf45638f7715a62b444348acb0fc61a8443685291e8633c431791cb0b1f234456640638e9a3a241ba8a8306ba04ac54d854105c2216c46688d10ba22b6456b88631106163c564862115623d7c0318c068c43234456b8a83119a2b6452682e110b60c141818621001a2b2c3268417158e1ba43768785036a459c6208d1a8b1f3a241ba874d119a2b644688ad7110604ac2e88541149a0d7454d8ad501321f0418283030b1e003479e8ccb082e08c464847c19506218c42d8ab1077a258c031ca2b1852018a2e8ce8906ea2a0c4668ad911a22b5c4418a9b0a8229341ae85d10f823cf456480990b1e0ef468884928b1f2b645268305060618840068acb0c9a33342c78ac68f8322f42c28653194d193621e92dc8c430c0c182800d011a180c81145d1953621c44418897115e0c2442d8f830e8e2ee41bc87210e3a293446a81e70f9e17448c48eed12ca0c1451e800d116618a42c08ac921a62b2c046864d2106008404245d1811e161404c8ac8856322cc15888b68797145c2f28e0c852f510c49741198232062c0a3423589ae15620d1c035080901ee14b85130346001c46882f700f608d462d8620846b144c03d87c11c2a234411a9341119217443798ef307960bdc05181a3119e04140288c0d065a46341b585df18b62b64a2891e712824d9451e8a4118c6275468b905a8f830f2c17b807b0a26068c00388d110ba316c310805500a20cb436ec87d261d188617b83cb075e2fbc0108025051a18848c645d183460a5c56886ad1ad501ee0d182f7079601ec696832d03b621f46f5855a8a27068c00480071192023445d8b93226a51a472e8fa88347068c14b432395ba2b9c54e8e27111a1f6466641a38a26068c8c687c30f5e0f2c17b8323046a3af45d48bee8a270bdc0d1918d204a1b7442e4323834646341e58297181a1f040418c83204a21f4373856085130c8c5aa42238ab2156c26b8b3483472324468823505ee0f2c45388bb24e2068c6f582890656088c43d86f1052d068e2e881a3051200344c085130d6221724c0c00d010e009c19690c109aa21ec9d048bb8c1a0232289c0210286430211ac2f707960ddc1968075065643b412c807d1176068c0068289004e234446485130ba626047798e01179200c41368b55093e1aec3bd87cf046a22cc4468aca846b23445668a3d134e0bdc1e58377065a01f4876825900ea22ec19581a3051223242898bc9006209b45aa800d0d76009c8c684d50066233c24f877b102a306c43c86e90bbe23444c08e151de6174c02e8a1f111a08d48818b1a98373e0c489918e97930bdc08a8471080a34fa4c0c2f706ee0cb403a807d21da09642d4800d05ee217477586bb015604545f748bb85ee0f2c6cd45d391922b62289c8c915b20bdc1e58377065a01f419590ed04b201d460d8289004e068c00688d11192144c77985d31792463c0e7826d0d762d54a04849f0ef61f3c4c08d3f07be22e645d88451171260686289810229306e17b83cb221a0ebc1f8811497930bdc1e58377065a01d403e90ed04b20cac60d80a303a6076c606800d231a1ac421d84cb0dd21cfc3cd90510152045469f8fc707be354c3bd45d386ee0f2c876825911a20bdc195832d00ea144c70a88c91de6233c03e805d147a29044d38c6313aa0a5c60d81d3181a4ffc006918d0d6210ec2ef86e90e7e416c3cd95310a8e345c2e94a1f95ba2bfc576858b1be126964d28d168ebb38d468b451397c6257411d8016846b29044ea8a3b133e0bdc1e583770656232446885c501e20ebc2388d3f231e34541bb858927fe2f8c11a823b234a58642024297919e232446883cb159a2b6456a829706ee43b412c8ac71596178431785291d0e345a14bc8cf15aa232456c88d1159a293474c829715963aac2ef918d0a26322c50f836b10fa2a6c1918bc911922b644688acd0c5e0bdc5aa875d1d91287e17b83cb06560cb450f918f0106366e941910c8a270bdc1e583751fe254341968c8300f6020c3da8513022a00c40b4826d22190a5e1e588d1159a232456c88cf15aa293474c82f70c1a46343c28d9b06ea02c41968c8300f61ed414b4d9b91a22b344648ad9119e2b545268e990c1a46343c282f719163abc56486351d0221f46cd8a1f16aa0a5e14b8ed49d0318348c688c915b20f2c6578d6d00f6020c26b829716aa320c7648e809d5f18348c682f710ba1b6c8784eab8796234456688c915b2233c56a8a4d0c5e3aac7c98e87911a18bc17b89cf139a267c5f28e869d57232456c888d11a22b3431788cf15aa293417b884910ba3aac52089d51f253aae56a8cef11662b4c35a8f3c9d332b3c12c8ac7159618bc7304e879b7a1714438886d10de03c454d8ad115920ebc1b58911231e0caa740c36b1535398643285e11f2638d64d28dd69c47) (ReplayFast.packedGroup 6 0x1a34287404191920dd47b98075227a1b3c02087a708c2032a367cf7311a201ec64488c9159a1e34563883b1596178456c862f2299143e3c68817158e479c5668ad90d9e143a89ec00b0d6652aa7b9c8d11ee5143e4578f5f0a1d3dce39f8f7711923dca287c78d102e2b1c41f883b107a539c42c8a3d148227bc4ea8acd15a2345c89e8d190a1d453640b845b1d7144f63c68ac7107620f453a8a6f0c5e3d82881ca3d13de4204568507da1ee170a7b9cad91ee61e34563883b107a2b345658ad11acf17847b040759ace0dac17a80750e9a3efe215885c80eb359c03a88d11f7d01d64688d6706d6440c795907d00fa01d4606800d0d621264374843b004d41f61b582f5294e005c0268c1301ca058c83e404d814a0132881cd6706d61d348814fe98e022b426b3cfe90ba623445648acd108220ec563858b0c6a20f4457807b1ebe30d451e8c630ade112c1bb878d10ca359c5688f6d1e5644543d34fe98ba622bc468807b107a2b247af8fe915994486a35906f0909445635681d908f63034454941ca21b20fc7f951038856362a3c6cad5119e5682126c83f107a1e34126876289331f0c24c50ed8d5a3dec3d38ce108be504a872c7351041433e1bb85b11225432e2c488cd0b4a2bac6638adaa18b28ac45044078c6a023c20350bf85ee0beca06922c9e971abc3d48f4a9a9f1d3400a8d4ea1531abc3c0946b14262dec0639060a0bf1ad439f8c8904361ebc03d8b7b0dd222b4a3080c7212d40ee3a381ee9f9f20fc41d91e31a1e434a412c73f10492dd681d8471035e2dd27c6c50102de00da1b6c36d25a13d5e00586b91e8139ee35786e90dd651ac5098e75890a13fc3be4e6b8d5e349462d8f7b060a33f26dec5671ef5056e82b87211e82504c0ad47118016001c75887110dd535fe854889a834700cc0d14cf185ee0eba636c8b518da412a616c8011cf52f863be8783099a12aa4cbc4fb0f0515d62b785750c5639aa192d101064a156c4a4c4d50ab919661f78fce8cab01fc0a2855a886b16bc1bb808101d509c62318181251d095632a86590af61eec138803683333d5c7a34049969e4a4a015c699085a10d44f78529111a21b470487d9138224bc45981991476267c480802b0b86012427388df1292265c24a878729e62eec24882548ebb2c5c432875c948739d456f484f811e2f5a28cc84f10a614a457e8b05160e453457f411390ea2f82063c2590c3e01ec5418acd04b2187c4678acb15aa09642ef861f158e031c4648ad91f1a14a44d28ff0818f2b1c08982590c3e232446785df06f216a47448f83018e096456c8acb10d2223428c875d10da3d923aecb230eba2c5a28cc869147a29044d389d51a2e063e6eb8b1a8227096430f88c9119e01ec2ef811315b22a0c5638ef315962b34564818f147a269c6bf418f90de434c85683df031e0cd44d5418f95363a0c79e411384b2187c03d8a8306f2096430f88c91de6233c2ef818f0226417c7c185890a322b7c5738adb15d6290c8ab45198e8e096430f88c91c02385477988ab114e233c2ef8869159a30b45648ad505c642fc34b885b0d5a33c428c8afe99e322444978cf1137e28f46de8892a17f21a46bd89d1139a278c4d38be521e6378c6779154985b38045558aa1153e2abc6168d7aa0bf096430f88c9119e177c5638ef3213130be1d783a902d21012089c18f04b2187c46488cf0bbe0bf40e7905f27fe2b1c9a88ef3159230bc5828b1116622c8c0898bdb22c530be5668b4b16022c9c25d8c2d985e30b284ccac9159a428c56a418f84b2187c4648ef3119e177c0c782fd039e2b1c82f909915922b34851cb4b15a1426612c861f210f233c56a505f86f24452826c7d921a5063e5638a9b04b22b2c12c85df0c3e233c4648acd1de6063c4e7948a831f2b244cf8bed05c609642ef861f1192385456688691c023bcc45588a700f6378c2128ad915a622344db802b0b861a5c078848729ae3c045c0818e93572b245418a9b1356293281ccac9121a2b4281ac9a51f2128365068674a06714a456550258d420b8c44881949fe33e445264fdd84b23dca7e3c62f23e53f163078f769f5716ac75e855b204601e2027c04f25b93de69a9956a9caf318c4d38e1527fe416c72b95309ea3459c61f90109e870bd41b59051006205b4105917081af3cac17a94311e86414406b804f29f6452c872843d0dd93d0e3568c9124a21baa792c8610a52166c808854522ba01ac03090329e0309a4a7f4eed8bca42a47164eeba55e00c43dd4ed98d6e118476bc5810ca22d762c28b5d0b013af691c92aa9d5f1bac37481db182d3aae04186190ab50b5e3568f211ad60b5a74cc03704124f1a6e6c18120f50b5e16b8dcc909b29845298ccd14a11d6635a87ff109a1d62743d4531661346e35a84cd243a346a740cc9f113939d683286749cbb1c749e891449c6b58646154e27a59e1c946a98c2a9be31c7c82b88129b9b0be4a194d9b9df222ca6a9c1711b99256e35a80371892256a696cdad0c7a432a68dc7690e39040e08185da8e8b07fc3a2812299072194792456994fe2a046e8888f0ad2249a608cc11094e19542ea813910021ad473a8a152c022d5436a41238d6a048a620ca5114da2b6c5fb8af097df53dc99885da86d30da47bc4bc98562439a2b4cbe512c23aa42b48e249773002496e4a278342)) (q (ReplayFast.packedGroup 6 0x45cc2a4854500da10948a6960514ad334e7258b03934e2afe5638ff11599163e2c78b0e950b36d456643cb910e0f2a18bcac7149a2a0c18b8aca91772a4c5428a8c8fe717847ba818f21e6295a2c7c8bb15c911e67a28ad88633084446786af0f5e095439f83191eee11e4464887911a2163c062c7af0d5e431c6cb80c50ef5163e2c0858502de3a9433484fd0ef511e618c82550d5e233c03d88c910f2334c62d8d8b0b02161417d90e28633095439f87af119e168462d88c9063243c48cb8cc900f611e218cc73f0d5e10f40668057001a0bfc0d780b70f021df401892e084ab1ebc10888d1043609542c785a11102316c18c81a51ed22ddc6578e7a8b1f1abc3d786e904363224a30807b212d095635787af0dd2086c21e843b0832322403d90a8842302c4563874d03de02c43f98f7704221ac400a8255157e163c7be8a82957f234456680b10fe62c0a12ac74d0d1a0dd45d342118fe609541088ad084ab2afc3a680b10d5e086c7588e1f191108466938255157e1fcc3a680b11b2239341084d918d664bda108c8af1b223a243f98255157e02c47bb88d10422003401a80310576119c334946d262647726c8c7f304aa2afc05888cf1eee1d34468835d04622f0c35982111c9a003401a80310576119c334858728da023c9898d909a4f1fcc12a912d0b1e02c47bb874d03de232402093b1155e2bac5848a611a4e2cb454b85e1204909563f988c9265a2afc0fb800d0602316c46480b10fe63ddc56c91c506de2afc0fb800d101a0f7c1808c5b025602c446787f329ce22d412a8a3a957f1d344688d9d157e2b326cec1ef119e0dbc00a8245255e0adc8028f0700192afe54d874d03de1fcc89691e51b3a417c6e880b11eee01046448abf23c606d45e18697149a2a0c5658ad11eea14a443a909ea3cb47e454151e39ba229345418d0d1595477645791aca25b1d340f7911ea0bf02c45634d9d81621fcc3a681ef0b1e2b1c0588f7700f62a0c6ce8f7d95963dd45264f038c5e23e26cec0b116073ddc56588cf0bc2174c31789a515a922ee52d8b031eea2a423f9c0b10d5a22ec70f87f3241a00323f9c8bb119201ec058874d11a2031c35681ef119e002c2308e951b4644ec6c686ad20be1ebc21d84d30fe6136a6c6cf7d102600cc6c648bb8d5a1d3405888bb1e7244ec59e8c89225922ee4688acd119e02c43a681ef0d5a11845e181b503b23c0c2318d77002a3bac1ae836f1ba23224b20895517ca233c5638dd10f9e2b545268a8315a6343445d8d9c9e0702c4356874d08c22f0c906800d11a207fc38d82311d123c0c4648e1f235b233c54d825515b22ac451d8fd1169944b63e788cf15a63df42c088d1159a02c44678ad504aa28ec4648d9c9efb37648964d9f95a21ab43608f6d119e2b5453480110e763ed4241842508961bb48d68f7a9b3b2b6454d887119de124c317808d1595095646785a5159a16a45268ac717da09547bb8ad115963dd4541807b156227e44648acd0bc22b5456c86738c5e21b47b0425597da27842d28acd119e2b542d48a4d158e010437991d904aa19cc5658f750bc22a0c6eb8acf1eda44f465bc85d18030bd417d92cf0b9119ce12a8a69158e233c56a89e123b21694020805b011a217456c8ab10ce60be417f917d1efd095656388cf15aa27848ec8bed0b4a2b342d48015149a257c565825510b9257e3a38ac700823dd42f08a831bae11ec56742558e8e27844678ad50b520054563895f08f60dd44a382f505f617fc12a92cf001a51b4600495f80b62b640468747158e233c56a89e123b216a400a8a4d150601b47be8cb71b3a1744644830712be01642eb4cb78e8e2b1c4678ad513c247645f685a9002a293456785ff196e30446cf887d0bbe00dc12a964c9efb1d1c0fc81a510fa090a339c05b011a2ac410982e1158e233c56a89e123b21bcc5f685a5159a16a45268589008247745418f7f0ce601b44248acf1eda3df42a551dd919e2b548ec82f505f64b3c43c85c8a3b31ab435a85fea3af2b5c74e8ac700824e7a73cca47150e595c87a47bd88aa1ef44864bb195fe14a45704aa18b0216145d8816f078a157242bc85710a614bc5378a53154239e45804d1d9a3a2baa7e4cfc913692fde53f8a65153a2fdc52451cf959214bc5654c4198822a1a8d7c3e116cd469e5268a8317ee2b1a8cecac70a522c023f2c7e5159941fe83f824e80cf019c2ed85d709fa12b435b8dcaa32b2b3c8c6c867150518063008ab0a007400c54640af815e003255fd1e5157e22545815033a0662b1a693cd2715d545b61ba832c9c1f383c2d9516b95e618f4580402d805a2bfa14bc29715a12d3e3a38b4e950b43cc542515581e20eb28a6c433149d17262e4871ca17f0be485f4f7386e65072343c1ed0371010602086869e0738c482f4d03950e3c0c31a805b152d2d2e04c8363135e340c712478d83564daa020c04126091b3e3158b4a88f71ab41ba81d908f6091c14986ce8dc722042d288d48a1f16a449480ad12ba1a142c140418082568224cc6e3103d01067b9804080eb438462d404180ea1e3440b8be3002a01041b5849903b255141e886ce89331264020836b00ea3a4c5da44999b1e010603a913d17c600543c688170082143c35684990d9e1e9c658c46126011b3e0ec8cb08a1f01d45f188c9002a01ec64488d11eee) (ReplayFast.packedGroup 6 0x1eb452f8aad292251dc57c405980824dd444e8a2917ca016431a8ff512962ae202cc041153e2bd455a952f0fa632a202ac2f91801014e04380550c22184c5bf88cf00a63ddc02d808d0e7e1ab43e186e91bbe217402c8181228a105c650405980b6016420b963922890166852800d00b21772043c087014b016c56c4087919e014c02a8607176d019e2c1891b01cd0156468805500a63ddc02d808d00ce0dc43848087014a005c849885d0e8e07fc7c1800d169e415c20e8620810f019c02a80531eee016c04680a510ba0bd404340a586e2016c42d824f014a0d5427d8356810f019c0298f770e1201541b8805b011a424c0438881044e17540c08620844f233c26681aa810f019c0298f770e12424c006885d00aa021c1b8805b011a2a645a48879273642742eb89c72595021e1b88f770b5240ec0568b3f0472500c00b939b0e16424a033c05500a63ddc02d808d00ce40ec043873f0d5a3c845f193db17860694670408780b6014c046805500ce233c7bb903b15a62b5464580870bfe37741138ab2810f3d7c4ef8be515b20c1c4388fa480cf233c029805b011a0c147008f5f00ce08bc1a093972726021c51e89e30a26149c1fa8af48a2737745708735044d0fd6293905286830c1402d88cf00a60234033822f15a60d04467805300ce0c1402d808d045e2b4c2898acf1ebe380402083f50d363c2c043451397fa0c1c174834195662ae4560953b15750c1e5528a9d155654ec551422f9c022cb45628f11155e0ba41a0406780aa014c7bb822f06f2016c04691150d5a483442e830700b2176c266806686832cc402088e1068108be02d8e0100aa233c0298f77011a010411785130e7e1ab45588f7f06ee44f448985c91ad6032c20e845f0c41144e5588acf158e144c1face0100822ca4555936f272e1a6c786422f80b63804029808d0082233c1828b2d16622b1453e8f11155e1cec174822f06832c7c449931c845f016c0468e01288a3ddc39f86ad1a8244f4a3085c90baa1404a0940879f4a2b4a02ac0531eee08bc1a090fb00b6023404388d107ea002487080550cd50d0646883f5068119ae8d685b28683016c02988cf15aa0d04563851395a61f4c78743d59c462aaa1a0caeb165a0f545984055800e016c046836b0a263b1c02a874706822fa2289c05b18262f5c27dd20b188908be1fa88d1010e014c7bb805b011a2b3c27d85db20f2175402c80550a2608bc7f38ced27ba2124302d1a714d108be2d9822f0b330dbc7c145138c52233c029805b15b22b545678e71147a28fc4f18d73126e2b4c39a8f8a89f7234402d8053011a0fd40438009119e3ddc24384cd2c7e12b427e84fb0bae01542c3822f0e8e1c8c0ff8f5f1c02144c1d988ad0f0a275c56c422fa7ba08bc424886f1881144e029805b17bd13362668eda87eb234404380531eee016c04686ad212635ac42e80590bb6175c0338fa9004620921eacb1514c22c7c2cc8a7c844f2b9c5759065153a18146fa4197909221c45fb8aa4810f014c7bb8087032e089c005824f0e7e08fe42e81a51785089e39f824f001a41e42ea8dcd030211844688664832f233c04381971bf633fc4564197810e014c7bb805b011a55ec1fa808700b6014c046957b047d021e467805b00a63ddc04381ab093a00340cb88ad011a0f546f44087832e22b41d9805b119e23440298f77011a1d1c39f8227010e2b3c9ee8ea5172a211c424884b158e41dc3c38bae810f065c43d80531eee1cfc3a388ad296e0f4c24e808721c22e2442e4227832e014c7bb873f0e8e1c9c4688227296e12744f943d5a1c24daa0cbc8cf00a63ddc02d8785099a06ac39387470e7e1f246fd829911a221ec0cb8227919e014c02d808d00822b3c9ee88491096456456384332b9627845048acd14d247b478e8ad2835706ac3b6822721490ca62308e94835713fc409963f0062093c6244111a3f62c9a042c141052a0ca41ea4053810a234430688cf00b62b545698ad9159a3f440299257261632bc6df88791592455c28b8a3d147e27bc6b98e3902222b3c3c390e48223183421e843f0d5a3d046b7885d0356041c0064053810a233c02d8ad91fa223445668ad315aa18341828d6d21e20d342c485af10f22b24a7b8a4d22ae121c28b8a3d147636644f789011c72241c8858acf19221ab460c885d1b3e014c0d285d1060d021630688cf00b6144c4688ad515a62b64566889102222b248ab8a3d13de19ac6b6834d0b5e21e48368085172638e42ed8023269e1ab487f8e5c8cd7183456988d1159a233c56a805b15b2224456486351e2e144c5418425261604243358acf10ce1cd43fb48918c1a2b4c4678ad50a262a0c05885a121e236fc5348f9100ba01fc3358891159e2a6c43381c113d232b27c8c60d2b590446306800702212e4e04290db2c7522461b88da311173f4c44043059122016c182466b887e3034940430595a6222c56c411180b604441828b93125a3a84335920b0c453df61d7847104d939065058d7312ca39047be4d6395060b8c6b14f7d9352274c2a4867d00ba3e9a6b1ca691ac62b4a2bec73b08661e642be442f859610bc7da4d918e9a3642783cdb500823e442a2914d14ad3ac618b8ea5949a39ee541836514d10c5e5638a4d0b360c5a245c6990915224656988911595387e5178ad71b3b327caba4d278082)))) (q (q (q (ReplayFast.packedGroup 6 0xdc42d48f85167e118c2bf81710c0e216c0ab457f901a15fa303c5a9167e118c7c2817102ae2f0417f83011c4d0d96425884703820d947c4893d045115fe967857f1bf917fe0b891a08ad717842198739140915a605888d48a4b3ddc440805300b61f9c7cb4513801e1d4227dc08116b10fd61fa8b0c89e3234c00743f59fee2c521b6c087283506aea07885f26ed04462d08c08801f021c02c805300b60c149e287c503561c9c10783851d2e044441d8b83284a0dd41b694e719aa281c5f284f120ba378431490f12a7e003a1b6cb1f10be2cca088c05b00a60e1474b93c5060a0fd40888de121e2177c44d8a2f146228a44f78d7317ca0db45968b310fa22c9a1b6d3c529ce517466a8b23060f23e41b6880e82234f146e4811129ce1e8c6a28b228357016427d837906ea06ac18343f580b6014c74b93c507ea2c72088cb2d02222cc227dc05b00a6235402c85ab110113c631a8f7887eb014c02d8b33287e0c1427883f526e913c65978b250e52503c82e8a3f099b35cc66a43f580a62cbc592872900b62ccca078629251e112c4e089ef141633521b6c62908964a3a098c5a11909021e02c805300b604342d58087026108de366885f207d04c602c808d021a00542d585a100a6016c098887d046d0d0695d8722846f1d1c11b88d4850f1d1c1b782868263043402c808d03ce07fc541805b00a616842d58ad7060a162413b813115363804a128ad915a629345668ac90c6a02642b5918911ea259451e8df684ef479454d4237848a090c7ab82d903c504c654d85a100b6380402985ab15062b6456b8a4d159a2b2404c8daf1a224622086c059011a014c02d90fb284a08dc098810d11aa06ae20683850c065692086c7fb0ff20432098c2370f9e01643a38f8306de0d7487d808d00a6016c182836d15ae23543fc92bb068204c439083f51e8104c602d8e0103ce06ac314816b099a09dc2ef8130899b38045148be521de298457d8aaf162a164c2b54277a84a226c5698ebb04ee2b3a0d5c1f9099a06ac2ee940d25b9133608784cc86db08dc02c90fb011a10341c2860320da54042ed410d821a00da11bc74700b20d0411b80350f7d0d067c1836f21f602343a3805b00d2192430190a0846f01643a38f8306de0d7402990fb284a023402d834115ae235411b885b0d6e093c086840506da3ebc221860b226a44221b6c55d00ba41b42a78acf15a62a0c3c78718821b093c35c885b00a6016c7c1836f15ae43ec182810d035618a40b8907f0c46495c2ac85df18d22b6211bc35d0e3e1c740fc823706da00cc23283f5a8262ee21b6c05b1c02509401b9323030241bc22f800d1bde45ec3c290d5285615742ef805d2aee1c645148a97200615a45434341881a0e14301906d1f5e47c42ec408d8b5e0de47c1405980b20de47bb874700b602341a084f107ea0db461c840310b6381a278c747006a07f403287230d6e40ec23243f580b602347bb805907ea0c1c6468053060a40ec27843f586f20fd2278d1431ebe2b343558a3b186a2b22266c0330356093c6e58b40868301647bb805b011a014c3e784cd11a632343fd92bb06da0d04272c5a9015642da1a0ce012286124c51d8a2b2be20d021b6c3790e8e016c0ff80a906da01246f39020899b01641bc8f77060e0fd62d88f82860f016c113c05311a90166113805900a6234c5678ad72be228bc4d38acd15062b1c2f891b685731d1c1b78709002a0a1e10c8ca5051e078a02cc05900a64f141138a83159e2b1c5268ad50866166c39a8ac900da149c27888d880b301647bb822f0b4a1924613812d19c908be02993c500b62b5456c8acf15ae57c45178a3113c635cc49b85170e6a3f4441041ab801200cc65d4059860a016c0468f7705720c1c005805907ea06ac117824f00ca079c70082271ba2014c1438b2b14be2cbc55694e9152a1f4c6dc428780b6023415c800b1eee0c1c02c830507ea08bc02993c5044e0a1c70080411ebe31b455842879eee0ae402d830700b2002c1fa8305011a3f4411741ab80b63ddc15c8307001601641fa808d044e37441278747060a1f3c0d581fd1d6e0054117824504820d740da8287092506ae7bb87470356093c02d808d23e2204c0198b49291228e42ec43f59eee093c3a3805b011a307461c80330062204a183c00b049e1d1c967832922761c840ff8d8c80b3014c02d82b91eee093c9e282270e8e0234182934107ea112c99b85b326fe13942cc93411ba23804183805887eb4d049e280410e423a540ff87cf1ba238048a180591b0e0c1c1a0c7ad15d22b0c4fb8a94860f4f1402088b10d3654b418383b91516478454343078082292c55c8a812aa64e4c0ca42b99eee093c02993c5044e1d1c02d8305001a25dc0fc871f10260ae46ca8031060e3ddc3a381f921a10c1e7bb800d03f21d1c18385a5184e005405b836f04890c1e7bb8747049e00340fc871f0f9e016c0468041017237f456c8f5f1c0222d451e8a3b12ca28ac29294c2844f089c029805b1eee323446a83751eee43ec3a38c8d0d021a2400a8947001a17540d5c05b093a06aa113c3751eee43ec02d808d00a60bec113868119a1089e029805b1eee021e64688d480b34f140208e0100b22cb458a8ac5163e3c445578b33184a19e202cce01278a021c02c936e810f010475c8a3d1476318c515897127ae) (ReplayFast.packedGroup 6 0x1b8444041298f5e2b5c0718a83158e1ea48f380170082087c08c87af01ea0224917881f0f0a1abc46a8345159617a48b38a2f146228a46318d7317ca0574436924b15aa04a46d18a6682531f64094415d94b20dc42d88185125203b4579808f0b1a42ba094c33510460b2c568886d0252492c63788b302ba0faa1a2c78501ea087c036859b1ea22b2a10fc08915b104660448ad90f5e02243c287a901ea038c8f3803b02322b5c54188631ebe2b541ef93b115a22b2c3ec8a69153607b43558acd043e2b2486984551a91087e40f86190f6617f470e8faa82334ec49178ad91e7a2b445418a6915360b8c1af86868077479c56a803b15b24ec456b922f00823cf456591cb18dd00ee02093b1245e00ec56b8ad915a22b2c3ec8ac714d22a6c8e5916703da3834517846d2c9d00ee56b8a83276248bc56c8ad10fb22b2c0208ac714d22a6c81991cb22ce1cc41f382e303da0d7c8f991df1c1a28bc35286a3043e269c4b288db0a9a00ec8c44089823202243d780f5119a1be4071881f02361ea43c286af10ba0b848198e4b068a2b5c37a8acd0b2e2b1a37acacd15aa2b4400b804115962a0c5638a69153638b4443835f03da21d428b8a2f23be390437a89a70d4a1a8c166915d20122d6a1a2cad71c962b340208acb150638b461f8abe860337642c0411981121ebc07a88cd0df2038c3d486af0b12479c18085a910ba2b44563887902323ac45bb8345194e4a6a1a2c6af10ba1ebc07a8e4b0082207c3c28303173a0fdc0808f7b0f9e1dac2128ad7075a0ecc4528a2f134e27bc2a28a691536214c68c411981ea1ec43578035100e371c6708f7b27b610647e6408982321ebc07a88cd0df2187c071881f0d5e0c042d4887d1b463a4c1eb808886031be446680f50f5e1ea424c41198f5e03d446686f90f5212643d780f5119a1be430f80e3103e1abc6d1885d21120f5c180800d068a3dec43d876d0113022408c803107f602d478943458dc2105c44083450b091be641686f901c61abc42e90890602003421e889190f23dea416c6f9103e1abc42e908919920c0467e481395123b3c55b46f981ea207c3d886af0df221742d08cc9019a10f402b800d143606bc90e89eb0f051be656487af103e03d407188cd0df216bc03f933d002e1e14409843701de023c990887b1cd60f5c4168147145e177c56b8857993e55c4450482d98c62b342c890ab1595204e40f80e30df216bc03f925c8df31be456447bfa22e02ea37cd33d15a22a0c5268a69193a2a6a21bc07f0b5e039a083c90d086d038e08388cd01c515d630c8faa827b318c81c40e398b60bdc17a81070f66207c357813d06ea1a340ec8d4f1d121d3489680e301b6038419989870dda04dca308b5105f7201c4028b57006d04f662d82f905f6003417b82f505c203d440f87af0f0a04f4041843d0aba157c2d785a10bbe2b5c56488570aea28bc88687d0827b03d43d787a90df2005c09e84999592392c5638acb159a18ac84c413d86ee207c03e85a9280603bc09e84988df31ebc07a8c5b05ee0bd417087a90f0a2b548f38a9b1c9601045658ad115622b5c5268ac7159a29a44fc852910ea1efc8b98517079600448ef8a2f0df2262a3e9ca4d14d20d8c54d4575a67a318c5668ac915a2164422a85748fa3327c44d47c390fa1a52083d277020e207c3d787a911aa16ac755433fa15a2b22083c7af01ea48bc3d487850082041c17a93b11ebe2b6456b87c323662b2a083c7af01ea1ea43c286af22a2041ca119151020e22042c486e3067e2cbc5998af9164a331c583433fa2a2041c46a88810b621b8c6c5833e8f9342bc564433fa6a201049178f5f15b20cfc3e887c2820f0104917835d06d63d7c56c93b115ae1f0c3e481070fa317a45654107a76220b408347c9a6322b8a3e1cf3d18dd1efe9998ac685b74da416d465b9666518c4388aac81eb1ebc02d80f50f522352327d047059628da2d6d3c11d3a2b0a083cab315ce2bac68e8a9d15c64f041748e4281eb1ecc9b6881f0d5e03d40038009020e175caa08fab0c92193c7bb873f19cd03d63d9936d0d5e03d4006914f095247c47d58f770e7e34bc16d40f58b5a03d417c8c5a8b5b1ecc9b687b10d5e2cd42068f770e7e303c42e40f58f664db440f85db0bae550407a87690c52192401b838f0cb63ddc2d687bf0819196e00582030cb51efe02e87b326da55043df805b0f5e1ea43c28089070a504c79c8ad91506330c9a895251ebe09dc51e871912ca530a3dfc259103e04243d992650bb612a4336cb7718b505862b1866d0c5605849b747ad8d6a28543ac478f90b60d5c0d690508edb02b41b880171d2625749cd4723811e462221ac07f0c1e156a0b0c05b160902fe04083770b5e005c6ad8d3d086a05843918611017e3e8417d843f103631d41974723886a0ddc2d78d3d02c22e7c97780be8d9b0204a4e46899f5e1a22355c5e51f8d1a2661e90d50ef513ae171869906be1cb465c42258e5a07b449e896313da28ec1128e6324ce13ac8ea468180b6233458285e5162119ae056837105fa005c335467987a63a42335c35501da03acb0c807f031118862d780530c1a32bc03f90668c2743b47ad815a8c230ddc2d4911113661a3c69e424f98860c3a053c24f0e16029c2c2460784aa014a092c12504e2532c2308b5c8aff002c23087a682af)) (q (ReplayFast.packedGroup 6 0x16f475a4b6384921d8c5694b6195aa2b446b18a9a858b0b14a424b5990ee4472269c4d30a3d2d4620b8f7a969f3d740ad4add8bd23c92529ca5300da2b725a0d425167d01864f189a70d92152c030869c967f2cc45584b358e8e30e2598c8af15063c5c0004ab38d6a368a557cdc9162e4ddc58f8ab316151a2e42f89e114561b2444d84250d151c0e54d866b8b5e0dc48bb88811196234c6e487270e9e005c557927b0e062b445698acd15b21f8c43680470f462ac43358ac88e0716bc1b888810e4e595c5458a8f0e062a5c3d1866b150d2cb62f4801e9657194c8954b1589aa449257dc5a106e20dac8cb40698e9e04442f9806895c321b417181c109d60892561c86f1ca52b069648dd8957733a4a0f83510d6e1c9255cc8d31d1d030e1b580c2956f344463b4ab588c2118c5b14ab38f462bc2557c0810b5e356c4698b5895032a040b380069503555c0b381149223244415c44c186de130253ec7471936251417f82f5002a0a1a533c5971b6529862888d76949f1ad4a4d4a4b9a96461a51cc5ab064e076c37392390ac120763758eaf03b6074c2ba46cd86d60bd404685af01021b3440e801701d60a546ad8d3d0152009c0c488d125c528de15883ea94430dac17a835317ae05b490b4a0586d60bd41028a0494370bd4384885d0d6e5082502c35317ae27de0b680b893e716bc8c0425584aa056a4f5c73f191127a622587048edb16a43b649d78b1a331a367c5e10d9d272e8cb843d1377507c066487390e623e451e8c6313de15dc85989ba938f2e9ca538f2b13831ac4a1049b38bca25da4c5c0cd0ab925de3158d551e8d25c61b78c8492b706d4660425f8b42233c2f98c0904ee097a015c62f0bc214a439486ab147a269c0158544929751ac85346218b5e2202042c5af086a014c310860d1ada32bc8848b55010a083c10d8fae928f2ce47bb46fd90ea215437e833c92374384198479d8e6a1e740df8fd68b4f46942d381fb20b1242631d9148803f2fb400f9010920f1adc35c94fa91eb1c2c8a348e1903e3aba46cc16f2579169e2d38f8481a7034c2a4442f8b3610ba277cfbd09dd22c673c8a8e914b3a74634476d82ae1db2450c8611c3121a60208e5690cb016c50d405f90be017a0cac8690329215e43b9476820f158c083424f90c6093a3dec8730f7920b6005895a904722bc7bc481390c239a23fac7f51ce506e643881b8901b28645b0456b90ca15aa3d9c3351de11ec60058a2082d705ac798453190e614c23d6c8711e191be6870933e8deb21947b146e1808244a2355c86d20991a1e3ff87ac8cbf002c6c8465985d246ba31bc875171514ae4318dd2893321bc81b445790ca375a156c86105590fee43b863687f3218489b437f82160dfa1c0c58b22e90c8e43790d282bb323429541138e52044a08bc2fd0cb104163ff8d08801b0414006410b8216003203bc0770019015e02b800c80a30144006403980720032004c009022d045600481148177002405d4007800e045205bc007016d02e600380b8816702cc330865f18560c8a059c0b302ba0c8e4068bb482bb0fec61540b3806a00cc0ae91b505ea0c8c059914b001a076422e820b23de3ce21b4d1cb15950c8e0ae8015006a00cc8da82f50b064ac482881d90656232c43c8daa82bb0bd41b480ad07f237642d48582811300d401886650701018e07a87af0f521e1435780e301120614031849908da2b5c3a6815d15aa25140208ad915a21f6454d8acb1592472c31e91f282bb48bc3a6815d025616241918ae715c6432c56e43238646115c56a8a6114b2331c529445786464d4470a8041159617a422b889b152e28bc4d38bb288af17a431e8f5122a601b480088b286472a1c5768afb14a201b47a8415da45e05745758ae315b6293c2ca832282bb574422b815d15da29447a8806d150d057670a815c88af38545938b0915f617a422b446d8f521ebc07a818500c6233424c4457952e2abc5308bb308aa268c6308df2843f2c1c589862b15f1018e3d78ad701121d340f787850f5e03d4071818500c62b1c5418acb00822b342948e2d19a628ba031c7a9011216940318c5a830b02243a680e301ea207c3d887a90d5e06140f785a1232e04ac21e80cd043e15a430c890512120f14329928e843f21745f98a1a830b02244c3808901c603d43d9881f0f5e1ea43c2821f0c3216ac2ba855b044604ac466805d02823c0413b922f02522b6438c8813030a14bc543421f8112087c09585890d5e368c07180f50f5e1ea43c28ad5159a2b24565852f0c5609944e889cf18c628ac8f485e510ad099662c84ba843f2b343d487af01ea038c56a8785267a2b5c5648a8315a22b2c43184550bca18ac4e541b38e5e40aa0c2cac902bb424499e8f65147a318c0838595149904a65978b33164a2c1c52f8af90233165466340898f5e2b5c35787a9103e03d40448119025206146d187af043e48bc07187b30f0a09942ba81b302b909969a8943d08da18f4544924b156d057600385ab0c3224140ae8457251e4b5409d84f50f8506ce08c82ff0d5e1ea440f80f5011204a40c28da30c321ebc10f922f01c61e14314846d02ba43c432986510dce0334132834b036511b6ab891e726a250f41a28a3d147627bc5158e81107e218c547900118b90d164599569287106163d487af011223520aec5a11992) (ReplayFast.packedGroup 6 0x3db41b58ad515b229a43ec8a9b1ebe114e17481ed037100fe42d803f21c10f4622983c59bd60f441e2445388a6303425ec08307a6157c373843d1235114e27084bd0ab2114c276c6b3138113862af84bd887e52da1e2c61d1bd630340ed83c50662216c870848b887a1bba1e2cdeb03b6187460685570dde370c4e043918bca4d62101c3910b52244c35685830cc2376445f8d771e4214441018f69205d0e46469803a863b2e9431b42918d62507a11fc1d7048107de05385a503ee08fc33f86150c322f1c947801d2116157211fc1f711a2509405380150b4a2334878890500ba41b414884170886008c01285a31a26468ca7d8bc7019a24743148fe3047e1d1c2cc847d03fa09dc9e2824120c625ec1d68ab1063a39c451d8a2b225d0c765998ecf152d08fe8788291082e241405381f70886008c8d194fb019a24747f188cd1ed243547d78ad915063a945e3891d21e2105c482805d11a25094466831d06f623b438594cb0cb62ac411f8ece863b23446ff835b07de2f0415e8ad715621dfc55c8ece8523029c0fb890521e223442d288cd117a161414886510ca6008c0a08037078a449418e8b5d0b750c76270906d00ba3a943a8907326d2200c6ca83ad15ae4f1487c4291a302468ca7e423f95aa08fc4cd42178e1632c20fdc3c517fe110c2ae41f78b4a3aac053801503ee22f42c286510ca619fc96b8037120a0f141b582f5189607ec3a882072b3e241c162872483f707ec95682b7047a07540e580270872507a0fbc8d1119a16ec2d281f71db2438410b831d1209085e2d28ed921c21854221831d0ab907de2d280a7002a21ec10b92d70aba156491c8391165607dc50d875083ef0bd4a86829103f607dc2cf43918b4a234446684ed006623d465885ba842f029c84584170c2a133c87082170ca223d442e42178b4a3aac5e3922517d5029e2d280d906ee029c88892ef01021a3c33f8615262a422c94740a781b22f8c39385a511a20ddc56a88cd014e1b042a090cf296a005c7bb821709164ec456c8ad703061abc5c9839103a6076c37295cd004e127c211844b1e76124c51e89ef15a23254382439195aa03642d288d1014e150486794b51eee005c10b88cd09164ec47af8ad915ae060c031839106ee1abc19586ef21c251845a184172a4e22f43288814872301041d983db03b63edc14594610efe1f3c1c8448b86ee02b460991a5275e38d210bd0cf0b4a15044688ad50a1e085a1c8c3691131085e7bb927715ae060e0208369177a2b42053c04101b22f8c39388d1119a029c12c8183097a2b5c10b8aeb11261974584421781b22f8c46880a70e4e0ddc56a8acf158e09641b4879904b20bdc0208dad145e278c4d38041206610cc7eb895b0a99060e053825901b22f8c39388d115aa23342969507245e2ccc58f8b2711262c2434c85e9224d029e06c8be30e4e234456a88cd156216b405387511eee14b42d393b103060ba410b8b33163e2c9c58487990915085e05388d12a0d029e2d280d917c6233456c80a701b22f8c3a3801702ae23342d288d10b5a2ac4020872706ee2b545678a6915362b5c563879908661a144f189a712ca085c3648e2510a60e42342cad7008228bc51e889b1d522d342ef83690c523f44613914f10ba3a7c02b4217958e10cc02089e3134e25947eb86c9042e214c8fb8391811e309c07583691a0d0366468803b119a03641c884e18e8e16ea1c8c0d900761d440ab88cd07222ac454d8ad9047f509411f8a828723233406c803b0ea2055c2d280a7002e1c9c56a8ad7122a1f045c980ab15362b3c5348a830f3207041af878b09c2532c95e83b31a4a11841c88e770e4a19243429369264603bc1d689e9826a2a023e0c03b01b21d440ab89150f822a6a48ac8cd15b11f061ae85a5007603643a880a715ae1c9c56a88830f824f14567878b90e2220c5348a831fa22b4c0e082e30f2632b43c584e08f83055c2d294cb1a4a11842c085850c5219243298e9901aa4af49b490bb0f061e1480e848724c21f0456540d991a22b5c46685a500762344440894515aa07bc06c8acf06ba2b6454d8c8b150621c444189e905c6541c534891503823f4456984e122821e4c3c5c3c113be27845f28a09180e3cfc410878b07ce467a4f4d1cd15ad245676c825b8d6a532a06cc35d284a2b540608ab11ba23d7c2d6865b01b2412c3cc8b1f14462a3411fc871000103665178a2b12b23a146038ad880772b542d288cd0a8227a4468894500761ab476b8ed908c6134c11f80d90bbe19fc91c85830156573401b8ddf03a2080c3c291fd1aee3d7c3e78a8315b22a6c56b887110c615b206cc8d10b4a22043568ed91dae118c1ae8dbf01b2017403f80770ca63af46ef81d10f0a47f412d423f93d2169456a8541128a00ec3568ed9047e33822dbc141075903662d2858301b21f0a01dc5a511a223345c1803b0c9234043018f768077479c2db803b0f0a2e7c35789148b6f2b5c9178a8310c639ac56c8ad115962b4c5f38a9b1d92358c4f685b7226127a62d28541002e234443d8b93011e02b44f44b8b851a0eb24f4c8cd15b22334393873f15064ec43608f3d1eda29a454d81ed06be0b8c19e8b8b12ce18a44f889e911792e7eaeb8ad6972731ec2c14b8397062ac25c5d3b127ee28f44b2833d2b3a2b425c1d3b115b2565456b45bd9202))) (q (q (ReplayFast.packedGroup 6 0x5410c8a4d15aa29a439d8ad30faa1f5c304805b0dae1f3c18284890ad61bc228cc7891c5514461b886208433086459a81ff06de329442d8353051e418a168c6ad0a1908be37681a11ef5080e7e885d315ae1b5c36c87cf0652080c11789130b4a23542408c0b00b6392ca01804115aa3b3451789a711aa016c00a8acb159a29344af82d0845f1b641018c0b00820c1444085a50c12016c4648e4b278a08bc5c78a310d0508be36c86d70406302c1178ad523b22b1a117c2030db208bc440434b8e3a118c2c188c702da4682117c6d70db21f3c2d485a50406302c0208329060a0d2c1178609119221749e28e4b14322ddc3fc87fb04ee2b5c54189370b1e1c6456387f314a50d2e36b86d90f9e0cbe194930084070cbc36b86d90f9e0d2c10186ad0a221c7a101c34b0c122334373805b065e392c020820315a60c149e287f911761fec49b8ac70a323c1a3fdc9a7145e1a0a3fcce4b0082279c5c78bf91462226c5838b13152a297c7ba8ae88697182446686e700b60cbc725804115aa2b4c3ea87d70dae1b643e7830506ea1fe49e2834b19162e3c2b58a3111362c4a3fcc32901950d2e1ba832f0c12233402d86e715aa2b4c3ea87d70dae24dc645856a865f1b9c304835d0dae1b643e783290696216c35686b90816017402894fb28422f1c461854f15620cbc56b440b8b4236fc58a855c86971b6430482030dae1f3c194871d0e3e0d2c5e386611bb221746ff81fd21c20dea1a5c6090dae1b643e783290e3e1b9c466805b04062b5456987d50fae0d2c3fc94fb03f20dec5268ad7159a29a416887890e76102a3fcc5a10c121b5c36c87cf06521c7c37388cd00b6080c56a8dbf0aba135431284431b521bac1188a4d05a329a439d82d08dcf3f442e942039fa2174c7e88ad90f9e1b5c1bc801706ee2b4c36c832915aa0c1402d88cd159a29a437386ad1e721c7c23191ff04050cc62d084ed0aba1b7c19847ef9346318485747a1a70a29e2166c73b059a1e8466c46d99fa21b620c7c5e1031d1f066568ad28db32b6446486d88f7b16bc0db807701cd1e76433852f06c20b8c5ac46f58a2e2b3c37a8ac68d572c8c58286ab15ed1b6636c8fd101491e4e2cd843310be47d429385f90bf61e4c51789e300c21e7447947938a4e21bc42f88131fc223fc0308f330c8a409a3c5c595215d1cf6219859b0a891b6636c8711919a182236ccad30dae1cfc3a3830515aa1b6456686f194d21b9e4ec8acf15ae2a0c34d8da08db31b5c39f87470e4e1f543eb8acd0ad729a49e28ad70817412400b86f3159e2b2c34d856b1c16145c5638a2f146613ec6cc89d5149a12ec7c9840b0c62260a27dc3770b5e356c27d46d7a2322b52355c52f0f791a3e27686858dae157232eca1b2529196e17e8e9b1b46422473e93fb022e176c49680372416364a32bcaab15524ee46988aa68ca7169445e85850ca62ffa2bfc73f0afd185639f8f348b4701742d145bb9532293c2308a168b4f1ad442e90e100aa12a42308a991e4d168e1d9922689831304488459f8b3e11c42eb8b910bb5167e0878b968a1f16548b14365a0da153a197cad315aa3b8c54142a58e5e357c6a38d30851b2a6c54182e30d661ac435686970ab21574664805d00ee53ec0288277054a0a34378874d261e3fca146c85b0f0a0bc426c8c0d004e2b5c14683af0e310a9635886b30aba01dc13b80510ab2177c6648a830d5e216c0da86d911020dec0eb8deb15ae0f744ab8f7d156107d601f81db03ea1574196843d21c100fe197803f06650a86410882904f60a9471d422d8c5618d44c041238d56343c70440d1861222bc78b88711536143c53481c102ae3a94526884b1092211c4228817119e1d0c56b88d3159a167c56385a10e7200447c48365122e24f44e781e7045a048c1508ad301a21e4c2fb85f511b903462ce824f077e03448ea863921cd167e2f88bf48a1f055c2e882b8890711542ca8ede85a31ab456b8acd0e7e120c04582d1084a142e7bd86ed0dd206844158d7689072b342ce8a6900222b5c56a88d50a2e016c56588870bca12243e787ff117e2b4c3c48cd51c1a282c50880411b322754241826508964a3c5644489959a016c5658ad50a2e1cfc356859d14d2004479c844b090626346cc89d304ca2b24194848909c30154790448995ae2b3402d8acb0bca2a0c4318e1f09032ddc79042d18e7e1ab42ce8a690022022c4658a831cf62b6443184e1089612044c489911b3228ac47782d11aee079c11481b50dda1bac7a58bc50f0a412c6d68e2d1562177c565810926150b464418e5f102e1ab43e792bb0fde20ac0a48ad30dd614ac0da8229045a0a8416891d512a2142c31c88fd09122da2270c8cb15b2022c541873f0d5a29a439e87210cae1f3c3fc87fb1056079c38882090dd606d4114893d127630a45f28bd51b5e2ac456482fd07e202d48bc8b5c864b051417883250dde138460b432595ae1ab456886af15a61a5c01f832f06ba177c1ba837706d629a454d81ed10ea143c8808ab105d23fcc2d0930f011e0cf44b389f1064a2f9c56c852d91962b52287c2f1004a13540fa887f0de10c96568836b15360dd4534873306ee1a5c1d987e31ede27b44f88a2b147e41142498843064a16847f944e183b600fc197835d078e2ac44fc80250d8205141788eaf214e18943a488cd0e9a) (ReplayFast.packedGroup 6 0x18ac718871d243a04143c28ac90082221c44d8a3313aa12ec566462ba7fe22bc788805b1c961ad43ff871d089618ac42246d7931a39fa361c0410ade1b5c63186c313a235ea422d3ff1c96010457c821f155a2ba443b8c970dad18ae3158aed110e1822315c8af1e22016c72586b50ffe1c7422588450c5608b4566462b8c5615ba422c84510ee2a7447dcda7154918ae4da8c63131a274473f8a428c3f016c56587ff0d6a2cd454d8a4d0e8e1ad43ff88c908fa2cd438f81f90696079c38e844b119a016c5668ac913b218ac8c3861f18c62a0c4e88c8d11db35ec56a461f8c56164c72443d78d6a1ffc38f871d00b621740be8d1b243a1df40128fec86971ad43ff871d119a016c46483291bb23f8c981834b173a248c0b184010b522ac442e8c790082187c725827715ae22241708f69292a2a0c70f83d7028e066c56389a71a4e14a452948e39bb24bc246cc2fd22bd206e27686ec8feb02048cd81d525451d9600b84fa82cb16bc7c3892902ca06da369c36b01ae312a368c4610ca509e6356873f0dd5095612a86b50f5e1ba410d807b04f2448212ac7af04361ad44768a130efa2d9440182551322289a12ac6b504a91b1635a84610e4a160446c85848cdf2d448ad4575960a2b0c57b42cf8d7612a46c194d726d9073637486eb087e07340eb8575004d0a860e681d71f5503ce13d82a1059e253c4c988ff092a03cc31885c68c6b0de4040881b22222ce42ae86550da117fe3a689c6898718a4a038ea688b312a483c882c87cb12a45bb421d88aa02641b0896118c246246f9821d09061164b0143b9883a20ac20b8d56862b10942b04311889e1b4a154c6af214d0a0e34c8af084d74614104425780f2157a001c2831266000a0e3c01b15b2071c5158897119a392c6a641c7803602920ddc1810bfd03fe21e949a8053006c51588890772218c44b8ad9014a227c4668ec2803700a4337801b0b5630a451588890772218c56a9107113e393c3cc87850bbe2b4c56786af01fe0d744898ad110da3a2400040ff8772218c172830917aa0c440da805d0dd636fc3a68b308053234c00dcacd132a25bc51588890772218c44b82e51cbe441c44f87850986177c00d86c1005206d41418fb31baa3d2c47d93cf126a011c10981c713b2064c694930a8053265400d8a2b10c622241dc889f0bbe19bc61482e51b760c5402e80290e920d7460583090abe156c21e85890b5e3a9413b8ac91432174431a8ad1009711544394029932a006c33783b910c60b943608a2b1112227c88384c31cbe205c4b790dd20aa0f845698a35087a264454d401b959e28ac43183b906fa24e45658a2b220e570443188890772227c2ef8785132a19bc61482e506fa360c00d831500ba157c6df820f08863ebc3fa94d30046009449b923120f214148b0826b21d1006e51591070f0a218c44483b9113e177c6c182a30ea6130c72f837d127225bc17281bb0d8a23ec471894d124a0aa407885d70c52006c54d9089007203fc01483e504ae1d9200dc86307c21eb43b2804b0035266e1b08c4f1d51265651589952a2a2b5200dc01b005203fa4caca2b112e441c3c2886311120ee444f866f06fa2b3456a8acf13b2393c4828ad293231abca4d49898be23532337c989115e28ac44b830906fa475c337951511a62b52337cf770de628ac1dc886306fa2b3c7b686ad11a62b548838e4f0f0a2b4c337861493132b2c5638a2b077240524c1c8810ab60d7471b49818d6a29f2001c6c5000525ce93291db0a7e0a9c5e3495f9d3650824add3fb075d0fb6932860f07d92546a3c8fa90bb524de83c86650ba9246e37483e30f9501c62ad855d00e2110a081c1450282040c2549492922f567cab68354892f180c24b491580ee157227fc00b0d7a13fa488cf2f26c1241e14a8141004d241635790a71342241402d885d034a3da465788d4920b168435785af002a2ac4853946b0942129c4d0805b11aa21f443c860d28ca58dc42e8d6f115a3a841708a19034a34cc010877d03ba1f3c77581e715b209dc7af888f03722a6a2a6d3fb0bb655fc2cf412f9bc200b48b5863d025e2c1a216c7991b5a28a45f28a2f134e22cc45b82b10fbe05545a289950a9a12d421684948a9b25cc2a6803d1ff916b691782590b5923f63e98f5f08a729a454d8ad11e7a114a47acb3f15b123b6357821b0f5e284c3748e750f01237653c8a5d15562d2c57b48bb9bd60f3417e82611d36368c1d786bd00a21572319ce0b0c6628ba449c43d0cd9211e2ad855900fe2d545bc4829965a26c20fac08103e9205655885ad0772066a2d1d0150b4640420fdc5a1251e16140b781fa89d713ac4f647f980ee156a3f9c169000d13fe3be878109fe12aa3ebd095116508563e78fd1042a1c723ead2c507511e765a08ad88e230dd474446f1812e024c5a346d98e22122236bc53d13622fb467a460995f22b6c6d38af08913080c56486d90f9e2b5436b86090912232402d8ad315962b3456b89d9153608b42c884bb10ee27444e78c63145615bc6d8844b1e722b3a373ca4d1496099236cc2030c12016c8e746838a5e2b222c7caef15462bf45858a8b0f3a2952244c6091192080c244860900b62b545668e4b00822b4c5648ad7045a35ec69a8d5e8ad7166459a81ff043216cc42d80db19d9122656687cf0db21b5c30488c90a22)) (q (ReplayFast.packedGroup 6 0x332412b85891e6e112c4648ad91de622cc51e8a3f18c635cc5668cd50ae912766b989b484af010437483e30dda30346f581a504ad0f1602086eb0dd2074c21e9496821b043402041c389e6127424380410a4604361e281c30219148e24e84f30bba148a41ac6ad19e63adc321474ba9be462a39bc0410d5e1ebc348c53b0dd119c6020860d00a641e42ed8c5b198a41822eec041130e02c439388d1119e29345668ad5159228442ce872f15a2174c56a8a830082261c5268841107620f42e88277153602644d789b918c625ac51e9189116617060f38cca8a47127446784a289e713cc24e450b8a161cdc512450b94f21cb459144f3919e2b3c39a8ad4893b2b5c24e95a8897b02041b981d9007d1276020849d130e542c1b383750bfe447a24ec49d09472b5439d8a68893b2b5c43184979506022ca088ad089231ccc547448d8082157466484ed13811086128868c847f0a4c11f439383f23d5a1bfc6ad0a150d9e0ec90fb06ea2fc42aa803e84a7210c41f883b1cb607c438042518e960d9c4e3424d8d5e51ac37741c380820f140e141c599024aec338803681371234420824d0922170404d41c3981a12f4020410f80fe051a04dc843107a23cc799839304a2094c47f809b11ad043602094b7087e01041e285590abe020c2768eaf0dde076c0e980272842136c79b88350d2213d429141038c06040c27984ac8207180c0e140dd85fa037401b40d58062043c081800b06fe035417b862302e21774210885c81ab0dfc029837f0206002c251810f0062016c3c880d50c5205c4954862310b604340e28a3b14560db44a8855886db4d4ca1285df03622b5a0e2c05b1c022b6456989411e7e43bc1b681c4821b040c005837f021e00c406a81710c46216c02d8791255238043148ad926a6128ca1280330b5e2b5c08690790bbe15440d88423145211ac5f280871e7e43bc0e2c2090e86300a086c37f020600cc2e68dc50abe1274010918081ab00c4087837f0f22016c56c9353092e128ca128103001600cc2eb85dd1eb2177c3078dc50842368c70080d515ae57040d88a29021a16bc0c6817307be15b49a487cf09121d0c74a410da84a016c9a981b114522f947008a1100b62b644a08f3f021a1d0c2e440d595b24d4c05d85af01aa1884642872711aa406c50d937503891e4699c8f59251d0dfe081879109521aec83c926504c2535c14c8d2081bb0fc431140d581ba03542ae41b1ab82226a081c10f0206175c30684a327d6016c5bb853f036209843ea83c7284a0ecc24b83f107be177c56c84011c022b5c441889f14522f9450888b6820706c45bb817102de476c081907883632ddc087803313fa05c41d881b106fd040e08783ab0a7e12844e28103004d1276005803124ca09b483c855f1a4212745bd91be8947043c018934f094649949f5907902e229d42af8a7d093a12a4013826d0282348253ed34f0cda0dfa53ac43d0cda4c2a251c10f094610f45bb866d291a14fa251d34f021e128c29f885b05ee0f8c3a683d90dde0a645c544a380b62b6408783df02e20fc420085d714ea380439f874918a249ac18284a294eb00cc1f18eb30d6227f24adc6b10d66256a3cbc7970f2a23ca2f3c5cb0b8e3e3c2f388f694b317945688a5915050d862ce836110c60b8c51e8a3b1482259451589d51caa0e4444f90e707ce396c0f881b894df1f646188f9294b3218c171852f1e8a02642c99187129e33344d886990fb228ac4cf8934929f14bc88d89b7125e0fa44d889cf1476461c4a74a5395b23bcc7b28a3d18c638545648a4113aa2b549ff953120b6294c2f084ba94a724345804a4b950e14bc5444991919e225c5918699145924fe71e8ae285070a0c57946fd8426479c7a487d90df924465588dd1122109ee8fa8b16824f09ec8ea40d383da00441b189a7127e27bc114822b12f209ec56e406b86c6282c5178a3d1dfe227c5a68991024e01ac06948198e662062516cb1b119e2c7242acad523ce2b443ec8e1515922b2c5348ac70c7a07b422a858d19d5143e5438a890a1e291a064c0c9215d206622a81ed013216541b18df3103226e442a8d68944729b45378a7514f20464522470595e62c0452c80990b2a333237ec1ed116628f44b289ef0e0225e4382885508aa29441b181b91caa1bf41f38091089d04be6f0863d025e2c1250dd4252b82226c5148be512822846566822d159127de51e89e793de318c2418ee114ad23b652089d511d900ae2c5802a93a71d244e0c7c71d5d26860e08bd286af0d5c4fb835293331e0c27e8be0932b30b489c4993950216124c8c89f055a0f0a4a7c2b11bf234ea216c5e90a52220c3cc8d7f113628a45f2897d19de10b42e2475986ee244c39f90cf01161ab46ae847b17e20b440ec911505ee0384a3084d7248a187c46a87590f9525369a789ba92731d340f7912d06ea07642ff80b328ad24d644385e51c5a227c2e185c5050a12dc09090dc92672b6c2f08aee8fab00c401987d5185d1fbe804809d0fdd24a665e8ad6924b487451649238d6a1c74b0e84c7145912564cc849491f723ec55646938c5628ec51580290d260da61b48845a39a36b2315c7d704b2124a13ac275106e1df21a5c8c900b62b5c1a58aca8c3f1bb420b8bc286971d1c35a805b119a1ffc59a847d0e3e07e41a5861f011a232472588cb15aa) (ReplayFast.packedGroup 6 0x7d2062c0c5052a086e02085af11a21d941299110818b233c56a88d10436031402b8289232a0f7c020883b107a01ec55888c915b231545688acf0fb245c40f38e0913e228fc4598a11016220c2144c8d1159a20ec10d829511922b64243805715a21f640e1883f107a22d451e89ef0e02079c63180c5089e0a245658ac9149a164c8c38ccd109e2a6a144c07b00822344420860d0512138c2ea8589275e18a45649171020d113e02088c915b201ec55888cf107a02c441887d308a50c7618e92208437232446788d10082086c14a807b0162014c02b81c315aa2b6436c883b107a113c4f88a3f1ffd113e41d8ad10082168436c883f0dfe1c0422581e70b0216140b78669275e45c48404295818a465210dc053089d03663c38e1a818b232427988cf018a015c243867111a2036414a410d9de6086a06cc04111a22b6408688cf107a1abc3d7906126f61dec3c080d90c3a37ac019850304c21d3443c887b03123cdc558801729363afc5419113121e114a14acef315b2015c14a44f3890e22a427986af2a4e1e04699885c89e7031446484870ce22344227cef300ae233c56c8295907a086e816933a81b31abca93878104361cdc85c40c5890e043446780570082104422780d9119e010402b8487021a104422785a10162232456c8671038620fc41d883d018a365c878855d19921b646f58c0d1b8601dc3588f3708ba2174377844b27b6284c14a849d178e02ac5408037175a0f7c42c8a3d13de350a24ecd210cd10316464804100ae121c0868411089e233c56a85a101622b6433881c3107620f421e80cd015657343598ba9060606bc7af849d018a16043148505068a1e0c88140c5919e20f441d844b018a216451e89ef15a6203c568449d8cd24702227c5a1232e1774a8880cd2386329a208c041071e1684058801711a205944e543e387c610f457d43e395f60e3c4dd4253810237ac45582f283bf1ac4a16878e833f00940ef4095802207b41b181c3108620fc41d8c2304520254048893d12762f444b091bb1a32094c3af819f089d0aa607a82a881ef210441f8f4c80af03dc02b86f307af46347b643738ffe05f207bc05710f203da179c37325e508861f98221186d0b16a10855a85130104306910881ef015c39f83c500ae1d1c00b804107ae234427d873f05e60f8c32e8487082201ec4648f5f0e862a6c421883b0fa620f456c8ef31d8228f44b2833b1a562ac43d981e715aa29044ea8a3b133e0a2425b8785112e0c2429c884110ba4384162870f1e4e10e432394b70bbe37ac2ab85c504e60ccc07b88f728d621ac3c3963c858b010439284171592156456685df09750a2656c8ef3002e010427d807b090e20f42798ec1147e35cc56a82c50f9e28543bd8deb05110b1654d81c3058a208428b8a5487c7010432e885d25ea2a821ebc87b00ad0b1656a81c310762b242ca8099159a2b2c66a849d2155015e1628057078b56a456b42c5858a015c24380410d5a022c1e289af0b562174ad9866721c210f41f186ed0642157c7a989c715b21ffc7f583d6938f022c457c8af11a926be16286ad11020c6e020885d21c20c6c59d46118c22168416b48dd9626218c545456f8d5a056a17cc0350062339a162d58d00ae2b5a10aca7b10c6298a04dcb2f10c62a4a02bc057232a010404d83770c41026e04d80570ade217402a8057013615bc42e90e1058a0be42e4841700f62ac402088d1119e070c10a855f01060c7c456906711921e1436c8ad91c0626bc566421580ae026c2b7885d0082085418d855311010856020861b0c8e177c24388d10822015c04d856f10ba438416282f90b92105c03d8ab1119e070c420855d0b12232443e88a715b23bcc199821511ba2b3c4e3946b1579271e4678acd15aa270628b8a0d19a926be51f89519ae6335456a456f80821ae435b82f3284215bc30d84430e2f21f42ae456f8082148e43e855a89cf00d442e919320ad104603d80410c1a014c2ea84e30d6a3a7c768409b80f6015c4678487008202c41c984e70136183400785d50d6a3b4204dc375119e010400a84e7006a4abc26e807b058a23247af8ad917d216240588ab100ae2344420883d1de6104477d8acd159e1f3c4008717147621744b7899f1202438456a8acb15a6102456490851776026c50f44e791922b64020801517d20dd4058807b058a015c46888cf0386121c2718ef308223bec5678eeb147a1c5c38d89e310ba43847938425087215542a88647296e0ccc3c295ba89c7183449b44119ebe2b642c48ab1108220ec41e8ef31df62b345678a3d1476318c4b7899f12022b5456590851592287c2b7844b09ce104438e86b50db22b4c04d8bba858b015c46780410a22138c03d865d256a4acc00a88c9275e0b1410c44e380ae465212bc5931499019e57f84e31549015e02086ad04ae10f4a4d843f10ba148c2d780572a9235ba02bc041130e005c2d7843d0d5a234430e8deb0aae229c6ef80570b921ef403380332825148e02086ad04ae10f4a4d8487021a148c2eec0b10aeb0dec6054523890e043402086ad04ae10f4a4d82770ce2234441d8f4103ce2a0c54d8acd1592293456580991932461a279c6d915aa070c5668ac9149a2b2c54d8cd5093a461a12bc4870ce21ab402088d1119e070c41d883d0dd20f8c3c28c0d0f5e37ac36c90f110ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267c51e89a70a5218bc2e185c5096e048422b8d1721b91a767548bdb1e3d10ee293879910c228f451d89e3134e318c51586c90a961a7440940f581ea10eca30861490ff2c349ff8cc715dd07a60f48eff15b921ae59080d314ed214643a8c828f7b04ec0c6431d9ebe2b4c56a8a9b15a229a4174831c8e8b1f3c63986d88d3b40f434e44a79eee01643a2898111a9101e733826127f61dfc08b84a7006d090e8cb8e9b1375078e1b785630136091412181e317ae45c41ef8406816f16042c2816f016d13ae55b8e2489cb1a642758d1887731ab464d8c39167a0ee450c42d582ae15fc2d487490d5a3204045801711a613945ae82d5156a1ef4670480589561dfa37cc2bb18ad199e1f98ee6816f02dc5ff86f883931684466805b0f0a4f143338805100e00dc6ec81c9251e43c48cb90c7228e067c74f95b32459199e9e28785119a016c33388510b4221fa244c8cd09121f3c02d85a10cce067c36a886b10ff135426591970aba1dec74f86bb284121ae46684890f9e016c428c617224a1a22427c84f08161aec35e8076909f213c34481c916d9213e466805b0c2e43c401284cb0daa1deca9388051bb200dc0558bc6909b2a0c0148a091d8920fe22788c68c4f1ac4ad9443b81ea252a168c0430e7e31f4356825905a245445f88da921c210ec313957a907b3ef4479483ba1861ab439f8dbc8eab216c3aa47f58d5e1cfc3ff930320823ce46bb8e31243a1dec50a8783251648a494c82088b731e2444389fb145e3ad42dc889a8f4b04dc540478b8d5e11b4375475fa44e0fcc61b89e918251d661b380e08c871d1c465836f251a07fc2cc8643002a16bc06d856b11820d62022c08b2b5201123aac6b127f6533a39bd32b23911c2607a89048d573a8c58643e58c1a419c08485bf07ca167a327cf151df22b12233d21d08ce140c3bd445d88ba385a12ec61b1bd618345bd927f04b9059e0af816701d90a3e08a8050848b090c1478244861f1f84327422590da070442f82e306be0c3c5018c290f4a0892348c6cd017d1a165048a0714562f9480c8d6111fd19c6939889e850f1c241434667a1e236fc0668689187a54aa094d0f1025236fa32cc3790c41185e2d090f11992189226fc41d09bd03863a6865f06ea076438882b5002a03843ac919925fa0ccc870945b0dda0a6421d80e30f951756357874d0696061434844f38b5204ac00b81650ed90ad60ec874d06ea090c12382b508f6433466b8c9289c71cfc35688cf193630e459e81ff05fa140c1ac8c891b2906ce4f78c630365137e22e937a891b3c9c5bb444f806a00c43324073a73201cc57a438f8d5a460c37543578fb21cbc7e7433186c618da17fc3630cb234447d142958f1227020b0c1610d550a2631485d91de509c63fa80be843f0264631878b159507f64f78fe8838720fc41d89f11fd104a630b80cc818b2c4c42f8b0a812b09c40fc81fd20b200dc9028bc6809f031456b95a9012a013c54d40d79416281c4f78be5060d013e1c7804e81370bfc1ab405797f6304a027c295018a015c0e1848700820c94027836b01ae0a24358833101362334469958d02520e1484192570c06505204dc8dd0326016c46586d90136113c2718841107e297c5928af9043e43d20c9c8dd108220fc56c819310c6297c5928af9281e4dd487a433190fa013a0c9c841107e064a144c36f06d60104a4d843d066221fc7bd40d780821abc031949b0ef63cdc281846a809f010402b8295064a03140e1804f0e9a17fc06b86af00c603fc37440d7808204ac2d588dd108220fc06b8ad710c6064e68188b081af010409585ab0b12016c46586d92b1a2c9457c821f01ed013e0208057052a013c06b86b1087a362c44840d780ae2864a4d905129f6035c36f94310325035e14a804100ae0c9450c9051135a53eca4d86af08d2013c2d58589018a070c243855f0bbe064c21580d7244e21440a29265004e13441448ad91de613cc24684df164913ce7fc8aef01ee2c3226fc05700820a54192804f29361abc50c9051011e53ec2af85df03262144932842b090e031423489ad01ae489c0a2802709a20a2456c83b30b1220ec41e848d16422bcc58090ab199a26c43aa90c4891b414404780410b56162424684de85130a24924835307620aec31144df8db201042d58589107620f456c8ef3109a29bc56a448d91962b647798ac908aa21cc569404f808222041988a1929365444828868f009e1a12198c0410d6210f46c58bb8864b16841f1812b06361ac421e8d8b232d0c6e50c941f20a10b2ea108f43242d025604a8193ab1a064a0e4d1c3019902560e48095066a0a5402b80150d1a29a20e4d5a90327031456b4095866a0a5406280570082210c41f8213012a2b5c42f8863159e2a0c3a48ff30b42302c246831b0dbe216c2768331064a36fa04ac0c515ae02541098335052a015c2438041108620fc42f8863159e2a0c35780631fe656cc2d088e928d60c6c041803e812b2b5406283c5018a2b5c2798295149a070c36c883f1a3227bc5058eff13ea25ac0f6884310760d8c31b833d02b22b4c3c4954d10420b2c26f88ff126220fc0e18d1910c61b044f68901107a1d8c04a8193039113ce02b8ad089c7218c908444f8db2335450589ef294a218c9ce4295818a0f1402081f52a150a265ec88c11186141a0fac5af06ee) (ReplayFast.packedGroup 6 0xe1c465805b1596221c44d8785202a0ecc56a81a11b3a382c1b7848f159e284c13c4387803e14b456685f11466275429c9341142234520d0c05b10c240546ce83b305fa0fcc2228c368297052c508801f00b62b2c566838703410e2600f805b15962b340d0c5f1119606821c3c14b1422007c02d8acb110e14a456685f10a72225c1d988cb15aa345c4e889cf10d2267c02e85c5244e03c461b9570834340540d08a3287032b54567863315a1052e0a5801f00b62b2c4438acd05ab232c158c5f115aa299c567414b89e6007c29c889705622dc40a586af00b6362c75842d18d5e11b4168414b8d5e11b43a6814b05a3527c3c542b1823e513a148c789079507168998ad482970fcc17e836f0cbe0d541488da2823f232c00fcad9003e21b456882b1023e2b342f88ad9007a052c29c874305a2055c75282d50d5a0714314862f13b62b2c5e18259036a2ac44ab8a8285ab00f41688157023e2b342f8801f1092225c29c85ad10c236d416a8a2f134e3c1c67b8a8c85ab55d455981b0838b00f4168815702961d0c158811f159a17c456c801f1092225c29c85ad10c21ab40e28db505aa10942a289a3134e25f45178dad113e55d43c283b304b20fc47d98acb142645542e242d58e860dfa168cf17003d0ac656c803d003e21bc9e78ac902a3055c260411f95b200f40a5801f10da030c56840fb85fa22cc62d9206803f052c01e8ad910c214e444b801f15963ddc12c815d15623dfc2e884a6803f052c40b8acd15b2225c29c85ad0be221842da85290c5e007c1be811f17ca25f445b88b3056235842e185c509d203ec1c48b45124e1d6c20a87ed0d4a236a08fc03d159a225c29c85ad0be221844d18a29113e36741d982f5023d007e5668ad90c5e14a401e8335112e14e42d685f110c22ac40aa82fd134628a444f83b3003e2a0c08fc36b065a017408f401f959a17c456c8861145236b444b85390b5a227c14289cd134618bc294814b102e3dd472f859722ba007c33b8a3b02a23c220aacbe512fa22dc45982b10b8617140aa84e907d5069e52081a193aa522a07ec0fd15b1052e44b88d481fb2b2c4f28ad4807b2b3456c88970a7216b42f88861029600f45658f770e7e03d407e884910e23804554859703422b5436c93f10a2e0fe46d28e0d145e109439d89a7192229940ec81ef2c69068607e8e0115b221c44248539159a00f4565825915623ddc0a585f102ba29fc4c48a2f134e58d42f982d481fb14e4566803d159609645588f7715b2225c2d685f110c203f40ae8f7f114a55d4ab88ebf142228bc51488990be625644b6827709de2a0a07ec53902962b3401e8acb01ea09647bb86ad0e7e2b642f88861112e1b6407e88a31ebe15b207ec1a1142214e40a58acd007a2b2c07a86d910c23ddc39f8259156203f456c85f1084a069c7bf94b303de28bc51489a717ca151c5a692fb1491069e5668ad9034218e450886290a72052c01e8acb01ea1b647bb873f112e31f44308259156216b4168913d0afe1e9c2208ca108c612c42ec9517006e0a740d38e87169a2aa49f88a650d0a3c720d3c63b0c7217c44308a3b145636b444f9013050a2daa0d0c53902962b3401e8acb01ea218412c8ad90be23ae41fe8a3a81eb3ddc356825901e903f62c493ff1b6a15045f18f7e807b225c01e8a3d134e068446e80fd11a9068656685f115b2218401e8a3b145618bc294899f1482275451e89ef02961b049d880fd0342165c68b846f23622c8c49a8477101d068601e8a3d134e2b3429485f110c20e0207ec03d1482275451e89a7147614a40a58acd0be221841c08749102e17c456c8861145636b444b85390b5a18bc294899f0b8612dc44f82850b8a04843c286c1084a23cc49a8dd50dd2247c32681a70d6224bc01c8597070e03f48a48b2c807b2b3456c862f0a52052c44b85f110c222d401e85970a8a10940d08a351281068656c93b127ed00f6566814b116a2b643178529112e14e42d685f110c21cfc35688dd11661f3c79c871f0896187c0d0803d0f0a185421283818b2e151201ecad90c5e225c29c85ad056222cc45b85290be221847168eed070228bc5148a3309d225f44ea85c502aa2d1449084511d5200f408fc5970a9100f601e811f01f911463e786f315b218bc2948539153e165c68b83290a8a2aac3f68039084e05743ad88db08a229fa46ec14b0d5a1cfc5668ad90c5e14a42f888610a7221c470085970a8a109437487851c5a28cc4ea8d1715560574b1a85f306fd22d656c862f0a52225c29c85ad0be221844d189a712fa28bc6d6889f22fa0a142e281210b8612dc45b88b3056205542748b6a9163115c55248918db234e40d8414b959e2b342f8814b159622c451789a70a72225c2d68a670b2e33dc5668ad90a72052c56582591ebe225c2d68891116e284424985f1116228a44b68a2f12b22ac47bb886115362b543a1815d2ae23dfc54184ef03de47e20a5c89115b2225c29c85ad0be22184294862f159e165c22b89a317da269c4be89cf145e171433b8dad113e22d40a5828527622f2245ac6f315b2225c29c85ad0be2382c6d88a9b0c5e14a44388e590fda268c22b48918be228ec51588b111222b2a458c861112e14e42d6889f1eee0964ab8815d24f9224644b85390b5a17c456c8861147628ac0d88753113e36b41428a4113aa)) (q (ReplayFast.packedGroup 6 0x2b2c5668ad103022b3c313866d0389057e3f983ae82b32b342cb8acd023e007c02d8acb0be2345c443852910c227444e789a71456267c2a2889b1d9a49f42e184250f0a121c126414b823e2b5450880e7159a17c48518ac880072a0c00f88cb02be09e40d0814b003e016c5658acd000603042d48ad50a8209ac0ac835f14d1056617188870a5217c443081951cbe0e4444d82ad038a29a43c28b690b2e145c357892b02b215142a48425084e2d7c37786a51426401c3be844b100e0c020acc1ed05c6268c5f68961139e18dc8c4867d02b205ea0cac2e3110e14a42f88861145e28c44d3892f1ae61a8c3528a690b2e45741668b5f0a91000e0af8279034203bc00f805b15962b3413b8a9b05c6000c16a8a2e800714e46da88870a5217c44308e5f11362b540e28a4d157e1e143cf85170e5e1abc0ca8d0d135206d4001898d20e21bba16ac01f00b62b2c2948acd0be214e4581427981ce2b4443a826b81de2a6a0d0c11f04d603bc00f805b15962b3413c815f159e221c29485f110c21a6416a8a2f1c162aac17181a085ab14a44d3892f05c622c213cc0e7003e016c5658887159a17c413c8b1714ce2c8a13cc01f01de016c5658887159a17c443a8aa514ce2aaa135c01f00b62b2c5668a8d0302232c54941a18b2e320a0c0c8870be2299a0a5cac90296057e0738ad082972b340c080c101de039c99e801f00b62b2c2c588611e8e1b3c414406780ce2bc2073c1a1003e016c5658887159a039c3a182b081cf068416a80e70a72052c50880ef003e016c5658887159a17c443082790ffe1ad40af83eb0e3d068616a814b01de007c02d873f0d5a06843ff87f51186057a0d0c01f0e7e068404580e70a72052c9a08a1101de016c56588870a522b342f8886104d610942a289a318c23e02135c8970d5a14e42f88861114609ac44d42d581ce052c50880ef159a17c444b82d51356022c3ac42d5803e0d2c073853902962844077805b1596221c56685f110c209e60d8826b9f3228ba0d0c0e70296060650880ef159a17c44d5414b959a007c0a5805b1596221c16a414b8296007c356834b0e8e039c02d8acb0a522b342f888610a72225c6da8015119611ec63e81810902118421184250a8a269c5178ad507f22b4a0c0c0ef04ee007c02d8539112e0c5a0a5c01f00b62b2c56688cb02961b640c0873f07f9052e00f88cb00b62b2c4438acd0296007c3ff80ef1196068413583290e3a33ec13c930287fb09ac00f88cb0342016c20a83fd0ffe1fd42bd871c882b14b400f43fd803e232c36c805b15962b34430838995a61e2425183ca84d7007c07780e711960684440837b00aa21720c0c897110e17c443081808343225c00f805b1596221c56685f110c21ad435686d90303570464581b10ff628c4266818e82bf20fc38f919310b9039e00f852d159a205c00f805b1596221c0a5801f034203bc02d80e706961ffc35a93030e3a1c7c0c0815f06523764697899882bf20fc13540e7803e2b3402d8acb110e17c407381ef142211040af8ac911423f6a0afc8170829039e40b86d9003e2b340d0805b1596218429c80e702be2f8ca0183890d5a29820afc0ef003e14e441f84450d5a3ce46bb8a270c3d039e00f8acd102e0684077805b1596221c2f888610a722024405803701ce05d40af845114224ffc2228d370cee1ab41d989cf169e34fc1fe4451803e16a447140e7803e202c4048037002e14e422885a917c602ac0738e3316ad114600f880b1012005c566881701de016c56585290be2218429c889714224ffc22286ad169e0ddc79585c90896504c30f88a310ba56cc3e88321145e03945648c630ae1111640b8acd003e016c5658415910e0ac20d0c01f11962b5446080ef00b62b2c4438529159a17c40d0841503de0d2c50884410e3a112c2228ac91142273c25d44458a724ffc44b88fb0c1221dc3614441910e17c443086ad21be06c220ac1a1003e232c460805b1596221c56684150e3e1ab4158441581de0fae3c692ea8713322cae083ca84f31ad4820871f25d6464c9b541a1803e232c02d8acb110e2b340a5c73f056103be00f82791186007c465814b034209e445f81570a7203bc3a3856a81df052c0d081570a724ffc00f88cb04f222fc508837100b62b2c4438529159a17c4430801707120bf48d4891706aa081428084fd285a3ce474a86b7235621e43708a2f1466269c4ea85490cee01740ba80ee871306840a58279003e232c0ab8a1106e2016c5658887159a17c4430838907d649f46ce82f5009a304a1f5c0170a724ffc2278529145e28a451989a712fa27542a485c30cee0174243817501de1a1c7c68e0e8713052c0d08157003e232c56a8a11159a17c443090df1d9909e60a581a102ae28441b8801f04f220245ec891705ea0bf4ab8838884f3007c94c814b0342055c56685f110c2232c3218279146627540d0801f11962b54566814b02ae28442f88d168343052c00f81a11582007c0a581a1070f0fac1c388c687d7202440592cd006e4ae485a87570b0d02ce86c8dd901662f64404838681670dac17a8151182645c40598a00870f2f642318abb0b0d09e602d8acb110e3b343fa927c8343052c00f805b1596221c56685f110c20e1c80a889b07661e1446581a121b2335c3af90b91d9a1ffc7ec41a190c22b342f8801f0296) (ReplayFast.packedGroup 6 0x2ac47bb817b112e000c46685ad15b21f3c3f081810f2629a20c0c7470e6e248a0acc17b15a903be0bd8ad5003e052c035873f0a72225c0bd80e1227a32dc077414da34234bc1d640ef9592000c466814b1c02007c03590cf0a72225c0bd80e10fa616b456c88610a4e03bc565825901ea2ac47af8fd11c062a6c51e8a3b05d22594515892f077a58f440986a90d4e027446b40ef8a4e000c466814b003e01ac86795d10e7e225c29c85ad15b216d42f480ef0c7a454c17b8efa80d7225c00f853902f6038400188cd15b23ddc8f38acb00d62b540538855154e275c54f414b9b16007a099c01f17da28ac2d1412f945e318c3e4406b80d6034e2cd8a4c80d714e47bb8acb0bd214a444b801f02f603841848003119a16b456c886114d2293454d8ad11e7a2b5400880d300d503be00188cd1c0214e400f913d112e05ec07085ad15b214a42f491530c561f3c36c8d7704120b0415d89431ebe0cfa032c6510259007e0bd80ef00ca04cc00188cd15b214e444b812f003e052c12c8ab1168216943248a830b023a942308a4f2b8231c4767414b959617a409780ef0266000c4668ad910c214e40a595cf0b36291c522857d15a9052e56585e90a5204bc0778133112e14e400188cd0b5a2b640a585e90a522a346d38a928297218429c8897175e0da46d38a2f14ae269c65a401f8266007a097c0ef002a01940998003119a2b6444b82872a0d03be0328133112e14e400188cd0b5a2b642d888d315aa029c07784a70b322b2c25c85e90b1a331c13d40ef8006019446980a715aa251409988cd15b2225c3a880ef1681039e00c879280cb000c4698a83029604cc44b85390006233456c886115aa01942d880a71c02053412c8acb06d2039c514837917ca3e0c09793f6829b000c099814b1506019405385b1112e14e446685ad15b22ac43ce81c706f228ec7c18ec11eee04ba032c003119a14e456a8ad904ee05347bb82590d6a2ac46e88f5f038e258c51d815910e20ce45a68065249505665528a490f3201b438c414d912e14e400188cd15b2218456583690bd228bc4d38fc280cb1f3c0f3806482972a0c0a58133112e14e400188cd0b5a2b64430817b014e2b547e88e010d25052e0998003119a2b6429c88d3029617a4565825900b22ac40cb95948297000c4668ad515b221844228cbf145d04ce00188cd15b221840998acb0bd205340a588d315aa05649d88181034228a45f289410c522b4456988bd08960a920c0c159029a052c00185a511a6029c0c182770e9a04cc56585e9112e14e446685ad15b221843578063032a1bac55895771ba23d7c0da89571456301c53f41598006052c2d288d3119a053429c818315aa3a2432f874d014e04cc5658ad90d5a3b6476b81590c3e1c6c0da8181132a481448e41818bd2218429c81a1038a29fc0c08a48838b28bc4ac827715060b8cb2041a19abe2b4a0c1c14b0006169446980a7029a060c1bd89128307052c00188d3014e05340998acb0bd2225c29c88cd0b5a2b6443093b1122206547e881a10c8218fc0c18a2f147a40546d694b110b20a141e093f107ce23fc0e28797165107161568b6a8307000c0a588cd15b2225c29c85ad02662b2c0a688d3014e24440ca8fd1034218a445e844b23ce27bc32b818323ce297453c80d3164506868f393b10bd22184ab58d81147a28ec5158dad1abe4fc44358a5a832b234c46686af00c6532c26f86528297052c0bdc8d30005052e0a681331596052c0bd8ac88297000c4668ad91eaa052a0bdcf23029a04cc29c817b15aa2b2c00188cd15b2331c568414d800623340a6873f032a1d240998acb15b22b5456489d715a106560a6874d0e9204cc5658003119a2b6429c8897014e3a9454181a1062d05360998acb029a2a0c00188d3119a1694095894515b206549258ab103430bf462d8a4d030301b40c08ad4832b000c4698897119a1b8c1ae89450bd22b644258ad5149a01b440a82fd18b6060656987890b363d420a6c003128a0cd40998acb119a2b640a688d315aa17445268ac902322b420a6c1331d4a2a0c00188cd1e2e2b2c2f48529112e14e400188cd0b5a2b640a68a4d159218f467c81551345053629c889706fa0c5a099c0030a7204cc0a682591562233456c88d32b2905ee356873f0c2504ce0a685391eee1cfc00188cd112e04cc70088d3014e0dec37141338006234c29c8f770e7e225c07a8c7d000623344a286ad1e2e169461386490b023b64371812d0c3e507c26981d126da176409987c2829b000c469814c82b31ab439f92ed1e7208c430f414d8a7209640019571156203d47bb88cd15b21b640a68a3b0ba2124a0a6c8610a72225c51581c70ac9052e5418a4d0bd22b244788a9a823f09d43bd8d65048d03be17e8003119a2b6429c8259159617a429488970b5a21844228a2917ca25f4564863d10de42b419188910b8617141ef87cf0d6a121c078877b0756347c4c740e790c22b247008acf0c7a10b4534401f95aa2b4400188cd0299000e20a814b003e03bc0ac8629159a047c00180e700b62b2c4438539056211b4357927705a22174870817b10f216020bdd0c7082e0932077cacd023e039c07781c5164103be08f86d9159a052c00180e701de007c02d8acb110e17c443087892896299c1e58b17225a479a0acc00302b2007c08f80e700b6))) (q (q (ReplayFast.packedGroup 6 0x18406b8acb112e25c45688309025a03cc14683ed0ab104b654d82e3159a000c563874f0cb229342ce8ad910da220c184827710c62b3c03486990e56284456487a308aa08743f58b8d145227341f482a304c503ce0018ac715360b8c0308acd01461d3c32c8a4d0b3a2b4456c886d11060c2413b8863087a03cc5088ac9114a115410e8e490cda2e3451489cd03e22b4c1f4889f0a56439a079c43d0e9e196400a8ad904be04a40668b770cda0fb493282a712e61b7c16c87910582090206bc003158e018444b80a30e9e232c4b88a9b15a22b6443688830cb229345668863061217943178a59114a0d84564894100d2224c8cb40a395a201845668863112e2b540518ad900b62b2c4ec888701ae2b3c1c08e0b0d321e643949127038228c45148d7312fa145c1e58cd9086210a46f287dd0fb603ca06bc06115a2225c56a80a315b2016c5658acd13b2056406b8003158e218c184814b025a13cc8cb414b82962b320acc003158e2b342d0814a81af225c0308acd01462b6402d89d915962b5456880d7029728440cc8ac881af2a6c09980a315b201845668863025a035a099c35d06be3a24534412d80b62b2c56a8ad100062b1c39780ef15a6080c14840ef887e10f402d81850d5e2174233886481af000c5638a9b05c6016c5658887112e2b344ec83090ab215741468617033e017426c8b8103364d3cab840a3912e22bc030c8630612225c4668ad9005a16ac568886d00c2234c56a950702560004558805915962dc456980cf1c72029c75288cd15b22b4443688d310c600b42d58061112e541c0958001156201645b88ad315aa29a43988acb019e203c22587891e7a38e405380d70b0a2934410808f0022028a067c86d112e27c44f78a3f0b72208a051cad910c60c1c4078a3d147611cc48c8a2b019e23940d0406191a62a6c0308a6906be2b440f682e3119a2b64436802d0b56220c4318309112e541c79e800103722ac41ef80591596028c0c286af01ce19b4811843d0c3248e4377826107b21df4628811481cf09a470e8d1309fd034e59d866c80c32a6c171802d0b56233456c88630612225c4698ad52a0e261c030827715a61e240518acb2106016402e871881472b4c79e8ad515a2034c31e80a31591034e3c4886d110655ac7a291f30b7a28ea051c6a110da220c31486410c7e16e42c089ef125e112c38385350a6e2e8a035cbdb158501963018385081a196cac140618e9a061435781cc803b36fc7c3801d178d01662d58603070a29d4811934f27f500b60018ac6803f41bc2634003800614e40bd8061005a2b54053801f00b21ad47bb8180803f000c01685b1003e0ddc440806102f614e444b86ad01c210ac03540598006233456c817b1fa2007c016837700c2216c29c95c1159e01647bb84f10d721adca7a8b8880b3000c01685b1003e0ddc440872702f6029c56a80610d2e225c29c88cd0b5a2b644308acb0bd203bc7068475224d00b60518acf000601942d28061025a016456580d30a72096455886b5014613c401688cd15b205ecae08697112e16b443080e680cb000c030812d00b22b2c069853904b22ac435a80a309e200b44668ad902f6570434b88970b5a2184567806501cf039c4f18cb281cf28f456a8f171592293453490470a4e039a032c6b70d6a0192069c53904b21adc35a85892ba201960328c270c920d0a02cc0a301a500b600188cd15b205ec030812d0d6a3f4405195c1003e14e43938c8b17d201642c485a51596459c0778a2916362c640168f191cd904b629c8f77159617a4051817b112e000c46685ad10c249f400188cd02f6028c29c8f77159617a42948ad9145e269c0a58ace814714e403086ad1eee2b2c0968a2f202a0ecc051412d912e14e4001801f02f6038409980610d5a3ddc56586b10d66233456c89a713de028c1d99015146235cc0ac836b23ce0c6c9a8812d1445028e03086b10d661ab442d801f014605641b5878f29f6489a0acc0610d5a01aa099c53900c21ab47bb8acb0a52000c4668ad902f61abc7e8863d0646163451e8a3b18c604cc083412d95ee2bcc52887d903d103be2f485391c2a218407791670f322bdc2198d0b064503be51789a708664c1a030c17b003e225c29c8003119a16b456c886101de01842d280a702b22b2c7bb8259184e192487d8ab10b0204b464585a708c23f448708acf030628bc51e93d7169a0ecc54d941f244e4a2480f4183ab82023c0bd801f0006233456c853913c625947eb81b522960d741b58e2507a905660bd800300c2029c07780d3959e17a4294817b112e14e400188cd0b5a2b540698da68297218439e827c80c3052c077801f0a72000c0ac80610b620ddc440872703023ddc7c18a9b112e14e400188cd0b5a09645588f5f1592380456c8acf0a4e21843cc8a69086616348fa8019061e17ec2fc8183077623cc47f8df70c8a10ea0c1cc47046e19140df8b6a83032b2456585e90006233444b85390b5a24a2030c1590006233407788970a7216b4ae88061159638542f489290c11018600188cd01de225c29c85ad10c209647af806109e22b243e985270c01018654d853904b22ac4ae881590006233470080ef112e16b456c8861159e293456487990d3a1cd42198527003218a40c0862b147a28ec0308a2b102506060778acf0e6a1e64564853904b2) (ReplayFast.packedGroup 6 0x13417e8b85054e21f40d341ef851a2b1a0d3cd250d760c6a026c25906de073c0e38897119e01ec83480c7054a23240d3829110f2013410881ef002a0ab483388ad004235948b442ad879a43348b4404d838e225c83480c7054a232412c8ef3034e0a4443c8ac715b201ec46781cf06de0bf42d9804d06aa0ab403186af1f5a1ba2026c2fd01b64abc1a88e6505ba01348b44291838e225c83482a511922b1c12c81a715b2233c1b78acb05fa3a244408727054e4d4477993ff055a023c148889720d2233c56585e10eba0ac41ef835303ce0afc4c8816115ed0afe2f0888d1ec10ac62f0888d268a287c520838315ed0ab69ff8acb111a0dbc676835503ce0f7c9a28a3d18c657e482d85e115aa45fc3ae42a79b46349435d941f2abe2032152c36f04b22b2c17e88d902a216640ff8e83252616248d483df011e2b6450f828d15b50a8e70a9530852321fc58841a7912e41a45668ac715b22b2c31788cf0db2223456885e110da069c459428f999a2b22146c00315ae09f446786d920d23c3a13ec2fd1e4103de2c8872f01ed057e46786d9060a014c17e88ad0f0a2d8c0af83a884f7217420d82798ab227cc2af425d80a6225c83488c91de64d44467830515b255ac51d8901133e1b6417e85df11561874101885d0d7e09741d7824915aa2b3c5dd8ad284bb2b2c07881150b8a1f54297824915ee2bd45dd8af0836728f40d98ac8803b233c56a8ad9111a16d4467807b04f222b41e7825d003a09f212ec8ad079e2dec1e688cf0db20bf456c889720d201ec51e8a3b147e09ac4f789011ae602c40e7945d10423bcc866850904ba02346e49351271a4e9c3b088670fee121c21284da84bb0dbc56c8015057245a49a8825d271a4e9c43c8867062a1fda13cc8cf0db20bf456c888d112e41a42da807b1bf609ec779827d147a28ec51f826b13de24046b9945d051a0ae49a8938d274e219c3fb842504f10a3644b906904f63bcc45488cf1bf61b6417e8ad900f602342d78dc926a24e349d387631dca219c3fb824907e210941d785610fe60a3a13ec6d915b20c8c564427ba1e2368c892843921a909e636c826b057209742af426b947e35cc51e89e319aa41d2131cb9b15a909768d1918119c509362f08ac684871ac42454225914e0892118c8ad044b314c1308dea843b118c1a042038c3a09720f8c50518a219a20d7c7ff0d7a2e1496381af132e328a0f5c7a5076107a6011843f0abe46048368f69075507761d483b1079e2a020ecc2fd057e0b0c08b83a90f4a0d6a0e8c3032a51071e563800315ad06860d083ac838b28bc514896517ca22dc72841c1a0de12ba0dfd06d120e0eba0d0cd2f04d9065e06a8d8316ee4fec1d8892d297d0616306818516ee15320cacc0b0b42465c2ae8327103505f65f7817c830b18341f288a91b05060e811855b0ab201dc03f843f0d6635ba0c0c74f0cb105f625486b5229e157c768841705b600da0bdc2f5170903862868b3724a62e9c3c284d705ee438420c817b02fa0bc414c83db026e176c25e804101c22b2c56b8003280652d44658ab115b62bac54e8e4b1a5905f62868b3709ae05ec25e81d91ee62f14070417b83b230343238f7282ef1e6c27993b882cb201c6ec414f8d66216c50981dd12b6067a06bcf770e0616bc1b8852481430d942ad855d09aa189409c8b98808f028c5688003158e01844318309112e011c2c485af0b4200545088ac9209e115406b8ad91106053c565816515623dfc014874f136228ec2bb8ec1116e336c7a7808f06de0f7c3e780a1199e0d5450c84a902f9059606b8061159a053c5658ad911062b440018ac7008e16845648455209e28442d78a4d0b12028c43181650906243454d8853025a0bf456987e310e61e8c1b7941082cb293456883091372318c4b58a3d189a23e44598ad3025a2a6c13b82e31cc6392429886fb174614cc6e0414f81ae2b64441806100062b1c02385a1209e2b2450885af149a16245688acd061214bc7a389b314b2319c63289b118c605dc0148a3d146d035e46580a2808f028c46580d7002e29a4051881715a201845668863112e2b64441817b1596276431781810ea6011c564852f0b223d1c4d98c67136226d4631814f1456267c4f889d10722227c49a926721cd011e06b8061112e218c5688ad910da011c558801702f62b2c56689d9030229a43998003158e0c240798d2515360bf40b2824283030184566862f15a221b44418a690e66000c563886315a63b248218f030d421f8c54d81eb1476290423f87a3055e28ac4ea8ac9078238b40b28797149a23fc2ce890882f7035c030886315a22b644368047156229a439980170146000c5638acd061203cc54d8da30d2e04b456987e30f462b240a5816513c2465c9c2841b129a2b3a0a5c9ed14760c1a096c2fd01aa349493a865b1d363f14203926481e701844318ad115b221b40238ab1110629a4051881700062b1c184812d02962b3c11283bf01e5052e3a48e6a825b29a456881ed06be2b64436806115a63b247b78629142227d42c1896b0e4503ce1af8ae081af028c0018ac715a2018456688630612225c3a788cb0cb22b644b88a4d04ee220c4368a9b0b3a0b8c06b85df0bea17dc0948a111592115410e84831c922e344aa8c6303e20fa44c18a3d077e31345b540d780062b1c051874f1196)) (q (ReplayFast.packedGroup 6 0x4b7a086c04d01fa015c56b80b126a241a404d80d905fa21745658ad9111a043430d91251175043602682fd1d360dbc4408727039e02c442e8697119e156c2ac807929f6419ca5e950307be0e5c0f3934521d228f43e781fc81fb015c56b906901360364026807b119e2b2c56c888d05fa07843a885111d4a043474d80fd054e37ac2ad805d20da01e4a7d811720ce52f41d983df268a28f44ac8a8302bf2b3c1868a68821b013417e885d00f61afc20d919704ba156207ec3cd0f6e098414d874b05bd036602b82fd009a026c42e86ad20d20364279832481b3015c56b82fd10ba1ab44678c5b20d22b2c56c888d0219026e17e8ba9218603f402682fd00ae2b5c10188cf20d22b2c56c888d02be02c41b793511de6198c04d81610a222b5451e872713de422456b88cf15b2013436c801d01b24e320afc05720d22b645658acd0c5e2b4407e805715ae01ec4678acb15b2223443681611476057c4f08e1103a22b3c5348ad50f822a0a0e8c6bd03a1057e51d8901009a0bf4101807b115a057c3db86bd03ca07420b0d4ad2ad5057e6e4804d05fa080c46788ad1bf6057a07ec2fd141d03ee56b88cf0a1628b458b873114e503162658d8880bf0bf474d8d25283d015e07e889715b2015ca838057112e017c56c80fd15962234026833506fa03ec38180c50b4225c40b0862f15b209444368b17043a2c82128cacb15b22234ae08215147622cc9bb821d15a50856515899f0429087656585e515b236c45148be511f22b420b0cdc92b822c2c5878b0d14e205563968160818b570444b8ad9159622345088155147628ac4cf8215018a0a4210ac5e51c5a06ae420804f0b85055650893512b82225c56c8acb111a22cc45b83f503560f7c2f28dad02aa28bc0478c630f9206fe2c8859d14a1055650893512b822b644468335182649ec1488a2917ca22cc0aa83f481f7015c07e805f112e013417e8e9b01f6368c35e81bf1a2608747d784cf1376198c234821507520eac1339557297908561f883ef042908760df804d01f6225c6d186bd05fa3a6c07e805f043a24542ac80a1232e134426583f107de198c2348214843b225c02f80fb037e344c02682511b461af417e8e9b00ae03f42d085af0cc611a400a827d0abe41b41b28117075e0fc401b87790eea087213ec04d0b5e168401282fd1d361344265855304fa524c43e82fd20a20d543a79169074a20bc3bf427d935a02bc08b8215a4ea3bf20dfc04d01f6225c6d186bd05fa3a6c02f8ad901fa2b2c446827d26a228441478d890b120a942d78015037e157c3128139028a524c1d5808f07be287c45b821515dd06fe02682fd1d3601e4a7d802720a2098416c874f037e091a152c04d10fa3622147c2fd1d36015c221427d809a0bf474d80fd00be225c4dd861684a3015c07d927b009a0bf474d889700be2b6407e8acb111a1e143d58e67052228a45f2825121aa185a128c2fd1d362b649a88a11295a22dc42e800d07be1dbc1d840fb80ae368c02682fd1d3603f402f86bd243e20c4205916d0cc611a488080fb015e2dbc93a849b043b146c28340fb85fa304c1cc949280af2dc444b805f11aa017c5668ad9159618bc3a480fd009a015c128836f18164d4407d4057809a1d2407e80570b42312c0eec0471505015e56c8acb0c5e01343a4851101fa223417e935103ba0dac6258f2b0b12414404782cb135a0cb41e491010f8e10fc2af84d1042a22cc45b87cf07be20e402b82b30c45085651e8c6321562b220eec0fd26a22b64565862f01f7011c02687490a222b2c4468a8f01f62f6c2874193912e218c0c98491042903f613e8acb15b2017c07e81dd24f6225c1488a29051e0cd41be821d14222b340aac88d0bca2b2478b852f02a90a467168acc843b01343a1851105fa16840508743009a302c1f883ef068e087401b428f912e017c46a41dd80be225c06188d483b32b2c446828e80bf017c0ec81dd159d0a365698ac91e2e2a0c31e88631c89077602685ab0e7e312c2cc883a83b301840ec8a83009a16ac095836b189610ac6d141d980be2b3a0b0c68b0295048e46981f681fb2accae0405f8d8201342d58ad91596234c56a8edd0b323ba40fb804d0b562b645648f170c7a1e6417e8da3170a2b4c02f9030809b071c44b9069159a2b1c07e804d210e225c834830504b22b2c2f0812311922b6477993511ec22b4206ec03300620372091c28d009b03f45b88ab32112076444b9069119e096456593ff009a0f7c1f9829115b23bcc126806b1faa4d7a026c8cf009a322c44b906900f6096456582fd11922b647799351049a048c0b08e1306e23f5462f41619f3e4ffc026825905fa079c105826712861a5c7ea816082472b2c126888d27fe3334459808f147a0d541ad8c6306e2079cafc8c5f02462b420ecc25901fa42245598b71009a0bf43e781d904160a440ee835a8523225c83493ff119e096470a8acb00820f7c1f98ad91de622e41268a3d00d6318c9af95f920b654c40158ad083b30fbc0ec41dd83ba1dd442e424d95ee2bbc5788adb1266269422b406b80d642b20f7c5e1159903f607e804d04fa368c9a786b1283e1b7418d41a78d761dbc00683ae81fb069c026889720d21db403d88cf04b22b2c18281ef11922b649e58acd0c5e55ac52089d5049a2b64565862f150a03f452141a79b46) (ReplayFast.packedGroup 6 0x12c026c06111a63882025c0d5000e04a4332401d80b62b64692818515ae220c0038a9b10e2177c301926529b219b4a658b7524f61ad41d982f1113e3bbc51485cd17ca22dc50885a1218e1602003c2fd009a001c02d8ad9003a3a6c32d8a4f18b618340969506803b001c02682fd00a6012c1b5837100ae0d9400e853f24ca4c2200ec00700a60bf4026885d003a012c1b8836b00ae0d9420589ad06b606b49fd841b0e2d015e025836b000e014c56b801d24f60dc418282fd009a217402d8ad901aa0f7c1f7803700ae41b4206840b1422148c2ef81b114522f945e788b680af014c56b927b060a016c56c8791125a177c3018a1100bd0076025836b000e014c56b82fd009a217402d80590d5a0f8c02b801d008e4e9a02bc6b10d664fec311844f0ea90076003805b00a62b5c026805905fa2174356801d00960dac1b883e303261ac435993fb060a2b6406a83df07de0d249a48037292628a4496855700f2177c3e3889f1baa0ecc0a7404b803a0bf4003804d10ba012c2d08c0b1fa643c42ae8cc924ca015c04d841f0e16451c280831b0a26403c94891a28137013400380d51fca4a3c1f7819080af1acc35681df0649012e026800705fa217402b801d00961acc35686b10f1e1494a7d809b0aa2505204dc00705fa013442e86b30d624fec00e805300b6157c305860f24ca0b4c46a87c71baa13140a740578b56222c1c2404b800e014c56b8a11003a0c1417e804d10ba016c56c80d500961ae435b865d27f649ec02b83df07de00dc49685df00bf06c45148be51e2e22da02bc2fd2b3e188a025c01d000e014c56b82fd009a217406a878f00960f7c70981ad0d7e485c288866b0a25012e003805315ae016c00e8bdd155e217c9a88a112b820c1417e804d10ba1a5c56c9349188e277c51483b30d961b240d881b5084a177c66b855f25b241b42cf401d800e014c56b805b15b2013406a82fd06de2dbc00e83df00ae14444408c0b002a16242d58a1111aa017c94993491452026c2ef926515920b6456982471b62075c025409b803a0f7c026836f000e015c60588810b56016c56c82fd01aa2dbc288801500be4a4c9a489df10ba540c0d6805315ae28442c48697125a04249fd83990d6209ecae09545036a0f1404d8af100972c5c0258b188137376c365405f86a226b412293ee80af1d343a787470a2500760e7836f000e014c56b82fd009a217406a83351d06333c1aa862327f61ac420f800f1fca035c4d6400785fa00741f9800706de073c4e4835500ae188c5408021026e403202bcacb00ae2b5c443801d11960fcc17e800706de0d54047804d13923a0c4668e9b0baa017caab942d29f628441d88c37002a25ec1d980a10abe156c212858910f2091c0da95a9013617943408e8b161a1e6439482368137221c04d889e81430ecc56588870bbe051431284d50aba162404d95a9113d026e5178c63159214bc827857280af232400e4007803a2324003809b003a0fcc46682fd033e015c0a280af22e2304c54083b10576082c5c2862280af0fcc17e848f186e04e4540835b0576082c5c2826c800f026c00e88cb07e6233402682fd0406067c05090c300ae02bc61b816b0272001a057c14507b9015e00e83f305fa45c402b8c128143387435e82691795026e00e83f305fa232404d80a10cce38744e2826916da04dc9928c13131e039a050c04d003a0bf404d8e9b11920fcc466885d02c22e1462d883106ca36fc2af8089224a082c6898220813700741f988cd009a0bf404d885d014202bca0f841b21e102be0579557135a106c96c40af876214fc3118ded107d028600e804d05fa23241f988cd18260d541b8887d0141026e00e88cb07e60bf4861809b06b6080471791bd026e05ac003409b803a232446583f3009a0bf402b91a922e20dc41b2809b1b7e02e204dc81102de4a6202bc1a903d638ba00ec05715ae026c02682fd10ba02bc35b80d900f6037456588cf15661b6456c888d021a2b240b08117199a023c0c4805d064628f44ac90690cc62a0c03d804d01d2233c6458ea5156600743c288ad0766057a0c4c04d05fa21742ad855f29261b6c43e88ad07320d520b0c5af0ff103a604682b881bb015c56b804d0c3a177c834810d1de6233c0578ab30db20bf404d885d0d6e2b2c56c888d159214bc1918a3b133e171407880dd031205841b8942d00ee16bc074416180ae2b5c467804d015e2acc36c810d159241a45668deb04e6177c56c8acb06fa045c07e410d80ae013417e809b10ba02bc35b8ab320d21684086411780ae01340578ab3149a41a456682fd0136217435b85890b262b24086d41f178e1614954908e81fb18bc297888d064629044ce85c30b8a275466686770cea047478d84b3202d02be06c809b00ae2b5c467906915962b64446804d05fa03f42d08ef3021a02bc2ef88ab1bd6098473283af07be03c49a28a3b133e1a0c2e240af809a015c56b82fd0136036407e85a1021a3a6c42e80af20ce22b403c86db0abd02be02680fd0b42015c56b90690136036417e810d1d3611a443c887d0b5e0054331858915b22dec0b09051011e26b405794fb03b2045c01b855f0f9e126c267850682c301ec46781cf0559043602682fd10ba01ec46786bf04ba09ec1e7963a81fb036402b8ad7009a0bf404d885d01fa02c408686bf04ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc401c8b7710b6007477380d71e6e3c9c21c80a1112e02f434440a195ae41a446788c90cc6519a02fc0570ee200e41d3839b16ee0bdc42d801d1dce035c565826704c2001c02e805f112e233c46888c9044a1ebc5aa87b505ba0a243318ad91c0209d403f919528ce223454d844b082e117c00a85592b163d942c4887d147a08f463180fb1586028202fc0570ee200e45bb82f710b6007477380d715ae017c61e8ecb091a231c22f8ad900c6061a02fcad70f0a216c5658ed30f52050c09d9425017a017c56440bd91a6232c41986630a0d017e22584170a0213d42ac88c700be162456c8ac31c8e0a42050ca8715e62bc45368283134101e62ac8d8909b2132c3bd4039803a3b9c74d885d18b603741d580a100720b142ac91251a260074773885d0d6a001c0508e9b02c2015c01c812908d2156ca7d807918b6156489284cf01ba1de406b826711a22324331818d0a0e05cc01b4039803a3b9c05080dd00ae001c42e86b50ef21a5c62d80d715962a6c2d085ab267a00e4467807b1192465456c8289111a3d945418a3d05c61a0c497403998b62b5cad4801d1dce3a6c06e803901ce524a01cc5ab0b42284400e8ee700ae035c565885d0d6a001c2c48e9b0142058434b803918b6023c05e816f0292231c56c8ad7110e001c99e8a9b159214bc2b98107143e26d4175833707ce2b444f88acf0e560c42050c01d01ba0eac1d98ee718b63a6c02b80d7159609842ef81451bd648e40138ad709aa221c05080fd2926026c2ae808f213a16244638ad92b5204bc44f41078a5e254c2b940fd80ae00741308deb01ba3a6c07340a1803a3b9c02b82611bd603741d58145004e3a6c00380330142039e90f854e81430284a4940dd80ae001c00e8ee710ba1ad434b8c5b1d36035c565826115360034028839f004e430404d933d01ce37ac91c84d515ae5094508855d110e16242d780dc81cf0074773885d0d6a001c74d805100ae0984006802701364cf462d839f21821dbc34b80d715962a6c0b0855b115a16242d58ad7284a284444380dd95922a0c2978cab020d035e133826101aa52ec932803709fa24b49fe83a71d35015e00e8ee700ae01dc42d94eb16ed01de74d93fb0761015e00e8ee700ae01dc048ce9b00a20ec203bc07700ae007442d82f716ee1e0c20c85590b5e460483685b680ef015c565801d0bbe435c2ab8091004e01dc14c8b551cce207c1d483ad15ae189442d82f7150241b44668783124a321c56c80dd150501de7738c530efa44045bd885b0d7601442a7405780ee015c048c4d909961dfa02bc01d00ee435c02b40778abe224c8744057804e015ca659241118a30f42af855d0b56189202bc01d004e498c42d86b50d5e39940488625119a013200ec007003a0e8c1d281691d3634949fd8051001a316c02b809100ee23245aa861b0346201203bc01d074a34941d18e9b00a2316c003816900ae024400693fb00ee068c4668625093649543bf4091a1d2157a03bc007003a0e941d18e9b1a4a4fec028800d02d2015c03b8ad710ba1ad462d8bab1fdd01de733877f00ee12ac24284cb0abd01de46581a280970b8c88d401d9a4a007400380771d361aec1d0804b0802015c3c18419083a1294878928f175619fc334404b80ee3a6c1d083950d76012c00e8acb07be001c06b88cf11a223247798ad515b2380444688b71476267c07380910bbe229c07e8780812323444648ad9000e380444688b7147e35cc51d899f147a25944ac8e9b05c21aec2048a9b20ce22b48308785021e46545668cdd012203f43c187cf170d03f624386830b85039e0b181b70b5e062a048c11b028e043c02e8277159a337419d8a830bc6474485e8313050223dc46f809d0122294206bc0771d360e8435d804b003a2b2c1ef800715ae221c07387830f021f3c02b8785105600cc0b1817107ee2b6470080d70fae28ec515899f01fa177c2ac90230872509428f805f052103f6443856d1082013c43185c30c7a2a1a073cad700ee3a6c1d086bb0096007456583df093e10642528bab15b2035c2ac8d891992177c2438acb110e03745438a4b0c7a41f485640dd890e221c431806111a620945678ad515921e64297863d1afd035e0038e0115b22b5c443837d0b1216ac2d78a112b1a07141488785159a1df42f28a830f9e2b241c880fc80ef012c00e83df16ee532c03b8779075e037406b83b329961ad43368acb000e2a6c46788d111922dec4558ad90992058444693450abe09dc8ca8a3d00ba2a0c4ac916481bb2ddca6580770ef20ebc06b8b7b115613248784077a9961ad4025807701b32324057407780ee532c5bb80070346035c1858deb01b200dc0b6921b00f22d5483383970efd036615e847116fa1dfa06bd4cb0d6a012c057c1dd15ad01360268ad680ef532c35a86970cda2ddc025801d07be001c3e7877500ae0ebc20083f702da486c62883b315b201dc4678ad711a65094565888d1c02163c2f288988143026c05e85af1292058204dc5a11865017e2d5869480970bdc74d80071a4a56cc93b921f292605b4025805700be09841cb90c080bf33c43bf92552201015e5b68fca80971de46789101099613242af401d800e016c06a8405003a0af46789101094248c200ecd25030a2b5c06a805b07be001c0d184051f9600742eb85db095219b4a6581610d6a) (ReplayFast.packedGroup 6 0x2b5c3e78a1111aa016c56587ff110e0a445178a2913de25f435585e50b8a011c52540919d360bdc00385af002a2b5c43e8879048e2a0c8ad80a280af00e43b4878500be0e9c01187cf003a001c2df805702022b2c2d585af16da49d456c8e011de622344598a3d147e318c6b98acd00ce2e1c56a405f807200740798e9b05ee017c3b583ad05320bc45be8091087210f441587cc8123157c2ac814113e5017e00e803901e63a6c692805f01a602842ae855f01ba16ac2d78090814310e405080268123162406b8acb15ae221c0118a11000e1aec3df8e9b05ee00e43e7801d0bbe1544312819f1702127ca93848d0896140c23587ff15b238040488175116628f45208c6313aa2b0c33b8aee81cf156c2ae84390c49034e692801d007203cc06b8acb00be3a6c17b82e10d76102401187cf000e2a6c02e91810b5e02ac0738ad71422034c443887701fa09843bb8027096210e424685591702112c2ef9425020a1fc43ff8ad5008e2a3454787292015041622587cf15b2509454d88770a5e2b5c44390ef147a28ec8f982af18c624bc4cf8285159e15e42e2869f013a04845ad40fd8d760eb43c08bcb0832156206bc0d716c9039e42380dd915637ac13083ac81a7008c56440ab9d36008c01c87cf059e01fe564807795962344466922f000e380456c863d00ee39bc4aa4077a0d20bdc170800715362a0c4318061011a20ec5348acf06be361202fc01d007203cc35d8d2500461f3c0038a9b00be05040a1807f02760eb40cb88ad0f7e099c3bb8acb15ae221c03b843d0aaa02ac4668ad91c0202bc01b81730c5222cc51e8ac9043e293205dc33d071a2b22057c50509f21a52055c2fb01232b5c5088acb110e1f3c54d8ad91c02198c0b99275006e2004459870513ee378203bc01d007203cc74d8023091a332428185ab08d600dc3ff810680bf007401c80f300be10643bb90d70abd017e00e803901e63a6c17b805f11920414057405f8046001c00e803901e61aec02f85af0f7e16ac2c48d250f02035c5658e9b0736549c3e78ad91c02198c7798077115a051c56b817521de039c52040778aa204fc2468173177d017e692801d007203cc35d878101ae2b2ca93802100461f3c003855b01a6177c6f59239027e2b5c508888700be0bec56c8e010cc605cc93a8037100222cc6f088ed1d2d017e74d82f7284a2b5c565802300721f3c003808f0176017c08287f115aa024451780770e4e19646454091a39a0a4203bc9ef0d5601dc5188d73159e145c85840779c162b3a02fc7cf15b22b5c4438ac91e5a3332011c039003a001c692805f00ee008c00680f280471684664802100461aec21e8419082e07eca9385850b0210d403f92a3060202ac282866880ef017c6928039003a01dc013809b01220374079cb771a46532a06ecd2500be01dc013809b012200e43e7800715363a6c35d8439093e0bdc878848d08ba2e04a939231230237ac91c844b08c200dc5658ad70156221c5e3862902ca2b6460f81f1116617cc51e8bdd13de2b3c61d8ad08123014474d86bb093e570a03bc05f1a4a168400e826100ee15646df80910143216c5bb841929ad01de00e85a100be02841e68261004a01dc29f885b16ee535c5b2841d0c4a19fc2c04077803a168402f80a1079a0f1c13080251a4a00e41ce8e9b18b601dc12d810b0c4a2db402640a184c20ea41d6885b16ee535c5b2841d1325017e2d08039003a1d9c05e876b0ed217f442e95b329960eb402b802716aa399c40f8ad700be0284246855d08c241b442780471c4102862d0841703ee16042e7819e80bf16842ac841703ee16040b288d480af008486b8222807300740038ee700ae098413380d7159600e442d82f716ee017c2d080a10f0a02f40138cc9087a105c2c2858103f605bc03f8d051bd641642128ad70d1250942f982911d322b445178acf17ba1a649ec40bd89b208d2050c77b1686127c664802680bf015c01c839b16ee0bdc42d801d04c2017c3bd8b43093e10740138cc904622b5c43c8e9503b9017e02b8039074e0e6c5bb885b003a3b9c06b8267000e017c01b80bd082e037446888c9044a2d54331855f014204ec3df817281bb00e45bb80bd082e015c133805f006e0e9c17b885b003a3b9c06b8261000e03cc2af85590b5616bc23587bf23021ef40b980230cc6232c1a580dd0f9903ce01c8b77017a105c02b826700be00dc1d382f710b6007477380d704c2001c91c84d900f2009c2d7813f08d61efc0b9866311960d2c36a80dd90f219ba05ec05704ce017c01b87710f0a00e41d3839b16ee0bdc42d801d1dce035c13080071e6e3c9c21c8027017a037456b868901fa48e42a8813f01e61efc0b988cb0cc503ce54d81810412005c392843717ba05bc46380f3150503f607e817f021d03f656587bf01fa234c2ad88cb0276041e331817281fb16242d585551422051c0ba82911466039e4ea89751599037601c8b7700ae1dc479b80bd04c23c9c21c8027084a099c02f80370f0a0e9c1cd82f710b6007477380d71596001c54d8897119e2344464822505122b647008663111a02843df801502e604ec2ad858910fa21e408f915b13fe2b3c07d8f65147a278c63186c9238e214c60a40bd80720bdc8ca40a18b5e211a02fc05f00722ddc17b805704c2028420b845f0abe37ac05740a180ae)) (q (ReplayFast.packedGroup 6 0x1d8c5484025800e015c4668ad9001a013446986d91c020c1403787d7147628ac02f8ad72b8249ec71f83b30362177c51e8c6312ca2b2c2d5808d04ee1d1c54d855b0ab241b4564852f0c7a00c49098025082e3a54057907a806300cc01891451be2112c0f38579017602647b340258e8e009401a814c804b234c4668747001a001c6f8840503f20684012844280df01340068059010d015e02f804d001a015c02d80d5010e23542b386ad21d621744428b7680af013404680071536017c56b958d001a2b2c03795c1052228bc631805715162a1c8c38a4680af001c54d804d011a017c56b800d060a563456595c10522028405181e7145e318c508874705c62b24297892f0d2e1c8422580570af102860068305000e2a6c56b958d159657041488a2f04ee2a0c05080a390ee2b22050c9652312015e02b953315dd015e1718c6300ae2b2a048ca2f12ca001c13b8a9b1c0201de5d080ba80df2b2c026808d000e2a6c02f8ad72b1a28443a3800d060a1ab41c98067005e232c0e08ad900de079c7008acd04ee2a0c1718ad31592164456485e50176258c326894e80df1ab47ce8f4110563562033c6ad00be1d1c026808d001a2354240856709ee185448d8bab09b23c140f4405f809a023400382770e8e00341828a9b119e014c46880b10db2232456c8e010fae28f44b28a8305c602ec0f3805f0d5a4bb43a09057002a504c775887d18d5017e0038a9b11922b6400688cf0db2014c70083050fae28f45668a8305c6318c565919500af019c564852f230e24bc34d8a5a809b2b1c0018ad71192001c54d8ad910e22b1c0018ad7119e41a412c8acb001a2b3456a80390c5e116c79f401d805a41a2006c01d001a41a2011c73f0d6a35dc71886f9243a1e0a00ec01d15ae0036001800d158d007600682591596008c4648ad9111a001c54d8871009a349400e88cf00be01dc45680c700de29044ea88cf00ad01fe819892e80ef017c00682591596008c4648ad9111a001c54d8871009a349400e807b119e01dca6586b5012201fc7b24091ab9a024203fc07f147902462d4930c80ff269c12c9033157e2a0a03bcb7b0d76127c6a8885c80df3d9445986b521761f3ca6582092585017e2e9800d1fb9013600682590fc9008e00682591596008c01cc1ef158d008e026800d04b2385400e88cf1596001c01180c7115a2dec4648ad91c02223402f862b1eca1f3c35a80390ef5017e52089d500af2b545638d17159900e63a3888d090e127c24d85c3133e28ec31584650e89008e464800d04b22b2c56c888d000e380454d805705c600e40268e15003a34940208ac715922b345688a690b161fbc35a90bb00be26c451d84990c56112c3e7802280bf162c44689e117da267c4db8de300de170c212840f096a18547dc8fdf159d015e03d8a828073003412c8007119e232401c404d801a09644648ef280731bcc01c401d9a4a2df45aa805f0f5e003403b8b7700ae007401a804c80af01dc5bb82e1001a096446480070f5e233c3b4809100ae118403f4091800e003412c88cf119201dc5bb87690f9e2b2c56c888d153621c43d78ef30c5628f4631807f08964ffc561824c80ff1b1c79340779a4a2df45aa885d00bf216c0d3401d8f5e3494006801d04ce532c026c8c9119e0964003804d10ba0b8402b84610045015e5658ad91ee22b2c4468a9b10e23d9451e8ac71596223443880410a520a5a026cad915963bcc01c802308964ffc1268ac3136a1b5c563403995962b644468a9b10e2294a00ec00d04b22b2c4648ad9111a001c54d88710f5e2d545be8d25119e01045f0849d0f06121c20e885d05c200741d680f1020251b401b8e151de60a742e589bf133e318c4978a3b15aa18ac45b8acf0fbe0fa45638ac9159a2d147fd809d1ff9007612c8acb15b222340038a9b10e200740188d5314a6008e73b871c803b2b2c56c888d153621c4615872514a616042c385a9194d003601180390f9e0074692805f00ae2ddc33694cb001a01449fd810b0d6a1dd45b69275075201dc03f88d12472498c026407f8bbe0ecc56c8007267a3bcc03f80910c362b5ca1282ae81232dec312407f80fe2b6203bc0391a4a017c02b810b16da2b6493a94cb0d6a19b403b807f80f6541a03bcd2500ae058402f80512996156c00a802327f600e40858b6d0b563bcc2af842515962b64446801d16ee1dd41d480070d6a4cf493a866d0f9e2a6c92d887d10f21f5c3828c93147a1bf464789ff1b3229c46b88a6c80af017c00e8e9b0d760e9c02b8781083201dc86b906a80ef017c74d83a70d76015c3c08419093e121c69280d705ee03c403b82791596008c01c87cf000e177c31288c915b23804779888d0b8e43dc459407780be3a6c1d386bb00ae1e0420c82f70b56157402e80ab2301015e02f8e9b074e0bdc01180390f9e0074003878500ae435c26c8b55103e509403f8ad70bbe2a6c03b88cd081a2b6484a91f280ff007402f8e9b074e015c86b881f05ee2d54a1284d90f0a008c01c87cf000e2a6c02e91810aae01dc1c2807e80ef2b5c2ef8a110c4a47cc05240579d360bdc02f80570abe156409a89f280af1e1474d82f71a4a10e421e8417106e015c5aa8e67004e0a4c048855b00ba460417b8ad700be03c401180390f9e02844668ad9159201dc06a9541006e200c0c340a1a84a) (ReplayFast.packedGroup 6 0x4c02c88d32a0d012e00e804b119e2b5c5088003002600340038a9b15922b445418ac7009a016c56c8b390dee293451e8c6309050136566801315a20034569801d1592012c4678ad714220c141be8acb13b214bc7a3859112ee26c4515899f042a17142e18795023a013c338404b803a004c0068ad515a62a0c03d8ad70f123b52013c08309da274a00ec027159e01340068027003a233c56b95c111962b6402580131b920c140348ad302aa29a2034c01315a1013600e8035919e071a00ec01d0b42003436c804b004e004c0038a9b006a2b5c07d807b009a2b4454184e514d101360138ace806b0034013804d00b62b2c01a8068809b009c0098fee806b004c01388cd1fde41a200ec01d04b22b2c020804b00260034182800715362b540268ad700062b945718a6b006a2b7a026cac70096001c009800d060a01ec0208259159614a45b0404b804e01340588123009600340078acb15ae01a636c8051ab8200ba025c04b009a16846048a82809701340588ad7007b004c0234027804e09645658041002600340038a9b009600f4466906915b2000c4698ae515c64e545358ae719be479c0678d18807b012c013800700a2233c4658ad7007a2b1a028c25915960104009800d060a001c54d86d923ce071c03d8a8315a20b8c43a805115ce2ca453c852911cd01460208ac70a52358a025c027007708440e340358a32351c91040278026003400385a1004e002c358843d1992012c0fa89871ef61d2400b803b006a014c606885d119221ec37782e115b24ec4028816708020f62028c013000e00341828a8300162a6c08a854307b2023c1ef8859147a2594099833a806b07d401a8ad680971684013843d0aba332435895b32301009e9a78026806f16848c8403580260772013c03516ee1684006803729f6156c0138021028a3df2013c03729f6026c013934b006e53ec04d8027009616842ae95cd16ee001c02895110ae901462d0801301622b5c48580611505012e01b95cd29f600542d0855b0aba026c01a8b770026003400394010a4a25cc3c8885d05a6393415b86df04820dea01bc5a10026464201ac5a100264d3c02895571315004e01a878500261ab4026853b0c290096356838f02b60be41044013806a004c012800d060a001c54d95c115ae41a446780530db22e5456588c9159a2b643178871116628f44f1806715a900d601a804d0026009441d4035800e01a4465874300960094026800d00de2b2c06a90c3006a00dc605866503e601340038069119601bc56580d5009600340128743218600d401b8c0b0cca233c56b86212576004ca1283050d6e1ec438f8ea703ce177c048889a806f001c0268025002601a446588cf15ae1d0c006887d006e1ec42ac836d159e28bc5348ad315061ce44f19384806f001c012801306f6013443e80d5001a1d0c46590c3006a00dc4678b7727f62dd448a885d1a26449201ac03509ce216c35b93fb16e501be0068305002601a4467942515ae01bc44d8a2f13c600945698acf14d22a0c39c938480df012c03488cf1d5901a60348acb00b6012c006822680d3003436c804b0026009403488c915ae50941488a2f1462278c6b98acd19163354a2e8a930f422c6a034c00715362b64438800d0db2012c0098025060a322c566862f116609ac56a404b80961ab4034404b80962b2c00388cd15b2003402688d311a241a42d58013004a01a439f891306f600ec56a815b051a1be411785df087a2ddc0b082f9071e3c146174069809a048c02580071536233456c8871001a234c36c8013004a0c143eb8ad5147a278c541806794d244fc569404b809a234c46888cd001a180c1c28059218651e4a0a87c50c961adc20b820f2289004e026800d00f60bdc56b80130b56019c0258acb0ee6420a033c7852b821ab439f881c8097001c54d8013119a2b644388025009a02fc3e9807b11a6003436c85ab15ae0c24182837d00ce3cfc51e8a3b12ca28ac4cf806f0bbe17ac2f6804b00d21ab439f8913204620747a08a3903ce1bb405d843f10861f2c44e8273078501a6006807b0026234c4668ad9000e2a6c438830500ce3cfc51f8d7315ae1b6451d899f00de17b42f58a2b061200941be8ad3159e01a44de406f835647ca034ca6915aa322c29040678026233456c863d1592012e026801311a6001c01280bf0da2032c0fb401380f62b5c009804511a9004e0128007009a02fc009807b15ae0bdc02d8acb11962b3402585e5001a1b64508805f89462b4c56a8a4d0b3a0a5202bd1871499012e308885d0e1a00c2012c04d001a009403d90fb06ce323456b85ab2b82021c36c802f159500ce4e78d14805f2b3c5668ad510be1cd41e5402580be0094019804d0b421d1c046800d000e005401788d303ee1b443568095039a02f411f87ca805f01343a385a1000e235403486ad005e04942b38d888067017c56b800d00b62b2c46688cb21861b64033927b2b820a445188d7304c500c62d0851c804b017c026808d000e09dc3a3800d060a2a6c02b88cd0b56234c56c8e010db201bc3eb8a3d12ca009435681cd002a36a475e823f03ce01da012c00700ae233456c800d009a234c36c8e01060a01bc3eb8a3b120228ac56585ab00be2b5c0468a9b24f657040d88e3f0bbe0ecc012869710b6156c836854f15920ebc1ef82490096))) (q (q (ReplayFast.packedGroup 6 0x28fc645895080c3015c02d80070022022c384822680af001c03d804d1596018403b8a9b00de015c1b3873f04aa1b9c56a405780ee2a6c565800700f60134558808711922b6463b80571479021e03b8a9b000e2ac4565889500f6013456b85e52b5249f4517805798c6015a03bc0610d6a001c03d856305ea28140bc4061800e01ec03b886f10ee2b6454d8d8f000e01ec2b180c300c2197203dc6cd011a02fa03bc04d04ae01da02fc5e500bd01de03b808f010e4acc03d408780ee0e3454d4077800e2ac45658895009a42ac4d88c63145628f403b8c8d06ce1b64569832315b2232456a8ad7078a146203bc07700f70bd4790865c80ef2b2c02690ab18c627444dc896b13622404116800715622a6c3e98e2515b22b4c52688cb15aa1b6403b8acf07a2099203bc52f112a1a6c885804f10ad01d62d086b50d8a4c02037c8cf008b011456b406985ea2874165905080cb0044058813080c700a451d40618e8e004400a8643117e0862028c00708b1012e02393ec807b003456a836b00222b44006803d00b62b2c46489d915ae071c0ac8c0b0ea21a3c6c5403d95a200340088ad9006e302c3a883d111a900de4368007156227e45638f77159618bc6b3400d95a200dc4678ad7005a232c3a48c0b0022011c541836b001900de4678ad700062b1c56888cf006e2f744658ad9009600f40a591d315a500f65ee8ad723a600f2026c011159900f60038ab1111200f2025c8cb002200360068a9a807b57045678dc90d1500de54188cf00d100468348003158e234c008401b800e2ac454d82e91f7638947e08ac8802316ac0038ab120d222244668ad9002200dc01e804b0256261c54d8f5f1ba209dc5648c0700362a0a025c03703ee2b2201ec5ab20d2225c46690fb0e2207dc6f04037a0d2225c4668ad90b56004401b871121f6541a01bc0110b56233456c9069000e2ac401e803701d23e0c0468a9b1ebe37441ae804b011a16ac25f84f0807b00442d588cd15b241a40038ab10256261c54d8f5f1ba209dc01e804b959642b451e8a3b12ca006c5b38a46807b16ac00390830c060e1415082a924ad004600886c10b56001c55890691112233456c8ad514d20144565804b10c62a0c0fa8a4d007a2b240268f5f0fa60b5c229403d9082001c558863d06ae165401e405194d22b5400885ab119a2b6483480071562420c3f3805115923c5c9258a8303ea3aac62584ed149a238454d82ff15a501462d58385087e180c8119083000e029c32490a100ea040a025c0110b56001c55890691112233456c804b1592029c0268a9b1ebe1f4c438845324961ab43689301150501362d59069009a2a0c023873f0d5a3b64a4d404d8b560bd4625836b1f7d012e53486c1000e2ac42b1863d0a5e2cc40fa8a4d0b2a046401ecb4b1eda312c54d4011919a2b648348007156207dc645804b15aa2b245348acf1e2e061c42f879916620c3c3488a4d00221654026863d0a5e2d2c54d836b007a0bd450283df143a304c02e808f019100f62ca8007156241a444488cd15b214bc00c863d10be01ac50f844d0126025c3788b45007a3ff4177829e809b16ac0038acb2106180cac18384809716ac1ae88810ea207dc0038ab120d2233456c8acf10be2cc4348865d0fa500f6834885f000e2ac444488cd15b21b643ef80651596287c29790ad0de228f4177869f125d00de8348897119a0184710400d919e21d419a8007156200341ae87d3181602fc3a4942e801b16844678ad7000e2ac456c83e1111e0ba419a8c070036003419a81290bbe293440b800715620f8444782e9159a29a42ce873303da0cc400881b912ce25a43f587e911d62754114822b1212049a005c33500162b24009c8cd00b6001c2d088cb002602c401b8129033e00f401886d50286155c312919709963a7c90f86bb245900f62d0874d01de065201bc0b1130e213a005c00b159200dc0588a68806f232c00ecad70db2233402d8acb15a62b540238a690f122a0c49c802e8017084c19a800b1592004e00385a100261abc03180ef10ba33242ae86ef034a23a48918f688027232c3a888c91816213c018837b2bb6487a005d3ed1592004c399800a8027084c19a8047149a003605f8a82801703041b1801115a6002c46586d88017233444b805b066a04a40cf81ed04262b2c43a800715620ba49cc89f511de25ac1158229067a18dc16481b5011e0f7c5e38037019a37640058617041a09bc26c82c704861ff40284007807a0134003804b003a004c0068ac915a62b440238acd15ae233c56a8be713e228fc464915715b100f60038a9b00960b8c009801d267a003401e804104b238545658ad315a2011c6db8ad713da233c71c403d8096004c01e8069808e2b5a01ec03d0b5e013400e8013001a233c0298acb00b32b245088ad315a22b54526852f221d00f60268013003a003401e8ad7119e014c5658ac914222b4c5688ad50a5e01641bc910f14990166006805315960074564852f00262b44569804d1422001c54d804b05c60c2474488c9232a11e201ec03d00950136025801300c241a2025c007009641a40018a83158e0bdc02c827100990166025906900062b1c2d58a83112e233456c801311a61c44a83404d949a004c568801d1592001c99e8a9b14d20134565852f10310136025906900062b1c44b88cd15b2) (ReplayFast.packedGroup 6 0x232c0108011001200fc0038881008a1d440ea81cb00aa15742ad8faf09aa1b5491540558642257a022c05b000e038c35786e528d603142ac403f836a232c02d8acb004221e401f80e30d5e074c0ed86e9217e05e201fcad707020132004cad7009a016c56585e51196001c55888890042004400485890b4221e4508878b2b5249f45178a3318c6275468a8ac9164614bc91a40099196016c00280210022001c01f87bd0106011466b832b0026216c87087bf00120bec61e8078808b020c02d800725c60c7c1ed8e9b21fa0a2c27f9420807f00fc02a40058022001c1bb8005008a13ec31085af010207d446480170476015619992e300e10116002802b9192071a002c00503ea071c00281f5158e001c558804d00422b64008800503ea03d44678ad5111e05dc565862f068a29044ea8056800b001c5588ad9111e00443a98021009a01144a38acb0c5e015454d8ec1147a28ec51f8a4118c627bc4cf8d7313aa0184467821b15aa01d40158be30e4e01dc3d685350a6e14a45d8919d20ca1f64089897908fe09fc7d880f9000a1254043407780ae24fa03ac2531ae900ae5658e15005501860268ad90042251c565862f06ee004456b8c85000616a42d782a280ab00844a38acb002208e48828e15006a00ae00893ff00824d440268ad90c5e001c558888f15aa0d141268a3d18c654c4afc85e100561d72022c0211062011456b8003017e2b1a022c0071ebe008402a8ab115b2223c008804d119e1d9456a93451eee29045658ef313aa011402bc5e11a2d01560108be3001a1d42022cd7915c500860268007008a233c02b80550f9e1b6435a80910e8e01d439f837700f6055c46480611ebe2b64565864f0c5e3bec51d896f00ee4904010807d0cf101de0038ab115360ba412486f9231e0e2c96183b321c20caa03ac0451192011402b805501221f3c46786d90d6a0c6403b874700ea21e443d8061159601346da8041000e2ac456c888f0c5e2b1c2f085291a2a27444e789cd134e267c5f285490b863aa402e8487153650c460d878281231f3c46786d90d6a0cba02ac057008a0154108873f0d5a1382045c04d159618bc6da80071b3629044ea8ac70bc23daa043c5e70bc6171a02ac045119e015456a40778b4202c43dc865d00622a84230942080eb421c02240618b4e014a02ac057008a01340038ab100aa01845f1903b02ae1c9c4648a9b15b22d3451f8a411ae6275466a80770b4e2b2c03a8ac680ef014c6ee8acb00eb17844f24061808a0184467805500224322030c057008a233c00a8055009a36d40038ab10d6a01841ba874709820d2c23e885d15362b6495790e1169a079c230882d147a29044b289d5158e47dc0478587180a18a456585e11a29018602b804500aa01342d38acb11922b643178ac7149a3984567405580ae011400380b10b4201ec03080750d6a05ec42e8aa10e260152030c04511922b6402b80b1119e01340298acb0c5e01445038be50cba39c2028cc8b1af901160288ac9002201843a3873f002e01dc4ae80450cba02ca022c045010d01de0308747002e2b5c001801100ee13ec563407780c221ec0308747038e168439f8217016d018656b800300c20dd46058ac680c32f8c0228ad7010e016c565806100de1ad402a8b8480df2b5402686d9071101860e3801515ae1844ad440579592014602b81c70ac6015c008806f00a21cfc2d9888111920182028c8cf15aa014456580570dea0132037c0570022158c9ff88cf15aa0ddc0288e1515960104026822d000e2ac44648ad900de2a6c7af8ef70f5a01ac50f8a3b14821a5c225808f12de27540488175011601dc8a284dd20de015c008856327fe014456588c915b2001c0378f5f00d6112c70a8ab1008201341168a9b0f5a1a5c50f809f013a104c42e8697000e2ac454d82e906ee0144565889500ae43848ad842301c21124a4486c7096222b41d98e050716067446f8f290496240a03bc0511596232456c80570022158c9ff800700de3d7c50f808f009a08b44678ad515623bdc52089d5012205d4035844b1c2a010454d87ad0d2e0ffc33187b900ee2172045c7471b9d01de1bb800721c201dc87d874708fa1c84416808b01ca05cc119800907a60cca048c67b0cee17844bf408b80fa037c004817280ef0ddc00b85c910f203ac076807d063e05d4714906680df232446782f5170a2b6402b80110ac64ffc1bb80071562014456588950db20c8c6668a3d011e318c5eb8c1325662b0c1028207275e100c00b844b1b2a58640b1887901ca3a54a7a405180ae014403b81c680a3015c02d815d00222354026822d00b62b640038ab100223bdc52089d5147a318c4d3805700de014c35a856327fe016c56c886f02ba01043dc885d21c212a4045809108fa01442ef8b7f1156290c97382f28123158c9ff85c909ce112c49b853d0bbe290a045c05309521ad454c8a1716921c3c49b8a1516fd01be02d8ad9009a08b40038ab1011601dc0378ef68117015c0ae80878022235203bc17b00a501be51e8c630ac6015c026822d1f01018656c804d000e2ac41ae837706d62a6c1c684ea80af01bc030805700b62b64437800700f601341168563156201dc35a817b0f72217477b90e11482275456a80870bbe35ea043c4a920f205f203bc01100b62b640268007001e014c9e286d919b6)) (q (ReplayFast.packedGroup 6 0x18c46b9898d104e0edc2174015958e002400a802115820e1a010c02115a10056007802115a2004400688d50012003400a85a1000a013401386d900621cfc35680ff18d500c654180511416278c03340278b421ad45c2949b08c21b141a785848043003456a802700421bcc3978ac700120014018805b1596003402685a1016204ac56b81c9091250941e5403186de02b42d482e71f09009e010836f001201945634021801200143798011000e2ac40108ad910da3dfc5418047232a104456b40218de6007e00280d8801f003456a400980122b1c0078ad1159200240078f771596013400686cf15a9003e0048ac7001200449ff8041001a0014003800315ae00841b8802715b2007c3a381ff0b3215ac018828701b6003c1ac844b0e2a140c23283df037636545a98acb1de601ac12640318b3207fc3a383710d5a138c82b80db01521eea013c00327d9008600480110b6616640018ad71192010400fc00d000a001c47a400f86de1d1c0244009800a2a0c0068ad5000e2ac4010800f002a003402680110012007c56c935111aa02145658ef5007e55a200fc00f002a012a004c01f0042003c00a800d000a0134008800715622b649a88009111e009c56580530c1a1c24261807c804f001c5588ad9111e4d44006804d0c5e01f200fc04d037e00440038ab100b62b2c4648ad7142217940148032802b023400a801e8043003c00e801515a2007e1b7800d000a1d1c41a80e8803b0234568401b800e2ac402d8acb1192270c56b400f801e001456480d9209e003456a8ad1009a08b40028011000e2ac456c8f7f0fb203da007c005001e1cfc356815b01fe08ba007c00f002f2b240038ab115b20044002886f232a3dfa007c00f0e7e016c0088007002e1ad404487ff170a06bc1b988c910f23ebc03c40178e4e232400686d9000e2ac4002801115ae2b549e2884c801f004428888c9001e016c00386b501121ffc5c281af0e3a007c1b9400f801a1b6402d8acb009a004456b8a1100bd003646588cf15ae001c55880050022003c00690288027177c31785c2801b233c56b8003158e00145418005001a003c56c88711536004c0688ace80271d0c35680ff06fd003e4678ad700062b1c0068743000a003c1dc80e8801f2b6400388cf15ae0014007958d04bd003e0028011000e2ac45088a8300c63bda006c8cf00132b5c0ee80058012233c56b80050059002600281c7000a2b54010804d15a200dc2e94005800a0ddc00884fb0c4216bc0408b39002e08ec03a86350666438432a80e6800b0014010800904260dd4006801b0026009c00780b10039003e00480050036004c0078021009a00446da8acb15a22b1c819803915a62b3c56a878713b9009e03280568037003400488cf0222071a006c009002a001418280210022003456c935100e23d3c51e8c6313de006c604874f0b1216cc21080611591006e0028021001a4d441828ad900e22f32009c00906ea00543a68f2b0569003600280210022016c56588cb00b1002600988cb0042004c1848009092e2f72004c021000a002456b8013001a2b64008801b00620bd49a88007060a28447a78a3b147a27bc569803515a21f8c022804300e645bc0f38aaf17ae45c451080270da626b49d79227213a492497184ad0bb100d6393874922de4e32009c009002223540108ad100122b5c02d8acb0042000c5638013009a00840028011007a0162009cad7009a016c56585e51536002c1168054801323240038ab100121f4c0028021119e0c72004c02115a200140298acb1192004c01088cf23ce0f440044013800a233c36c8053004223245688ad910da022a004c0050db20dac2da80211b920c140268011000e2b64317886d068a28f44f787010dfe079c2258bd722e24ebc0b68669251e02e40344005800e2ac401a8a9b05d200840048f7715962254002804d1b6a01ec2f085290106001400a800900423ddc01a81c7000e2ac4565889500220c6434688c91de6004a041cad110a22b3a03dc009158d00d600480350042002400293cd0056015e7bb8acb002200e40268f7715962b643178db5000e2ac444a8041158e1d744368345147a29044d389d51a2a063a018c0111422001c55888890025002600280210012233c02b80b106323a7c3a888310062302caed942080af0084568804d0042002402b8005119e232403d800715622b64447935106ea17fc17a8e9b010601f484340838c523bd4a69921f069901f63ec81b3068901ee0038ab115b2223c00a802100222a6c3468f5f268a28f456a8ad10fb201c44f38ac880e300445084057800e2ac400488c915b2223c46780050042474c47e405583322b52004cad7000a0084008800911aa006c02a806500190156564800715622b5c444800915b200849a8801114222354002801500aa108400d8c850b12015c51e89ef18c61d3c030c015009a2b445268acf090611543958a9b1d1a078a02bc021000e3b0445b8ad115922b3c1ef84550e56304c8b8808f03ce3f242bb405595ae00445088021000e2ac4444800523a6004a022c04d15960084568803f947a318c7a38ac880272b640038f5f0fa6004a00dcad9000e2ac4444802100220d741ba836b001a3d7c508801398fe006a004c021009a004402d8acb119600241b5801315aa2b2450882650a5e164409e89d08013) (q (ReplayFast.packedGroup 5 0x1340008ac9000e2ac4008800f15b231dc52089d5001a2b540028a831476145c50885910cf642344b78a3d18c63d7c0608dd10016149c28a83fb00323c240a983b504960e2a007c05b119201340008ac90b22003456a8517002228440028a83000e2ac456b89d91309002e00389f9156100260008009002e001c558800915b2223c00180011c023d7c54d800d000a01345418ac914d231dc1af8a3d08a6259439f91b903ce15ba004c0090002000c0068005009a00440038ab100b62b2c56a8895003e002c39f86ad02b623241178ad7087a28442f280250f0a08544e784bb1591002e0038ab1001a00140018ad515362a0c5348acf06be30849f64009808200ac007400180062a6c0028011000e2ac40008041001621d400980091efd004e00980010075004e00480071562000400586f31eee2b2c44a8003153621d402080051ba200340268ad90c5e2b547608a3d1482275403b807e80172b44000804100160024007c00315360014008800715622b644388f7e801700040208005000e000c54d800d009a2ac43a3800900162b5c108903b1b6a2b5413b8acf158e2a0c526843300da003c4d18955236e152c17690bd0bde3e541da883c801f000c54d8ad910e2001c5588be512c2380c2e087b280170004016400980560006002800700063744006804d00222ac42d089f915062b540058ad1000202c43a3903b15ae15a413b957100b62b2c1a589d90db22b4c0cd824f0f1201740da802f12161ab4223400180162b440068ad5000a2a0c0018a9b000e2ac4534835f0002016c565800915ae218c610806f159e3db435a87f50ffe19840118dcc80132324000c003153600145418a6906be002c0038ab113f216846e8800d009a2b647af8871249600046038ad71082013c8ca83d7133e00242ee818300262b2a005c00d15aa0014541856300062a6c008800715621bcc43a872f0016011c56c8ad71e7a3e6c0588a3f1efe29a40f681c280130034008805b0c0e2352001c015009a14e40018f77159617840038ab1112a0014568800f0ce6036456c4003800a2a0c0048157149a002400280150a72055c0a886f300062b5c0108027159614a43028f6c804f16ec02940218042002400a800315ae009c56580530d6a293c608846120f602d46024027800e2ac40088005001a0054004815702a20084013800315ae013429485e1206a18bc2e9402795260b9484d40218012055c0a8801500062b5c006873f0c0e2b2c56a800d00062b5c003853913d61b640028a83009a178429480051d4a14e46da8041001a00440038ab105ca293455f8a69094601b468690351352145c15581bd0c5a) (ReplayFast.packedGroup 2 0xd15aa013428b800115920024526859300062a6c04c80050022284454180071562266c00d8ad880130004564800d15aa0014541800900062a6c02680071562003c56c8c77147600a456b859100162b1c042801d198e2b2a005c0031536))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821860 : (runProg 6 (evenMask 217) (s1821860,get4 s1821860 0) p1821860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  intro h32 h60 h96 h100 h105 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1821860 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2844,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z3817,Z935,Z935⟩,(R Z1583 u96 96),Z2354⟩,⟨⟨Z463,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z463,Z463⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u36 Z1823 36),(R u128 Z2467 128)⟩,⟨⟨Z609,Z3384,Z609,Z609⟩,⟨(R u121 Z1258 121),Z4134,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z2002 71),Z2616⟩,⟨⟨Z769,Z3635,Z769,Z769⟩,Z1430,(R (R Z2217 u105 105) u123 123),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2880 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z968,Z3854,Z968,Z968⟩,(R u65 Z1685 65),Z2377⟩,⟨⟨(R Z495 u3 3),(R Z3182 u64 64),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1116 7),Z4068,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1886,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z641 6),Z3443,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1303,Z4153,Z1303,Z1303⟩,(R Z2061 u72 72),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3689,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,(R u124 Z2252 124),Z2768⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z2917 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1000,Z3885,Z1000,Z1000⟩,(R (R Z1741 u66 66) u100 100),Z2398⟩,⟨⟨Z527,(R u128 Z3246 128),Z527,Z527⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),Z2541⟩,⟨⟨(R u70 Z676 70),Z3512,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1348,Z2130,Z2677⟩,⟨⟨Z860,Z3739,Z860,Z860⟩,Z1500,Z2285,Z2796⟩⟩,⟨⟨⟨Z425,(R u57 Z2952 57),Z425,Z425⟩,⟨Z1039,Z4031,Z1039,Z1039⟩,Z1786,Z2427⟩,⟨⟨Z568,Z3323,Z568,Z568⟩,⟨Z1216,Z4116,Z1216,Z1216⟩,(R u7 Z1965 7),Z2579⟩,⟨⟨(R u71 Z717 71),Z3572,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1378,(R Z2169 u122 122),Z2721⟩,⟨⟨(R Z895 u66 66),Z3776,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1547,Z2330,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z945 u67 67),Z3827,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1640,Z2359⟩,⟨⟨(R Z471 u66 66),(R u57 Z3112 57),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1855,(R u128 Z2473 128)⟩,⟨⟨Z616,Z3390,Z616,Z616⟩,⟨Z1269,Z4139,Z1269,Z1269⟩,Z2011,Z2621⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3653,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1440,Z2223,Z2755⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2885 u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3873,Z975,Z975⟩,(R u36 Z1696 36),Z2382⟩,⟨⟨Z506,(R u128 Z3199 128),Z506,Z506⟩,⟨(R u7 Z1124 7),Z4072,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1895,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z648 6),Z3469,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4158,Z1312,Z1312⟩,(R u57 Z2070 57),Z2648⟩,⟨⟨(R u65 Z830 65),Z3712,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),(R u124 Z2259 124),Z2780⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z2921 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1004,Z4017,Z1004,Z1004⟩,(R (R Z1745 u66 66) u100 100),Z2409⟩,⟨⟨Z542,(R u128 (R u124 Z3291 124) 128),Z542,Z542⟩,⟨Z1163,(R (R Z4092 u32 32) u96 96),Z1163,Z1163⟩,(R u70 Z1938 70),Z2562⟩,⟨⟨Z686,Z3521,Z686,Z686⟩,Z1354,Z2140,(R u124 Z2684 124)⟩,⟨⟨(R Z870 u2 2),Z3756,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1513,Z2301,Z2802⟩⟩,⟨⟨⟨Z433,(R u57 Z2956 57),Z433,Z433⟩,⟨Z1048,(R (R Z4035 u32 32) u96 96),Z1048,Z1048⟩,(R (R Z1796 u67 67) u100 100),Z2432⟩,⟨⟨Z576,Z3333,Z576,Z576⟩,⟨(R u57 Z1229 57),Z4121,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1974 7),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3578,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1404,Z2183,Z2729⟩,⟨⟨Z902,Z3783,Z902,Z902⟩,Z1553,Z2335,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z2855,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z950 u67 67),Z3831,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨Z477,(R u57 Z3122 57),Z477,Z477⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1869,(R u128 Z2478 128)⟩,⟨⟨Z625,Z3417,Z625,Z625⟩,⟨Z1292,Z4143,Z1292,Z1292⟩,(R u36 Z2022 36),Z2627⟩,⟨⟨(R u1 Z795 1),Z3660,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1453,(R u36 Z2228 36),Z2759⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u128 Z2896 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z979,Z3877,Z979,Z979⟩,(R u36 Z1705 36),Z2386⟩,⟨⟨Z513,Z3231,Z513,Z513⟩,⟨(R u7 Z1130 7),(R (R Z4077 u32 32) u96 96),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,(R u121 Z2522 121)⟩,⟨⟨Z656,Z3488,Z656,Z656⟩,⟨(R Z1320 u122 122),Z4164,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2078 57),Z2654⟩,⟨⟨(R u65 Z837 65),Z3718,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1480 u125 125),(R u124 Z2268 124),Z2785⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z2925 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z4022,Z1019,Z1019⟩,(R u36 Z1751 36),Z2413⟩,⟨⟨Z552,(R u128 (R u124 Z3302 124) 128),Z552,Z552⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z4096 u32 32) u96 96),(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u70 Z1946 70),Z2566⟩,⟨⟨(R u7 Z695 7),Z3546,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1365,Z2154,(R Z2696 u100 100)⟩,⟨⟨Z878,Z3760,Z878,Z878⟩,Z1525,Z2311,Z2807⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u57 Z3012 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1056 u69 69),Z4040,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u36 Z1802 36),Z2444⟩,⟨⟨Z580,Z3341,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4125,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1979,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3593,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u124 Z1411 124),Z2192,Z2736⟩,⟨⟨Z916,Z3789,Z916,Z916⟩,Z1572,Z2341,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2860,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z962,Z3839,Z962,Z962⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨Z484,Z3167,Z484,Z484⟩,⟨(R u70 Z1103 70),Z4063,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,(R u57 Z2490 57)⟩,⟨⟨(R Z632 u69 69),Z3434,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1297,Z4148,Z1297,Z1297⟩,(R Z2035 u8 8),Z2636⟩,⟨⟨(R u1 Z806 1),Z3670,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,Z2236,Z2764⟩⟩,⟨⟨⟨Z368,Z2908,Z368,Z368⟩,⟨Z987,Z3881,Z987,Z987⟩,Z1724,Z2390⟩,⟨⟨(R Z522 u67 67),(R Z3235 u64 64),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1146 71),Z4082,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z668 70),Z3501,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1344,Z2117,(R u36 Z2663 36)⟩,⟨⟨Z849,Z3724,Z849,Z849⟩,Z1488,Z2278,Z2791⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u57 Z2929 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,Z1763,Z2421⟩,⟨⟨Z559,Z3318,Z559,Z559⟩,⟨Z1202,(R (R Z4101 u32 32) u96 96),Z1202,Z1202⟩,(R u70 Z1951 70),Z2571⟩,⟨⟨(R u7 Z703 7),Z3566,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1373 u123 123),(R (R Z2164 u105 105) u122 122),Z2707⟩,⟨⟨Z886,Z3765,Z886,Z886⟩,(R Z1530 u96 96),(R Z2326 u125 125),Z2811⟩⟩,⟨⟨⟨Z454,(R u128 (R u124 Z3095 124) 128),Z454,Z454⟩,⟨(R u6 Z1067 6),Z4044,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u36 Z1812 36),(R Z2459 u64 64)⟩,⟨⟨Z596,Z3376,Z596,Z596⟩,⟨(R u121 Z1251 121),Z4130,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1994 71),Z2606⟩,⟨⟨Z752,Z3610,Z752,Z752⟩,(R u124 Z1421 124),Z2196,Z2745⟩,⟨⟨Z928,Z3803,Z928,Z928⟩,Z1578,Z2346,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2845,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z937,Z3823,Z937,Z937⟩,(R Z1584 u96 96),Z2356⟩,⟨⟨Z466,(R u57 Z3106 57),Z466,Z466⟩,⟨(R u6 Z1076 6),(R (R Z4050 u32 32) u96 96),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u36 Z1824 36),(R u128 Z2469 128)⟩,⟨⟨Z610,Z3385,Z610,Z610⟩,⟨(R u121 Z1260 121),Z4135,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2003 71),Z2618⟩,⟨⟨Z772,Z3645,Z772,Z772⟩,Z1431,(R (R Z2219 u105 105) u123 123),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2881 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z969,Z3861,Z969,Z969⟩,(R Z1687 u105 105),Z2378⟩,⟨⟨Z501,Z3183,Z501,Z501⟩,⟨(R u7 Z1118 7),Z4069,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1889,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z3445,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1306,Z4154,Z1306,Z1306⟩,(R (R Z2062 u72 72) u100 100),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3707,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,Z2253,Z2770⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z2918 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z3886,Z1001,Z1001⟩,(R (R Z1742 u66 66) u100 100),Z2399⟩,⟨⟨Z528,(R u128 Z3247 128),Z528,Z528⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1925 6),Z2547⟩,⟨⟨(R u70 Z677 70),Z3515,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1350,Z2135,(R u124 Z2678 124)⟩,⟨⟨Z863,Z3741,Z863,Z863⟩,(R Z1502 u32 32),Z2297,Z2797⟩⟩,⟨⟨⟨Z427,(R u57 Z2953 57),Z427,Z427⟩,⟨Z1041,Z4032,Z1041,Z1041⟩,Z1789,Z2429⟩,⟨⟨Z571,Z3327,Z571,Z571⟩,⟨(R u57 Z1220 57),Z4117,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1967 7),Z2580⟩,⟨⟨(R u71 Z720 71),Z3574,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1383,Z2170,Z2722⟩,⟨⟨(R Z896 u66 66),Z3778,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1549,Z2331,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2850,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u67 67),Z3828,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨(R Z472 u66 66),(R u57 Z3116 57),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1091 70),Z4055,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1857,Z2474⟩,⟨⟨Z618,Z3410,Z618,Z618⟩,⟨Z1286,Z4140,Z1286,Z1286⟩,(R u36 Z2016 36),Z2623⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3654,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1450,Z2224,Z2756⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z2887 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3874,Z976,Z976⟩,Z1698,Z2383⟩,⟨⟨Z507,(R u128 Z3200 128),Z507,Z507⟩,⟨(R u7 Z1126 7),Z4073,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1900 u69 69),Z2511⟩,⟨⟨(R u6 Z650 6),Z3470,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1317 u122 122),Z4160,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2072 57),(R u36 Z2650 36)⟩,⟨⟨(R u65 Z832 65),Z3713,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),(R u124 Z2261 124),Z2782⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u57 Z2922 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1006,Z4018,Z1006,Z1006⟩,Z1746,Z2410⟩,⟨⟨Z544,(R u128 (R u124 Z3295 124) 128),Z544,Z544⟩,⟨Z1170,(R (R Z4093 u32 32) u96 96),Z1170,Z1170⟩,(R u70 Z1940 70),Z2563⟩,⟨⟨(R u7 Z688 7),Z3522,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1356,Z2141,Z2686⟩,⟨⟨Z873,Z3757,Z873,Z873⟩,Z1514,Z2302,Z2803⟩⟩,⟨⟨⟨Z434,(R Z2972 u60 60),Z434,Z434⟩,⟨(R Z1051 u69 69),Z4037,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1797 u67 67) u100 100),Z2433⟩,⟨⟨Z577,Z3335,Z577,Z577⟩,⟨(R u57 Z1231 57),Z4122,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1976 7),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3579,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u124 Z1405 124),Z2185,Z2730⟩,⟨⟨Z905,Z3784,Z905,Z905⟩,(R Z1555 u32 32),Z2337,Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2856,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z951,Z3833,Z951,Z951⟩,(R u1 Z1656 1),Z2365⟩,⟨⟨Z478,(R u57 Z3123 57),Z478,Z478⟩,⟨(R u70 Z1099 70),Z4059,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1874 u5 5),(R u128 Z2480 128)⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1293,Z4145,Z1293,Z1293⟩,(R u36 Z2023 36),Z2630⟩,⟨⟨(R u1 Z798 1),Z3661,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1454,Z2230,Z2760⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 Z2899 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z980,Z3878,Z980,Z980⟩,(R u36 Z1707 36),Z2387⟩,⟨⟨Z516,(R Z3232 u64 64),Z516,Z516⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),Z4167,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2080 57),(R u36 Z2657 36)⟩,⟨⟨Z840,Z3719,Z840,Z840⟩,Z1481,(R Z2271 u100 100),Z2786⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u57 Z2926 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1022,Z4023,Z1022,Z1022⟩,(R u36 Z1752 36),Z2415⟩,⟨⟨Z553,(R u128 (R u124 Z3307 124) 128),Z553,Z553⟩,⟨Z1190,(R (R Z4097 u32 32) u96 96),Z1190,Z1190⟩,(R u70 Z1947 70),Z2567⟩,⟨⟨(R u7 Z697 7),Z3559,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1370 u123 123),Z2156,Z2700⟩,⟨⟨Z880,Z3761,Z880,Z880⟩,Z1526,Z2317,Z2808⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u57 Z3013 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1057,Z4041,Z1057,Z1057⟩,(R u36 Z1804 36),Z2450⟩,⟨⟨Z584,Z3372,Z584,Z584⟩,⟨Z1237,Z4126,Z1237,Z1237⟩,(R u71 Z1988 71),Z2594⟩,⟨⟨Z735,Z3596,Z735,Z735⟩,Z1415,Z2193,Z2738⟩,⟨⟨(R Z919 u3 3),Z3791,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1573,Z2342,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2863,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z963,Z3840,Z963,Z963⟩,(R u65 Z1676 65),Z2372⟩,⟨⟨Z487,(R Z3179 u64 64),Z487,Z487⟩,⟨Z1105,(R (R Z4064 u32 32) u96 96),Z1105,Z1105⟩,Z1881,(R u57 Z2493 57)⟩,⟨⟨Z633,Z3437,Z633,Z633⟩,⟨Z1298,Z4149,Z1298,Z1298⟩,Z2040,Z2639⟩,⟨⟨(R u1 Z809 1),Z3675,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1459,(R u36 Z2238 36),Z2765⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2914 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z993,Z3882,Z993,Z993⟩,Z1725,Z2392⟩,⟨⟨(R Z524 u67 67),(R Z3236 u64 64),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z670 70),Z3508,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1345,Z2118,(R u36 Z2666 36)⟩,⟨⟨Z854,Z3733,Z854,Z854⟩,Z1490,Z2280,Z2792⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u121 Z2943 121),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1034,Z4027,Z1034,Z1034⟩,(R Z1772 u3 3),Z2422⟩,⟨⟨Z562,Z3319,Z562,Z562⟩,⟨(R (R Z1210 u72 72) u96 96),Z4113,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,Z1952,Z2573⟩,⟨⟨(R u7 Z704 7),Z3568,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1374 u123 123),(R (R Z2166 u105 105) u122 122),Z2712⟩,⟨⟨Z889,Z3767,Z889,Z889⟩,(R Z1531 u96 96),(R (R Z2327 u105 105) u125 125),Z2812⟩⟩,⟨⟨⟨Z457,(R u128 (R u124 Z3096 124) 128),Z457,Z457⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u36 Z1817 36),(R Z2460 u64 64)⟩,⟨⟨Z599,Z3378,Z599,Z599⟩,⟨(R u121 Z1252 121),Z4131,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1997 71),Z2607⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3613,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1422 u96 96),Z2201,(R Z2747 u125 125)⟩,⟨⟨Z929,Z3805,Z929,Z929⟩,Z1579,Z2348,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2846,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z939,Z3824,Z939,Z939⟩,(R Z1585 u96 96),Z2357⟩,⟨⟨(R Z468 u66 66),(R u57 Z3110 57),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u36 Z1825 36),(R u128 Z2471 128)⟩,⟨⟨Z612,Z3386,Z612,Z612⟩,⟨(R u121 Z1261 121),Z4136,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2004 71),Z2619⟩,⟨⟨Z778,Z3651,Z778,Z778⟩,Z1433,(R (R Z2220 u105 105) u123 123),Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2883 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3866,Z973,Z973⟩,Z1693,Z2379⟩,⟨⟨Z503,(R Z3184 u64 64),Z503,Z503⟩,⟨(R u7 Z1120 7),Z4070,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1890,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z644 6),Z3446,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1307,Z4156,Z1307,Z1307⟩,(R (R Z2063 u72 72) u100 100),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3708,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,(R u124 Z2255 124),Z2771⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z2919 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1002,Z4015,Z1002,Z1002⟩,(R (R Z1743 u66 66) u100 100),Z2401⟩,⟨⟨Z529,Z3257,Z529,Z529⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1926,Z2548⟩,⟨⟨(R u70 Z679 70),Z3517,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1351,Z2138,Z2680⟩,⟨⟨(R Z866 u2 2),Z3746,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1505 u32 32),Z2299,Z2800⟩⟩,⟨⟨⟨Z428,(R u57 Z2954 57),Z428,Z428⟩,⟨Z1043,Z4033,Z1043,Z1043⟩,(R (R Z1794 u67 67) u100 100),Z2430⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4118,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1968 7),Z2583⟩,⟨⟨(R u71 Z721 71),Z3575,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1389,Z2171,Z2726⟩,⟨⟨(R Z897 u66 66),Z3780,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1550,Z2332,Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2853,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z948 u67 67),Z3829,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u1 Z1649 1),Z2361⟩,⟨⟨(R Z473 u66 66),(R u57 Z3117 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1093 70),Z4056,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1860,Z2476⟩,⟨⟨Z619,Z3413,Z619,Z619⟩,⟨Z1290,Z4141,Z1290,Z1290⟩,(R u36 Z2017 36),Z2624⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3656,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1451,(R u36 Z2225 36),Z2757⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 Z2890 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z977,Z3875,Z977,Z977⟩,Z1701,Z2384⟩,⟨⟨Z510,(R (R Z3209 u122 122) u125 125),Z510,Z510⟩,⟨(R u7 Z1127 7),Z4075,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1901 u69 69),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z651 6),Z3472,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1318 u122 122),Z4161,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2074 57),Z2651⟩,⟨⟨(R u65 Z834 65),Z3715,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),Z2262,Z2783⟩⟩,⟨⟨⟨Z391,(R u57 Z2923 57),Z391,Z391⟩,⟨Z1013,(R (R Z4019 u32 32) u96 96),Z1013,Z1013⟩,(R u36 Z1748 36),Z2411⟩,⟨⟨Z550,(R u128 (R u124 Z3296 124) 128),Z550,Z550⟩,⟨Z1176,(R (R Z4094 u32 32) u96 96),Z1176,Z1176⟩,(R u70 Z1941 70),Z2564⟩,⟨⟨(R u7 Z691 7),Z3524,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1360,Z2142,(R u124 Z2688 124)⟩,⟨⟨Z875,Z3758,Z875,Z875⟩,Z1516,Z2304,Z2805⟩⟩,⟨⟨⟨Z437,(R u57 Z3010 57),Z437,Z437⟩,⟨(R Z1053 u69 69),Z4038,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u36 Z1800 36),Z2435⟩,⟨⟨Z578,Z3337,Z578,Z578⟩,⟨(R u57 Z1232 57),Z4123,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1977 7),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3589,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1409,Z2188,Z2732⟩,⟨⟨Z907,Z3786,Z907,Z907⟩,(R Z1558 u32 32),Z2339,Z2829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z2857,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z952,Z3835,Z952,Z952⟩,(R u1 Z1659 1),Z2366⟩,⟨⟨Z480,(R u57 Z3124 57),Z480,Z480⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1294,Z4146,Z1294,Z1294⟩,Z2025,Z2632⟩,⟨⟨(R u1 Z802 1),Z3663,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1455,(R u36 Z2232 36),Z2761⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u128 Z2902 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z981,Z3879,Z981,Z981⟩,Z1710,Z2388⟩,⟨⟨Z519,(R Z3233 u64 64),Z519,Z519⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1322,(R u57 Z2081 57),(R u36 Z2659 36)⟩,⟨⟨Z845,Z3721,Z845,Z845⟩,Z1486,Z2276,Z2787⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2927 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1025 u5 5),Z4024,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u36 Z1754 36),Z2419⟩,⟨⟨Z556,(R u128 (R Z3314 u96 96) 128),Z556,Z556⟩,⟨Z1193,(R (R Z4098 u32 32) u96 96),Z1193,Z1193⟩,(R u70 Z1949 70),Z2568⟩,⟨⟨(R u7 Z700 7),Z3563,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1371 u123 123),Z2158,Z2703⟩,⟨⟨Z882,Z3762,Z882,Z882⟩,(R Z1528 u96 96),(R (R Z2323 u105 105) u125 125),Z2809⟩⟩,⟨⟨⟨Z450,(R u57 Z3014 57),Z450,Z450⟩,⟨(R u6 Z1060 6),Z4042,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u36 Z1810 36),(R Z2456 u64 64)⟩,⟨⟨Z586,Z3373,Z586,Z586⟩,⟨(R u121 Z1246 121),Z4127,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z1991 71),Z2595⟩,⟨⟨Z739,Z3598,Z739,Z739⟩,(R u124 Z1416 124),Z2194,Z2739⟩,⟨⟨(R Z924 u3 3),Z3792,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1575,Z2343,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2871,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z964,Z3841,Z964,Z964⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z490,(R Z3180 u64 64),Z490,Z490⟩,⟨Z1110,Z4066,Z1110,Z1110⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z635 6),Z3439,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1300,Z4151,Z1300,Z1300⟩,(R (R Z2059 u72 72) u100 100),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z811 1),Z3683,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1460,(R u36 Z2241 36),Z2766⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z2915 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z998,Z3883,Z998,Z998⟩,Z1727,Z2394⟩,⟨⟨(R Z525 u67 67),Z3237,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1921 6),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z673 70),Z3509,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1346,Z2122,Z2674⟩,⟨⟨Z856,Z3735,Z856,Z856⟩,Z1491,Z2281,Z2793⟩⟩,⟨⟨⟨Z421,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z421,Z421⟩,⟨Z1035,Z4028,Z1035,Z1035⟩,Z1783,Z2424⟩,⟨⟨Z563,Z3320,Z563,Z563⟩,⟨(R (R Z1213 u72 72) u96 96),Z4114,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,Z1958,Z2574⟩,⟨⟨(R u7 Z706 7),Z3569,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1375,(R (R Z2167 u105 105) u122 122),Z2713⟩,⟨⟨(R Z892 u66 66),Z3769,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1533 u96 96),(R (R Z2328 u105 105) u125 125),Z2813⟩⟩,⟨⟨⟨Z459,(R u128 (R u124 Z3097 124) 128),Z459,Z459⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u36 Z1820 36),(R Z2461 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3380,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1255 121),Z4132,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1999 71),Z2610⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3620,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1428,Z2203,(R Z2748 u125 125)⟩,⟨⟨Z931,Z3806,Z931,Z931⟩,(R Z1581 u96 96),Z2351,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3826,Z942,Z942⟩,Z1586,Z2358⟩,⟨⟨(R Z469 u66 66),(R u57 Z3111 57),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,Z2472⟩,⟨⟨Z613,Z3388,Z613,Z613⟩,⟨Z1263,Z4138,Z1263,Z1263⟩,Z2005,Z2620⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3652,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1434,(R (R Z2222 u105 105) u123 123),Z2754⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2884 u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z974,Z3868,Z974,Z974⟩,(R u36 Z1695 36),Z2381⟩,⟨⟨Z504,(R u128 Z3198 128),Z504,Z504⟩,⟨(R u7 Z1122 7),Z4071,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1892,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z3456,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,Z4157,Z1309,Z1309⟩,(R u57 Z2067 57),Z2647⟩,⟨⟨(R u65 Z828 65),Z3710,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,Z2256,Z2776⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u57 Z2920 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1003,Z4016,Z1003,Z1003⟩,(R Z1744 u66 66),Z2404⟩,⟨⟨Z533,(R (R Z3263 u123 123) u125 125),Z533,Z533⟩,⟨Z1158,(R (R Z4091 u32 32) u96 96),Z1158,Z1158⟩,(R u70 Z1935 70),Z2553⟩,⟨⟨Z682,Z3519,Z682,Z682⟩,Z1353,Z2139,(R u124 Z2682 124)⟩,⟨⟨(R Z868 u2 2),Z3749,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1512,Z2300,Z2801⟩⟩,⟨⟨⟨Z431,(R u57 Z2955 57),Z431,Z431⟩,⟨Z1045,Z4034,Z1045,Z1045⟩,(R (R Z1795 u67 67) u100 100),Z2431⟩,⟨⟨Z575,Z3331,Z575,Z575⟩,⟨(R u57 Z1225 57),Z4119,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1971 7),Z2586⟩,⟨⟨(R u71 Z723 71),Z3577,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1403,Z2181,Z2727⟩,⟨⟨Z898,Z3782,Z898,Z898⟩,Z1552,Z2333,Z2821⟩⟩⟩,⟨⟨⟨⟨Z141,Z2854,Z141,Z141⟩,⟨(R Z949 u67 67),Z3830,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u1 Z1650 1),Z2362⟩,⟨⟨Z474,(R u57 Z3118 57),Z474,Z474⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1863,(R u128 Z2477 128)⟩,⟨⟨Z622,Z3415,Z622,Z622⟩,⟨Z1291,Z4142,Z1291,Z1291⟩,Z2019,Z2626⟩,⟨⟨Z792,Z3658,Z792,Z792⟩,Z1452,Z2227,Z2758⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u128 Z2894 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z978,Z3876,Z978,Z978⟩,(R u36 Z1704 36),Z2385⟩,⟨⟨Z512,Z3211,Z512,Z512⟩,⟨(R u7 Z1129 7),Z4076,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1902 u69 69),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z653 6),Z3479,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1319 u122 122),Z4163,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2076 57),(R u36 Z2653 36)⟩,⟨⟨(R u65 Z835 65),Z3716,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),(R u124 Z2265 124),Z2784⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2924 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1015,Z4021,Z1015,Z1015⟩,(R u36 Z1749 36),Z2412⟩,⟨⟨Z551,(R u128 (R u124 Z3301 124) 128),Z551,Z551⟩,⟨(R (R Z1184 u8 8) u32 32),(R (R Z4095 u32 32) u96 96),(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u70 Z1944 70),Z2565⟩,⟨⟨(R u7 Z694 7),Z3545,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1362,Z2143,(R u124 Z2691 124)⟩,⟨⟨Z876,Z3759,Z876,Z876⟩,Z1517,Z2306,Z2806⟩⟩,⟨⟨⟨Z440,(R u57 Z3011 57),Z440,Z440⟩,⟨(R Z1055 u69 69),Z4039,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u36 Z1801 36),Z2437⟩,⟨⟨Z579,Z3339,Z579,Z579⟩,⟨(R u57 Z1234 57),Z4124,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3591,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u124 Z1410 124),Z2191,Z2733⟩,⟨⟨Z913,Z3787,Z913,Z913⟩,Z1571,Z2340,Z2833⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z2859,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z953,Z3837,Z953,Z953⟩,(R u65 Z1670 65),Z2367⟩,⟨⟨Z481,Z3158,Z481,Z481⟩,⟨(R u70 Z1102 70),Z4062,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1879,Z2488⟩,⟨⟨(R Z631 u69 69),Z3433,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1295,Z4147,Z1295,Z1295⟩,(R u36 Z2028 36),Z2633⟩,⟨⟨(R u1 Z804 1),Z3665,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,(R u36 Z2234 36),Z2762⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u128 Z2903 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z982,Z3880,Z982,Z982⟩,(R Z1718 u2 2),Z2389⟩,⟨⟨(R Z521 u67 67),(R Z3234 u64 64),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z667 70),Z3500,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1333,(R u57 Z2083 57),Z2660⟩,⟨⟨Z847,Z3722,Z847,Z847⟩,Z1487,Z2277,Z2788⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u57 Z2928 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1027 u5 5),Z4025,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1760,Z2420⟩,⟨⟨Z557,Z3317,Z557,Z557⟩,⟨Z1196,(R (R Z4100 u32 32) u96 96),Z1196,Z1196⟩,(R u70 Z1950 70),Z2570⟩,⟨⟨(R u7 Z701 7),Z3564,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1372 u123 123),Z2161,Z2706⟩,⟨⟨Z884,Z3763,Z884,Z884⟩,(R Z1529 u96 96),(R (R Z2325 u105 105) u125 125),Z2810⟩⟩,⟨⟨⟨Z451,(R u57 Z3015 57),Z451,Z451⟩,⟨(R u6 Z1063 6),Z4043,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u36 Z1811 36),(R Z2458 u64 64)⟩,⟨⟨Z590,Z3375,Z590,Z590⟩,⟨(R u121 Z1249 121),Z4128,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1993 71),Z2600⟩,⟨⟨Z746,Z3602,Z746,Z746⟩,(R u124 Z1417 124),Z2195,Z2742⟩,⟨⟨Z926,Z3801,Z926,Z926⟩,Z1576,Z2345,Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2875,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z966,Z3845,Z966,Z966⟩,(R u65 Z1682 65),Z2376⟩,⟨⟨Z493,(R Z3181 u64 64),Z493,Z493⟩,⟨(R u7 Z1113 7),Z4067,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1884,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z3441,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1301,Z4152,Z1301,Z1301⟩,(R (R Z2060 u72 72) u100 100),(R Z2642 u123 123)⟩,⟨⟨Z814,Z3684,Z814,Z814⟩,Z1462,Z2250,Z2767⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z2916 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z999,Z3884,Z999,Z999⟩,Z1736,Z2396⟩,⟨⟨(R Z526 u67 67),(R u128 Z3245 128),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),Z2537⟩,⟨⟨(R u70 Z674 70),Z3510,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1347,Z2124,(R u124 Z2675 124)⟩,⟨⟨Z858,Z3737,Z858,Z858⟩,Z1499,Z2283,Z2794⟩⟩,⟨⟨⟨Z424,(R u57 Z2951 57),Z424,Z424⟩,⟨Z1037,Z4030,Z1037,Z1037⟩,Z1784,Z2425⟩,⟨⟨Z566,Z3321,Z566,Z566⟩,⟨(R (R Z1214 u72 72) u96 96),Z4115,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u7 Z1962 7),Z2577⟩,⟨⟨(R u71 Z714 71),Z3570,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1377,(R (R Z2168 u105 105) u122 122),Z2716⟩,⟨⟨(R Z894 u66 66),Z3775,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1534,Z2329,Z2814⟩⟩,⟨⟨⟨Z460,(R u124 Z3098 124),Z460,Z460⟩,⟨(R u6 Z1073 6),Z4048,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u36 Z1821 36),(R u128 Z2464 128)⟩,⟨⟨(R Z602 u5 5),Z3382,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1257 121),Z4133,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z2000 71),Z2615⟩,⟨⟨Z766,Z3633,Z766,Z766⟩,Z1429,Z2214,(R Z2750 u125 125)⟩,⟨⟨Z933,Z3816,Z933,Z933⟩,(R Z1582 u96 96),Z2353,Z2843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821860 ok1821860)
