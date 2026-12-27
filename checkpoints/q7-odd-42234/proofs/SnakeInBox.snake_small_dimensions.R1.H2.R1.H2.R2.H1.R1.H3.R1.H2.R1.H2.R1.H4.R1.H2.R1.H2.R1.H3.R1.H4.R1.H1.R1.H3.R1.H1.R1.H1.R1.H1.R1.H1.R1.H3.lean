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
private def s1822003 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9298240007368015970476) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 3440955) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 99516339658901) (lf 141303419347153) (lf 99516339658901) (lf 99516339658901)) (node (lf 102816082649251) (lf 3309929) (lf 102816082649251) (lf 102816082649251)) (lf 15638077639) (lf 123710025162911)) (node (node (lf 50031738724379) (lf 141304224653533) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421747) (lf 128654135607336) (lf 3691421747) (lf 3691421747)) (lf 5436465227) (lf 1876069)) (node (node (lf 1318945) (lf 3211535) (lf 1318945) (lf 1318945)) (node (lf 31339638497305) (lf 131955757547606) (lf 31339638497305) (lf 31339638497305)) (lf 52232775721043) (lf 15638241449))) (node (node (node (lf 1417373) (lf 69826438324271) (lf 1417373) (lf 1417373)) (node (lf 1035927981128999074) (lf 3342663) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 5033746499) (lf 68725987057693)) (node (node (lf 47832446984211) (lf 974899) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315234853) (lf 3391859) (lf 7315234853) (lf 7315234853)) (lf 1044949476048404616) (lf 53332690051161)) (node (node (lf 981871590655615122) (lf 115457138711701987074490430) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282388627) (lf 139650057355316) (lf 12282388627) (lf 12282388627)) (lf 16040714443) (lf 130307497435301)) (node (node (lf 2886000675) (lf 3490073) (lf 2886000675) (lf 2886000675)) (node (lf 94905178115550791936065562) (lf 126459138850916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122060287959190) (lf 131407546245291))) (node (node (node (lf 5570207763) (lf 140203773485263) (lf 5570207763) (lf 5570207763)) (node (lf 89464347826477860678582280) (lf 3359063) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1459221259950268482) (lf 139103322218701)) (node (node (lf 963870386017198226) (lf 8523800679) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228259887) (lf 3359103) (lf 4228259887) (lf 4228259887)) (lf 120410282221763) (lf 123709890961617)) (node (node (lf 10537361557) (lf 17249067261) (lf 10537361557) (lf 10537361557)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (lf 16174948557) (lf 108203214782563847118569510)) (node (node (lf 1351717) (lf 3211559) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 15101272279) (lf 68726792478821))) (node (node (node (lf 46730922074131) (lf 62129722499121) (lf 46730922074131) (lf 46730922074131)) (node (lf 8560118005452542083208) (lf 3440993) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1468229558850871362) (lf 53332690001951)) (node (node (lf 101715631349911) (lf 8389615723) (lf 101715631349911) (lf 101715631349911)) (node (lf 16040583343) (lf 125354526933016) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 7181492323)) (node (node (lf 4228112411) (lf 3326211) (lf 4228112411) (lf 4228112411)) (node (lf 101717107957927) (lf 2064508) (lf 101717107957927) (lf 101717107957927)) (lf 46734814781461) (lf 62129454227497)) (node (node (lf 99517413531813) (lf 3309873) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 52233044189259) (lf 132507057873069)))) (node (node (node (node (lf 1597587) (lf 62129856929895) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 3277117) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 53332555817037)) (node (node (lf 810733705035423890) (lf 8892402629997261095088) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 837765199746654370) (lf 3457387) (lf 837765199746654370) (lf 837765199746654370)) (lf 15637995657) (lf 140202699612375)) (node (node (lf 10404368998033204142098) (lf 140754468831452) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959873587) (lf 100067638165556) (lf 3959873587) (lf 3959873587)) (lf 5302214727) (lf 107598678076773038304280612)) (node (node (lf 1297089471455674396) (lf 3326223) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12416639145) (lf 125358956118106) (lf 12416639145) (lf 12416639145)) (lf 52232641470487) (lf 1925227))) (node (node (node (lf 385055) (lf 132507192090855) (lf 385055) (lf 385055)) (node (lf 26940786663461) (lf 3260747) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 123709890978005)) (node (node (lf 10256777044239291965458) (lf 811091) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12684992683) (lf 3539315) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 106390194929471084095537232)) (node (node (lf 2214830107) (lf 141304358756543) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 8781650092566125297862) (lf 1062975421309026468)) (node (node (lf 6644129827) (lf 3244315) (lf 6644129827) (lf 6644129827)) (node (lf 103916399648939) (lf 139653278580836) (lf 103916399648939) (lf 103916399648939)) (lf 1777753) (lf 131407411962059))) (node (node (node (lf 3422773267) (lf 9372026984762366017742) (lf 3422773267) (lf 3422773267)) (node (lf 92919941079177) (lf 3490135) (lf 92919941079177) (lf 92919941079177)) (lf 117111747289283) (lf 9298167940976811344076)) (node (node (lf 18143619768341) (lf 7986798647) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228243495) (lf 3473791) (lf 4228243495) (lf 4228243495)) (lf 129206509461699) (lf 141302345375905)) (node (node (lf 12684894365) (lf 17249067233) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163571364) (lf 128655343566906) (lf 846777897163571364) (lf 846777897163571364)) (lf 6107603027) (lf 131407143526599)) (node (node (lf 55528894275619) (lf 3408169) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860077) (lf 14564384921) (lf 68726792478765))) (node (node (node (lf 29139004497941) (lf 111225898279995991998988336) (lf 29139004497941) (lf 29139004497941)) (node (lf 58827026571307) (lf 3195235) (lf 58827026571307) (lf 58827026571307)) (lf 14430101703) (lf 52232909938719)) (node (node (lf 101715631349909) (lf 8523833435) (lf 101715631349909) (lf 101715631349909)) (node (lf 62125695688745) (lf 138548666662936) (lf 62125695688745) (lf 62125695688745)) (lf 14027432139) (lf 7181459491)) (node (node (lf 6375858207) (lf 3482023) (lf 6375858207) (lf 6375858207)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (lf 102762974708232082422267924) (lf 15638257893)) (node (node (lf 810742502202319010) (lf 3424565) (lf 810742502202319010) (lf 810742502202319010)) (lf 1135011022429847708) (lf 50033349713947) (lf 139104127639757)))) (node (node (node (node (lf 17716936713) (lf 62129856897103) (lf 17716936713) (lf 17716936713)) (node (lf 127005338443943) (lf 3547567) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196298414) (lf 68725718605909)) (node (node (lf 954862087519273109) (lf 974965) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1417261) (lf 3309935) (lf 1417261) (lf 1417261)) (lf 15638143173) (lf 140202699579599)) (node (node (lf 102814874558611) (lf 1153060608667254972) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 117659824472116) (lf 3959840787) (lf 3959840787)) (lf 7449862223) (lf 130307766132963)) (node (node (lf 123156108132508) (lf 3227925) (lf 123156108132508) (lf 123156108132508)) (node (lf 12416524441) (lf 138553095848026) (lf 12416524441) (lf 12416524441)) (lf 103367511432038939215151126) (lf 59930565173291))) (node (node (node (lf 1433759) (lf 140203907735783) (lf 1433759) (lf 1433759)) (node (lf 26940786647049) (lf 3211601) (lf 26940786647049) (lf 26940786647049)) (lf 15235342531) (lf 121510733455565)) (node (node (lf 118208171548823) (lf 1859763) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906250925) (lf 3219847) (lf 15906250925) (lf 15906250925)) (lf 50033081278531) (lf 106390194929469984315408416)) (node (node (lf 2214830101) (lf 140754602934462) (lf 2214830101) (lf 2214830101)) (node (lf 93091568025198314593337380) (lf 126456051843126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1513262256791076940) (lf 61029942616135)) (node (node (lf 12013838499) (lf 3211553) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276699) (lf 139653412798566) (lf 105015911276699) (lf 105015911276699)) (lf 53332287332377) (lf 1071986469458690250))) (node (node (node (lf 10403094675) (lf 9372026984762097385646) (lf 10403094675) (lf 10403094675)) (node (lf 101716705222821) (lf 3391835) (lf 101716705222821) (lf 101716705222821)) (lf 15369609413) (lf 9298167940976408625308)) (node (node (lf 48930482233365) (lf 17248755897) (lf 48930482233365) (lf 48930482233365)) (node (lf 11879702695) (lf 98966247473176) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 9445746397716005126304)) (node (node (lf 14832607389) (lf 1157564759124345056) (lf 14832607389) (lf 14832607389)) (node (lf 846777897163456660) (lf 1736788) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839151171) (lf 1071984270166999206)) (node (node (lf 55528894341157) (lf 3162411) (lf 55528894341157) (lf 55528894341157)) (lf 11658617006051033448476) (lf 1777877) (lf 68727060930637))) (node (node (node (lf 10182836931263069331474) (lf 141303419363565) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 58827831861283) (lf 3457381) (lf 58827831861283) (lf 58827831861283)) (lf 127008023044291) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 8255135803) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849709) (lf 102265856147496) (lf 132503030849709) (lf 132503030849709)) (lf 14027432133) (lf 15369789635)) (node (node (lf 14966595743) (lf 3227913) (lf 14966595743) (lf 14966595743)) (node (lf 855785096552530070) (lf 131955623329876) (lf 855785096552530070) (lf 855785096552530070)) (lf 119311307415701) (lf 132506789404841)) (node (node (lf 1026919682631073957) (lf 3359031) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 34638576148511) (lf 104576584825607806998102042) (lf 132507057823917)))) (node (node (node (node (lf 368669) (lf 69826438324327) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 3342661) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 53332555767885)) (node (node (lf 30238650343447) (lf 958515) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288703013) (lf 3457393) (lf 3288703013) (lf 3288703013)) (lf 14564335753) (lf 9371954918371161194654)) (node (node (lf 120407194820755) (lf 115457138711704186634747998) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148170915) (lf 126455917625396) (lf 12148170915) (lf 12148170915)) (lf 14966989007) (lf 125909316706469)) (node (node (lf 2617548835) (lf 3227927) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399003) (lf 128657893703776) (lf 34638710399003) (lf 34638710399003)) (lf 122610110881991) (lf 109412288176133265261609002))) (node (node (node (lf 1204243) (lf 140203907735727) (lf 1204243) (lf 1204243)) (node (lf 57728186064937) (lf 3424597) (lf 57728186064937) (lf 57728186064937)) (lf 46734412128323) (lf 139103053766813)) (node (node (lf 118209782145171) (lf 8389566517) (lf 118209782145171) (lf 118209782145171)) (node (lf 8707709976289488486564) (lf 3441021) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328513094859710530) (lf 123710025179345)) (node (node (lf 6241361941) (lf 70927023841393) (lf 6241361941) (lf 6241361941)) (node (lf 93091568025198314593222676) (lf 139650191573046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15101206735) (lf 61029808136231)) (node (node (lf 15235080355) (lf 3178789) (lf 15235080355) (lf 15235080355)) (node (lf 855787295844221082) (lf 138554572243056) (lf 855787295844221082) (lf 855787295844221082)) (lf 14564384981) (lf 1071985919098699946))) (node (node (node (lf 12013756563) (lf 62129856946257) (lf 12013756563) (lf 12013756563)) (node (lf 101716705222793) (lf 3318163) (lf 101716705222793) (lf 101716705222793)) (lf 1630279) (lf 69825498701915)) (node (node (lf 84628054252200188107210760) (lf 17181638840) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226795) (lf 116558433779736) (lf 12819226795) (lf 12819226795)) (lf 5167996997) (lf 6913040483)) (node (node (lf 2214846487) (lf 3219847) (lf 2214846487) (lf 2214846487)) (node (lf 93696104730989123407855638) (lf 1867876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1744981) (lf 1908841)) (node (node (lf 125905424130211) (lf 3309867) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 15101272217) (lf 110016382146554406048989228))) (node (node (node (lf 117108257235091) (lf 141303419363537) (lf 117108257235091) (lf 117108257235091)) (node (lf 129204361732267) (lf 3408231) (lf 129204361732267) (lf 129204361732267)) (lf 14564253893) (lf 140202833862875)) (node (node (lf 7969822190145161560200) (lf 114852675792889672658288700) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 131953275027628) (lf 119858042454056) (lf 131953275027628) (lf 131953275027628)) (lf 15906480325) (lf 15504007331)) (node (node (lf 12819095703) (lf 3260685) (lf 12819095703) (lf 12819095703)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 118761551593620) (lf 16175145189)) (node (node (lf 30239724216359) (lf 3506487) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 122610245001371) (lf 139104127590573))))) (node (node (node (node (node (lf 548883) (lf 9298226494919463764140) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 3506491) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 117108525703317) (lf 141303419314353) (lf 117108525703317) (lf 117108525703317)) (node (lf 129204361715875) (lf 3359083) (lf 129204361715875) (lf 129204361715875)) (lf 14027382921) (lf 140202833862863)) (node (node (lf 50031738740763) (lf 141304224653501) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959857203) (lf 131952670539816) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 59930162520133)) (node (node (lf 53328528793625) (lf 3244303) (lf 53328528793625) (lf 53328528793625)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (lf 48934106587207) (lf 1974505))) (node (node (node (lf 1679517) (lf 69826438291535) (lf 1679517) (lf 1679517)) (node (lf 1035927981531660455) (lf 3162443) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 47832447049751) (lf 1007715) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315365933) (lf 3424627) (lf 7315365933) (lf 7315365933)) (lf 1044953874094915720) (lf 53332690051153)) (node (node (lf 981886983952629915) (lf 115457101795695841518534718) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550824099) (lf 102266795671606) (lf 12550824099) (lf 12550824099)) (lf 14966972615) (lf 1062977070778040516)) (node (node (lf 3422871587) (lf 3522841) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559987) (lf 128658162139236) (lf 105016045559987) (lf 105016045559987)) (lf 118761685827734) (lf 130307900334283))) (node (node (node (lf 1812127763) (lf 140203773485231) (lf 1812127763) (lf 1812127763)) (node (lf 89464347826477860678565896) (lf 3408215) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13758931139) (lf 139103322218653)) (node (node (lf 963870386419859607) (lf 8523800663) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7449485359) (lf 3383707) (lf 7449485359) (lf 7449485359)) (lf 129206375243971) (lf 141302345474265)) (node (node (lf 12684861595) (lf 141304359002353) (lf 12684861595) (lf 12684861595)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (lf 16175079633) (lf 108203214782563297027211302)) (node (node (lf 29139809902627) (lf 3227943) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 123709622509721) (lf 59930565189709))) (node (node (node (lf 29139004465171) (lf 111225898279995991999184976) (lf 29139004465171) (lf 29139004465171)) (node (lf 8560118009301034123400) (lf 3490145) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13893165251) (lf 69825498701903)) (node (node (lf 101715094462601) (lf 8389615707) (lf 101715094462601) (lf 101715094462601)) (node (lf 8781505959783715651750) (lf 126454038577176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 6913024067)) (node (node (lf 6375596059) (lf 3350935) (lf 6375596059) (lf 6375596059)) (node (lf 101717107957911) (lf 2080894) (lf 101717107957911) (lf 101717107957911)) (lf 102762974726248130400632900) (lf 1621357445551800420)) (node (node (lf 125905692598437) (lf 3277107) (lf 125905692598437) (lf 125905692598437)) (lf 851282596235411612) (lf 52233044189211) (lf 139104127639781)))) (node (node (node (node (lf 1597603) (lf 69826572574827) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3309885) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 68725987057755)) (node (node (lf 954848893111279762) (lf 9445818464107209818288) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1053937981860438178) (lf 3309933) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14564335813) (lf 122610245099679)) (node (node (lf 87421711769747) (lf 140754468831420) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405347) (lf 102266661453876) (lf 3691405347) (lf 3691405347)) (lf 7449731147) (lf 107598382910851810972958756)) (node (node (lf 123705863954585) (lf 3522835) (lf 123705863954585) (lf 123705863954585)) (node (lf 12416639129) (lf 126458467762266) (lf 12416639129) (lf 12416639129)) (lf 47834326425623) (lf 61030211084387))) (node (node (node (lf 647199) (lf 140203907735787) (lf 647199) (lf 647199)) (node (lf 31338833174565) (lf 3342667) (lf 31338833174565) (lf 31338833174565)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 87421443301523) (lf 811059) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218155) (lf 3252619) (lf 15906218155) (lf 15906218155)) (lf 50032947060803) (lf 106390194929471084095537184)) (node (node (lf 1946378261) (lf 140203773386943) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 119858981978166) (lf 33538661834789) (lf 33538661834789)) (lf 1712209) (lf 1062977070777794724)) (node (node (lf 87650737709102135901454371) (lf 3277083) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399648923) (lf 128658296356966) (lf 103916399648923) (lf 103916399648923)) (lf 53332287348821) (lf 131407411962027))) (node (node (node (lf 5570256915) (lf 9372026984762366017710) (lf 5570256915) (lf 5570256915)) (node (lf 128104447402149) (lf 3539287) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 8265136760400524181660)) (node (node (lf 13745439023113) (lf 7986667575) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449468967) (lf 3506559) (lf 7449468967) (lf 7449468967)) (lf 129207314800843) (lf 9445746397716005191888)) (node (node (lf 14832378013) (lf 17249050865) (lf 14832378013) (lf 14832378013)) (node (lf 846777897163571348) (lf 131953878499386) (lf 846777897163571348) (lf 846777897163571348)) (lf 5704933443) (lf 127008828350631)) (node (node (lf 29140078370853) (lf 3424553) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860061) (lf 15101272277) (lf 68727060930661))) (node (node (node (lf 46731190542357) (lf 111225898279995991730552880) (lf 46731190542357) (lf 46731190542357)) (node (lf 58827831877675) (lf 3375461) (lf 58827831877675) (lf 58827831877675)) (lf 15503843527) (lf 69825364451407)) (node (node (lf 101715094446217) (lf 8523833403) (lf 101715094446217) (lf 101715094446217)) (node (lf 62125695672361) (lf 139648178307096) (lf 62125695672361) (lf 62125695672361)) (lf 13758980293) (lf 106993846205060452603936802)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 105015642841239) (lf 125358553464916) (lf 105015642841239) (lf 105015642841239)) (lf 102762974726246480931749908) (lf 128108608659625)) (node (node (lf 1026915284316102818) (lf 3473717) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1135011022027194524) (lf 104576584825608357357961290) (lf 139104127639725)))) (node (node (node (node (lf 17717067785) (lf 62129856897071) (lf 17717067785) (lf 17717067785)) (node (lf 127005875314855) (lf 3178821) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196298398) (lf 51133398294557)) (node (node (lf 1237015) (lf 1007733) (lf 1237015) (lf 1237015)) (node (lf 3288703019) (lf 3375473) (lf 3288703019) (lf 3288703019)) (lf 14564237449) (lf 140202699579551)) (node (node (lf 120407060603027) (lf 2089087) (lf 120407060603027) (lf 120407060603027)) (node (lf 92484965266054652776169490) (lf 119858847760436) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 100949364644900102929465414) (lf 128108474425541)) (node (node (lf 123156108132504) (lf 3277077) (lf 123156108132504) (lf 123156108132504)) (node (lf 833265998702641304) (lf 139652607492186) (lf 833265998702641304) (lf 833265998702641304)) (lf 103367511405016791359471638) (lf 61030076801099))) (node (node (node (lf 1695903) (lf 132507192058063) (lf 1695903) (lf 1695903)) (node (lf 57727649128485) (lf 3342673) (lf 57727649128485) (lf 57727649128485)) (lf 15235375299) (lf 139103053766869)) (node (node (lf 118209782161559) (lf 1851570) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992677) (lf 3375485) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 123710025212121)) (node (node (lf 4093911069) (lf 1153061708313116862) (lf 4093911069) (lf 4093911069)) (node (lf 93091568025198314593337364) (lf 128655075131446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1513271052884099148) (lf 61029808365639)) (node (node (lf 15235063971) (lf 3277089) (lf 15235063971) (lf 15235063971)) (node (lf 105015911211163) (lf 131957099724906) (lf 105015911211163) (lf 105015911211163)) (lf 1549291054346977364) (lf 1071986469458690218))) (node (node (node (lf 12013707411) (lf 9372022478413690945710) (lf 12013707411) (lf 12013707411)) (node (lf 97318121808009) (lf 3440987) (lf 97318121808009) (lf 97318121808009)) (lf 15369674949) (lf 1826911)) (node (node (lf 48929945329673) (lf 15638143161) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819243183) (lf 100065759117336) (lf 12819243183) (lf 12819243183)) (lf 1053962173398221003) (lf 9445746397715736690848)) (node (node (lf 8117414157133615939732) (lf 3162371) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1499191) (lf 1753174) (lf 1499191) (lf 1499191)) (lf 5839151123) (lf 1044962122311188646)) (node (node (lf 10773348923201055662114) (lf 3195179) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 11658900734477227884572) (lf 14564368537) (lf 68727060930605))) (node (node (node (lf 10182981046451145187346) (lf 132507192107217) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 10994520702001000833058) (lf 3506533) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023109831) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576596) (lf 2072701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030849705) (lf 1376296) (lf 132503030849705) (lf 132503030849705)) (lf 14832771277) (lf 15369789603)) (node (node (lf 10671579287) (lf 3178765) (lf 10671579287) (lf 10671579287)) (node (lf 828762948696850582) (lf 138552693194836) (lf 828762948696850582) (lf 828762948696850582)) (lf 121510330671253) (lf 1908967)) (node (node (lf 1368103) (lf 3408183) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 122610379350219) (lf 139104396091597)))) (node (node (node (node (lf 630813) (lf 61030076833871) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 3162439) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 68725987057749)) (node (node (lf 47830836387863) (lf 1007735) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094042157) (lf 3482023) (lf 4094042157) (lf 4094042157)) (lf 15638077577) (lf 9371954918371161129118)) (node (node (lf 120409073901723) (lf 115457138711704186634747966) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148170899) (lf 128654940913716) (lf 12148170899) (lf 12148170899)) (lf 16040730831) (lf 130307766132933)) (node (node (lf 2885984291) (lf 3277079) (lf 2885984291) (lf 2885984291)) (node (lf 34638576115739) (lf 131956428636256) (lf 34638576115739) (lf 34638576115739)) (lf 122610110881943) (lf 109412288176132714901618730))) (node (node (node (lf 1543675923) (lf 140203773485287) (lf 1543675923) (lf 1543675923)) (node (lf 89462576903014139050622984) (lf 3473749) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 123709890928845)) (node (node (lf 118209782210711) (lf 7852564565) (lf 118209782210711) (lf 118209782210711)) (node (lf 1433647) (lf 3473789) (lf 1433647) (lf 1433647)) (lf 113813212455107) (lf 141302345490649)) (node (node (lf 6241624093) (lf 70927023841377) (lf 6241624093) (lf 6241624093)) (node (lf 101716973740197) (lf 1523770) (lf 101716973740197) (lf 101716973740197)) (lf 16174948559) (lf 108203214782563847118798918)) (node (node (lf 12013887651) (lf 3227941) (lf 12013887651) (lf 12013887651)) (node (lf 855787295844155546) (lf 139654083887216) (lf 855787295844155546) (lf 855787295844155546)) (lf 14564384981) (lf 1941613))) (node (node (node (lf 801725406134829203) (lf 62129856946225) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 6789194545579406164104) (lf 3342687) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687883331) (lf 53332690034719)) (node (node (lf 88520954929301) (lf 15571026104) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452267) (lf 117657945423896) (lf 16040452267) (lf 16040452267)) (lf 7315497035) (lf 7181475939)) (node (node (lf 4228128799) (lf 3227907) (lf 4228128799) (lf 4228128799)) (node (lf 93696104703966975552176150) (lf 1884262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 48933972369429) (lf 62129454243941)) (node (node (lf 99517413499043) (lf 3522861) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 15101272217) (lf 132507057873125))) (node (node (node (lf 99516339626131) (lf 141303419363505) (lf 99516339626131) (lf 99516339626131)) (node (lf 102815948431523) (lf 3424615) (lf 102815948431523) (lf 102815948431523)) (lf 15637995717) (lf 123710025195679)) (node (node (lf 1269787) (lf 114852675792889672121417788) (lf 1269787) (lf 1269787)) (node (lf 131953275027624) (lf 123156577386536) (lf 131953275027624) (lf 131953275027624)) (lf 15906611405) (lf 15772442819)) (node (node (lf 14966579351) (lf 3293453) (lf 14966579351) (lf 14966579351)) (node (lf 31339772813353) (lf 125358687682646) (lf 31339772813353) (lf 31339772813353)) (lf 120960574849172) (lf 16175145189)) (node (node (lf 56628003282983) (lf 3522871) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 122060556427466) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 141841429446674) (lf 9298240007367613317292) (lf 141841429446674) (lf 141841429446674)) (node (lf 10846928735012546469922) (lf 3522875) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200551866551) (lf 1810525)) (node (node (lf 117110136316053) (lf 9445818464107210014928) (lf 117110136316053) (lf 117110136316053)) (node (lf 129205167055019) (lf 3391851) (lf 129205167055019) (lf 129205167055019)) (lf 15638143175) (lf 140202833862815)) (node (node (lf 50031738707987) (lf 141304224522429) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187619) (lf 138549740404776) (lf 3557187619) (lf 3557187619)) (lf 6376005711) (lf 59930162520101)) (node (node (lf 53328528777241) (lf 3260687) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107974297) (lf 139652339056726) (lf 101717107974297) (lf 101717107974297)) (lf 48934106488855) (lf 16175145129))) (node (node (node (lf 1679533) (lf 69826438291503) (lf 1679533) (lf 1679533)) (node (lf 1035927981531652258) (lf 3195211) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 6644359235) (lf 68725718556701)) (node (node (lf 10256632915856673923090) (lf 1007699) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 90673421238059478307651620) (lf 3473779) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044953874766020744) (lf 53332690051105)) (node (node (lf 981886983818403986) (lf 141304358887647) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550824083) (lf 1490998) (lf 12550824083) (lf 12550824083)) (lf 16040714439) (lf 1062977070778040484)) (node (node (lf 6644097059) (lf 3162395) (lf 6644097059) (lf 6644097059)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 999917878962077846) (lf 130307900334251))) (node (node (node (lf 3422740499) (lf 140203773452495) (lf 3422740499) (lf 3422740499)) (node (lf 97318121824421) (lf 3424599) (lf 97318121824421) (lf 97318121824421)) (lf 14295802051) (lf 139103053717709)) (node (node (lf 963870386419851410) (lf 8523800631) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243499) (lf 3408255) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 141302345474257)) (node (node (lf 14832345243) (lf 141304359002337) (lf 14832345243) (lf 14832345243)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (lf 1080987069898670284) (lf 131407277777095)) (node (node (lf 55528088969251) (lf 3309863) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504349) (lf 1777879) (lf 59930565189677))) (node (node (node (lf 46731190509587) (lf 111225898279995991999184944) (lf 46731190509587) (lf 46731190509587)) (node (lf 8560118009301034107016) (lf 3514795) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14430036163) (lf 69825498701855)) (node (node (lf 119307280507017) (lf 8389615675) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450033) (lf 128653061865496) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 6913024035)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (lf 102762089264516544363790356) (lf 132506789404901)) (node (node (lf 125906229469349) (lf 3375413) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429913260) (lf 51133398278219) (lf 130307900350669)))) (node (node (node (node (lf 13020446866) (lf 62129856929839) (lf 13020446866) (lf 13020446866)) (node (lf 127004935774371) (lf 3277119) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 53332555816989)) (node (node (lf 954862087250813074) (lf 9445818464106941382832) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1053944579064430763) (lf 3342701) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15638077637) (lf 140202699612367)) (node (node (lf 102815008792731) (lf 140754468700348) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405331) (lf 1474612) (lf 3691405331) (lf 3691405331)) (lf 6375989319) (lf 107598678058756990325784612)) (node (node (lf 123705863938201) (lf 3178773) (lf 123705863938201) (lf 123705863938201)) (node (lf 12416622761) (lf 128657491050586) (lf 12416622761) (lf 12416622761)) (lf 103367511432038939215151174) (lf 61030211084363))) (node (node (node (lf 647215) (lf 132507192090831) (lf 647215) (lf 647215)) (node (lf 31339370061863) (lf 3457359) (lf 31339370061863) (lf 31339370061863)) (lf 15235326147) (lf 139103322218715)) (node (node (lf 100615582834835) (lf 679987) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686309) (lf 3449251) (lf 11879686309) (lf 11879686309)) (lf 58829040083011) (lf 106390194929471084095471648)) (node (node (lf 4093878299) (lf 140754603065566) (lf 4093878299) (lf 4093878299)) (node (lf 29140480991253) (lf 123157516910646) (lf 29140480991253) (lf 29140480991253)) (lf 62128917192783) (lf 1892455)) (node (node (lf 11208532131) (lf 3490077) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 131956831289446) (lf 103916399583387) (lf 103916399583387)) (lf 48934106603545) (lf 131407411765419))) (node (node (node (lf 82814444134824463330082835) (lf 8855513644349823500462) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716705222823) (lf 3178841) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 9298167940976811344028)) (node (node (lf 18143619768329) (lf 17248887001) (lf 18143619768329) (lf 18143619768329)) (node (lf 7449600047) (lf 3539327) (lf 7449600047) (lf 7449600047)) (lf 129207314768067) (lf 8302034753247350751392)) (node (node (lf 12684861589) (lf 17249050849) (lf 12684861589) (lf 12684861589)) (node (lf 828761849185206420) (lf 138550948364346) (lf 828761849185206420) (lf 828761849185206420)) (lf 5704933395) (lf 131407143297191)) (node (node (lf 55528357437477) (lf 3457321) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 15101272277) (lf 62129722662989))) (node (node (node (lf 46732801155093) (lf 111225898279994892218925104) (lf 46732801155093) (lf 46732801155093)) (node (lf 32438747488291) (lf 3391845) (lf 32438747488291) (lf 32438747488291)) (lf 15503909063) (lf 69825364451359)) (node (node (lf 119309428007061) (lf 8255266907) (lf 119309428007061) (lf 119309428007061)) (node (lf 1369121227842879528) (lf 98967321215016) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14832738507) (lf 15504023779)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (lf 102762974726248130400518164) (lf 16175145191)) (node (node (lf 1026919682362613922) (lf 3506485) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1564735) (lf 104576584825608357357961242) (lf 139104396091621)))) (node (node (node (node (lf 11342651529) (lf 69826572574799) (lf 11342651529) (lf 11342651529)) (node (lf 100617059360931) (lf 3195205) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196232862) (lf 68725718605901)) (node (node (lf 30238247673875) (lf 958563) (lf 30238247673875) (lf 30238247673875)) (node (lf 3020251173) (lf 3408241) (lf 3020251173) (lf 3020251173)) (lf 15637979273) (lf 9371954918371161194702)) (node (node (lf 120409073885339) (lf 70927023726655) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (lf 14027448523) (lf 128108474425509)) (node (node (lf 123156108116120) (lf 3162391) (lf 123156108116120) (lf 123156108116120)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (lf 103367511432038939215052822) (lf 61030076801067))) (node (node (node (lf 1695919) (lf 132507192058031) (lf 1695919) (lf 1695919)) (node (lf 57728185999397) (lf 3375445) (lf 57728185999397) (lf 57728185999397)) (lf 1017924579749298371) (lf 121510733455517)) (node (node (lf 100615985488019) (lf 8389566565) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906218149) (lf 3391869) (lf 15906218149) (lf 15906218149)) (lf 58829979607107) (lf 123710025212113)) (node (node (lf 6241394717) (lf 140203706269886) (lf 6241394717) (lf 6241394717)) (node (lf 93091568007182266614972436) (lf 131953610063926) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14027448525) (lf 61029808365607)) (node (node (lf 11476983971) (lf 3457315) (lf 11476983971) (lf 11476983971)) (node (lf 102816351084699) (lf 138554169589866) (lf 102816351084699) (lf 102816351084699)) (lf 1549291054346977304) (lf 1071986469458493610))) (node (node (node (lf 10403111059) (lf 1974385) (lf 10403111059) (lf 10403111059)) (node (lf 101716168319113) (lf 3490139) (lf 101716168319113) (lf 101716168319113)) (lf 125908377247941) (lf 53332690034775)) (node (node (lf 84628054252200188107210772) (lf 17181769944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040468655) (lf 102264782405656) (lf 16040468655) (lf 16040468655)) (lf 1679437) (lf 9445746396616225063072)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (node (lf 30239992635415) (lf 1785946) (lf 30239992635415) (lf 30239992635415)) (lf 6107586627) (lf 1071984270166769830)) (node (node (lf 95119098552483) (lf 3244331) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 14564368537) (lf 68726792429645))) (node (node (node (lf 86321931657363) (lf 132507192107185) (lf 86321931657363) (lf 86321931657363)) (node (lf 10994736874783114616866) (lf 3539301) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1035945575865442498) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 114852675792889672658419804) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 116559507521576) (lf 132503030833321) (lf 132503030833321)) (lf 15906513101) (lf 15772475619)) (node (node (lf 12819095707) (lf 3195149) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552431766) (lf 139652204838996) (lf 855785096552431766) (lf 855785096552431766)) (lf 120960776315076) (lf 15638257833)) (node (node (lf 30239321546787) (lf 3424567) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 122610379350171) (lf 139104396091565)))) (node (node (node (node (lf 630829) (lf 61030076833839) (lf 630829) (lf 630829)) (node (lf 819750800968704162) (lf 3211591) (lf 819750800968704162) (lf 819750800968704162)) (lf 5033730115) (lf 53332555767837)) (node (node (lf 47832447000599) (lf 974947) (lf 47832447000599) (lf 47832447000599)) (node (lf 7315267629) (lf 3506545) (lf 7315267629) (lf 7315267629)) (lf 1044953874766020804) (lf 9371954918370892693662)) (node (node (lf 120409073868947) (lf 115457138711704186634616894) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550856883) (lf 131953475846196) (lf 12550856883) (lf 12550856883)) (lf 13893198023) (lf 130307766132901)) (node (node (lf 3422855203) (lf 3326231) (lf 3422855203) (lf 3422855203)) (node (lf 94905178124558541550665770) (lf 138553498501216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 122609976533143) (lf 131407546245347))) (node (node (node (lf 1812111379) (lf 131407411994831) (lf 1812111379) (lf 1812111379)) (node (lf 89464347826477860678582308) (lf 3490133) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042086981) (lf 139103322218709)) (node (node (lf 819742003801809042) (lf 7852564533) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3288719403) (lf 3506557) (lf 3288719403) (lf 3288719403)) (lf 120410416455883) (lf 141302345490641)) (node (node (lf 85837127663781805736280084) (lf 70927023743073) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973740181) (lf 116560715481146) (lf 101716973740181) (lf 101716973740181)) (lf 132506252353743) (lf 108203214782563847118798886)) (node (node (lf 15235113123) (lf 3309861) (lf 15235113123) (lf 15235113123)) (node (lf 846779546229620890) (lf 139654889193596) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311441764505) (lf 62129722712165))) (node (node (node (lf 1220629) (lf 70926084202545) (lf 1220629) (lf 1220629)) (node (lf 8560118009301034123428) (lf 3375457) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687948871) (lf 53332690001999)) (node (node (lf 101715094462613) (lf 140753059381432) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226791) (lf 119856968712216) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 6778806339)) (node (node (lf 6375612447) (lf 3260675) (lf 6375612447) (lf 6375612447)) (node (lf 93696104730989123407757334) (lf 1917034) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 51132995625029) (lf 57731273498665)) (node (node (lf 125905692565667) (lf 3178801) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 1777817) (lf 139104396091627))) (node (node (node (lf 117108525670547) (lf 141303419347177) (lf 117108525670547) (lf 117108525670547)) (node (lf 129204227498147) (lf 3457383) (lf 129204227498147) (lf 129204227498147)) (lf 13356277897) (lf 123710025162959)) (node (node (lf 32437539397651) (lf 114852565098911132447113276) (lf 32437539397651) (lf 32437539397651)) (node (lf 131953275011240) (lf 125355600674856) (lf 131953275011240) (lf 131953275011240)) (lf 8707854109071898132676) (lf 15772442787)) (node (node (lf 14966841503) (lf 3326221) (lf 14966841503) (lf 14966841503)) (node (lf 31339772813337) (lf 126458199326806) (lf 31339772813337) (lf 31339772813337)) (lf 990910679573102740) (lf 1908965)) (node (node (lf 56628540153895) (lf 3359035) (lf 56628540153895) (lf 56628540153895)) (lf 11732412989545260630046) (lf 122060556427418) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 1335443) (lf 1957999) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109418018) (lf 3178813) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 140200551866543) (lf 53332555817045)) (node (node (lf 117110136348821) (lf 9445818464107210014896) (lf 117110136348821) (lf 117110136348821)) (node (lf 129205167022243) (lf 3441003) (lf 129205167022243) (lf 129205167022243)) (lf 14564253833) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 139104127525053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187603) (lf 139649252048936) (lf 3557187603) (lf 3557187603)) (lf 7449747535) (lf 107598678076773038304280644)) (node (node (lf 1297054836638056472) (lf 3293455) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12416639157) (lf 123159932829786) (lf 12416639157) (lf 12416639157)) (lf 52232641470535) (lf 1908905))) (node (node (node (lf 13691617436) (lf 110620845065368920025317422) (lf 13691617436) (lf 13691617436)) (node (lf 1384489) (lf 3244363) (lf 1384489) (lf 1384489)) (lf 6644392003) (lf 105180088500219139439820828)) (node (node (lf 10256777031044749778962) (lf 1007667) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11611234469) (lf 3506547) (lf 11611234469) (lf 11611234469)) (lf 1044953874766004360) (lf 53332689952801)) (node (node (lf 1286173) (lf 141304358887615) (lf 1286173) (lf 1286173)) (node (lf 6863008549520194945170) (lf 116560447045686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040845519) (lf 1044961022799544484)) (node (node (lf 3422904355) (lf 3195163) (lf 3422904355) (lf 3422904355)) (node (lf 105016045559963) (lf 138553766936676) (lf 105016045559963) (lf 105016045559963)) (lf 122060220711062) (lf 130307900137643))) (node (node (node (lf 5570224147) (lf 140203773452463) (lf 5570224147) (lf 5570224147)) (node (lf 101716168335525) (lf 3473751) (lf 101716168335525) (lf 101716168335525)) (lf 15369543875) (lf 139103053717661)) (node (node (lf 1253401) (lf 7986798679) (lf 1253401) (lf 1253401)) (node (lf 7449468971) (lf 3441023) (lf 7449468971) (lf 7449468971)) (lf 120410416439491) (lf 141302345474209)) (node (node (lf 10805813397) (lf 17249067249) (lf 10805813397) (lf 10805813397)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (lf 5839167571) (lf 131407277777063)) (node (node (lf 55528357404707) (lf 3375401) (lf 55528357404707) (lf 55528357404707)) (lf 68723570860085) (lf 14564384921) (lf 68726792478797))) (node (node (node (lf 46732801122323) (lf 111225344864161882050265136) (lf 46732801122323) (lf 46732801122323)) (node (lf 1400875) (lf 3162467) (lf 1400875) (lf 1400875)) (lf 15503777987) (lf 69825364451415)) (node (node (lf 119309428007063) (lf 8523833451) (lf 119309428007063) (lf 119309428007063)) (node (lf 26941189365801) (lf 131951596797976) (lf 26941189365801) (lf 26941189365801)) (lf 7315628109) (lf 7181459523)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (lf 102762974726248130400632852) (lf 15638257893)) (node (node (lf 125906229502117) (lf 3391797) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022429913244) (lf 51133398278171) (lf 130307900350637)))) (node (node (node (node (lf 1122313) (lf 69826572574823) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 3350935) (lf 100617059377319) (lf 100617059377319)) (lf 860289795624386718) (lf 51133398294605)) (node (node (lf 954862087519248530) (lf 9445818463007429755056) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1053944579064422562) (lf 3285391) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14027366537) (lf 140202699612319)) (node (node (lf 120407194837147) (lf 139104060407996) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840803) (lf 116560312827956) (lf 3959840803) (lf 3959840803)) (lf 7449731143) (lf 107598678076773038304034852)) (node (node (lf 88521290514584) (lf 3195157) (lf 88521290514584) (lf 88521290514584)) (node (lf 12416622745) (lf 131956025983066) (lf 12416622745) (lf 12416622745)) (lf 103366625961301253300994070) (lf 59930565173323))) (node (node (node (lf 148439304618014) (lf 132507192090799) (lf 148439304618014) (lf 148439304618014)) (node (lf 31339370061861) (lf 3178833) (lf 31339370061861) (lf 31339370061861)) (lf 13624729795) (lf 123709890977949)) (node (node (lf 118207768879251) (lf 111830139851395718072385586) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685025453) (lf 3187075) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 106390194929471083827036192)) (node (node (lf 6241361947) (lf 140754603065534) (lf 6241361947) (lf 6241361947)) (node (lf 93089501971846011145191444) (lf 125356540198966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 62128917192781) (lf 61029942616163)) (node (node (lf 11476967587) (lf 3178785) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276715) (lf 138553901154406) (lf 105015911276715) (lf 105015911276715)) (lf 53332287348761) (lf 129207851638955))) (node (node (node (lf 10134659219) (lf 9372026984762365821102) (lf 10134659219) (lf 10134659219)) (node (lf 101716168335497) (lf 3359067) (lf 101716168335497) (lf 101716168335497)) (lf 14295867589) (lf 9298167940976811278492)) (node (node (lf 18143619751945) (lf 17248886969) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702699) (lf 92369177608216) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 9445746397716005191840)) (node (node (lf 14832345237) (lf 17248952545) (lf 14832345237) (lf 14832345237)) (node (lf 846776247694688404) (lf 139650460008506) (lf 846776247694688404) (lf 846776247694688404)) (lf 6107619411) (lf 1071984270166999238)) (node (node (lf 55528894308389) (lf 3522857) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 123709622493337) (lf 62129722662957))) (node (node (node (lf 46732801187861) (lf 132507192107241) (lf 46732801187861) (lf 46732801187861)) (node (lf 58827026554915) (lf 3424613) (lf 58827026554915) (lf 58827026554915)) (lf 127007486173379) (lf 69825364418639)) (node (node (lf 101715631349897) (lf 8255266875) (lf 101715631349897) (lf 101715631349897)) (node (lf 1369155862660497452) (lf 100066832859176) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 15906480331) (lf 15772459235)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (node (lf 855785096552530086) (lf 128657088397396) (lf 855785096552530086) (lf 855785096552530086)) (lf 121510599237829) (lf 16175145191)) (node (node (lf 1026919682631049378) (lf 3522869) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 34638576148527) (lf 104576584825608357357895706) (lf 132507057823949)))) (node (node (node (node (lf 11275534473) (lf 69826572574767) (lf 11275534473) (lf 11275534473)) (node (lf 127005338427555) (lf 3227973) (lf 127005338427555) (lf 127005338427555)) (lf 1144019320927797406) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 958547) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315234859) (lf 3441009) (lf 7315234859) (lf 7315234859)) (lf 15638143185) (lf 8265145767599913156766)) (node (node (lf 102815008776339) (lf 69826438225983) (lf 102815008776339) (lf 102815008776339)) (node (lf 12550840499) (lf 125356405981236) (lf 12550840499) (lf 12550840499)) (lf 14027448519) (lf 130307497681061)) (node (node (lf 1335331) (lf 3211543) (lf 1335331) (lf 1335331)) (node (lf 34638710399019) (lf 126458870415456) (lf 34638710399019) (lf 34638710399019)) (lf 103367511432038389123694614) (lf 109412288176133265261609034))) (node (node (node (lf 13825851550) (lf 140203907735759) (lf 13825851550) (lf 13825851550)) (node (lf 57727112224777) (lf 3391829) (lf 57727112224777) (lf 57727112224777)) (lf 1613893) (lf 139103053766861)) (node (node (lf 118208171532435) (lf 8389566549) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906349229) (lf 3416479) (lf 15906349229) (lf 15906349229)) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 4093878293) (lf 2105473) (lf 4093878293) (lf 4093878293)) (node (lf 93091568025196665124454420) (lf 138550679928886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 132505178595533) (lf 56631493189671)) (node (node (lf 12013854883) (lf 3522851) (lf 12013854883) (lf 12013854883)) (node (lf 855787295844221098) (lf 139653681234026) (lf 855787295844221098) (lf 855787295844221098)) (lf 123709622509781) (lf 1062978719843958954))) (node (node (node (lf 12013723795) (lf 62129856946281) (lf 12013723795) (lf 12013723795)) (node (lf 128105521160357) (lf 3277149) (lf 128105521160357) (lf 128105521160357)) (lf 1026937276964839618) (lf 53332690034767)) (node (node (lf 84628054252196339615170568) (lf 17181769912) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11745452199) (lf 1245208) (lf 11745452199) (lf 11745452199)) (lf 5436448843) (lf 1859683)) (node (node (lf 2214846491) (lf 3195139) (lf 2214846491) (lf 2214846491)) (node (lf 93696104730989123407855654) (lf 1835104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6107586579) (lf 1071983720075411622)) (node (node (lf 99517145063587) (lf 3260715) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 1843417) (lf 68726792429613))) (node (node (node (lf 99516071190675) (lf 141303419363561) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816082665643) (lf 3359079) (lf 102816082665643) (lf 102816082665643)) (lf 14027382981) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 114852675792889672658419772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318457409704) (lf 117659019165736) (lf 97318457409704) (lf 97318457409704)) (lf 14832738501) (lf 15504007363)) (node (node (lf 14966579355) (lf 3244301) (lf 14966579355) (lf 14966579355)) (node (lf 855784546461073558) (lf 119861129461846) (lf 855784546461073558) (lf 855784546461073558)) (lf 120960776315028) (lf 15638257833)) (node (node (lf 56627600613411) (lf 3473719) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 121510733373595) (lf 139104127590605)))) (node (node (node (node (lf 147339658756124) (lf 69826438324303) (lf 147339658756124) (lf 147339658756124)) (node (lf 1035923583082487970) (lf 3227975) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 6644342851) (lf 68725987057741)) (node (node (lf 47830836371475) (lf 974931) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094009381) (lf 3359091) (lf 4094009381) (lf 4094009381)) (lf 972891882010476680) (lf 1843297)) (node (node (lf 837756402579759250) (lf 115457138711704186097745982) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12282388643) (lf 138550545711156) (lf 12282388643) (lf 12282388643)) (lf 14966972619) (lf 128108474179749)) (node (node (lf 6644080675) (lf 3424537) (lf 6644080675) (lf 6644080675)) (node (lf 94905178124558541550665754) (lf 139653010145376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 122060287959238) (lf 131407546245323))) (node (node (node (lf 3422724115) (lf 131407411994799) (lf 3422724115) (lf 3422724115)) (node (lf 89464347826474012186542088) (lf 3539285) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1459212463857246274) (lf 123709890928797)) (node (node (lf 963857191877664914) (lf 7852433461) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3288719399) (lf 3539325) (lf 3288719399) (lf 3288719399)) (lf 129206509478091) (lf 141302345490593)) (node (node (lf 10805813403) (lf 70926889525345) (lf 10805813403) (lf 10805813403)) (node (lf 99517816152213) (lf 117660227125306) (lf 99517816152213) (lf 99517816152213)) (lf 15101206733) (lf 108203214755541699262988326)) (node (node (lf 8338730055520019054755) (lf 3162407) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855786745484361882) (lf 15101272279) (lf 68727060930667))) (node (node (node (lf 29138736029715) (lf 62129722695761) (lf 29138736029715) (lf 29138736029715)) (node (lf 8560081976655523119240) (lf 3408225) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1468220762757849154) (lf 69825498701911)) (node (node (lf 119307280507029) (lf 8523849851) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040452263) (lf 123155503644696) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 6778806307)) (node (node (lf 2080595991) (lf 3293443) (lf 2080595991) (lf 2080595991)) (node (lf 93696104730988573316399126) (lf 1966192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 51132995624981) (lf 62129454243881)) (node (node (lf 125906229436579) (lf 3211569) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 1794139) (lf 132507057873101))) (node (node (node (lf 117110136283283) (lf 132507057856721) (lf 117110136283283) (lf 117110136283283)) (node (lf 129205167038635) (lf 3539303) (lf 129205167038635) (lf 129205167038635)) (lf 14564335815) (lf 140202833862871)) (node (node (lf 50029725442067) (lf 114852675792886373586534460) (lf 50029725442067) (lf 50029725442067)) (node (lf 1466419) (lf 126455112319016) (lf 1466419) (lf 1466419)) (lf 1695823) (lf 8634112179769926238370)) (node (node (lf 8191210140627843104918) (lf 3162383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772715033) (lf 128657222615126) (lf 31339772715033) (lf 31339772715033)) (lf 1761367) (lf 15638241449)) (node (node (lf 56628003266595) (lf 3391803) (lf 56628003266595) (lf 56628003266595)) (lf 11732696719070832476190) (lf 999920078253801626) (lf 8855504637150434525356))))))
set_option maxRecDepth 524288 in
private def p1822003 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2437f4da394862adc5504d0f9a1e363a520c8cb1481368645f8d58948302742c8496f946a232c04e896f148216426cccd990665367e1e083309b3b24fc47a4d9b8a8e158a6cccd0d13c9365e40589189b2b11642504d038db61ef4405893d1a061c226c9c38906e536461c688d69b1f151c2b34d8d83061aba6c5c2190ead3626316890c9b0f13442fd4d8589a2180a6c1c943121536064a189089aff1bfc4594d7d89a218026bdc8190e7535e632f89189aef151c30d856719d623f24b3c96714dd35d61c38315069135ce40c873c9ae31f0447e4d6f8f76243a6b6c7c111ed35ae2a5854d17c91f0e36d87c3087a1c1a6b4c76d1296235a6b3c8ef061222ba6b2c3c10691270600289c112af2ac44ab4bf197e200ba6b1c4590b25358604e85929abf02741ad479b8f361e6426d84b69abb01a41994cbd80da32f26adc1f30e7925ce4b9801e9ab3151c6abc06d0acd327664e870692ab10dc250495392aa254a548c06d0665209e0178827130e2964548426b84d609c42f685eb0202355608284b5095e2f92511caaf14450f9e21584eb08ad0f961f3802107c9354e46f88f9156625bc5608bd49aa3015c05e4d4f906a085c3a84d4d9886133a694c4731a51352e27d80270c86200a6a4c00b08e2351e3a78d458ea620d410e4d4389ee115a6a0c835111934fe5bd875b16f934f63768726981318e46044d3b906e14ec4464d398bb21b4a69bc46b0e9d34d642280369a6716f42d14d31810618fc2be4d2f85e62232696c88f05aa2212695c2b5004d34a6419874e9a4f1eec3914d2587e63382691c2b3004d34861c788d89a3f0e3c46b4d1d8dea1d3a68dca6b101e25bc56089229a3323d468bcc91156534564158c469a272b0c5354d1198fe1632522caad1489343e60a858c9a1b2b0c5204d0b98d629aa1fec02f07fa28364c28a8f141926261f083df1311342637788b29a0f265455789ae8a0f14142834d058ae60d3a4c4c7f3004d258e01789631311340e67b89189a0322c43d94cff823a180a67ec8c11046246267dc38711b533e608e83be939f1fbc013496d92da273a4e5caad139533de6488a6a99eb05f4679c2dd082933c667688f899df114c3914ccb8fe6332a676c96713d133ae4b38a3899d3203c673c6d90e751c3e36c873e8e171c2c44a870e99cb084c3a84ce3863a10141dc4ce18cbe230c48e4cdf8d223376422892c99b711b43a74cd99922297266bc2dd006d30366068ac099ab1db446a4cd388b21cea668c38711b1333e35785078a0e2462503ca0707a5279e55b89e6999b19d42d04a6d956e29b2665c7f5004d268653289a099931e0c46a4cc790321d0a4d2caaf134915b63c38c948a232474288891a8acb159444b856c998b00bc0848981134f2ac44d34cc3899a1802660c3d9077132fe22a8026997b151c2b449cd862a0e1c1b8496992d2273265dc6870996180a65cc7f9004d32de418892e996b2adc55a4cb38b76236a658c5c511a932be5ef89e492cb259453c4cad8ca61682655c68b0b4d32a64038750994f13343014ca58c5217f2651c33513df25b44f74ca1907200da64fc31507060dca4b5c96b147932762b48a7194e22a6c51d4c9b866a326651e8c9794ca27b251bcab7146d32561c688da9927306c4f54c9195862b02647c6890b4d270e30588f886732aac4e1432f865e226419c4c8d873a27f64b789fc991711b463c4c898ece2352643c7e3121532162e888d4990711742c685110e7532062c6892318ff29145568ac698fb11b43a94a1f93062aac50f4c7b881a102c01b4c798b72168a63bc315070e0dca63ac94f11a931ce23685c50b4531c64d589d7951e275a637c303078e0cc2636c30106f607f419a873f13ca31ae5618a7698d313dc0134c678db21c22632c1510c9e13b427d87b698c725242ed88d898c301fc2bb4c4389da310a62fc5bb0b41317615e827298b7288c5578a1298b31c9c39284f90fe2009a624c5251891315e4238525006d315614387b898a71b6c3de879898a308343ba8752989f20a43dc4c4d8db61f043cb4c4b95662a0e5618a8298930b8401b4c47928e24b2622c4ef0c01271e53b8ac3138d310e277890898830eac2fe4c3f823600da61ec277077530ee2048407006d30e637988b2986f20dc4a1892c986b028c0508c2e98672b7c0368b14986327dc53eca9b14f930be1008203179b2f340024c2d80ba159a615c1c10e5130a620486931269309e0ca817e984b05441dc4c23877230860be85fc983f04742fe4c1d8a3e00da60dc96914e1306604e8358982f07f41ab4c15981a2902609c68f18231a3401b4c0f8dea22ca606c96f1469302e39487230efe07a25f1c00503a22f8a604c637004d301e1ee8bdc980b0f74601c3db004d30061918bff864a00325fec7b30f720adc5fdc4ef004d2fe64a0893097ef13140134bf590862fce420803697e326045f7c01f12b325644ba4bed90121cf24a9c95300092fae37d84cd0f6d2fa637d8be78dfa00325f2c00517c7007c4a98aaf12e52f86557895297bf2b0c4f84bdd8fd61fa40134bdb89962f6634685fa97af22c45e24bd5918a0fcc48d4bd388da167a5e8c463179f131c21a4bcd805e255c558898097972604017496792ce2ae25e4c42d08561ec25e3c0b30b452f161098752978711342bc4bc1810a15e25dfc141004d) (ReplayFast.packedGroup 6 0x261653386ea8a2728b4289431393c60c4a152c9db054906ae4da81aa92fb26dc0d5413d935a04f2026c98b009900be4c3802e92f32614017401f92fa007a4bbc977003d25864bc801e800b2584002495f92be00124aec95d0009256e4ad800498ab1bf462a4df1919237c2135c8ef04d5387e3ad8e1e9a07239c6814c6d919231b21ffc80f07fd392645e8e489c7722ec71d4d0b8db2342a6bbc8b71aed320e4638c829b8b01646e24ee191723b82772c8c51dc93ba645c8ee89def1bbc77b4e33918638ca674c8c119d135b645a8d6c9a4b23ac6924cc78dc2331a766c3911d993a7e3ad8e9e9d230c7c7484ec187223b026f0c8b91bc1330618b8cc09a271d746894d4f8df2353a3e1c8bb0f8531be45c8c6e989f1bd46274bd591d62f52628c6f918a131364708c4c9d931df46dc4c5d854e3b22149c29318b9391e2758e469e231dfc46d4d6386ba0d640f988ad1ac61d52787c1d703c20a2a786c31d1d393c2e0a886511e1300941f54f07899617ea782c5270a322232781c8870a36223a780c4cb0dea20f43d84eff899614a2544ca9b15113bf623685bf09393bee64889189dcf005407c4a858f4e18024f4caad13d126062a78d1092eb2adc54247c991be3ba440f802f13022ac44ba8ee70f921f1c00f4ef988a21caa77bc7e50f6213ac3914ef582ee0ee2779c05f01a93bc63ef87e1004d3bbe13f83b692ff25fc0174eed85560a2a775c67f12613ba631083cf11f13b9e47b88f5079e0f3430f801e9dcb0fec771c66512393b8603483cf06653b7e09c833292f7007c52c897a9dbb199c2a7858c9db7238476cc7bf11ed3b5e3058b669dab0c04465809d06fa0d6c6d485949da732d45214ea79d4e218a768cd171bd9277e46f88f692af255c002495985da007c4ac89de9a0334041db4a179556285a767ca31142b2ac450a4ecd8f0e3b2e2ee88dc9d9306bc0f74ec78a5611642524ec5836e06d41db4ec3900e11643a74ac195822192760c0150bba03da75fc8e31d7b182c47a4ebb98fe290255ac3c1156e2ad447b4eb9854e0eda506c8c904021b9439e43ff9022204c0178a0d07fd3ade3c385c511b93ad640c89189d670a1c1db4eb188ca168a705c3251c153abe232859e9d5b1a2449a4ddd8efe235a53bcddd14ed3aae2a78b669d532194753c8f71d4b32d454a4ea388a21c8a4e7c3bf076e050c5fe47fd8fe2273a3fdc7fb004a1ff2750c8e118a5286e5578a1a9d3f1b64460880f0e793a76109836e9d370c241f9839e9d332f545924e979d2e23144658b849d2f2ca44618b389d2b2c8c4658b3e9d272ec44618b7c9d2308641bb4e8f804600843ff4e8d8c662434745c5fd0bf60adc0a18c43004d104e0bc817d18bd1046209803108213a2655c8a610c4223e409986aa9d0f100c6244e8585b60a2a741c6470c8a009a740c6410c86009a12bc25704aa129a73fc65d0d5e140c2c64e7d804600941f14e79871602cc73c80f71cf712242d14e79828e06440b885a09cef05f420a4e75928e2352739c5ab1b3539c61a683491cdf05340454e6d8f0a3642735c9471cbd2a8655088ae9cd31de45ac4e6783b21c92732c839080e24ba731c2f310722232730c6930d2200da72fc5c5199139763bc872a9cb710344984e598286009a72bc30306022c8a72ac8bf117a2daa728c03718763942729c037081a394634989309c93073c7248d129c9f05e42d34e4d8012002c7014e4b8db21b6c5d54da3828618026b3c8cb1ace368c5204965915e259439d497f955e25fa724cc930661391e21584d09a171cec68587069c8b22bc6d1858c9c8722f45ac4e418b7615da71fc02f014a2614547899a9c7b0c0c1984e3b8ac629c43864e05918e381271cc941125938de1808c189c6b23843e088f49c67237c6bc4e3191be23d2717c75b0e0d38b647a8e2b99d6158a51ccaad147138a641d892c9c4f0c744594e2592ce1c22537caad14dd267e556899e9c471ebc3014e2183661bfa70fc8df0f9633a46ef88f49c3b16e45e94e1b93ea0d624fdca1113f5386600480551b09385e473891a9c2b1ebc1df4e1380b2047a708c6ed1c19383e0048471017a169a706c3151165382e02a83b89c13073c19a4e07928620c44964e058b1a1cec53e8a469c070c9c4594e018eb623046748dad123937fe6d689189bfb1d9c3a84dfb88b216326fccac910d62a6654d8a989bef0c6c4594c978dda07943b58726947b28f464b83329beb1ef46f9c6db0e1137c61ac8c3506ad260e4c1802e99b333643554def9b5e0d62531ca6514c537b647087bf11e937ae004811d1b09312e62587989bd313345f583b50c05379e3dd87249bcb0ea43db4de3878223e26f0c8e5078e23e25f0c00517c226ba6efcc6b15652b065608ddd95862a4a6edc8510f61376618b83b89baf345c47c4dd59a2e24626e9c6ab11f2374665a8a5e9b9f0e2c07b4dcd90121b8439d4dc780ba371a6e5c07f069d37260598d329b8f10dc2bc4dc59b4a22ca689c8bd039e319a4f8cd1313e1370e3d583be9b8317246904d9791ce365a6dfc22910c936f63dd8706943f287c0174dbb88da1dcc2e284a49b73171446d4db780da0cd26dac1fd0e7936ce0fe88af0e7a25964b28aa09b630d5c6d7cac713eb2ab44fa4dad958e29ee5568a7a9b571bd43d84da9949229944fc4da781da039c02d4da5800e)) (q (ReplayFast.packedGroup 6 0x158c036843b159e177446c88d506f20e2c3b98aef1be22bfa7c7c6d90db63e3a7c5cf8b1f4d3ee61818a2c9f4f3de45a18b3d169e2d145858b41167e181c2d58f7f123a3f1c2a48ac7146e28445228e731b1e17b42f5843b00de019c7e64f8b96a23de45a98fbb16aa151c7c58b95162e2ea430385ab060624745638ac5147229144d68a110ac6363c2c684250bd613640338fb89f173ed42a38f8b16422bb458a891d0c0e2b1c5628acb147229145088a630ac6363c2c685910bd61aac21e843b026200ec7df4f8b9f1624745cf8d07160d3e2e1818547158e2b1451c8a45135a28442c68f8b0c0e17ac2848fa69f172e7457d81cf1f153e164988f849f9f28145418fab84d61e627c2cf791f562d0c59e8b4f168a2c2c5a08b3f0c0e3dfc2a488c30b563f1c51b8a110ac6363c2f685eb087601bc0338fcd136e34345658a5d123a2464355815b0a160b347c281069f9b16342c88fbd02be28b40838fcb860a256c4d44fc7967a2d0c2d588c3168215247bf86071486297c562858d0b221aa4355891d1232140c0ac82cd12c625e45108a3313563f242f68a531472158c7e3843d101e14ca7e4c159008604a40834fc7967a2d042a48b430c0e158c21d84609f573f0c7d54fc596ea230c5b24fc396a6230c5b14fc18716235a7d5cfbb1f562c327dfca6d0a123ef4516830f12b63ea451389770eba12e43e28a689f7b1b6436f8fa89f7723ac4788b929f572d447d58b589f73142450dc4411426286c4a986e508c13eae5aa8af31f563ede5a98fb58b562d5a7d9cf371f6328b45624fab9ef22d4c6838b569f170c0c51b89e7145a1b6436e86df172e3e2c1bc8fa09f170c0c19a8e3d00de019c1e083c312b624344bb86051f35341e2a483030c0e3eac5218a5f0b1a164435486ab0a0605647c5837b0702341c2f68a5314723e9c4d64d0782b2040408281871a0e02927c5c503039e15247d886dd0dbe3e9c51a8a3f140a27bc2f685eb1c7a040408284d71f153e9e36f86dd0db2363c0338fa69f63073c2a48303135a26d44578a5312d627bc2f685eb1b1e38f408084d700da0f0c7d7c1871f5b25844d94fab8c0e15241818a37142228b42b18d8f0bda17ac36c86dd0dbe1b6c21e806f00da019c0818fa90b1a343452e86a90d561404514c187097228a44d94fa98a123e9e2308fa5800a28827d1c303145a3e7c36c837916fa3e863b988d69f3f0c0c51b89e7145a0cd471e86dd0dbe01bc03383c312a625cc7cec6191f3710f42b14f998972256c5134f97962a3e56589865516213e4e5b48b670caa2d927c8c6d90db63e3432a8f8f972e20ec5cc4f8d96fe20ec5be4f838dba3e0a7c3cadf1f0e2b727c5c3c317c93e264d781869f0f152430386a90d56141c4bc89b3030e04a409885ed0ace28e45294f85934e2f2a7c1c6df17993e067a48f7f91d623a45a04f7d91d63d227bccf791ef62e1c3338b789ef7196432f8b769ef32e7c5c2865517253dde18483569eeb09e43da4f738d2600da7b8c5190a4612927b7c00d0862168a7b6caf30ec22d7a7b5c287139d3da6297852d17e13d9e245849111113d9604e85949ec72ccc3e08b2e9ec3085c3ab4f5f850e3bc43d94f5d9de21ec27adc0350a3e3d663dc8a9b05113d5e3b7874e9eab23944708b489ea705ec0614f5195aa3cdc5694f4f8a4611d26b9c6e1118235ca7a6cb990c162e327a4cf4916753d2e1f98b249e933cdc5924f3f9e7e3d1e5db87c117513d1679b8b351b2e2cca7a1c8090f2d3d060bb811e9e7f2edc79c8ba89e7b392c79dc7c10e0d3ce636d87069e373c6c5d987c117493cde46283f312393cd629388511e6700c434e4f318dfa1a6618c88b28d2b1a6401986949e5f239446f8b4e9e5b1bec4594f2b82f602fa794c8a5114e1644793cda906b53c96222849e9e4705ec0624f218dee1d3a78fc319116606cc1a44f1d86960d4418c81ea9e371efc3e58ba29e332b7404e8b2a9e2f002c0dd84cf0f713c56724864f0ae93c4e226800c9c9315e40a78574956f18c455b4e3381720dc270fc8e311ca2d026bbc42b089233a2558c00706362ac26b6c3c711ca1f2c6638ced11ed352636c81fd145a1cfc2c5c58b06b533a63d88a9b10092a3e0d78a8e998f073c6374ac38eb62bfa55bc5f30c6a2a6c0134ab180fe2abe1a6834b056607aa556c5d115571dcc46d4aa9839e0cc2553c5d311b602cc73c8c7901ea11f42bc4aa5863e0c840064aa3899a10d2550c5d1153f1df446d4a9b8f620aac3dc4a8f854e07a2534c1cd18cd299e49c8e1e94cb1d747244a598b5635da52ac6f71a91294649d8e32949f1d6c6744a4991c235b2507c8c1198d007e507801e800b283c002499d941e2672017ca59005d257e52c895e92f32a3c4bc4961951e25824aeca8f12b928a65478a2892b72aac4ad49bb955626ea4cccaab13312646555899092e32aac4b846eb95621baa512cab11449274e55889d2931f2ac44c74985955e26124e8caaf13a126fe55789be932b2abc4ca49ad955a26b2516cab71541284655b8a5093ff2adc4ff498b9586262a502cac3149d0a9650882a492fb28444be404d942201324f1ca111409268e50889a2827b299409e49db94ca29524dbca651491144e54d851283572a6c0d548af955222ba4dacaa7115d26b655188ae93172a7c4574987954a22ba375ca690dd5) (ReplayFast.packedGroup 6 0x28d451f8a0513de17b41cc83329937073c2e28c9a9f030e041734c9b91b20de4173878f9fa63e02173c06d1936355a152c427158a2844566826b0dd212bc259878f12ae254c4b98bcb0786072c17382a4a073109c36d86df12ae00144d88a2b030e1ab426b850109713fe68178ff916a940de2a5854d12a53fe65638a391ff22d442a486071aae171481ac8d51fa640ce8068ff7164940368068b589ff33fe41bc85c511b13fe60e78ac713d238f41e08ff920661d646584ff9958e28e44548fd70b5217247fc5033958e29bc38487bb1215355e2d88d56a0172d5c8058b0ca057155c4ad500b96c6402c0d5902b15e540c65ae902d921624343238bdca0572d64817902b205940be32c8b54a05b3eec8168b5b0b763e12816c6d90e5a073c18185bb205223641bc8dc7158a1e0c7cb502b8eb240a62dd88d49b8f29b44f3870d1b8e0cd2813c5bd204b02cc2d050238aaa28b2810c1fb03ee2f3280fce1d1916336c293817b0d35407621b901b8e4e1c8c15a81e8a03302cc1b8500ba01606aa80bcb55202b19645ab4ffd8fc63ff47418908a02707f46b950118aae15540818bcca01f3f4c592500d8ece2d6a805c5bb20131df446a4ffd8ff21bbc48582b305521ca43d987b7089a14846a64f979fd224620d5c1ab1f2e3ff45b04d078b56151c5638acb1472291468389aca00f1bbc3f187b1200b24244858c431ffd3ff65b18b530efa2c348008f791f760c0c7fe85a91f0a40142a385ab17323fac5cb500596ce2db45b7854f1fd53ff65aa8b57060640047bc8fbb0a9e3ff4801cfeb16b9400637787e31212242c39184f71fff05443254ffd8a9e3de47dd8b5b1f0a17747fe8a43146e3fe27fecb5b0a9e163422c8fe3100e24645638a391ff32b5c7fc8b509ff731fc48c4ff980da181c2b34f9783563e5c5b04ff79e6e0fcc1bd81fd1fed3e5e5b18f9716193fde6d78f769f2f3e5c5ab4fa38ef21c927cbcf791f462d4c2d485af06063f4c7cb8ac713ea2bcc7a58b251f0a0dec1ab81fd16b53e8e7bc8b531f763e8c5aa4ff5821201cc4c889a89fdf0fcc1ac4fa39f462bca7f5c6e1103228b47f2cac512313e8e7d186d71fd63f947f74ff39b2e2d7a7f8ca4116693fbe7d18fed8dc22d6a7f5cb5d08a61df43f187229fcb1d9c6424fa38a9e0c0c2ac8e45145a262c4da84591486297c56289e513b6164448e89191f46201c0e08fe31fca3fa65ad8fe7901e2d7a7f2c7ed08a639727f1c6ed0ece1d3a7f0c7250dda2d6a7efc44d08693e66376872283572d6434a83951f3206aa7eec3f707ea2fc27edc3030a9e28b4562891d136a276c4db898b13ca29747228fa30b213e667bc8b531f322d527ecc76d11ad3e667cc85a90a9e3f6458a85af15a23e1458c86d91f7e2c847dd8b091f2e0c247d84fd98b52153c5ab85af16c60c0c7dd8fd31f2e2b1c4d68fd78db23f567c28b5a9fa723641c58ad69f333e645ab4fd195ae3f1e2ea8fbf871623627cccf9916193e9e0828be49f332bcc7dd8f991f4e0c0c2a78fc71f7e3f3636f86dd0db2153c5638ac5148a28442c685ed0bd604147d44fa78606153c7d38fc7945a2b147dfc91d16c53e9e3028b6116c61b7c36e81cf0606153c6708ac7158a27a452289ff0b2224341e083371c7a0e7c01d837b0702040c4ab899701493e660e783030a9e15647dd8f99131626d45168e4514ba27944db89db158a16445b18fa382ca0fd448c850f12f225fc4c989b31f4e17b435581011f453e9e181860d0c1225cc1e183371c7a00ec1c080729f332d8436f86dd039e0c0c2a785591f763e644f38a111f4e17b4080810507320cdc71e838100e6254c4c64fa78c0a073c48683c11c7a0de41c088d90baa2b5a7d1c399030e0e0471e4f998dba1b642a78fbb14862b142c6859102ca287c5b14f97872a3e027c5c5d11f0b1dcc46a4a1f87ea24642878a1f08c106ae7c283ed1f1606ac59d4f91942217b47e685ea9f1f103401b426f8bba23620d5c1ab1f263e447c7826e9f232e545bd8655171109be7cb830307da09bc7cc8b8315ee2ddc5bc8e39039e15243038f911f46262c4f98a351f4d3e665ab865516a906ae0d58f8f91e22d52683ca630b1a286c35441ab87da06ac6838b6b172a16ac5bd4d0796a209be5a985a90a8e16ac2d68b9d15f62c5456f8e390606236446a8f8f06f20e2c3b98a2d165a2e5c4f98c168357341c5b58ba715fa2e5458b8b7b171238e430383030a8e06ac51b8a11145a159c2b185eb084e019c26c826f0b1a343452e86a90a023efc7cc8ba09f7f20ec5d18f8d8dd226562208005143109be303856309b2159c03384270a123e320d5c5470606181c5218a5f0b1a164435486ab0a0605647df898b136a261c51a89db0ace158c2f5806d00ce106c26e844114262654511897f12a6029425c81f9038609bc0d54fbf8c0e1aa42818425143628d450285ed0bd6041426b8f8d9f1a3e6637286e11f313e362128ba110762e8c3748fa89437109428185670ac6019c26e8a1a9a0f2d441f68d0717062bdc5bb8b1116f238e40e785490606181c7d189f31f4e28d44c586d90db63e327d3c56700da2b6c2ee88d911aa0de41c587731652305c5be4d0796aa0fb45ab8b0d0c0e151c1818d07160a38e47df8a2d136a39144f98a5f12d61aa42818fa69f7f1b6436d8aff10762c027d3c5470ace))) (q (q (ReplayFast.packedGroup 6 0x1e5413a50ab8c3637845598c91123a198c332891b078e0c0c4fe839d058e0e7c55c89e91472177c84f8979179626ac084806f066e159c0cd908ea15301bc19b50a78b924092852c30320ae0ccc0338108a1470cdc2b381c3211d427e2a680670acd3e1e1ca81ab1e5e3e1c5ab507594fa261a688c66f1a2233f27c3caf30c36378455e8a631566324455c89e907ea0fdc18183c720ea0de41c08f4b15ae427c0e7833700ce3e1c2ad85a91316237436c877316b53e1e5378a1f1f0e2f2a84fd0671f822d4c8378a509f0f177484b88dd135a1d647c350758c36378455e8a631566324455c89e914720fd41fb8303078e38f482b90790666070c033806d213e16ac83a8f4aa1433f4c569509f8872287e3318a1e887325fc21c8bca835706ac586509d8c0a0f04486509b921a242c3fc8c08a1331dbc66d443992e610e44ab50978dbe1b744ab50958cbe41720d5c1ab16ad424e5cd880b173106ae0d58b60a123401c6ab908f8a9615344ab508d808602a2845c4370e4d410e3778724995b06d41444c9b93e62b141ac891d012632b24ccc8eb0b56338464d8ac48357410c0d58999211323ac5b1508780de019c4b9897712a625c40fb8011047d26664cc8b62a10b177480450838a8e2e12840ca3d1b1d41f64c58a6b0e11419e2e48fbe9f033e042d390358d0e00da7f0c5c708da168a7c0c473006d0b2e16182cb047910e62a584390ac5287e28386a893332bcc4cc837b070240d4592499995e63e044cc8303143e194c48b8fe120ce280483e890d07820e7c83fc0fb0bf941f631c90769fc30e54403890b121218e41f182af05523f844038b5f1016203c5ae8b5b20e31bd43d94fe18f06221a50fcaf313323f848338ac720ee18e450f907116b1287e48683c11c7a27946868af320ce2b1c48e83f70f760c0c5328b5b20f62d4c2d585470b1a262c36e8a1ea0f717147c2507799962f74819506794de27a471e83c120ce24327f0c807072a242c48483c10c0a18e471e83e313ca27b414882af1922298c7a4891d07ee0fd47f0903595ae17747e94fe18b621aac35481850a563da44458b5e933326640e581c3039e40d432990771fc21fe46048e8a9fc33a2c31c8ccb1fc141de0e781c1100e0e5448589090c720f8c1578b5920de41dc3928b5f0dda203c5ad50778ef2221a81ac303072a3d245ac906f11ae0e2c56b903520e31f8c3f68ff39fe62d7281ac90b12120f043029034a0df2d6480687791fcd40d62d8806d066627b44b58a631aae159435586a9206e061426e8972933326641fb866520f53f865ee8ba510162e8a4cccfe10ca6198c32f89989fc3073c5ac8fe10fc61fb4819cb5d10162d7a7f0c1cf16b207041819077164a40cc7fb8fe09f032bcc81a86530cca198c32f907120de3e02839c6db16fd3e0648d83f517aa0c0c74c8b5312f22f2c839899b1d1616c4036860518120cd47c0829113da15344b589a10152159406a818517de10f42e2900916b141be5638a6f13d241ba838d0350cbe198c332865315e6073c0e181cb20e2246c1fa83031d322d645a989831796401c7458c090ff2242c1e0907300da0ccc4f6896b1aae152c2a6895aa0e32bcc81a865f0cc619943298999958e27a482b8ac513fe29bc0e581c30606177c4cc83f513062f2c745906712160f04199806720a6418c4ad4999958e29bc4cc90671d15266656389e920ae2b144ff89f50606177c48583c106660e7c033806d021226a44cc80a706b22d4c56b9071164940d65798919158e29bc4f49079206a41bc1fb891920f7070c0e78ac713d241e482b83031596298c56289ff14de2d6483d90670fc61fb44868b5d16be0f048318333073e019c0ab895b12ee186429786aca0f72b144ff8ac713ea0c0c485907707822c941cf815f06b141e61e181cb1c7940d6579903507ea246456389e920ae29bc1818f4b20f241be71e83c120dd41e65648a99039e2d6483b87bb0fda2d7c7b4823390c608cc4345077958e27a44858909078218141998d0700da41d65a9907395ae41c62e48fd2a06b177c5798919158e2b144ff89e920ae0c0c83883c11c7a0ccc1cf81cf00ce01b408489ab134a26bc0c38acb14c6258430c86ab0b5240d2838caf312322b1c537906f921a419c485506d8bba3e12835c5c5094d41a6432886305d23da2833c7bb0c7230245ee8ccb0ff22d745af8b590db6073c3b08708a0cb1de446b50638a961b9c4d6506197ba417e37e827d0f6541762a38590a0b7027456750598a8e26b282bc303078a01bc1995055866604ac1cf5053934e274c13a83a1007a0422828c6ed0eca1c92827c7cd0a5e218a826c1870d59412e3f18e46a093073c385504383562d848218b50998b0b1c6624e8b921a3a2c4845047807a3fd2822cbdd1215410e1ca8e8ca083147c7234f9f9f3e0e7a746c633121a242415b8e8d207e05340138c430c0201447a0503f8c6640f62e88576835706ac586503b90521d3a0d5c1ab16ad402e4058bd49f3f278c56641ab83562d8a64dc1cf1f3d06ae80581ab19362bca803c61d0c322fba7fcc3351f0f22a42b0870c99372d847dd8ff9205e326a6b5c1c3039635aa64dcb551f762464403891d07ea0fdc181839516a215243038c9b073240d42d485c915c23e1c8038a6114be2b944d68a110f2617aa1ccc6070a920c0c1c0806d1aae) (ReplayFast.packedGroup 6 0xe5450185a90f1d280e50f86ab12fe04c47c449e188a615e24dfc659143e1aa45e58bef12ae135c2aa85ea9353182c32c89919bc2345c48e4763830e25fc4d7404382be010c084401180222d8a39ac6d90eba1c32313c1612169010601e8041074228b416281a4802300445ab455b86060f1c6f088f709ce1cd4211812f02720e7c19989e91401108e313896114ad00462ad81ab00222bcc18183c7072a3cbc5a8876306f20e044d4891d158e2b144f48a4513fe0e7c1ce8cb50bbe0c0c1e383951e5e378477488f70c3e0a5c46c85a9048625dc4b089911356108a4d4c65f048623623b1cb510bbe0c0c1e386af0b2a2ae455989e913fa3244199839f123a00f43328109135226443c880728b2b1abc18183c71bc223dc302861f0e6a1d8c48e8ac7158a2b2c4f489ff14c638f4199839f073a070c02e85770b522fbc4bd90b514622764014802b02ae09d43df85948ec71d8c357c303078e26fa2cac5330d5d108e85c807302120cdc0af81c30b2a1644211895a937f3ba455c8ab313d227f482a47959dd233b477047918cc6199418183c70ec62ae455989e913fa3244199839f073a246c02f8cc48ec7198c3328303078e378447b861f0e6a2fbc4bd8bcb15161d8c48d8ac7158a27a44ff90b5073d1d8e18183c710420b1c40b839d0fb228044f48cc68e6b0c0c646401180222bca023c5950b1a011c05240118ab60e540d58f2f00222d441c086a59fa23d2a350c03b0aa61642256c9790f2a264c0008072819b072c19b4011802216a41fa83f70bbe0c0c1e380cd13d238f483c8333038601743508ee10b5e034402f8b510aee18146f08abb15662af454489fd14c612b4067c6ad1ed2033a350c5a90d4903362d485df14022ae456390c11bc227ac4f286a112d203342d789190bbe1cbc40a80cf96a6397c5af40cd87e624642ef872f19fa20547e98b3519aa2cc2008c5df019a00441e3830313d20ccc02f8ee11c7a070c663907913960fd41fb873515762acc55e8a8913fa324453184ad1232033c85a897307422744862897e819f24641fa83f307ee0c0c1e3861f143e1aac354802f1796033c7b489c513c22a048619052895b0fd41fb8303078e198c48b89831796256c5f79053095a1f1c37387968e6b0f1c18189e90666017c770805d198e41e471e83f507ee378447b861f216a25cc4bd90bd12fe2a2c33187350742278c56689190f9220543ec473593d23b8430f897313a218140e181a5135a154411dcb511c822d4a008c9e9078e0c0c19983f30bbe08ec55e8a630022188409886ab0ca6197c86482430d4b3f4c7a542438b76175456d401184762af45318ab3192227f44f4907907ea0fcc1fb80110cc6287c283861f1f5e1aba008c3c713d238f40e18cc706060ccc83c89cb12f200bc4c18bcb132626cc4e289e1150225c45f7905300e6061c30f80410d6226b47b486e105de00443b1423b878e27a471e81c306060ccc83c83f507ee378477488f70c3e42d44b98bef12c227444d88993030e01cc020897f135a198c0d283a11406278c5318acd199d06963c88274819b177c5008a6115722b1c86089eb13ca27b460d896913421cd46f0861f078e23dc77485df0d4a246468683c711ee378430f86051dd20fd41f983f70bbe1f24397850719fa143c40a86af16a2033459a8b310ba23352066c919100e0fd41f983f707da0f1c0d281cb0fae0a744df8b530b2a024c066823b048607cc3ac837716b622c43a849bfa0de40a20d2c30312e625ec4bb89a5137e278454582ef0fb2073c0d28b530b2a163404b80cd0aa2042411d895b03420e820d2c5bb205215d43ac8437047a0694386472f87ea0fdc4bc8bcb13561cba352c3f507e60fdc18186630cbe1a944bc8bcb1356266c5f78297074204248468ef28e6b177c86089eb12d2279455c8de10c3e18141e388f71dd22b1c50083f507ee42cc83f90b112321cbe6f0861f078e23dc77483f507ee0c0c5f787c903960a5c3eb829d0742042402580010006262c375872f0e6a08f283fc3f507ee0c0c1e386530cc62f2c5f7829720fe0e82864cb2715b2429c5b250c195724302863c4530e55431640f82748f2b25e45e5899320a601cc020803d135a1e541d050c390320bbc3b1c763040e0902860cac71402378430f8ee907ea0fdc18183c71c7a41e485a81c317de25ec1d08bcb13b2198c13a87c9123142fe2298574a17b38f483c90bb83862f9285cc5530086164285bc44d0ae906960d28206a16b0c0c83c833312c200f44d58108a1632b1c53089b121622f2a859cac714c226ac4d28979135e198c858c507030e1aba2adc55b16c53e1e0ad86aa9cff061c73f455b83560e547978f870ab62d5a857c30315722acc4f489ad13fa0e7c1ce81a90f2a09d400c81cb021242b60338336a14b0c0c1e390a10a222b1c56289e9196a27fc82b90791bc20e7c31190a5215726944b950a186060f1c4bc897f135642846f088f70c4618944b98c8da0f20a5c64689e4a1430c0c55c8ab313d227f4852839e8ab7177c18183c70c36378455c8ab313d227f4648839f073a246c48e8ce1058e194c3328663215616a42d8855b15ee25e44d5859f214a11b41bc8aff11ba203c3c18b028ab716a455c85df078e156c1bd90a1164a275e8538b528ab70b1c4f483031c7a41e419990a50386156c4d589ad13ae)) (q (ReplayFast.packedGroup 6 0x1b41c089e9147216c419a90d9086e073c5ac81c106660f042ae89ad1aae1b5c30287271dbe400c8064dfb91d60c0c4b2891d19c2246c3298d6f901e334e5a98b5b154f17145e9496591d63d2c5a88aa70ca6198c32f891715022d4c2e285a10b3e02e422c846508da00345ad8197063e1d7c84788b30dae2592553c9191b2e201c4078b5d16b61bd43b987510e9e08642338229a19e00320fac22903ea2d823c7ca0514b907e61c08cc520f22fba0fac0110f1e334c4a58ac713d22d7c4fa88eb06062d5456b8659154e3d2c592837b06b20d5c7fb9079012607cc0fa81f916b5340e403880b0ea21bd45ae41f98cb22b145088ac7148a23ac3b98c8b16a6153c4d68be10dae07e46fd8752954f17541c588db155a2a9c3be8b5b16a62d642a786d91359334e008894b16be1e3c475839516aa2b5c32c891921ba3d223c7c0111296031c7f78b5f002e1e3c4078d6f21cd1e3e5628381060617443c787590ee61df47e68b5a8f1f2d7c5648a99158e29ec5378ac507020c0c83b8d030f761e3c5ad8cd31f9b2d640e786d91b8d334e229872309461b5c6694d0390c614ac253843708a6412a3c7cb550cb20e0456389e90ab223ac3c78b59039e340c71e8b5d07821bd4487901f0c0a2d4c2d78fcd1fb535be4a58b5f100e202c4078d6f16b941de5af875f0ec22d6c5ac84530dda129c39184a309ea418628b85449fdf41847f78f4aa0c323ac817891c9fdf252c4758b5516be19646cb891916ba201c4078d6f96b62ab4121c6f5119e1d441b088b284532d8486188eb060600444a586330486246c5638ac914de27a44fa8a9916be438c7f78ad70baa15dc2ba805d20c22c941bd8357066a0ccc11483c11ade2192830c4370baa0e2c46d90e921da0cdc1e0890f0f761c6c825d04916b13fbe18183950ba20e0406386330aee15d47f7805d20fe0cd41998601039e0f0428f8b592096243a121c6330022252c4758303072a201c87790cb04862b1c4f48ad7164a17541bd857700ba020c19990770782243a121c633123a338432982430bf617f42bb857509d610ac83f808300f22efc08f8033001a418472350cb872a2d7c86590dd901e0e2c86e50ef8022252c1ca80c716be432c40790e7872643765568b5aa197432c5af50c3802243745638ac913d22a648738b6107020de41fb83ed06060e544a586331e962b5c5af90e30baa15dc02e90c3019a43b419b83c1078a243c834c7bb20d143b61bc81cf21d72a845ac40cd86060f0c06650c3900e202c86150e7802243745648a99158e27a45b083f70606252c3198f4b16be439c56b85d5071615dc2ba88db00ba43a619983350782073c487871b16b1439e31990e320f20c0c1ca80c7198a432c83487bb121e0f0419990e580ba40f2871c76116b243862e890bea19718cc403880b219543761f688eb072a438486e86530cbe245c7c1c8eb15ae3e0c74c50dda1ba2d8448c880712963d245af838b1b2e430e4078b5d21862d6a870c8eb072a031c86e86530cbe2d845a9863321bf390483f85fca1bb43743198b60a1bb24644038b611e92252c5af8d972197203c5ae8b5b0dea432c4598321063e00347ad84cd0c0205dc83f8e410d39430686085faa1b71f6c3914e7f8e522a3c3db4d6b951e1c922aecd6b0aba14bc35449b1958e291456285470b1a341c5169007084a26c450e8e7f08c143662b285690c3235aa867c32111652f8630690ce83f3153c5658a63158a284456389f5159223ac1f9835706b207e42c280a101463da486c86090bd641342138be0a1b32fbc4b98bcb12a6205425885129cff2b2c5318ac7148a00ac73f4fad8d561aa40ac81870a5e3eb286bc05d1c114356291869aa1a70c7c868c6fd1165433e08085eca19b12e42f850c38dea18cc64690cb11660c8418f90c30019432e37a8633216722cc85985faa19305dc02d50c5a0fe1802861cf5b099a1a74860c1770c0141367b4904ca1670c8418f90b1899a0032846c21506dd41fe0a08051011141560a0857a9fdf18cc2ba85770bfa17ec02e814100a2047c21584eb066600cc1e084d11fa32f744874ed786063b5a7c4cb2515ae3e0e8138b529de71da466d4edf8fc6243a76bc3c51dbd35765e589d304e9333e3f18728998b0c0c1e28d5c991b02cc1b883751d220c8410d800d1f0211c46554a8b879223dc14b839c95030fdc1fa8bca802300445864a298fae29a24c8c3091fdd1a9648e83f507ee23e447a86a9143e0f242708bf089572ae45598a050bda17ac082839b0a163e0c4d6401180222d8a0d5c0c90d55033e25585ea80232bcc0678011072a06ac797837b07021a944c88b87165a2b7c7e38a8116d224743088a2893230e5479789a916562b745458a8114ae2642514cd171bc11a965ab80cf07020de400881ab0d4a28a2545cb2b1f8e2b72514c3951e5e295c6f08ab915662af45028c9114c62d5432c891916a2196451c83f7060615244d685eb0bda142c3c98427020228a42d488d89453158c35586a909ba28a2540d0671ef1295e30d8ed6819f2bcc0678b568f1f1bb4677404193fe0102067c011072a06ac79780cf13522d52067c0cf13de2afc6f080d18c162d52067c3f507ee0c0c1e38e3d20f20ccc0e18b550c1619646f08ab3157a28146488a630f1e1e5402f89bf0b5e0344067478f9bc22af45318ab31922) (ReplayFast.packedGroup 6 0x265e8738b52814f2d7c4a6865311d60c0c1ca90e321ce265c05389e516aa2d4c8518b591c362d442a48fd71315386e4a6863d20d2317c70d80db0d9d386e4a6863d20d2317c367804f028e02224cbc37911b1029e873894d16aa19ac33690a321ae2d442a4830311d62d640e78761211a0cd44cb8bcb150201b403380a720ee3f4c5638e1b1649435e1818b5921ae41a2873c66716a9438e31686cf1212243486ec14921b30adc1f14dd191d62f2c5408dd0a19718a42bb50c38ec237d2857c3c11c793f566698b610bae2d7c4a688eb072a428c5ac81cf0ec23f547e98f49164a2b1c1bd8a6f13d237d471e8b5d078242a6822864312193f565af90a316b21d840e7894d11d60c0c1c08fd5158e29bc4f48df51c7a0cd41e0806d20622d427eac94d1232203c7ea50a3929a40226fac1cf1be9424648c8d97101e2eaa846c1cf060641e482b833517de019c3e69097210f306c4c3507791d60fd440b891a99731fdc65c50698c7a15da826c6e11459412e00f8a32a08f0c0c1e290a88f9b10f43e69048a0732b146cb501f8f7a1c1a779c6ed1de5400e8128b249fef2d6c70e8b529fdf01b42b44bd38b7e2f4a7edc76d11b5374640b82e91ba13f3677d862112e6187c3e888f48c4318841e588f89f130c7c8464efb879239a63e988f69bf7291451c905d0192363a6dfce9f0f9636fc6334df9958e2b2c0d5ca39148a298c6c781ab20b9334e6698b0c9ba337e448d4dcf83fa3dda0fbc6e503ee1cf26b7d07f0af535ae53186ac99a700445b1497192e225da646c52f09ca218a555c0fb07412a462dc8574940718cc2bb401180222d5a0d2c1a9034926a61fb83f512fe28bc31186251fba1f4c175853110d11abe0e790ad212d11862ee8a9e858f25ec4ec83c706061182066c3c711d627944f78c91157e24646f088f7102a188c31287d31fb9011e37785770aea22cc03c831f1e2500465798047078e23ac1818011019a1abc4d48b510c36378455989fd19220e7c48e85111236058c017c303156627f41ce82c7073e2ae44f4802f12f22f2c4ec89ab215e15348478109038642a24ebc77d0e4926fe6768de08d5f0f1c47988eb06060fdc1fa895116a23d2c30d8de115722acc55e8a3913d23244531862715ae1abc50f8a812146280c32987918cbe275a357c38b0b521cba313c38115211656676833288c331bc3138460819b011c1e388f311d60c0c008855912a2033432986590cca197c4df87910f2a1abc2ca8ab9156627a44fe8333208e0e7a3cac37b1f111e46475830307021e5432c8790937f3d2c5aa8b530b76409c2cf8c5f15ae437c05c83810c0a18d46f08089157215e44f48429198e31bc0068b5903821bcc3bc8c58819b0f1c4758303019a26fc4d4891d158e2b144f48cb515ae37842ea86050b2a15dc1bc805d066e073c73488da937f3d2c56b85d507161cbe3c188da819b23ac1c080cd135224745628cb50b290336475830307021e541e383f707ea03345aa860b1bc22ae45598abd13d228146488a63066631bc83c8cc700ba017c0e18b59137e16a44f040cd870223ac066872f12322b1c4f48cc721d51cbe475830307021e5439785d111b51f262a8858c8e5f0f1c181876d20de2d6c53287d710461f547ee40cd878e23ac18188d1119e03341998c6f198e01740e08b590aee181431a8de118b22acc37686ef1922090e5ad8eb516b9033647589e51df6201c2ef8f4b07ea0fdc47589eb13ca27bc4b489fd19222afc3e4872f16ba33f41218b5a8003000401e80cd04e926c6117886a92cb0bac3e988648abb1d6446d41319bc23744354401980320c0c0988129066e11861d081c304e907d63b388da808f2bcc00881f5008e2d821ccc5470b190a963b98cda808f252c0238b5f11d60c0c5a88b550cb215243038399158e2b145658a39135a28445318d570dae2f842f585ed0952041408182a520722d745ac87e30efa35ac3db43998cb223ac1ca891d12323d241cc880f15ae2d6c116c38b1331011e2ae896516be2b1c4fa830316a22b5c02386530cbe2d4c85385c90b423d2c592809306f60d62023cad71596298c5648a99158e29ec52289e9139629bc56288eb0606011c230837913620de42ee822d1332236c2968b5b0efa2d6474f86d91c0207dc51685470a96423c50e845e93632b5c4078b5b133317745554461958e27d42308ac713d2415c83c8ac9153229ec4fa89cb14de23ac1818cd3164a3fdc1ac8b5b012631cc5a985ab0a8e26644d8446188c22b5a4d9c0b30b92373a230c80f16b617743b98d0311b607cc1c58f771649011e56b88eb06060fb41fb83f307ea3d2c1c589b3008e11842968bcb0bba236c3be877316b22d6c74f86d903ee423c516446195ae08b62ee88db0eb21df43b9886b16b22d6c1168e9e808f2b5c40a880f12f2258c5ad899b144232345a985ab0a8e011c516842508c126ce7a583f507ee0c0c83c905713662054669cad70716177446d87590efa1dcc5ac8b5b039e1b648278a4f066a1c3420d908693672f2c4bc9007136641324b2cb5f12ca194c32f88eb15ae2d4c8538d6f1d312596475830312ca24722aec8eb06060e045af8dfb158e2b245658a3913d22a645319079198a2d4403685b1066a07040e181cf21b242445ac84370aba194c33286630cbe2f2c40b877d19a61cac3af90688abb)))) (q (q (q (ReplayFast.packedGroup 6 0x6a436e8163007a2f32016c3c711d60c0c65a89ff1bc223dc77d90e3073e1f440978422805741bc46d401d803a0f1c47583030056018c00e807313ca00b2039cde10c224282016c01d1bc218944758d6d0c460f1c47b87bb0c220c0c63783330382157c7cf88eb02c60e7c50089e3135a2b3436b891b16b241bc392402b91d600ac016866b2149011e0e08de6803b0f1c47583030d3e0074023806395722acc4f489fd192231bc83c839d073e41dc48d81c302c6202c6ae404791d6438c2ad401d91d619ac2888d170ab500662eb8001122e2d7c475869f008e02a40398ab915762acc53789e91532324400c81cf0ec21f2c82387cd12ca08e45f78507146214c200cc3c700e62ae44f48ab3192227f455d8a99157a02a41fa88eb0d3e034c3e887d30f7e018c00e866b15023f744e9806f0032040409e401d8d3e02a40398ab915762a6455989fd1922034c3e987d113d20e0448b865301aa19bc00e89b081ab2b5c7a5902516a5018e32986050c22018a069ca390702245c1fa83f711d608e428389a912fe28bc526801d0cce152429884dd019716d42b1401d87ee0fd44b18a5b13060c0c1e3891713522a0451c88eb0ce6151c4d680cb09ba00742b590630dd2019c4ad40cb87ea0fdc4bf8a2f0a61007600e886880e70f1c47588f70f9601ca054c91707ea0f1c47583030d3e35b40398ab915762acc4f48a9913fa3244313905718de0ccc83c81c300ce02a406582330fa21efc7ee866b058d032e51c83f507ee23ac2838a8112fe10e44ab8a4d20c616d4333905281530c0c1e389e90666019c83c90570c22188c1639063217901ce32983c711d6378447b86050c221efc031cb591e962d745aa86ef2165011e5af800100e6245c1e388eb0606011c0e787610f9623dc7548ab915762acc1758a6f13d22a64648870920920cdc11c850709ba2a045f78063212d011e1c08379122e194c1e388eb06062b5c5a8855d01522ae455989e919223e0c3338b55219618a402e8337045e011c75440a996a20f1c4758de111ee1814023c7bf16b23d2c0238b5c80e7000448b83f507e60fdc5af8653078e23ac181869f1ada2d440398ab9156627a46488c6f066601748658b550cd6199c540897f12f226bc526899b1f0607e477087d10312032c4cf805f015216cc06c40cb846e08c4754407396a20fd432983c711d60c0c34f8de111ee3bec30287d10f7e01cc0938ed7027204d409789e513da27f44d083a1019619bc54089d304ea065c0d4898b0b0216242bb857501aa2b5c03c8f1316b1032e5a98e4118be013c04490271e9501ce211866b1fb900062eb80008083268c5254001878e23ac181869f16be010448e8ac7158a2b244f48cb513fe2a646f088f71df60e741cf87bb0fa21f2c3df812f12c225ec5f78973019626ac4ec8a3100e6184400080cd04ea40dc01489ad0212000c4c2875f0a623742066c9e9038606a419b855f13590006015802d00020422039c12f12e629ec47583030d3e01cc211875f101e07dc06640cb93d20c0c1e38c6f0386070409788eb0d3e25ec5f789d9146209d4014802d102e0ba485a85e7135a1b5c0658759019f14c443540cb8e4a2d62020cb5f0196033c4758ab31922246440a8303078e2ae44f48a6f07ea0fdc5e58041039e1d843e586af0e11010606588eb1566324448c880f00e60102067c8eb1566324448c8815101e365c020838107ea0fdc1e380730f962ae45378761039e1c2436e88a9209227a41818337156628144fe8bcb019e263c51284ab1faa138c86640cf94de1d840e787090dba41244f48303066e2f2c50a909700c612b400e843e819701041bc83f5078e23ac1818de111ee3bec3e887cb0f7e032c30b908d12f625cc40a89d9123215740398ac7158a29ec4ff81f704ea0e84066c1050bce254c37189ac819723ac1e388f70f961efc3e88efb1bc201041fa83f70196189485180cd12c225ec4d589d911d6205448c8ac915322b144ff8ac714f60de4181855d00e607dc13a83a10212019c19b822b045e1d04281886a81970de447583030d3e108c09c812f0aba01cc4078919158e2b144f48a7b13fe0cdc0fb83a101963572039c37900e5032e117822b046a0de4475881512322b1c5648a7b153221ac281874100e7403446d404187ea0fdc1e388eb0606010455c8ab313d227f45028c9118de0ccc83c89191b2e070c40a8bcb13a609d41d0812b007a2fbc82989570c2a4044067404191d60f1c47b87bf0fa237843028efb07e60fd418181a11fba25844bb897b102a264c19c89d912322b1c5628ac9139627a452289ff18de0ccc16381c300ba0104308895b00e6155425889ad084a1b8c289820710be218412080d30196164c11d41a187ea0fdc47583031dae04bc4f589e512d227f464883a11232205442d88571aba070c0d0823ca1c719b433583c711d60c0c6f08efb0bc6185430b839f17de278c5e58acd20ed3e7e1e388eb0606429485a8f9f20ed42861e388eb060627f4648839f20ee14440b190a093633f748238235136121a64d38303003613742b5806720a604240d483a08473218c11c8868a1af1f2c43150a38c4a188c7ee508d8c2a185c7ee5069956628142f54fd793c62afa7eac105020201ca053c0a715e53f4e4b589b49c37253431e857d0daa123446a40a799a63f545b085d7014d) (ReplayFast.packedGroup 6 0x1f6600f8a8d0fb144ce03f80870241218643085fc9a470c0446588bd1a4544c62978619222544be0a68088a25b202458d4dcf92623cac1bb47c98f92232c1ab835903fa027457147c996fa2cfc4648dce8837106c3e4512b87820cda894c151028a0eea164c37b0591449e47486671231449627784d0a247174c04451218ba603c288fc4eb099d447615782f8a237050c08f51198f96319a88bc2a7051114160a28120819b1414066511586960d3c1c681eaa227197c354510f928a24220d4c43d087606a214ec6d9222229a4165829c94d3319c534910e853b40845e5823d053a2fba165c1fb05961cf2888c1cd221f07145f2510d83920c1419a510b8f0643e2884c5d71f0926fe4df8c6ea20f1bd441f8a4ca20b20ec4975103928624ba880c173017d43fe3338d96a1fb21cc36850fb929a43e62eb88d48cd3026c334905ca1ef02ec1bb50f5879e01a419750f38a9e199c2c850f191d2199c48e50ef928624c2876c54f0caa1642875c61b1b3543a62eb84a2a12b230c84a40cb8eea032a871c5fb0a4e1ec2866c8410d1a24d20aec15b02ba247285dc2d305f121de49a88771261170e2e18ccca16b230466950b385ba087a55ac6d70e7a0edc55a8a78a14b0b7c10f50a391ca23da850c8e111f1333e3778cce9ac7232c4fa8a451ac542361ec834ea0f316b45205061916e184447188f8a0a7252c66a503b8a9218442b35011929e3352801c06700993fbe14283be9fab0a143dc4f9f85c2105a7c3c285080e0efa7c1c28b07793d660e590ba9dc7202c70b4ed78eea236a734c43b12b535663c28392947b01b42d68a3d1ab1386e46c88d50efe0e4a4b7c549117e16b46ac866712dd0ffe0fe83fe9beb1e0c46e4df39172165447b4de7843a1d5a0b3c8c507f60d640b3891c9ba30b5c1454dbf879a39a204cc8c507f602641ac4d998cb223a448e85ed07da357607d83b89a471b647224c998c4623d2634ccaf06652fb64fd835a97c719847c34a09814616421e8c96114120f4211dc76104752b3640486e11b652a0647583f71dc529de4a2892c94cf171c2d04a5b8cf224c2526c2850f651c0e65a870311e9285641490988e0728dc51687030ac528060be8177077527b636e86df12a5272e130826505a20be24d8c5c913530e4446c40418082035a4d1c6d1119a1b324cfc8bf0a8e16b40368d991481266e4658c1882db03e407a816d0321263e2519061094d2616458836111a61d4a4b1c78711b5245e21e843b17c921ae4c58ab290d316ac2a38a41182a355a430c51f0c01215e0ba840e902f05c40c845b78b6e15da401c1d11be51bae3f387e5004d1abe1c78673810a0d2a32ec0230042200a2f3c783094d178e22d845d179916d61ef83e1004d16ce485890907be0f8463445899216242439281511a45157e1ed83dd0abd16064fd88ae8abf3a0c013855d89f224222adce8d0c66243448483db07ba144e27c80268a23151c2d68fee89bf045430044b18a8e16b40368a3d0ad112b621484748957150c36a44398a9e26b2212c5af0cba3d921ffca790e790ce61dc82a9077d0b26180875b0db2344c0fe8a6b18d62f7c39e835b06ae05941ff42c79bb20ef416c8eec84830794392402d8dae00b4383423b917a1b6c8438df4846f18f4484890d056e08dc01384f504731b2c36a8171031d08de0a4814d1c3508d61c38c7706de013c119c403017d08c620283b6845f136421f422ba10e1c1a103c4ed004d07e636f8305135906a60e48be2833f103405f41898dea40ea0b1c8b5079a1f5c47b413b8dbe0c1451640d39272237c3e588b50db21d6c460880f0312246c48c816902c6034c39d8d0b14ce29e453d84e314da32d454b8c6711ee218c09d829f12e6141c4bf40d39272203c46088df0312246c0b189190eb61b643e588b5033e2a5c54a8a6f196a319c38388f511ee138c09d829f01a506861c3836e833f237c49c880f1182062448c850d1236058c0b4875b0db21f2c45a886312fe258c5178a21033e1c1c60d8abb11ea137c3518530833f143420d84dd08be197c2984189901e1d6c36c893911be1f2c45a8ac7158a2b245378a7b196a2a6463387071d3e36fc47a88f710ca0a7c27182bf02762562069cbef01a5058e407875b12721f2c16482c11d3e29dc4324139917e0f1c3088135866632642b3412f82e602f206cc6f701ab1be400640d38a1a03360b48bca8197084c1c48260815315dc2bc8151197d029e3c08015094501ce3708bec80c722c47ac402f8cd633f2016c4370ae900ae2a485ec803b013c044400180022bca00cc19b052a09d2001c19f03a500060538cd300022d7c00c85d7003a0de401583c711d60c0c00181cf0ec21f2c47b8ab9156629bc4f489fd19221c241cf90770a22058c3578bca800700741bc838100560f1c47583030d3e000c55c8ab3147227f4648839d073e41dc48d851102c6202c407802f179625fc33385e30a9229344d681a90dd6107c0654003803a0dec1bc83810056194c1e388eb06061a7c6f088f71df6438c31186250f7e258400f8bef12e626ac519802d0ce219bc2a38bcb102e0ba483b8ac7158a2b244d689ff15320e741cf80cd0212000c4c2875f019d00b656b900316a500ae1e388eb06061a7c0168ac520ee246c288802b039e1d843e588f715722acc53789e913fa1c2419b839d073e)) (q (ReplayFast.packedGroup 6 0x23848bb87c30e12218c432843b03360a5429682bd1ed22f2c4e98a25211e255c14984b7020a01945f083cb0d4e04f2920c677006d209e6488a05123a24642f582cd0a16209a91fc847006d3cee36d8f3aa47b2c2c1848b08a47713b426852398b561954354523796b62d5c5af8b5916a22d4c36c861b0f9648d62a3923390d623d2918cb4b168a2bc45a382c9164548be5a281cf15e148b60bc840ea457180c2fd8145023d48a60108650a44f1f2c5af522591ca2cea911c06d23c9488602a811ea43f24c48f8892ca43b2d7c90dc7cb16b1485e36c9216a4331b64717512d963a44b458c52178e761d743ad8b0294af295c5b48611170d48560e081f305ca0972909c5150c0617ec0a284f30ca1145628a84e90a8948461f386030bf6051427b8650a0eb41d46e6520f841e0dba906c1910326051c00a80f4a41705341f5520987120efc0da821e9be3151c2d58e45115e117422d89fb1be1480e2059202a40f1a44902c8411259480e421892ea4030b844264c6998d2266a8ffc4a3094a13c422b51f182f231228efc1c11005461e0e782e6a233232459250c385be00da6ceca571b393e4645e8f909a931d746a44a1b9152286a164c7cb05912b363af8acc9f9b23947e641398a9204e2000c9130001004619480109fd723047f544bb8df612ea4cfc301133d3cf63c48f3c9c6f24f48ef4e3386fa38da401c75b22311f163e288029af722f4861484b918235ea424c3211c65193642480351095192632480230c993e462a78f909a9323246a44a1b912a286a6e3c8bd1b8d1c0e45d8702959b23245664fcd927e3f32716c8e11c5945de45a918682730c0c09c4dfb8b5a37ea000c32900012a2e4728a8a85cf22fc1734011922600427f5c8e71fd53d164758f44897712ec8bb4a3d917e28f2258c8bf096108d618e823490d322fc434499f86fa267a6bbc42d1aed3ca64658f289e2f22c478b4f3d916a3cf26b6c8bd1ad93df61ca8f7c9d3323ac74c51df918647c28b6c6db22d9026e461809a9b6f22fc6db4e37919638da6dfc8b91b7d19a62d68668a23322d488c41f9917a07e2310c8e50c411f363b087cc884b232c2124efb91ca3bea401c8bd100504ee45e813a8f2b0e043ca4d57917e355a5f0c8f117c1189e45f86269f5310847d44fbd884e3ef27adc5271eb53d964658f649af71b846bd516791ca477a514c75d145138d645a8e34a2c720648b34771906a1dc2878c8c321e140ee45b903aa1e7230c879510d917a4432017c8e9005d427e45f909ea0af22fc82b4f618df23d8279bc8eb1e6d3a6e4758e9a852f1bf48b1422f883a08ba118c31d0461069614b81a49fbf1bc47ef4cad85ae32b288bc1af222d04be02a812ea3fb231c5ad51fb8946145c2534d379a6e00da880c055220147e61c58460a3ef186c73951f5800e077c73851f3864622ca8f8c65f1b2d47be18e840506dd47b618a80b3070a0dca8f5c007011147a618a8e71233a001c8b441ab957206ac55e51e7927638c28f2c8e5078e37ca8f1c06d06fa0cca8f0c66319f9477e45c83c711ed4776720804f18bd476e0db821ca3b3162c5204bed97da29fa8ebc1af03d547561ec890ea3a7174c2bb420b84160dba8e8c007011d473e00381ad1ce14736180835a83331b7c0cc87089383270410251cb886e1c1a8e4c0090111471e6d68920a38b375c48d51c38c3638c28e0c8d106e13b4e461865f0a8e186c2c68ed31c6146fe2f384ad094946f636c873ca3770c540d050958b5642528dcc8b50f821b6c5248709078207041a451b7835a07aa8daca4520b946ce1328263035a07ba6d4c7dd12113066462865f0b5e30646d48f64a3630c041994d77889a35da8d7c62511f146b621b856aa3570e2c46d51a98ece235a8d3c0931399026e04d86710b21469621b8722a34722dc5638ac5147232d42b18d2791ea10dc69351a18382319a8cfc4cd0bf52f163b58bc4a33b0d340278e70a337060c3555199886211d28cbc1f712a5465608e83bca3271f04384504ba09614ca8c3c7cb230e1c1a716c7bf116e38b28c8ca7b0e75463e2ee85d10121463630d8deca31710b422b5189823a18028c3cc1b157623d2164c8c9059146161bd8a64a30728b44f98c189f63153c7d890f0a3033b1410e495d80ae22ca189c95d062545fe07c80f7009e03128bec7bb111145ee0428576a2f3129425684a6a2ef1f9422587b10a4a10d28bac315164945ce3c291718712235a8b7c3d9062e0eda8b6c7bd0f2d162e46588ad0b1545ae5918b4f20262d228b4c37321660dc28b3c8c11c2d4596004808aa2c70a1c3db515b869a0d240a6915aa2c30c5c1a4915f87aa0f5c013515d86321bcc1a683490e4a1c9c0a684f922b70adc0135159880e210c49a515782fa00da8aac7751929454e47a88f90fa20f2c4b95151871a0e3c00b514f822a054a8a6c017094136862d68da0a297276c565514989f60544013502b8aaa40aa8a3c3170ce542662368c8b21323c8405780d4a28b22d449f8d6c92f3284445d88e90bd600ac48e850b02c200f409582cd12f2260c5e589ab12b6425c083830f1459450e486890907ba332a8a0cbdd07c2243289fc5430b961b2a3b8c771227b08443a84a29916a28a27e7c8ed1f9d44ee37886f3001944e670e8c8b02f602f289bc319226b0c6c0064a8d8ea21d3c23382190019) (ReplayFast.packedGroup 6 0x14a29c9c6f323e54e4667b8706a71f197c5ca538d8c362e5293dcbbb175a2e9493d8b811736230c825891ca70728d451d8c9118363cfc46f891c90fb0c8c61c868d27060c8c003886107660e9c08a85fb116612f429081b3125a1e1c43e538b927e2d5a9c4c8b5116e2daa9c3d38727122b642d78b68a71316ac2d68adea70f2de45b285b115b538b65bc8b6517022dfc30d8e2ca70b4e1446588c916f94e1659488c716614e0e9c184bd25b54e0e2ff83a7121d4e0678d8e5514da32d49bf88a311c21c1c5d1537f91ea4df65a8937b8c362d5a9bcc3dd004d4dde18b907ea6eb009c2628f5ca6e70c5c3d987df1de2495e8af9256a6e305e40b983bea6df05cc02a80c486bf23141af536d975e18445c5536b8ef633ba9b4c3ef07e22f2a40ec1fb103a1cf283ac6e120e94d9e1ef87f51215423618b908c993b22ec64e51d9948627cc8ec536590c24d8e7238600a6c3366c2b1854916ed34e62a18d38a6bf20ec49a535da26e22ca9adc8b106994d6604285bca6af1bb43b587509f4f04047d3530988da4c229aac2dd04394d4e1f384a0a6a3398470e50998ede42629a7c0af00b54d3644e8891039e1c2299dc6ed0ed249b299cc177063a0efc16582a905153d86349869124ca086c7b088b1063e4ce27b0c21b06ee4cec2ce8f60a4cb0c8401b821b24c94d2e1e391671fae0e7a9a4c6071aad440e41c9102a4ab16e492a53478af2392404453458af6037c2ba53438d764d0a5ebc77708ce2f5a9a1c6b70ae94d063418a76a57f211495f413980da2cec09c8b60a67f11c4006533d817648fa99dd0f724ca48fc06c9339a666003287bc40d21ed4cde2009335880600da5e2c6ed17894cce2388756a66302e406c532f85a6222a996c0b90b4d4cae41f883d006d4ca64198835006d4c9e446888505620bda4ddc9bb12ed4c9634980bb0e9a169a991c4cd24f11a9e35383b6a6430c541c18e9ca63f05240c7531d862a0e0c441531b829e022a98cc0370816430c49a531784c6098415682f8a62b210449a5313862a0e0c9075311804e11542ba530f8dee0032986ce712617022c01081eaa6131ddc3aa53078436102c1b7523f908a48fa982c1e722b61ca2981c405126903f633d80fca60320bc1798888a5ff06dc0d8825ea5fb39944978837006d220e109837290fb00d401980270242132c43e82fb0ff60ae243ec88310fa0ae2289ce41152205342894bf78bfa17ec08a8bf6a5f7177469052f987160e2400b52f78b76167a777c3db1ddd4bd63c385d10712236a979c8ef11da2d02978ccb90e3605342be52ef8ba24bb63c18e74a5d7242c48486450b69324e6bd8c93198d37fe40c8dff1ae54ba63f287671fc61d4493381b50f714b9e0eb8348a5cb24344c48908a5c7005c24f52e1850600da96fc847125d4b761de817502414b6e602890ea5b3243448483dd19712fc62578bf0a5af0f6c74152d58db629243e08c4aa5a70484013817507b64b4613d83b6a59f22d445c8b16a59b24bc49882db2597149c01b52c9876649d2963c82d105e00da4e1c5df1c3e270a8e9c07923a54b1615183d08a0b0ef41db81750a094b0e1db83b904fe4b0608a8026a57f11ac3aa52bd8fba1ed295dc6350c62009a2dec5bd0af14ae604292b7829615da8c9c6db23254ad615981eea56716d448592b1856a0d3a957c8b900be0cca956c65312614aae49790c306ed4aa67418800a54f13e427d857aa54b0794120872709f2456a951c59d1ea54a8659681fd172d4a7e45c8000a53b19fc775892d05c2103c916816f0b4a1204369529b929e397a94cc2b3252f05441f45295856e0ad41a852938c3638d2948c773251f128424e85dd002d4a365ee87b2a1fb21c487e528b916e24ec8e151f186e61d4c8f887509d4b3a9443152898a42180c64785fb1deb05149104a078b4225b602780bc8a1f101c1db82db12690b2e0be8ef4826f0dec0fe88c90eba1b6445e81cf0e1a29ac53a8c6b17be25b44f791bd0e7e0d5c1ad82cb047a0cc419a850f02ca0a6c09b897f140d4a1e45887531e424a1616f821c8c7718ec31f8026a5070c840038c77070e013c5575281918224846d691bca38f230440791c71d3d49fe3188600a4fb49f45de88e3172549f646f88e9172149ee5dc88df177549e63db87b105b60a2293bc7b10f6a1bf493ac2d9051149ce18a8387069549c631b86390b6a41128a0d141121149be0a7834aa4db114c85f87230e4e392427d8d2aa4d722c40bd90c8a4d31c8c39584a70de600540f452678a3a10bc26740fd898a009c317810f0bf901963ba8750809b2fbc4ab806501fa013263ec77718f9499605c8376a4c70c8c0065261801202fa92fc847126948860b99220a4bb1efc58d525982fa496292dc6111c6149660ba85fca4af04541de525588d2167a929c819163549464e88972a49f20dc496524d816e0032925c17900b5492610b8036a097186c32f85ab0a8e230446f8ac7158a2b2c51c8a45196a298c6cd8d8f0b1a38c447c9113087a04dc22e87d7209546fe8df825984b2005a773c3911dcd0d7e1f9830906bd491e055800ca48b0464748800ca487237c71888c51ba93a860698b1c8f8737ec35546a784ce1e621e5c5c10b3d0af65168ac512450a564708dd51c6904f649f861b1c6a2aec5448ea1189a2acc5028a99157229bc55e87c10db6))) (q (q (ReplayFast.packedGroup 6 0x3dd493b5453a8264d92a28ce27082d513e6d69162a89b307ca1585faa89700dc28f9188a89339042dd804f0b45372e18d8dcaa88f2ed459b8baf20262c12a22c8f90c362dbc76c8b70a887510c5b988bf163d510e45c88b7161d5106181934aa87f169c2cf85c9025d45ae5a3916b15e150f65a68bbd00022c7aa1dcb47101e2d2aa1ccb9b172e2e64596940715f550de03f807d07ca0ae40135435967e4a7c588543380f6016a78dc77d1e3550c6078836701f150be5de88c1175d50b65ae916316b54fa601a840e9e373c6c3bd93e926c950ae215800ca8530c541a6542799a650969679424a45f48bc5855253a4a62c62a12cba7117a2c7aa11c07f0019508605c800ca83f20645ad541d9c8e17eaa0dc055017d50665da8819175d4e2e9c58b5e9e373c6c9b28175278f45d49e34de78eea379aa0bc60128270474006540b876222caa03c1fd00e53c6e78d93ff87ce1dec30093e9823a0ec4006842d11653c6e78d83e7279e10541f38bd9006d4e065d38bb50db64e0278dc3e70c023c6c01887731b8a446c48753cda79a23ac4738b48a79b2d3c4778bb69e371dec3c18f1aa76b151c11d517580a24ed278dc3e70c0217ec78d938900621254248865305ba11ec1f684370eb210443b987871c962d8c9e68675272e4fa41a9940d123a2b1c5628a6f196a407c9fb93ff078245d41c38c7725060d2c05f80db280d4f369e684109e3750349c4849509220fb43ac840b12521a243b98b61006210dc78d94151b8a502c9c28e4b26de371446c88b3023e4ed41bc82ff027e03c4a095415a81e2d42a09c8af045627eca08cb2f16f6266c570540f8a8e2d4aa06cf55169a23bc5da540b885a0032a04d38511660bfc91b540780aa02fc9da80f8a80b49ec5de8bb9127a2e7280fcba7176a407c5dc53f79e3623da9e6c031006a4fcc2d1869ca74f00c401a93f30b361a729c8ccd316753cfe79f8bbc90fb008c01283e88ef721f492c8037274e4e449e6877aa7231bcc38f93ec8ef74e9c43e877b24b200dc2039365074e243c72385fb0ca60454191839508020b4c16c83ed086e4e549fb939128071e0ca00cb6127f74f545b15391a7f2392c9cc875927f61e149ff8ba7177a2ed45dc8b1f123a1ef445e9390a7ff3c6c9678b63123a2b1c9feca6f0e0e2d629fdd3f927324ea45b1891d27c22b1c53793b2a7f34f5c59c88c917614fde227802703b60ae29fac8cf1e3d4e9e43e9259274e00da9f9c36727e3254446c53ef91822d6a9f2cf1b27ca2e9a8c9c8b523254e9e9d393cd8dfa4f629d3c0310ef6001c9b293b5278d1dee43e93cd274e1bcc38f8c3b27da00dc08d817d0bfe391c14387b30ed21dec42853ed86460b749f5c281037d4f8e2048036a74f4f3443e83ed086e1d641f382970bf605f401b840708021dcc3c3878327c6194c9c493a7275a4f9c9f4cb6127ab24e45af53a7a732194c74b93d50cea4e9a9f3d3991c964eb49f0891d158e29bc3838f1b27cb2ed43de8bb8a7c7243c1d38600a7c32bf45d08ba3165e458c9efcdad20254eb65838bbd17622edc5dd8b391e7e07f45358c6b00e54e669cc93aca79b1df49e653dd9e5e23ac5a653db923a246c9ce880f27414f6617082d90f654f36005845707ce008c9e653ada75a2ef29ead3d527af23044628b30a7ab228444f8b0717622edc5668b38a7134e245d388bb16e54f4e11593d186122c929e6d3cd279f05f40ba85fea79b001c08f8600a79700cc9e4c03508294f169678cd3169e2d145a380d316954ed60a0811e90fb00cc43e8035082a4ed443e8033000e1a342fd88610a42047c0a093c4a78f12442bb53c58aee233449653c381ea03dc0a3808ea7831b8439e53bf96e2151c5c053bd96de1b845b652a1a5422bea9ddcb71163a32f457353b9967e151c59e53b7892211ec2cf53b5a76a1c7c37989d6a76b21f401a80330016001c22b83e70046047c9da8414a71b4e345b553b58d1a17fa43ec78310f94ece72592cf27631c3479e93af9636073c5805397a72e3a4c5c253ad91be239c5da539b974620645d0487d864621f443083a7022a0ecc3c3844f2736009a973c38d25cd4eae1c68348a73742449cd53a9974e2ebc5828b37163e04de1808136a74f2eec5d68bb317722c0c5d28b9b166a20640fe893b25014e8e9ce93a3274b2ef45c1865f17394e8e9cf93a101a64e3e9c78b7aa7432e5c32f8b7ca73f2c1c5d48bb116420b2459c539d97762e0432f8b9aa73700d417d82b8a72b1be4459487da72621f29c1cbbb175a37fc5d94e2d844606fa43ec87d001610dc3ac845707ce008c278849108f61dcc3c38e2d27293a4e4608e92a7032ee45de8b83176a2e9c5b98b9d0f7a22ec3838cf71c6d392e7258ba30dc22e82716c6770d0e0a5c1918601074e38b4848c1b3116538b63298323000e47cc36b890f2122022c9c3834f1c5a2c7c5dc8b83176a2e9c5b98ae90f7a151c0368c9c9c5b38b493dd27b177624ec5cd527b92724e02848c0350066105c4a88fbe9c5b4e649c48f1b07da38b49c1909123ee24745638a6f14f61c1c5d18ba115fa404c597509187da4e2493d89512122334458c8b2101a62c5a9c0c93f173d42469cc938124f638b45629383212247de8fb8b84a733237c4708bb69c5b227c9cb8e2ca4f749ec5b851f7973e47dc5ba5397918e3a4a9cac2970c9a) (ReplayFast.packedGroup 6 0x14a2a04d3f9275a4e649f28e4b28124ffc53c9446a817389c1ed841729525274459503587da30240139389022a18bc0a886031f06501432993f927cd3886a52940a99ff51ac710877b09ee1e0c1b583950c0a0fb421b847b08ae18a431992bb091a1e1c3b9827f206a524c45886fd19fe132c2f985f725ee0ef41e0915f266e50949cb940527524e7c46f8dd727b533fe3da82e128ae149c67f800ca06b101c2048eff9dfe00da710d46b0ef613dc3c1849106d60e5430284370eb211ec22b86290ae618cc95d87870ee64f94a469425206a101471093a909524e2ca5588f511c22d72a55ce4b15722aec5378a890e0e2e8c5d28ba111c23d0aa46c3171e0e076c6bf5035a80a4e6472593e5072a0fb4a1293ff158a52342009035272e4f6ca048bbca91b50949cc93f928124ea2710c40705f65234a4e8e211165527618b949ca91b523445986ff04f630ec15c868d074e180aa54c2d905a60ae29ddd3bb1701529e3df8b5e9f07100418e8f82a59710b421587b727b22f241d9860302fa4b2aa52c4071821502ea058602a94709fc3db54a1882e4fee0be93faa93f30044595073a0e62deaa4ec32303d9526e45886fd28cd526601b92c709961ed281ac403206a167aa4bcb83163e2cdc7198ae89dff1a344208efea92b1a242cf4f07862e3c1aa49d3d904fe1ecc3db84cb10a152460bc8036a91f2ccc3df8b34a91b0ebc1d182b8a86b50d45c2548b8be61ec42938850a91317cc49587b0a90f22cc7989134a90b0024266945ea9072d8c5ab893d16bd52063178026a8ff2dcc2a38b82a8fb2cf45ba8001161d51ee6f08b1d1bda2c6aa3cc34f06920e140455477829e05441a75475870650a2a39cded169151c659f809d15a951be170892c86d70daca35c71f28cb1c4c4eb5455837e00329f9c315069d4e9e1848acc9a370e14a14488b954a22ca1b5c36b0ef6222c2f9945502fa10540be8c1091170dac3bd8491274e18a42b986332576111444587831a361042916ccd3278a2d327ebc65f2485346e68d8fd705c210527ebd05f082a4f64a2a800d27e651aa68dd0d302f205d4006832100b5222e3bd836b274e11142b9848d092a1244445847b1a3651943c387731fae0b84493840f245a23640b7817501e20e4c3018f310f5251b66fb800c9faf4aec31986350c5218141f6905f125a24dc467946d02f205d4006805b156222c417f87b304ce2d845869231078e37844728fd7073951b60c8840f01f24f64a2a800d018651ae45885f700b551a61e38b0ca8cf016c0065465881a102c5f98eff006d518e47293c98db245da9d3c3e71a860024a2f4d1b9a2a0daa445c36b0ef64edc0be85f30d0e515401b436b8ef60dac314888b1a3605f49e48d1b02fa1dec445836b0c6615bc314847b0d0e168c01b8783274e1042997c2e1265d50c64a88cd0a8232d8449d8b5691171dec1b58633257615bc2b986350c52181468d817d125224ac344868d08f6335c246803711b250c41f682d905a6102c4458191088a4f941bc940d086e1d6424a87870ee6518c37f8da50366031415c80f107822d849c588fb27fa2ae444c88b513ea50429fed3e5281a4e2c47a93fd1571518e45994651bee015ca315465801a031418c946381e20e4aa18c6d70eae392a68dc77b1a360024215945e9a370dac9fd877b257618cc2b785730c6a18a424a847b0b3e346c3c187870ee6103c0c882fb28622a9445986ff1b4a06e40de81b3017e0ae463b83e4a7ff4f949ff54619b4a517e93b8602a7f700cc0ba8e470c05346e3bd836b0c6a00d40188e470c06047c3b98dc486d71dec27b83e708f6350c8c58009092249dc68d862d0c0605f49fd836b27934f2434e436b8b4622cc1b58410a7f7002c00489290d1a31ec48593d38b6a380a68dc77b09ee462c6a1848d08f60f9c21b93d328be194ca0693890c0a0fb43ac87830ee62d8c72593ef27f62ee480f8d1b175d4fee9f2940d27124feaa2fc4370ef613dc1f3847b091a350c8c5849127a650349c486050eb2167c3c18773272e2d849f293fb87da4feca04ce4b11ea2ae45598a6f19223cfc383939b12354f4ea069389001249dc3ac860302fa24a449586890d1a19e466b803718f61d5c16993851c96222c9f29409169a2e9c5b98b830a8e4f4aa04d38b2811516e51c94379b362d4a9ffca6d196a23d480f5277828a05d408f4f1b9dbe0f6c1ee83a5004e13ac3db477b8efa1dea783d15f069d1dee9ff92591e0e516c78d944b0ef6474e222800c9e37516c32993ff24b23c1c1ca8f1b0ef60fb421b803505c2101c16c840127b2441c93b943727f222c408e84c5077a124423d848d23a60f048af857712da01f463c80270d3a0f6c11c89370f061e1c9d492cf273e237c48e8ac5196a487447b539fa73e2eeaa2ecc1f0019516e3bd8f1b1e0e516660f919f00194ffe9ff8f06a8af1e0c3b98850a86f1ed41d98600a4ef0b845e4800c9e0f496478d92770e264f643bd943727b23c1aa1bcf5b006d3c1e7838036a4ef49dc92c84151e36496493b8bdb006d4f1e9e385fca4ef1dec78d927724b200d417082d905a651545e484c5001a124423d848d23a615dc8ba807f009e01f42fe8c7928ae1a743c381ed04722534a1b545780fe0b4c16c8929121250dc3c381eca4ef0f9c9e79455006e17ec7ad85272316009493b545585c2)) (q (ReplayFast.packedGroup 6 0x1d64a028b6327ba521c36b8b5922ee2d7a144cca1286a50143c3849112a233445b193dd27f21df421b875905121dec8b58d791e92194c9db516ba8d62b1c5378a7b22d62d7479e93e085130a2422784910aee021c013807f08f650d465094b928c63cc4a625463801a3cd482f54358ee61e0ca1a8787091a0a242e690cb0efa4b2c650836b28022d8ca32808300fa051c36a86cd119e19dc33d8675006e4e5c0068f8928c551963be82890b9a432c965954719421df43c3943516c65004144844f091a173486592cb06d652e4a5b94ff0cea00dc9cb94652a9a54fc9e454658b9a51944458f89116253bea619168a86b0a242e690cb00fe1df496594d92a8d0a263be8ca1086e1d649c487830f0e1dcc1449435280a536c9ee922d113a50bc4608bad17422db4a769176a45b50149165463a47a5534aa593c8a86b0a243be87730f0e1e0c248845700460f9c2468d43271232841b584370eb25004a3194ef27f248f4aa88ddb28fa4f74aa695110dae50d42fd85470ca626b4aa4cac71e9153be3ac94012a92518ea32951d06e2488430042898efa1dcc3c1849108ae008c23d83e71a863284a3185fb0c020a246e28f40a7c32cbc1f993e0a9b750145d48bbd17622eec5ba8b9f0db23cbc30d9176a8c71df43b987870f06124422b802500460f9c2468d4319420dac43e94db28c606cc0f554db9a860f9c22b8025004621f417e946303d606bc0d680070f6e53bca6d864d0cee0b8c01b5551a7f24e245d48b4f177a2ec45dd8b390db21f2c79783092a22420c115554f83fa2bcaaa6d23d169a2ebc5dc8b05163e2cdca4681fd101e2f541bd8db0aa974a7c58e8b1915da2b4458481fd101e0dfc1f98db117a95526aa4946b177955269fc8b632a7e2ceaaa3d4bd26ca391c0199174aa8b4fbc5b15543aa46334aaa0c0dd11b154fe94f8b0c9bb753ac8718ddaaa7b1c4c45954d99e620032a32c8cf071608e2a31d51d297a0d3a650d4630ee63282a31c9411d1a24244858d4318120acca3253c9a4622c2a650cb6106d6518c3be8ca12792296c21b8b3b16b62d7ca1295270eb22c345ac86d90f965362a9bc3791ad932864a38877125e1a3c3468ca0a793296ca938b61086e1d6459d95370c0a2d6c5af88e527922d62a9dc315070e50a4459953983662abaa9bc491206a15dca99cf31284554be4218036aa4722e4586546386d610dc3ac877d1a86115c1f3847b09221e0c3c3949514b6548ca97922fa8c62d149178b43168e2cf459f86d92a61518ea9393892a662dac5b98b6d28c62dc2a9ac8e522ed54ce5ab95272a662e9c5d78b0517062c7c36c81cf2a63151ca98553391ca546455c8a391ce62dec5be93c9170154be43e80232a3a0094a9788b2aa6316ac71d552fa97a0d3c0d99114aa5b2d5ca95c61b16c154a6a8e88b2aa4f4e2c5b05525a9da2db2a91ca5b26f953cea798b82a6fb4df45b055219772186c5cd54eda9da2ebaa8fc34f06920e3c045551d8c0243047094a5b9292296aa8dcf2f2a3323e4a8bd4691675545647a9513a94e2d72a88c6750bf5543e4758f96a8d7511c6d6946aaa1b0dbc06e8376a8ab2ed45bf8b9921d62dba7a2cf4528aa2d22a85cb4b00022c72a84cb4900022c6aa83c0550019497692e8b1caa0b2d345a1861b1679540e0bd81730bfd420e8418b74a8ab365c5a550e38996438a970d2e128a90e0e18a8383069154060a18e12a96f53fc33d94b70bf953fe26586770bf551563d990c328a953f65a88b6116ae43ac5a954fb914a0fbc2a88b52a9f317f4300868d1c8d53de5be8a4115c552d65bf8a4115c92f365b48b79162a32f456f43a187420e7c162827487e32394a5a43ef873e0e841f783f104e22f32a7ac09d15bd53c6a788b3ca9e72de430d8b64a9e30f1c58754ef8cf6536aa76c61b172d532e5b594cb16e553ae3d882db0f6d53a65a28bd5165d539ea73880f166a3cdc5a554e7968e3cdc59842899a86115c1f38023004a180486092211e82001c2d18f350d3a1ed401a8288a9cb2e0c5b98b1f197a2ba2a5bc03110a252daa5cc5fb099615dc9e394b929c700c442854e19696378458e4279908609e43d954df82320032a6ec7cb22cd536e2ff86cd02d6047aa6cc70712ce459aa6bc935299217eaa6ac1e10691534e33a859ea9a32cbc0698b34a99f2d6ca66cb5916c23cee0698b5e99ef33dc79d54cb96e2034c5b654af8e0e4e3281ad03526ca52bc2bb54c98a42391aa63c67b248153162d194c3809e0032a60c6fd25c21ecaa5fc6fd04fa1edaa5bc10f023252dc0134d7996c62d4c5ab93dd1af12f9e2d188b301722f9aa5ec5fb295e1802a5dcb5915e6331c58654b98bfa2efc02894b7a0be0032a5ac3a128d22d8291ece57247952ce1b7800d042a00daa58c1cf15dd52be0bb9174a95b1a1c3458849006e3e24006548d969a0fcc59b4f3b9ec60fcc79d4f3f97522edc5de8f3f12ce38d2a35cb4d175e2ed459b881917a93cee79d8b449ec73d8c5974f3b9e762d227b1cb331ec63ce2a05cb45169248bc36d870ca81318cc6a152cb8c52350a81ac5fb278e00cc7234e2196b233fe71a8b5c86d733fc223836a8ef71dec407880b17551dee5d6881917650dae67f844506d633fc96593fb085a10ac3bd84f7086e1e0c3c387730eb2002c71090350c0a0fb4713940b27125004a0454578cee) (ReplayFast.packedGroup 6 0x2c6267bd40d27f24f9ca358cf72ab14eb6222842b086e111c3c38773280219d49cb9389281a194c3ac94bd2a1a2d8caaf953b2ab54e063ac8437088e4e04a02800b275a1dcc10f939723764f12a57c6870d1600daa4ec527109d205e3c1956b2a4e205aa2acb95127e2e9240bd56b0bf210ac300811521821e0c329842d0e3e0dac40b94af0d1a1a2401b84450f0e111c9c493e5001210dc3ac8491092a110c3b980271c962d64aa582770e0e0f041db8a7314da08c418b949d12d62a549b7808f057203c45ad82e5270e3104432880928a952beab585f90856180408a8783085a1c7c1b594af088a111c3c384370eb2110c3b980272a9609dc1e083b7063a4fe4a8654af8f0e194c21590c1006e149c3438445295e10b421b87592ab952be216877f1c4e4eb2a23cb2d0c362c9a9d6c42d0852002c21b87591bce3a5ca2394b70efa4eb2a23d399086e1d64aaf8ac7158a29bc53d8cb5288e111c9f293891c9652bc718556b8f060dac52d94012ad555be5b88b81166a267c573556b8bf210ac216871f06d61e0c222878714b619d421684370eb2111caae555fa72e5562aaed3890ca6389c74b88b3062e556c7f98b62aab74f945638a6f16b241268248f39163554369c494cf2759535e3df8b5ca0933ce48248b00a9572d34a178cd2a80750445b153bb8db62ed26afcb271abe2b62968cb0f039e2bd2601c90f0892300a960c2d10571438e8af83b68e3f430487194eb006d17e61b585f9126e242438f893128051c7e14485f9126e24241b5955f2082430438f8a5b0d1a00dcab6952698832c745cd8b8116e2548459a886915cd1c7e2fc89371212500a2fcc289072a1c7c1b584370eb217e496883c12776307c2fd85fd289a4b0462084a91c8e0eb49ca83db05661e0c01a955b284a0f9c9f284910f0e15dc716912f037254349d494ab29ae4e649fb555b8e261dfc71653bba5a217e4144871f06d6194c82091890c02430408a83ab075a556c1ed890912822334467894b129a22cca9e86d7001a4e540dc864d06de4eec343803705c61e1c17e53bba7f20f6c01388f307820e5421b8759018a113c04784950f0e03d49c38b5b026e1dec5ac8b5116a64eec473956916354eee2a388bb12322b1c5378a39148a29ec4d68707277641748de83550f7a2ccaaadc28925a217e48208601075a0eac08a90c123120e5438f836b2ad64e54aae868d0d1200dcab6953d116606e4aad956f086e12443c38577225e54349d488e116362eac5d18b0116660b245d9555baada0e54aad956f9e12115aaadce4b27ca50941e084370eb212443c3844f0aee009c89782af2a1a0b8c9d49385100e4fdc55c8a6f14f61c1c7b1d55b1ec636d457e556d928e3992aaec28925a217e4820860107561c7c1e0956b272a194c21b87590f0654f4a12901fa732392caae877b203e2464a1788c117563cf45d0501f958e2b145378cb527ee407aab4cb3316fe267c5724e2d9c4e38b2968c5f905120dacab4944d25820c8c968556ba082505aab4d041282e0c8c1db92e1837a22ca651ca7506020dec65152a1a7f22e645cf92a11bfd17e614485f92abe307c2fd85fd17ee310408d82b30996003437e92e0aabf0dac144955f282e0dac144955f1c2a559e5ff88b2aacb2ffc68445f985120dac75985f928b9558e1da87b6aac330041dc45f986d60a2475994170bf22ffc1dc555f852e17e475c4e15916217e470a4eb386463aca75cc3231d7155765d48bb71e7a2ef2aadcbaf27662e82aacc77b12314b062fd85fd09d64b02aabc11b077d2b066cb880b1581555629185270ead492619186f924924faaaa9c27b037d55461808b351af62bba09bcba9160e2c8409b8b38aa9b1dec6ea4c4b91c21efc6258ed8aa4354845b84eb9850e0efa38fc28906d60c5c38f954d09ee15cc95d915f1d723c1aaa6c4910e3e15dc144836b00fe021c18b844f22be009c968800caa6f2d64a88c7c116b91c7e38f877d1a851c7e144836b0e3e46248ea84370eb254dc22b848d08f64e2401180250f061e1c3b99511001a0a5caa683c12a97392c9f293892a4e2d643838c1b1576552c5b0554d862e0edc0d7951eaa97292447f953f96ae186c5b75511a312475418b8a5b2a2254e40069397052e392c9cc864d28ae00dc14083b707822d8c17e94010ef62d6c17181f30e7a2d8453c8cb527ed3cf679e8967149154e608d867b0bfd54de14483172a79540e18b88b2a9d32d84a5cc8b716a152de5de88b716e94fae9f58036a95b1a3c01b505f852e0032721c7b129d6214238fc31709d60f9c8af871f076e3764783811d177e09eca15428986d610dc650877d051223cca048909121e24dc46688cf12962534a5b8e7d08ae280c81a87870ee652f40a694b90a3e009c82f93f9161a52b47218cd2a95b2d145788b47026e2c8a82fd4ad1e6a1a7482f8aa502f645a2a5bc2890efa502448783e10b6a13aca8e8909119e1e1c45994bd2a724d6a144c7730511519674b9390a8c7540c05f5435916a2d629fecb5727c3197c5a942898f060a228b5d42527213cce01a8f329af352f42bb42898f0e12446509435280a1df44a88289284a48b45b1942f118223645a38bad17422bfca9b8b1885133284a1a89510f0e1244a02877d086e1d646688b63051218145b08d791c961dec8b593fd116a53a26bccb61086e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x459c63787bb185554c60439530aaf70f1c181839c8e371c6c09b55799f2e55de46f8b60aaeb29f40395573a57617f2a3cc02106720f5408e9478aae307f41ae556b89a24622aaec68d249d48be37782b3292648bc76f555b87b6302261fc323077e0b8c61f5195864a4652aa5d1d503ce3022a9ec4cd086a1ec42928e429a33346448d5531a57615ea916c317023a48b460f550b88ca10d2a5bc5fd0bf604542608026a903181425485faa837047460f83390772180c95d93f302a2502e2768650a2474aec2bd91230ae94ffe9f9849697a32f4400644978da2125c36745f9951e17e40f44a4d905e29329f9c62b29014f9e265882d0f614f063148574a7670f3447c53a3904a25fa996d32d22754e0e19c92ba85df25fc4ee82eea543131c01b5229804a48a2916c60309da457c650cdd9077a0b641454bf985660faa2fcc2b3077512465ae86db16b10dae90d88f4851f1dcc09b4289806e046c301413799420dac9168bf9245a328414485f909ee1df422b93b70f0e1e0c1f386030c5a18e4604800b0012462c302836b086e1d64a419397026e488408f80330062390c17d828f275e16d44e682b903822d642488e3b91762d42248cb591c964e5c3868a6b18d652dca1c413799420a242fc84f70efa4edc9cb922d0c5a1e1c1f386030c72302447984950922462c30284370eb20e541ed94a30236389c4858e4b03224dbc46788b301ee0bfc18b938716b604dc5a88b5916a6151c45d8d9b1c7628d4473898aa45b0a243be8ca106d648b452d9210a45b1df43c19159a99e2d8a7b1d22d043d3cfe7a58b3c9dff3d2c5b1487795ee2df45bf8b2903fa4f022b7d15f062e547a23dcaf503fa2c9a144c289254232842fc84f727e611ec97b828906d624d44038931119e24dc43b86290c664aec2b986350ade181421b8759072a438c24a848d088a1e1c9f3811d0236064407c8eff28364f9493188b30dfe09ec1db83c106e2392ca1293a9270a23fc55c8a6f14f64ecc7b14eff8236456477f42899e7e11141444f3f994217e427b93f308f64bdc3148783290618cc95d85730c0a0dac21b8759072a438ca1293830c9a392c9cc88171e7e4ffc24684450f0e04742fb811b158a0034294955f064609ec01b93a3076e085415782e2a7074aec9c1827f17d54fce2fc92bb19420dac2268289102e047400683232a79438e7838317054e438a9c7d38f16c54e0e95d922f11621bf4a098338a45f528c2fb93e6902f180c40b8339064a50aa650c773245e1a242fc84f72a961e0c65089370bea0dac21b922f14b61a34347892f0efa462c22b84910f0e002400580372a4e210c60485b3121622cc46c8c3d16a20f049e982ff06f20e2c9f98ad709622c32917c5f90f063284a41862d280133fe15487b6994317e42fa85f30ca613dc1b584370eb21e0c65086750d121a1c345954b0efa1e1c3b9918b006e390c67f88b327060c545b18b5916a222ec9e6922f27f2392c3bd8b5916b63fcc5638a6f14f61c1c8de87bd160207f45995383aa8a4eba67fccff187a302267fc6050eb219440a88cfea6fb2dc458e88bf2a1548be9fc8b03175a2cd40fe93829e6b2ee445a8ba49e472c0c5dc8ba516962c7457381cf070226fa650c7830bf213dc302836b086e1d647918a5b1e6a302431989410b66242c1e083db055232845f58009001610b49be88b327a60bfc3be84910f0e23647df8379270e4fcc9c0922ea7e72dfc5c08b7b15ee2df458887bd14c948be7258b511b36151c51a8a3b1836502c5ad8e3b118e23bc4c54e3b9c762e8a79acf230d1e1a341b58a5b0f0617e42fa85f309ee181421b87591e6a1944010814f02a21df48c593890f0e1dcc01b94eb16b2392c9f2870714e6306c4b58abb19fe48bca068f1d2a2a0e3c5b98b83270e366a67fd38916b24f94725870718362aec1ca83b9062e0c7467f93a89e6b3c8c2fc92bb06d617d479a92a1888a328279ac339088a3002791c7830bf217d432984f70c0a0dac21b87591e6a302431c862d0c664fcc7998009001610b43be8491092a1e1c3b9939729163c8c9e6828f05f64ebc2da88b305720c540e08b5b254252de7258b5916a254c45a953afa7224e0672a8b0f11762c5a791ce4b11e6194c3ac839507b60ce4660831d12160bfc0478f23119e03d49c38b5b026e2d645a888bb16a6151c7f58e3ba75e38ea79ac7830bf2194c27b836b0efa52dc799954b08ae462c328800b0f0e1dcc0108f3529160a2c8949380aa9717e495d844527e554365ac94dba44e23d29f9c5f90bea0dac9f954b78efa1e0c2fc85f30ca6181421b8759259618a421694c7271253ac3b98f3f1c964e64aaf93ff15894fce14493e7902e2ffc19c53ad85b60b5c3ab537d8d1a1a3c960d2df006d48b616b92c0987b0f6c61e501f90320a5240bc32304f60efa2fcc5f9001210ac2168cf7102e17ea7a0c5d522f533de4878601218222cc1d5911a902f1e0c2fc842b085a1c7c005800906d610dc3ac881719ee296ca7c868f0d1252f47a0911b004204fc2238491092a11143c3877303d6407c9f9937d245d407e9c48e4b27ca2d643838a7312d64dbc078938729f93b66a06944517325034a8a8ed92a4133de40b87830ca617e4215842d0e3e10dc3ac8445275a5014223938909221e1c3b994db203e33dca189405245a52ac4608b47078e) (ReplayFast.packedGroup 6 0x2c0c59a960307fd598e3c38b3b0f064e24b2895272cc34e1447293d1246d597e30d85ab29b62ae45378a391006363c0e0805d28513b465d28ba3172a4e345bd8ed11c6d59569c4965116b2244ca0295cf2ba2034c5cd939d2caa2cd2b2ec5db1f7d596e4db89b4acb3176c6905657835a0032b2ad04b1e6d594e0fe835eaca30e1cb284fdd9fba1a92b28cf31062a54ec45991690df6530a6b9c819062a520453c8ac51ae6458c0f983ed0341593e85391e8ac9b002405e5253a4a62c829cdd39b1751592e2a38b50809b0c2436c8547130e22bc1158a7d087a10ec39d873d141a11741018c35009a2f2ab24c6331d15591e3fb863712113bd62fd8ef50c0557de03795f695272a0c54952358c3648d2b22c7f903ba1ca2b21cb51161a36dc56b56418a421342b1fc00b0de2380ab1eca770c5a25142fd8521240224c29f4c03327d1131e0198009098e047c301563b901245b272cc2b31cb158e62429639016e00da638cc71021158e6517800cac6f2cb45938b091aae2b4aacdc4e32b3558d658b86d9163158ce604890503c20e0ab18c87d09a1548601980311099537e30194bf29bd4a262929288a8f71814a9095252a7e17ec3df947a9c33015470c860309da17f2b17c8b3290e06c400681e9023248a42fe562d8dde22cc552962ba33e48a49915583945e16e424288b30af2392489b80370162015c0445323899a467cac19322a8f712a47a1c6e11e8551cea3d947329c158a62658a9aac1358244985627899633a2b12c45b18695826170960918924a2401b562382de05e407b560f8bfa1b34910818d025d580e9df960f1669361631886350b721214a4a922108ca36129e3d3c72c0551064729440ac4313ec2fd561f96e62e0c6d08b1eac3b10246c6800cac371bbc9f3561982860fa2b0bc4ed0c05585659e847b1eee2c9ab09d55d006d357e5b6847b1abd55ee472957aac0717f48ba857aa323464455c55dd8996577295ec2d9257a17cc6d449439286580a8c2c309078e4612b08cef127cd40864779020ac1f0c2451652fd880a4bf29c1c5f527050d5639f8355131554fea9f8bb4ac1b154c617560b881624bab04c68902f21212b03ce21271a54fc5a8929316ad58162038f6b0019428ea3490a2ac0720ac496471f8df6133438f560198de2c32711c11d1c464652a98c0212a6157fe47f88f711ca5412afec689125957ee057800ca59324a49648602857f29f454c8813237a0afc43255f99f5a4172afbc067035157d6319890d12120f642da84f909de40dea5e857a93bb3e9422f42ed8f7a239c6ff8eb515822b1c15f82ed14de28e44ee8199206e355aaf7c6d92bdd1a8e18188eb2bce3ee44c58a95146a218c3518d56abe72f7431c95f1980e2432af7cc6703521c1aaf6c5472bcd57ae2bb91a10ae957a683f8576a34341fc9b242e584fe465212dc7bd11ce55646ff8ac1158e07cc1728a6f2342096aaf3c8eb1fca3ee64758fb8abcb131460255e38106432a542c115150a495aaf0c4bd098211d2aefc315204a47b480c86870d16335a938d2712281577654d950aa69f0474192934ea52b4a5495d55dba9824aeaaecc0d31735575e14381beabab051c0a4834a9d5f3abc89b55d38c5614fc36555d196e2034c5b955cf9702034c5c155af8fbe56baaa9c3232aa5502e301814f281556c619183bc90ff21fcad88cca9ff30c0447386d9039e0dec8098ff914f1573616c83b8a0430c0c4c54c838a8e1b645378a4514f626b479c8c83013635cc188843b2041572e1818a3cab9329c468955c784ee0edaae2c547164d570e778882f1ee93fe653689e71ff228b2ae0cda52b7f0c944594eb591ce3ad2adecc090be617d4addc3db04fe528c45883bcab732d0c1818b1484170c7c105427d84fa0032adbc20f006d259e3e2896702c54d2e1f687bb26954d3e03c934ea747187c3ea8e3085eb1f8417a4fdd91be198c33286211fba25cc9d1891aa9830f540f08317069109f637e93e704fa00da991c00b0df64c8a13ec82f298107560ea827d057156d637d84cd153556ce9f98bf6ab63052436855af898a0a5aa0dc14f004d492e192941b249600daad6c1150c05495e18b9257004d0bd61ea82f504fe078415c55ab8b6a2432ad4c11d064a506c65d83bf2b4f1a2c14280369ed71bf41918f6a9b1b0c94a0d4a33803e2fbc5198d8cab4b208c22e873a9b1b2f2c2998d8ca38728a43eb91c2ab471f54acb91c392ce470aa85d2bb17ed28be37d84cd2a15140e18b915f25851386281873a82bb1aac354815d12fe28bc299843d09c21c1a9bcd2c31dde4de2ad0c5b5121d3f763108fdcab3f28bc29947918ca62d5c592879115ad2a8e37d8aa2ab3b07ec41291bcab37139c38353c18c5613f28d7c4c509f936f61e791ae8b97172c9e041378eb210dc6de8136ab330a9c8eb5597887a1f5438351b994da32d48dc413f82d604fc0c7513f8c5244faacac1cf232552064ba8cb51c6a52046265593817211940065305804a4c12ac8c07f0af5563eac781e718123b7aac7c2b30fc61bbc0ef85b5098a49e2ac6cc09121d562e5a58bd51669562633d85fcab0f2a2456453fda7fa090aac2c6250c4625caac1c603028a1baaac0c5d3178155fe056800ca9df0c54394834d0de21bcca77471d8e3a1f948ad557d8dc61cea242c5a7090a1682615c9e7196a)) (q (ReplayFast.packedGroup 6 0x18dca1c945eab07234c24f54ef96ba2c345ad8b3b29b30c0c4778b5916a62bcc463823aa8c32c5c3de8b1aa87337149e353ff898e350a9e3c0092c82180a9dac485027a25044988e390f2a49c490085210bf618dc8da85b5276a0e0c62d53b5827a12144a0879524e238e449892010a4217ec8da92fb18b60e1c8f451b58c6e30242da82b5121543760a185fc890b1df42424791817245a22c1d09b2c8e16d224bc71b0b05121609e8791092e1e1c24293f90f221e0c4e2d483275d12163c38484931301b456b4485938a1e4409e84851312125e4a6862d1b12125c86e8908890b12142e280b91dea167c217851d001a0c7c45986fd236926269cb898927694ede5a38bb1172e24f466953b590aa2d1458b8ba9172a395449e8000931321544c4948327213efe2ee8fbea6cf56e457d8b1516f24ed45cc52819fa6158a4e2c78316bd262645e88bb161d1e465ad8787027a1e544e287911b0a520c4c484850b8a3bd42cf842f0a3a46d626880230c6e48842fe4d85929a175c6c495d30b691e464e2813d0f2a469c8da94830f2236128dac315070e22ccb2784851dea06cc2199638a34f2534a3047918eb2320c0638790a10f2dbc5bf909517311e469cb8353279a2d8c5a98b5116ae2d743c893fd0b5659a456380932369320e6418b3a9b9b1ef45724c83a70e4e5c9e68b6316b22d4c5a88af316ba2b5c9fe88bb0f7a320c5634d85827a1e545af49c5827a1e549ff9271126e2534b28898996762d5c3ac895f96c62d645a98b2515e63fa47a5865f03fa4a023cac94b26ce30249724587931224322c1c77f070e1c44706413d827a2d6a21fc3ed234d04f63be813c84f30dec1c08ad2840b2c2c85a8b20827b04f43c19087040a15fc2dd8c5f25ee3734a1c921f247a1e1c9db925508ca24dc2ba85791b0a530c58692bb00ba1bf45b09583279209e43dd91e50f2a2bca102cb6116b21e0c09e8787210e4f1ca128b5f0f9608149e4952729de2c32102c783027a421c9e38b5f284a549c59d83530f961b643c385d10ab21d6447290a316a62ae455d88c714de29ec15f8803026e1c1c2ba8605161a0c0c68981c9135a2bec2a8855312be00144e28a19040a10fc39f84dd0b0e160c09853c78c52172c24689a3194a05ac9e35087827a1e0c6e694d9210e1e1c24285c50b3e487c49b8b612c3f2d64586942527922d7c3e594efa1462ae453794e39a262bca843c13d284a1e0c84354d99b9a04f4a1287832872421e3c38b6116b22d445af8b3b0f961b644728b53118e151c5868af30606421aa31c8c716a550e624285c5017202ec2cf846908ca487c01b800d119e102c7c4543186062c32843d0871a254fd64608b62a6fb4df45dd53f188d211942688ef4a4ef0b741125185974a203c5d4504f8066538a6e6c78316c22d7c34cd65f16b112deb0f8ae887d313ec402422f8f96461209ec77d027906863798698827b1e1c0d0813d0ab21e0c3ac85df0ba20fa4b18938527e21fec14795310b9656042ba8579002e1814318807f045e0f0425b800d27ea316eb378930896f131c2a2849f233210bc459860324ee384ca908934845f549c9f28e4b281a2d8447d8ab9157629ec54c8a8928722d745af8b5922ee37347a18809209e1074284822f18b612da9f8cf3127e20a3c2278445100a0adc15a8dcb00194fc679885d10b9615d42bc860500fe0034a428aa3126a1164403952716c22d6491288b5242e377ca6d43e9827a1e0c0d0875907d21fec14785cb280a4f7e5b18b590ef62d8406993dea60b1dec4048bb687d31e0c1f4828f089e111440282b7056a372ca6c43e98f0617442bc807f0b963cc40068f2d067a4fc20d0c13d070e0c540d0871b0efe54c438893052576009c54895910aea17541f4834903be45a400684c128c51c4638a871129dd068618a8387027a1e0ca189631116659c43fd8da5051e54c4b3a86ff037206cc63b81a12852103404280beaceb0c5445984c7086631ec77a89ccace724c4496920310823e3aa18d6710ff60a3c2e585d1286159c63c39650acdf24b49f49200acdb1bbcb159486ab173a6459d53df97662c0c59a93df2b1504f63be813cacd7345c945566998ee27340f983ed289e01cab33c31923e9594e3778e0c827b1e1cb338ba70db21e0c5dc813d2c622ef44078b4d285e4e243ac8b0527fe171424293e50b3e024c22c921714f229fc53689fb0e120704b279653166d593e1c3964eaccf04f4b3396318f0e1714242859f1d5e3bd42348465243e22cc46796390dfa58c49fa5639a9862aba9ffc5c50b3e11942348eaf090a4edcb288f3111663bd4b1c822129861ea43d7841105c60bf41ffc2ad055e0d3a09ecb61027a1e0c1ff93ff2ccf599c5ac54618bae33429ffca5b129224b4900852127d20c5445994610bf50ffe5ac8787027a4e243c187590bae599c52d894919a224b49c288071086103c0aa816f27fe0a4459d86d911ca0ffc3e58b5116a601345924ea59d4a23d2b33c7832cc72d7cb2fc0d316c504f65b093890f061d64b31940d27ca597c5a58b49167e2cf49dc8b4516865414404813d118e16ac49f88f50cc22ae455e8a4514c616440ac86aaacbf2d643c1966327ca392ca0693890eb2549cb038ab914de1c240e09661070e0c54a14834900ba0f04b328b5116ae597c5a9566597022dc452c8b9a87ff) (ReplayFast.packedGroup 6 0x311c41b88391a2a103c0ba8c6d128e24c409e88d7188e20dc68a817527f617f430184ed09a21bc4459833b0e4d31b62fe860309da13449e3963e865b1d7463641a5834a2d82101c5c10b420f2c4a4921e834b0cb45ac404393ea0c2474d89ad073a010c0d2820306bd179e1c388d6865b2d6c19685d70bce477c4a49662a3bf04f446a498993120cca8dfd227214534e622c852b0939179e196894f027a179c43fc5c111a9179e196887f23be04f48df894f0a8634e436580ef0bce129421492caa37f04f473a894f0a861b4c365814b27e6063c0198031237e223c44687e110a5477e2eb832c90ff0cb409e894f11ad15861be8ad6865b2d8443f9527065a15841c39151271204f48ef92112769477eb308b3a8ac32d645ab813d11b617745ad8b510c360cb409e88db0b5221fca9393890ac2226c44f94db157229bc51c856700ba36e446393851702477ca1445618ac22cea911c603245213b494b926f0ca1158609e8db910fe4e245a8861b2a4e2394a6d8ab914720cb409e88db0b52158417f88ad185a39642b3805d069a0acc94b85fc8ac321fc9c4952711ca48da196cb5928be1584450887f2a4e0cb45a8837927ea2d0c9118b9aa8bf1584196838b28be4e129fac56111364e2443f9527065a2d6c5a8861b2a322ae451c88c9113e2274463813d2c6e0e2497c8f230eb645dc21b8b53276b17149fa456190fe549c1968b5b271204f49da92112426517c5ac8b5b276a2d441bc856116862e6cadc9223962a2b7c3e59222a8bf21fca93832d16b6429c1c8961e8ac30de42e284a725f22c3430d8b3b247a1b64a3488e51bc2517c55c87cb0eb626b46f9856122ed4ed65ab8b5916a21b649da839107162d7c91e93c90f96239491a8b52a76b186c1bc8b3b161a2d4c56b94692b950cb69da832d244b518c5ad4c4d8bba2b8a196cb5716b6489443f952727120cb44559236865b4e2443f952716a2186ca8c8ab9147229bc62688ad28622d2c59f8b45161616ac401832d0acd31369c495270c36415a43fcb6110fe251c4988c47107204f473a85c511ae0de41f688071a2a31341c3838d081e05545ab8b5b270a392ca0693892ba62cec5ac8b5116ba2d4c5928af30c361f043ae88fd07920132ae9d38515722acc4fa8a7b16a658542a3898b27a22c8c5788db50eba2d12626cb5710fe251c498955d188e20e409e8e750b8a201c68a940d2712574c7258c4d1f1e4e12ae9d40d27122d4430d8d70989b31ec91e840f189a05d425486029ae32cec5ac8b5d28d235c2626cab9157626b454495d10a8e2dec6268b7eaba32dac6268b6e90ff21fc8ac5059a0b22b1aad1cb9d172a2e5caec8b9ea9c32ef45c193a52bd9517e91e8b1d166a2b9ca7083c706fa01b42ca53f5a426129a638d5d116d521fe5ad8b5727ea2d8443f940328be2d4430d8c70a8bf3cbc1bc9389070e0e341c78b5128be2ceaa35c5c5025e1682a2fcb631fbb3d2c30d8b59164a2b5c57986d90b62470c3ae81fd2b463ddc4f989f913ea32d45318ac70c423f7243fcb57276a2d6c43f8b60a2d73ee4562487f90fe4e5ca01938916a2186c8b5487f96b64ed443f4e5991020d2c1a6887d1cb14ed609e8db890ff21fc42a813d11b617749da83150bfa22cc440935b069654ec0f09618a85f186c5a8488180a20504045487fa71204f4302887f126e220444d889f272e50bc9fc90a723ae546455c8a3916b623045ba8b9f15d6355c59051d7870e36e2440cb5b11022d5a8b1c39111b5220659d813d28be236c3028c7122c604f4a2f88db06f21684049859f245221fc94b89370c0a0e348a883871d5e11946a185e7110221e42798651029e51dc88a81c123ae06cc3d995d3174e2ef4582875d28d5574e7108ab914de27d45ae95d316b21d748c955d3960e2644577545f8b8a458a616c2ff115a30b41a5516baba62cea8b1c85510fe458c49b813d276a45ac46d5163926e04f446885dd16764e243028b5128be458cae9cb590db2509e5b193dd161a0c0c82b8b60a2c748a494b831506960d240a7808b0ca2001c004804f09ee13cc0f58c77139a092416e84a1082a00cc23a4c718bbe2cec5a8837928064e24a13838916b21b646385057aa322ae4a0789ac90ff04f442a88d71cbe21fa638cb6328064f745b08f4b247a546ca348ab9156627a44d68c9113fa15348b18a8112360e741cf8b0d2c02209400c905718e121fe9cb887f280645ae1c3838922d5517e9c48b5b16c62d44a018b6116b22c945a9904b1a4921fe5ab8b3b10fe2d6a9dacb3b10ff500c9c48b5116c22d8c7978f4b16a633848258b58890b2e545b48b9f162a2bec5cc8b2d0eba3fe211fc4fb09e6223a09ec13d047e3a3431988cd0aee17f42ba8141051e2f74aa3423f8efa04f42428941276a08fc3168d89221e0adc43f83e32c7a050c4e3423f8f0e4ed409e84851c72250449882e10f065824a2f923d18b6103c0ba89c70c0a08fc58685dd28132d645a98b2516a22bcc5ab8ad7039e151c1bd82e6847f04f424287831282517c62d89311c720b842078175047e271e4a08e3912121e7c2ff423f827a12144a088d906f24ed43c1945f1c72582449893e918b6201c3ac8637290a151423a9409093e003c586938516b62d645928af30db207f40e7823f138e36d2a2fc485027a38e44a08783126259cc90085210bf6))) (q (q (ReplayFast.packedGroup 6 0x14842fd863927fd271e021813d128223542e28e3912620b841f68d83081e05d44e386370c723024a42904517ba0f04a6f87a90b1217749c0923d16a62d445928b0d18d22b5a6c1c0431282316c0d2c043128224c4aae8c7b0349250e81089e4834b010c3ca89411c7224c4170840f02ea06921fad385164a4e0472583f516a6250c56b43f596222b4458d83f5133531b6b2387ed0b11250e5ae8e3307eb23bc2c041a5aaba250c745860318da18dc31c943909a2332c005843327a6360a021c13d034a010c1fa85c10406235446d85a1126e253c1bc809329720e1cb0786ef1d5e22cab07cb6327f21dec59d8e99158e27d44c88b24a973010c0d2813d07ea170446d85a129720d8c05c95d9a27622caa5cc04307ea17042d08093034a04f446a893711b6080c1e596150dde22cc02b832703621c9c39284770fce4fccb07508f98621d021fac3f50086069409e908f22a2576446885a10b3e52e49098ef520d63abc2348d091c8d52e609e81a500860fd4aec88d12972251c2d08093126e423c1c3961586f257faa5cd62b297157fe59d93f916c650b67a58b25285a36bc4c8515da2ba3bd2aecc043027a32c2138cb61280609c45a8508f87ea0de402181a5027a171446a85a10b3e24dc049846908ca423c4a88ef522ba1bbc45982ff06c6015c00681b10e4a1eec3cf893507da2d84a218b5b29cf2cec8518ab913ea2c944648358a2bb386472384d122764572847c0430b8a167c23281a5027a23544a394b9211e2d82a5cc5a10dde1f6c459872500ae06c4006508f87ea010ca218b5b027a235449b85df211e429c1c48b63040b08144608011167a2d0c3cd8270a11f510c9fc908f07224e42847cb5104e22d5c3cdc5b115ad0fd60d28ec9008509c6a218b5b16ae2d8c460940d0c36546c55d8ab3157a2a246488a63143e090c5ae86650dc220645868b3b1922385c81083f50a962f2c512908f04e21e6a8aec4ef0e453f360ef915c80c3186c51b8cb5145a363c7e686e30dca01844a9547b8e4e111c89b542789ee1c8a9facde119d63682634c06d06fa31a2773c5ab0a8e186c32f91a329ce29422c2c5dd1dcd0ba61748b48873f2f5459642e98cbe3faa021c04316c1033e2ed93f480870e7c09e8043019e0e1c18a85e713a2236c72c86c30bf9033e59d813d034a0e7c021947b284e52e4a0093971e5e1a7c5ad8b5f16a22d4c5928b631fd2151c1848bd5158e2b244fa8a7b135a2a6436b86e30dca574c579875f03fa0d7c3a080a30142161422e85e312ae468c1748a310c46033aae9c5d70ad950de2ed838f11b9010e0218b3a865f01b42d68a3913d232f4845832e8087574c9cb813d073e010ca1b9401161a2d8c94f83892357175c46d49d18bb646aa021d4372ba65004a218b3b272e3cbc2ef946916b62d7c5a88b53164a2c345b18fe90a8e3d2c74c8d53158e2b143128623196a27fc6df916712e626944e88042aba70e7ca3dc13d28b7252487c5437873e509e09e934aa7eb0e4446e534b929e43e21cfcb61073e2d6a937d4eb222e1eda8fac39111ad0e7e59d813d23ea0e7c91bc5dd071e236a911c5ab246d0e7e8fa839f070e0c5472c92230bf948de30d8b53164a2d8c2a391a31a490e7e0d2839f23ea2d445ab966d116e2b5c9c38b530a8e2d745928b630dc2197c6b351f5873e500c9cb94431676334c8fa89511d9a2d44a018ad716ae186ca8d9427157222a451c8d57161947d6a21839f28064e5c0d2813d19a638ac76cc5dd22c538aea21938716a22d5ca018f2f0c363b64a1386ef0fb622a439184371c553b66a01861b13c6509a709c38f08c10e7e59d9237034a04f41cf8e1316a247e4b16946928862394a938ed915722aec51c8a8928f62c34472830327ea2b6c57288c70dc2415a709c387062a11848fa8e592ca6574a1cfd237034a04f45a8926f153e484cae59151073e0e4407580ef1c25422e0e0908a9c5722dc71595189c27549c5868fb72426576437788b32c5648f4a3483e511ca04f4a2d943701f6384c0898145064e2f6c01b81b110861c949a58934a86f22dc09e85fd0c061814265951908ea2ae424e8a39086e50daa2dd62b0dde22dc09e962f0e4a1c9c3dd86eb086e57fc087815315721814a2d55d9a47a22dc9c288e52a4e2d7c5ae8b5316ae1b843df9234ab97129425384ad0a4a536e9f48934a4df069491b8b5124de1774468839f0342536c377962b28d9536e0d0813d29b6574c72c88b10636384c0118021028a2004ae585faaba717f4301922909da194494b8801029e0d2c458831b2b9750ac39154db8066548449a817527f617f4301922909da2004268945f8de21c8a13cc27915e52afe4d689e38dc22d721cfd46911ca0e7c1f6893513c62afc56b945f219a54baa2fc8b72a4e3b6455c8abb14722a24586947b27eb36845a94abf827a548408781190dde58ac375800d116606c439249e387da24d42fe860309da1944290814b18da1bbc42188b3006e05fc02b80c0873f549c4f1923d28d223941cf80fb27e9278e45b88e513c62afc9bd9518a7eb22dc47285fd0c0a546455c8a39161a2d4c9dacda115ad4b2e1c88460a4df48dca9381a5027a235c498892d18b60b845a8840f02ea59b445b83790dde23942fe86030c0a1e7ca8c8725157207044f49600a46f251c4988c47106e31ec4a38931034a) (ReplayFast.packedGroup 6 0x48f45b1811f167a2c2c45f82e8823f2d6c5a98c5b126e06949cb83f516c61dec74c8ac7247a2d449e6854716ba1b849ff89ac809b013408f89e30bfa51ac3518055227622cc1b18ec893c7047c026804318b625341fa813d1d764ff44f18b3aa7fb0e1c18a85fd0bf63834440851528520d2c0f287190b6a57848a649e396a6316c49b8043129a587c0d28b5127fa278c5ad53fda72e151c9e693fd161a2b14b12c8bf1f71587e0d28b629d77010c62d894d07ea0694b0f8ebb169d587e5a981a507ea010c62d894d279a24dc9cb8eff16c64f6c5638b51164a29144a68ad72c2b027484a8b569df3240c77c85b4ac1f2c545688b09013a42527f8d387277e2e04573939d1fe1047e026811f2c1e17f42fd888128d60e1c18a953b285222cc0eb84330dfd583e08f804d2c1e0e1c18a85fd0bf622cc44084330dfe06cc1a6560f8086316c4a681a507ea2d8cb078ebaac072e9445d96029d774e1c5a18b3f27722d2c56a8b231692197c75d8e36ac1f0fd40d293cd0086316c725939716c61dec4a69387126e3a645638ac9148a2d7c5a88b530a8e2d64b0793a129ee2cc2b07ca7b149e1d6c45d8a450a8e117422d89ad06120c3c1888ad31666255c04d87bd057e2f2a08fc04d00860fd408f85fd0bf6585401092210d4717142d0411f834a010c62d894d126e2d649c08e4b009a4f341fa9397275e2d8c3bd960f071217f42fd8dc52c2a0084910811f02ea0dc417f82e916be1a8c3de8b5c85d32d1c5a18b3f27720ba2351d39716c62d445af8b5b16ae2b5c5868b530eb6151c351561584b6243c0a183e2ac1f2d8c91e8b3b16a2271c74c425b89de1ffa026c13d04b648dc02651d7871e24146049633062a236c1a4834b03b6037c8b4404d84b6316c0218901120a30244a683f5027a01340f387250e5622c49d58349069e005c46888810c061454723851d0949013612d8c5b00860fd40d2813d009a475c59d8b630ef62d7c5ad89371d322b1c53d8b59149e1164176c5c50b3d013648286390c0a253449b804d19062cec3bd938716be0bb45a84c83870e0c54459834b1b4a022a176d39716a63a645658a63158e29ec5228b570a8e197c84a91130b1a14b41768a4116490bb65718ad315c21d6cb1291bc809b25349c393971c9630241488937279a2ea45c28b7517622d3c5758bb7173e420c5dd93050eb61ef40268b392c66320a026c8bb009a19846b3425b84b60bb48fc82ed18b6010c4808c090c0a253449b81a5027a5854b0781e32c332d8ca5cd4b91675564e2e285a12b26167aa5cd3ef297158569e6939716762c345a89387117e0c0c66981e30e4a1cac36b84372813503c94042ed84b604f417693f1871641662ee88da85db010c31b8c5b129a24dc1fa81a505da50249d793f1272d0bb60d2804318b6253449b825b18120a4430283f5027a089c1c488db0b8a4e5c5ac8b5116c62d7c586938116ae2b5c5ae8b530cbe2d6c3ad82ec938f41645a9425b8086316c4a6893707ea069409e93f9138e096c9659391a7fe4e4212dd3f9275e0e4412d94df8b92236a12dcb6316761dec9fc93af07224e04725923d279a3a6456389ad002a1dec74c93811c962b14b01940f16da2da45b28b6f16d61d6c32f825a938f069462d804312023024302894d126e4f341fa813d29be271cb0781e307263b22b07c7250de217142d0859f08d245724e3d3f916762d44b0781e30e4a1b5c63689c6ac1f31b466954df808618dc3028c5b129a06949e683f51c964e044e394df27e316849f8859ea9bf06941fa93cd0086316c4a68e4b270217144e34c5b834a0fd4021813d21ba316c2f388d711aa0e24a4185c516764e5ca5cd3ff19a55026a4193af0b8a4e5a86ec62d1b0a362448482b721ba0f8a62dc0431d1606949e683f5008604f430286370c72316c2c18cb90b121b5c46a85c50bba271c9ffcb5118db22fc5864c5b87ea069409e8c5b1a3e4fe4a4191f5275d316e1fa81a5027a316c6c88cb129062d6c5ab8b3b16b22d7c4afc75b12bd316e30293811c9606949e683f5027a32c44e3d483247a4fe49c38b3b16a23bfc5a98547145a262c5628a3527b6159c575806d16410fd6021813d12961e541fa87dd1b52242c30283c11cbe271c2588fc111ae0de459d8b0d06064ffa4e3c6ef18d912c64a58d83129636a43ee890b18121e5491e862d1cbe0abc15983c10c0a12c444789c706f24ffa4e3c8dd093209921fac04312960fd43168d891212437466543f58086252c09e88d5138e397c1fa49c79296426c3f6890918b63022429c48b111d0fd60d28043129604f41fa88d706f23f043ca89c70c0a18dc31c8c091996242c1e082af110e3c0c429943900620b8416f80bf06ee0bfc9ffcb51161a2d4c51e8ad687eb010c4a5813d07ea360e2ee88d4890b4e049fc8485172d0fd6021894b1cbe010c3ca923d034a252c09e8b3b1dfe0fd4634d09b0fda242460488d518b70abc159888f091639721fac7951296271c30286391812332c48582af056612c44438f0310a60b7c12e837916a2503c1fa49c792963a2a258d40916190696021813d1282235c0d284b124e20e1c62d44b1808625044e39673008625044988e39138e1034624813d11ae4be47e088d5034a1714900851b094210dc634909b07822d4c59d894111ae0de45a88b0d060612c456b4c699c72)) (q (ReplayFast.packedGroup 6 0x2d7c347868d117e0c0c2a389e321360f0431349e38a8e24dc1948b5715ae00dc84e8b252406360ca77494389622d444a189e2a0af415c5b151038bba00543c38f710d3a05ec0b88ec0a0af45aca8749e3917e2d8c5af880f13c5250e02184b116a2415c346868f12862d4c5b08b5f006e2504842885a92d31f8c5ae485b8a8e2d643ad85dd1f7e3b3446c8b2515e653641bc81cf03fa2d74421892f07da3ddc4f989f714da25a453e8d13047a216c8de49438086415c347868d09622d443298b611282440c84d83c116a6250445f83030a8e189e5ab8ad7006e42745928d8324062bcc5ae89430c4d440e5a989410a8e2d5c56b8b5f006e42745928d83240653645ae509d933e42744344fb9872237726c1c78722e112c659d80430ca62d4425889372206500c6348fb90f06360a7dccb53270e500c49b88bf0606151c5b18b5715ae2d644758fb900da22bc4c58a4313de28d42c893c50a22368404b8605035244ac48649c78fb64f62258c04316a2415c3299103117e0c0c1948b6118d2334c4a591730f0a12c49e68b63138e3d22881c04320ae2d44a5d89470d1e1a3445f8653270e2d845a9803715ae151c41c910308164af4aafcb251ace2d72634c94b0ef231a28fac94b0f0a47d2a5dc7830bba39d282bcb3b29764e2c82b554789ea1512a5dcb3b11e6551c19488e5060622e44a38b5116a6151c4c58a352abe2b5c3c185dd1d9a23741bc908511ca151c4c589e52975557e9bd8da0aa8f500c5a9954716a1415e4728303117223cc1948b512a8e53cc82b55478a8e204c5ab51e38aa2116c72246cf917e478a2ecd16d1512261a0c5c5d903161b3a9e2c8bf00de18742b35007917e3e748a98bef200e01bc2b351538f9e074463346a592761a924bcc54912f129a63ae8a689c5b0c8c71643ef91de0fba825c8b520953d5677d91529ae33d546b84ff9917e3fe298cc9132789470e05d93189f6324ec8e14f1b8fc63c6a092c00702493b4e45b8ed29a2323a47d84237929a08da3c8c8c71a211c4e00387908e231c4c3884f6188163d8299cc17d267137fe4738dfea26324f489855158fd656ea9fec8c127f94b563af92d4a1d716ac875549b8df6526a288c8bf0a211536183854ca60b2154982451398b6144aa7dc83b2bfa1bd48828cdf125a1a4ca7d55019076252449686790dea1a0c497817d29f7335c3ab803705b21ee49ec84ef24cd0a763ae829ca9cb16acafc4df1919637c2413c8e9104d2ad64588ab49a0f22fc68354e1917e5382716d3951c59529645694fa87df0c241f7504b9276412a64dc8c519350cbe45f832ea90b22f4af75035a06a15d29e9cc0527a54a762df929ca2a723948a9542da7ae50b26b8d2cf1ae13fe64648ff8a7b72304b345235916e48d2542ca85004d492e08e924aa78b4e5c9ed527ba4f64f12974c6f925d139e62ee8e78985b2264616546b9226557a8e1c8b7238521de9c2887687e323cc1f84bcda70e2f32a25d44329c94b4e7aa9514824b4b4c092537f91724dfa769c93b1da53ec64618fb0846f173411b4d1188ba344212cc5ab04b11e4619087908e231bb438842bf8eb60afa650c31719413d864238f60a67300c499c4dff918237fa959c025256544c62d59130858f0c5c16341d5918607524b3c8e112cd501e46195a49b6b23246da53fd8eba56729f5c8b52b2d36f645c8dbc9f3b22ec7ce50e3804a438a978c5732a8d4b564649406a1d722dc87552af86464faa483c90725e12076370881ca50f238496a525b916e496a91cc00b250d47963039238a0070c1c9575001860647922a6c54d20053e0610d8f809ffb3ff48005047917e411a2e7c5cf2bc50e161c295dea7bb0084ae14eb591823ad29d7c8432c094c163969304a743512c60f5391a90a467a973c17d29494aa618c92e68a270adc28952378a924d226c5c6f91b1545763768dfca29313ec9544991918a26427afc6fd1ebd447e3799644a10318cc2ba50438756540276cc91327b93a4e4898e92991b10ac88f4c5b856e45220ffcbef12e62f2c0ff895290270c0c45f861b11ca21ac6f046b18a8e355c35486b10cc2061a1facc8d08810d8e3f1904284b322fc037861d210107fe40981ff0e79075632f8eb4834b1f6cb0d404d90d65462021c043009a04f41fa90fb03aa047c0d285c50b42236c77a91510a2a0f9c25341d587ea010c026813d21f6069487d85c50b42167c46d88d51dea119428a836307ce41ac97c80e3072604bc12c82570bfa3024482890103aa0ae400687af12b90d8e37787e313ae22cc02b836303620c9a0d2c13d18b648dc62d961f034a0fd45af8ed916764e1ca41939711d63bfc75d93db16da2df49d08b31158e151c52294f69db304f4021804d023e49c41c383152ca258cc2fe85fb110213142da834a9d772d445a9880f1d322b1c5228ad72c2a2c9262dd61f034a010c02683f529064e5c09e8c5b197a3b649c84cbda9062cec7f487e30dde1c8c223843711162d449c38e99158e2d4c51c8a452c1e22fc65e8ad698b7587c0d283f5272e2d6ca418b5f16b24e0459d880f0db22d4458689e396ae2d4c32f95ec85d31b645ad411f8dde1f8cac78724809b0694021813d18b624dc4a6804d023e172485394df0b42167c9fc8391071e1194234915d275d047e026813d27e204f402692370086316c4a68937034a) (ReplayFast.packedGroup 6 0x3b9a6c0d16b0086194c793867916a22d4c2a39397280237146c0516b808619dc3bc8543929e175c2a188dd22a245e2773c5d7153d278e5ad8b0d1dce2534316890d0b6a310c8a080430cf6278a773cb53008619e486d912b1dcd436e47288eb17793b9e77394cd1e4d3ece79d8b589e4f010c33c8b629dcf2d440218679272e194c4a78ee70f06179a773d389129e151c5928783286e2b5c2d68df49b032c94693c8eb06123eca55fc61b146e32d469390ea80c307f4472854706fe027403089f306b5271e0f28fcd04c3099413082d10449161e2c38d8092bf1bbc86d44ab83fa0dfc04e8f2684871774570407396b62cec03986e10db222ac454889d112a228c0218653026212ac4af9483161a271c5ac877d023e2edc1218abf158d271ea4186d90dae228c4a88b5116a62d644e38b5716c62d843be8ee6938f1df42f3495f89562c344af894124e2160c725495f8086194c5a988ab1152227444a86d7114644ac5a88e0d16ae2d845af8b250b56384c56b8a4100c2290a255c6d90dae010c2558f331cee2c343ca8b5116b21de45a9895f070e0c548dd8fcd254a087a4afc6d916b21de4a0186d711462d5c9118b608957010c346868f0dc244ac36b8b5d138e00da039cb5b167604c45a8895f16a612ac03980431e6639dc58689cd16ae024c2a39483272e194c2d58591148a2b1ca878b629d7744043004e2b948a42524afcb571d7604c40218b51095601cc5868e2b29064e5c329895f0efa047c9e68b5f16c63e5c563908994f6415e5ae8e6f95e64b54592495f9d7604c40218b51095601cca41865316b2257c7374ebb82622d442558073161a3aec1c680431e661df40f28fcd044a097488e82f906920ac445882409d7704c40218b51095601cca4186531cde440c75d8b629cdf4e5c5dd88eb1f2e580c5624e2b895601cca4193970086194c4a88b0d1c560e3c88185dd16c623743ac877d27be59545b04073895601cc4a09057161a42242c19271062a0e1c97d91e9236a22cca9d890d1b4a39ba844c9411b05415e5a98547161a49c42c1896916be2bcc5928b5d16b20c2447788bb159925a61c6878711ad01ce021868f0d1a12ac329896920ae2e0c5ce8b1f006e2ee446385470b56102c98991bb139a2c140f980930ebe16445238a7d00e642245da50578086194c255896916a6549c021868f0d1a194c4638b0d20ae2d5a844d6532ca1415e1c38547116e239430d85ab006e102c4e680930b22290c6f1ca37196a28b46f18c2c9a5b1e1c6c1838911b624a401b85dd041e0dd41b78321017d25a65b09527161a2d4c5ab88b7270a25a41c784612cc125a62d58b250a8e22dc4728df515ad12ae02189691a5a3ccc73b93970ca62c3425589cd02f600dc28c852716c227348dd8315070e500c9cb8b530a8e22dc049878311b616a42ee8591233a290c0d68cb5043e1614122917c8957194c5b088b716a6151c472940316c63df42558ac69c572d849c388e5116e2b5c5a98547164a37d6184965b148125a64b48d2d8f2a2c324b4c0430d1e1a343298d2d12d2371645b8b609a5b00dc65ec40b0c4d25a64a394bb0f064e1c46b837916c22d4c56b85472abe20ac49783ed16ae239459283091be11616472937b11e912ae9e889ac865f4c4cb284131808604c4255832f167512c6316894d0fc62422197c32f0c5a25344848b5b0dc225a4895432f96b61b643298679272e2d4419483e51156225436b86770cf612c4a008b632a1e00045638ac50f0e27a465a832f0d7e1adc8958b6106520f1c85187bb0e461c9422884470382078c0ec8337004e003402e811302a50cbe3c385d711ba3b341bc8b5916a62d841e3832f15ad12c6370912b09621f6c5ae44b1896200da255cb5b1676010c09886790ca632f44a6862d1212243415b83c1272e0ca41f18149029a12ac4a68b510f764224a0785d716a222fc181898b145a29ac562858511aa1df4a718b588b0b16146c18b631dfe55bc407892289572534316890d0652242415b83e30292175c2554cbd808604c433c86770cf6194c194944316a22d4c9cb8cbd280234b449b8b590ef243e2696d4011a5a2d842ed893706060f1c01b878309623b3446e87bb15e60de45324d2da8022d8449b854706060f1c472898b13ca2b5c2eb806d06660de46fa4cbd8a8e0c0c9cb832916c223944c58ab3214600dc3dd90570963253c3c185431a5904c602184b116b62cec5a98dc50652225444e8e2b2906334c37086d90262440c194948319a62d8c5ac877f197a2d72098cb510db2194ca41813116c138ae6e286d9113a22547158c6916b138ae194940319a61e14881832916b238ac5b04dc58d1e1a346e289410dc21b6436b803716ba2d643f1884327b224ba6e2cdc516a2194c59d8b532a4e2d8436c813196ae22a444e889511460ca42d5861b2a3204c455c8a39148a286c2c6511ba7ea2b5a6e2cb510d1e1a34329911b1676251c37086d90dae3714842912b8db22d6288dc9470dae31a4725882b1b521f74a44892e9b8b00dc5b0862708160ca4a34956916b2271e4e38626896312c45ad49e38c02371488d49439b422baa42dcaeb14822ce2258d4630961189e4a38839125d12c659d84b100862d444a194830d1a1a3c3138b5f16a6520c49b9085126e216c01b462796a6010c32984b116a2250c49b95272906)))) (q (q (q (ReplayFast.packedGroup 6 0x26864be83d9062e0e1c24b8fcd0692552c65c8115058d25f637787e32a962096394828f0e49003e0078b528e67302413f94a329261ac62fb83ba8c3b47e49c3400f801e2d6a0aac41b01470c144ca400f96ae01cc00780a30c3a510c5a88b61161a0554638895f16be06964048b5c82ab16ac40388c70a8e1c045b183f50cbe209446f88191fd241bc5ae86ef0fb606941628a4d0f621ecc55f8037086e290c0aa8dc521d6163401c8a350e66178c182898a8c3b31a409986b1177618743bd46b1826631a430e930481472d44007807301462ae45638b0d16ae22fc3588b610c3629445b1895f16ba31c45af95271bd9257e37787cd18761a344209629099624b462a92c90f711f367c390cd286e00da358cb5718d204cc5af8b631c6e2d7430ec7e30dde04cc3be83630e46111c228922f180a56322a6c33905150fd6a018c6929050f4e93487230e560acc153911f0de2465400642c1863a0dba053d1f9166d028e4638b510a8e003c0398a3913ea291453d8b0d16ae22fc2d580a3014e2bcc3af8b5f18d22d84a7e861b086e36841628ad716ba47e437088e10537057459240a7961a4b2c5ab85ab117e231c2a3870115ae3684288861b16c231a4099948316c6197c84a907908360b045928305063a3fac6848b5c81472d5c2d58b0d118e151c380854d05362d8c32f90950b1a11640538af303ee0b0456b91f9164a0c041bd80a303fa02841ab83f90bc50b066d08511012e0b02053c77d01262d5c2d588bf0e020f4c56b861d0bba31a4053843729f90f4e049854d118e3684288809d012e1864592899513421b946ad429b8a9a2d5c2d58b0d117e231c0998b6129fa186c21b8da1213e2b5c9658af3053607dc5af952712a626bc50985ab213e15342a393c5118e1c041e983f50a5e2a7453186b08c3b0e4400a85dd1d82029c252920d08a200cc2a2454d918e116cabe43d38e0226540fb8a0d23f22bba175c0ad22750b163bc895e858318644ca429b8ef239d44a3955d11ae0a6c45886f10de6003408e8da685371c9c391901b151e1ff461d832303f704541df41658d1e1024498415d860226b2099c9412136027eb238c04801f2c345ac8b5117c6003ca41939702ba23cc9c08073072a2d6c5a98b6316ae2d7c7f4875b0a8e197c2d5829b15e6073c04f8a61152e2b1c89889191242229c16087cf02ca01bc30e93c50d5628fc0998dce82cb073c2d5865f0db2151c702845b08ba2fbc4bd897314160f4c0b28bcb27fa07ec1628a7914fe25f44f390ad12a505960b28161212a291c5258a7d0a9a465a160c5ab0a8e1d6c689886310ca29ac53982c105d634344b59095278a05947b4409f8eb616ac32f86d90a8e381422d845d14de28e45228a7b22a61f3480393c5212a4ff40fb89771796027c4ad429b96a62d6c5f18b5f0eb62d445ab85ab001e2d8c7f4865f0db2151c702845b08ba520c9cb815d11e64e040398395044e32745308a97158e44c471b891912422d7445383ed281e2b5c0368a75053621943e7897b14160f4c4cf8b25063a0e24777937906e230242628eba85370b0414d895894eb18740c2c1850d550a6e3ad81d122a60a6c53a8dcf93de0cda64eca4514f6425474f8093186a07cc59289a1863a364a007cb59161a0574039894126fe57cc72587bb17c62d445ad8b5316ae2d7c5ae88c70eb620240078af31af629ac63591bd1cde07cc18e84051f7e373c06bcda5219d003e5ad8b5f0b56151c3ad88c712821e1c6c18ecd11ae2c9456b837906020274036909d193a194c21b8e391262548462483ed24020d6428d89f90942268400780d6a6ff2424aad890a82bb2c345f1938100e60e549bf815d16c14dfe5b0937f16b12f665ec8c3b286e00dc7c3d3af064a04747c3543782363ae4a44537fa7022f8c5a8807316b6549c5af87cb286e2ae49bf8b5711c2186c47f83c116ba2f6461d8eb3291200dc1429195275d5226018868f27c65872a1bc7cb0db229bc51c88031c5e2d4c5ab85ab0c3657dc6c7540f8bba458e3c39162a7c7133414453af90860a149d786fb27bf13343dc4bd98d1a4334265884117b2180c91483e907661ed20aed3972b462d8ca658b592a4e2d6c069815d2b9d21ae180886a9c5748a41f44be380e62f8c6c0c94b228618dc31c8c051996242a5f1cb0d16c22d4c6c0940316c64e045a88b59272e2154039839516ae2d6c0aec5ab0c36237c0ae904b19c22f8c0b28e2b14c14dee19282cb0672482c02d5209863a0dc4904837682bb151c46f861b0b561e448258ce114a20b340ae83fca57b247448c83ed100e3daa0aecce10cbe151c2d587910db20c0469189ad13161cc41fc8a6114d6057282cc78320b1488eafb8330a2fb132cad69610a2e34e645ba8b9f21062ef459c8f470c3645ae18092329e4f00c408d85fd0c0613b478592290ca20ef40a7924b1b8a1344005828a9b8b1334143800c9b0301cc638d56d128e5574a5689472ada4f8c4984a8bab9e2dea4f1d4d1166d22ae6388b748c4b189459d47378ebe36d22a1c7830a85189658689e30e6e18945ad4737929a160a312cdc51b0245ac0218f270cf24e5c5a88b530cf250045b08eff0ca6543c56289ff196a2b1c52289f51156225454586e50dc622545928b5f0e6e02844a9895b1eaa188c31289768e6f22a42cb873706bd36066c08dc5870e) (ReplayFast.packedGroup 6 0x2d8a29bc0070c7230240ed951e84a70bac072800f00e60f64954853716ae520c0558b5116b222ec0058007272e392c18b91d50f763a3ca8f81c103b606bc92b825b22de13e427a83ed279e105c1298035158e11d453787090eb24a3a29bc0e5001e01cc1ec83871e3d0396a41939701560bac07282f5a7124f94ad188ab27322d8430d88f5156632445b1865f2af10396a41939701560bac039800f062e0f6468d8da50dfe10c417a80e502360454a8f959903d645bc01282b507da4754485860516a23ed429b841716b22d5c01a88bb0a8a1fbc557805d1b1e28d46488c6b04a62ec45dd8bb716724b5458342538cbe094a3f7d15111a2233c252453785d602ac17a8073001e0c5c68d8da507b2039408a951f2b3245bc1f68b5103d60ad48ea85f50c0a242c0e0811b0dfe10c4219864d070e45a4a9d8c830802024c01b805d23ae14a43ac852b29064e5c7da832f273a14dc45d938e8a6f4e5c6c78a351476306c29b8bb117522edc3de8c668a6f3434648877b1c2e421a197c54720ba290c5228a3714c2159c35488bb17290bd605582eb1a361bfc039800f07b20c5c1c693ab069607846048ca1296e440c44042538ef62482072c31719420ef401280212b3215ba055c073001e2f640728c710155039618b86fd050e37449b9882d006e046c1de95af22bd02ae0078073062e346c3f782451e662f64039800f062e0bac3ca8d1b01ca59443f7938901564b1c122811d082e00dc9d083390772146462d82f70f062222055c2450ca6047418b80ab059605f493593870782385402e91890c0a401a122c11d1c46371430140e5801e2f64039831705ea1fbc08e80e51e660a1430184c524ad0396039800f062e0bac5ec87951a3609143f7811d071a1e1446d85a90df64e2419792c7082e00dc9d085031b1a0ee43028d4318b614dc3298f4f078222245a8825304c24d6c072805d1d95094e12984a09ab7500cabb8918865f01cc007831705d62f643ca8d1b048a1fbc08e838d0f0a236c2d482f5271200cc0558d5b1bc64eac130916100ba150424983c10fbe131485691ae848b1bec039800d048a10041974245a29a4b1c1c686fb062e00dc9d084cb048a4eac9ad8c5b29861ed41d289cc848b453401b811d0996180c28c92c70f0a0e3437d8317232e46541a587a5298622241228c76a32f453401b811d0996180c28c93a1258e1e1462d949911120e9412291baa29b100c05a89cc9a1f151c68750ad8c061814329900796a23b2ea0185471b1e28d451c8d0d15722d8442d88df11f13aee08e8417006e4e841dc8c5b27cd356e08e8317006602ac6f18347232a0b2c6ad4de3823a016c7a9924a815701dc055805a9bb70f046eb4dd1905e0a149b94bd99ba2003c03982eb17b225049384dd185d601cc0078317272e520c68d86fb0dfa2a149c495a312a20034455811d0b5625a4b2892fb16c2373c30d8dd11bb6388c6ec8f330596105a6edc11d062e457c1a184c500b63d4c3014dd18a8e4d6c8b0805d098a363c3018a350ca63244686957910b5373eacc81eb05664652542c3d9150a0b940064a85981247543f48a84915722ac5b64dc5898a457a1f4c80507d231126adc11d062e2fdc6c68603074a1314a0d834a81cb01dc072805a94b313346ed953d29d6522c90847ef9e5a0032175c2eb00e6003c3f78a591a36356c3be86f30de201cc0078133227637146e7838f18b200949149189183e147c2684dcf8de61bc4039831726b60d248b0807707aa48b42288f4f0e5613d48a64dc5823a0c5c9d5838d1bba0f54916868d0d1e24a401b83bf059e0b5c12e4d5b9a361bcc52c8073001e0bac3f7913b03ce01cc18b811d245a3284347834700b6384c0614d1b80e6540c0074a9780462a5a54ec7250e4e13e42b78a978042200252cc073001e0bac3f78317070e10148f789cd14b21bc4379913b298604748718dd1077d2966713807293432eac5d7895f91c229623f7c13312bd0bae039800f02660c5c54b89a10ef20bac68d8a9d0fde1bcc89d811d18b20ce43f881e724520f5492c94a92741316618b922d023a3d4c650834300b51fbe18b8d5b0fde002c0ef8c59004651dc1eb811524ae37641408417006613449e747ef9ab61fbc6104d5b8042079c62c4c21a2be009c08a8ca0953b346c0078a9713421de40398fcd153a00943f786f1184211442a081e5229a3d3c916800c953b0c5c8af91610696079c4408ca08fdf1fbc54e4d1b9c26003a660cac5193b22dc6f14a9d8e4613ac54e42eb8ef201cc18b83871f9a389c37882eb184207940f38719002e45a4880913b194248b48af8f4f0a821282610d16117c71fbc2288e5c85d71de41c38fcd1c4e1bc418b8be303ca0bac8b44be38ef20e1c7e68d1b00ee00324d0ca9707ea01cc007813312a22f8c5b18b5116ae151c4d0938712a24e5c32f8ff3158e2b145228a7b196a3fc4610838d16b6327452094b525aa2b3a64ecb37291e4a2a610c77d11ad26864a8838f13412f8e24b85e6953b112c27b9416952f003c0398a73862e342225dc6ef0fca1314a758e431bb6522c25d8603023a417a505c77f071a4a924d0c77d1d9504ce18b858307b204cc4be89a11416240431b86391812552ca8f9161023a46544678cc104ee2936a50872a94170f648ea8cb90fee1fe408a925719820b1c1408c21082d)) (q (ReplayFast.packedGroup 6 0x167c218800d037206f42349337187e0edc7e9c2af05f93e761c489629e3f0c74200920e9ba3513c42546b196a20bac0999483001e37443588b591e3e2d8c32986b116b22c947b68cba9e3f167c232800d1f3a3c3c1ec8f1e9f6b2c945ad8b0d15e63fe45ae4f9d871e3c3e5b18b2516b62c345798b5d1eda3fe26e8c00f19ef0e443c394de8b2b243c27e8c0487a7518458e413382661714007427783c61caa099c3d30de61bc4458813305d6520c007800d023a165432986870d1600dc6e88e6904ee0e4c67b88da9d970c0456842778de21bcc006811d0b2a1a1c3458037116202bc02d8ec90efa421407582772312391c28a906a9cd3047435880b90802016c1dc8de3829a02426e8c00f05d60f4c37886f3001a04742ca86870d1600dc32981330efe3c4446a837907120e4413b9189224a374213bcc09120a09dc8ca4dd1a9064624723872b03822d8c6b98ac718ce2c946d8c301161935ce52c8b5a98cf27a4b214a599d6a2d722cac59f0b42386428e860287a7003c2e285951c4e04cc1e98393153d0f4e007948305d616540998e2711660c8c1928a590ca61a1c6338639197218dc2a2800d0efa111c1e94c6791660c94191800d1c4e04cc6338cb9022a1804723901b19ef1d645b18b2519772d6c5798b5d03fa37fa633ccf7121e13046024a59801a167c1f48429085e406c2fd863727a6426c46784608b2b003c09985c50b29291e31c8c091972078c39245958efe22cc19283231c4e3c4446a800d072202341f4868b032602f42d184290e4632e44818901229d0fa62cf85a1085e04bc30142eb801e0bac18b8f311a1222cc7968a85001a56a408e824519761a2c99b80371f3e0a148ca915f07aa13141f487b485d72d441759381072a520c007859511e6568c30d8c67148e1bec37e800d2b52047465d9337273e29647118f0b183d296608e8cbb0ca61a2c52c803707820a148ca4d1b856607c2641d1f3001931c615a81f098cf16544798951001e2fa62e28bd98f0e235252cd3f911e6237c6eb9578948f1654175800f148e527a399c6530e65291e47995a32906133452c87bb1c56467c3008653295e045414287b905c226841db831d0e671ccc5b149a1856e0faa399d3f911e64a2c5598c912af11656007859516c11ac618e90a70716406434393368b2b165439888b117d204743588cbb077a569c71145958b2a1cc6af9937e8d63241460284c52311165617a88b2887f0c7471383891e5a1bf40068849023a02e42018cbb065f335c1b942f586460c9400684cd05ea2f7448084de85eb1c7cade8de885d70bac4a8800f0dde389c84285c51c350bae25d86ef0fc63014399890e84671ac4a5141d79b62246a0eac59511f1069e7e98d56834b2c1c8c38aea81cb045437540ab8bf6180c08a8650801f003c5a9407383ca4eaa022ca39135a158c186830b1cd1003e5a880e500e631c40eb82eb001e03943ca9389015601cc18b804516b6500c5b09399272e151c7258b570b56069c1c78b590c36544491a88f515722acc5378a39192243ac7ce8d8f087600fc0d28b0715d601ac53441a583aa2d72022c00f01ca1e54055939928064e5c2a381d705d64e247258073062e0e541c38045172e2ec45d795250b5608ca022d39728060e1c0d28353008a2e7c5cc8b9d15f61d746b991b90ca62b1475a4045a72e500c0d293991c960ca42d582f5008a186c91a88f5157228e48758d8f0876017401f8aaf032e0c4a0d2cb950b5606920ebc00f01ca09240eb8b508493251c73641d796b6003c07287950156075c1c682eb271201cc18b8b57034f4e64a0193850a8e392c2d581a504922d8430d8c9d11ea2b1455c8a6f1472363c02e81a706990926a0185ab05e908ce64e8a43158a425421f8ce083af003c17580ab01ca0e343c28073062e41647138da51ce2075c0f0800d1842110c2188541094209248dd823318ed069e0e0870916c63b4c3988a50808b4e649cb8547177a4e945da94191fd607545638ac5148a25d484a858d0f32011422d81a706250bd69cb81a52a222d820d2d3990a8e392c5ca8ba9174e4e6c30d8cc114a103965a88b5f065e069405582eb00e6003c07282f52a4e2d6c9c48b5716c254ac4afcb5d1bda2ae453d8e6e865f01cc00780e5062e0e1c8f7832f0fdf06e4459432f801e01cc0728405139a024c1c391ef03e6069405582eb05ea1fec9f29527062e2abcb1c8e27043e01740278433085a00c416f82d7017e4c0c11883bf01be194c2fa83c122be236c27e87590a561fbc19788c713422e5a3f7cbb917662384b32432f9f6a0cbca7685470b220cbc52395752a7d14de5ca8ba712be2e8a0d2c0e5001e01cc1c68b510a6e4aa43f7938503491fbe202820a8a6f003c1c680730156039418b8537270a10144e693130ada17748ce91011e1e0efa29bc00f071a02ac03980e5062e14dc0d293ab069607846108ca10046046c9b7888103223b020d2c073001e02ac17580e505ea4e249f283c116b254b45af8b5b071a549c3c381a50eb62d8447f8ab9157629bc53d8a99100646f490a88648a6f01cc18b8405262614dc14582a728f114de0398405139a0c5c1df940f22010bd618b83d91282242c4868e8f181246d415591952a3d039605582eb272e520c07282f484a72b1465a928b16c103960728073001e0c5c1ec853704a6) (ReplayFast.packedGroup 6 0xfd4a0182712956581c85a8b6284e31e141c4827111b50fd6099800f06eb252c72f427da8622cea102c00f00ea010c345868702660814a0196190d161a1c3c2838906ea236a102c94b1b5230242f993dd006d04de007807500861a2c09985df07ea31a4a21813704fa52ac8fc8b63040a2d6a13ec3891e2209c62d48270826f1bbc16287db219e111c13e40ab964a2bcc5ae81fd141d01d60998783001e171409b8e5f1b02236c49b8dc500ea0c5c8a8838f116602ac843846908ca0cb49cc88ab2b822d8437f86530d1600dc0d984850782457c2a0906b086e42845d88b07176e2ea43ae8f3c890b0c5ca8f8115145d0cb618b88b3200e003408e82450d164a8c01b805b068628ba055c38f062e171437781a10de222ac00686870d16047401b8a2f22be0d045f140759b8a04cc0078e5f126e17143c188db1b0204dc1c9832d00ea2d842428b630156194c6b98ac5196a418c5a840ab8b8a1e0c46d8d81242216842cf80e308d21194835854109a202aa03acd810f0617141c286870d1601d49c9800d0de21ff6223901a80eb0c9408e80af006e016c03a87fd145e3c2c5fc91891c8e3972517d5cd07790e162d0859f015e119489d8c82865b003c2e281330f06236c6e2813707263604a2193f91cbe24dc1c29007145e194c343868b1cd20034192811d015e22cc2d1805b0dae116402e8ddb17622c1c5908b391752073c1964ddba8862d845ab942f1bb539a637d84cd295e20bc7ea4ddb91be56a401b83ed050a24746ed9194945f48442d08a2f2bf5371600785c502661e0c46d8d81063a389c1c392f91cd2371484395c108d211940069337037a0edc7b78f0b0b3a17ec90884d109d241aa6e2c31d0de21bcc6e24e69863a003c8038f2d1b8b564c0068e69295d10fe447888505aa0bda1f4cdc50f6904de5b183e9026e003c09987850b8a42b472f8f9d126e252c9fc88ab16ae194c5b08b510c362d6c5ac901f16b90fa609b800f02661e142e28c95270242b421f90071cbe4fe449b894b16ae2d8446f83e90ca61a1c3458e232b520c9408e803707da0b641de891d07822b1465a942f11f1388e00680bd1d610fa61f4800d183e3c2c2d083e9001a02dcad483251c463aec16c9194a143428485acab3192235ca850d38911f2277ca9f87c12719418e5ae929316b1401e19190d08a97252c8b9413796c6003c0998785215a31a409b83f50b8a15b41c288ab0ca635cc3808b570a961e6c5a8454b9596298c5628cb5158e28e45ab944316a22d8456b8b5d161a186c71890a114ea355c03683cd0f8e152c2b28f4b803e286422048ab8b3e16841f48469200d0e161628d09088e3002100d52b16a104de18e83891c4e3c7c37886f3001a047405c884900b6100c99b93a10d0e502a099cb6304020e144558137002e003c09980430d161a1c3299483216a2d7c5ad8b3b11d63d2c5ac80d31c022d8422c85c50b4613c405e896d1aa2001c4598aaf1b4a233c93848ab96c608041c2800f0266010c32994830e262b1c53d90b516be2d6c2e2877d115513c625284a309e21512455c8d512a2047c82b413796c6003c2e48201070a04cc0218653290622ac85a838f11b62d7c3898ac714f629bc5ad849720ae3cc409b44979e7e2dac23d91c6826f2d6445d8a4f0db2116409b84969157520c09980430ca60e149fc8713158e29ec100800f0efa384c842937d12a222ac9ff8cd32a124edc57892d5164522ae34386ef0fc60d8c4598e43036207a42f988aa98db0e3ca6f4201870a04cc02186532906003c2e2878716be2d8c3898ac713ea29ec1008b5918da0de446d420182660e1400785c50ada33dc5b187870086194c7648e1b06f208044a84c6d96b6293c22c85a30126319e59289b993222cea100d48327f21c4c5638701044e319c9e6877b16a22d6c63689e9247a2b5c59d8b2516ba2c34a1696431e96075c83186cf012a08044a983c31372074a633c363038248f46338ac6a15b0e44a6f47139efa2cea24bc5a3154657ea1c2c133001e42b42e28385224a0c541c391e9092e22cc389953b03664c2a1c2c5c501660e2ca6f8e7b07093c3e7878c76892f0e1c24b88daa24b2d8c85ad48329710e161c280b307161c4c9e150ad801e40262e28f9c9e1f335c4e64eb7a16a2d6a1bac59b2b6e0dcc1ba88b1063e0c8420a82d905c24f7c00648ab85663b7a099c00f0b8a04ca399c6f100191ac614583ba8863053c04842eb87123772099c13312a20baca41800f08621ac49f295a311563adc5b087330b3e168423484651e1e401e0978fd38c0648ec2fe4f0f96b24bec7874eb7826625445ec46b182662544804443185d604cc9cc89510c9a520c0078cd128864024ad188ab08621ac43298b6327ca1dec5b0861b23ce2acc6488b5b11822462358c31d0b3e1684ac9846901764cdc01b8281042a0edc7e982e288630e2475b413385d604cc00795c10b8a0bac099800f0d6210c480386530d1602f42d1845929062d8c6b98ac714f62d645ad8a4f16bd401e2d083e9025e02f430185fd006648ea218c6b102660bac3269483001e0c747138f9d086252bc2008f6f0b3a2d8c00794af0d0e194c00b8e27200e421c467937f2a8e127c27c918a9edf3dbc0dc8376a10f128c21691fea00f100446d82c10eb207cc6ffcb5b1bfe2d72353c7bb12061a9a218ce27063a))) (q (q (ReplayFast.packedGroup 6 0xdc58285390ebe129422c8dd08d8f003c8fc965d129a45620fdcf3b16b5039607281fb05fb003c716915884472b1c110ca45271d07ee1118031006a07ec0728395001e088455a82978bae1e1c00a80cf072245e4364917e8443088c01a81fb01ca003c2eb894d0c5a243448487311d9a0f6c602864d04b60bf429f84f926160b8c110800b08ea12743ac8fb4844707ec0728395001e088c71682970f0e2ad214bc00f044638b40fd80e50bae0a5c32686c7006e19dc29c8d8d0e6600341918fb307720edc09f827b27e61b327d9d39927ca392c4f1940127024e5c98f86cd0c0a533c8418bbd22d62c82399c53908c64a84a2b46c79c5a1b1a14bc00f044638b498980370cee132c6c68733001a3acc75c922f052d1cce265800f0cee38b407284630df6467c551860527e610dca5187bb0e6638be7d98b628e674e045d78ba7177212dc36c8a711c5d088e0fd80e5072a003c1118733156b2d847d9939e8e67003c2eb916283f703949c0800f0bae4e5c7ce81fb00622ad400b8e2d280244949cc8b630ef61ccc06b80be8e6744949f28035001e175c18e938106ee389c0f982d72332421c3ac8732a24b0c741428f2d077e0474733d007001938b62eb894d0c5a24341ee8c050a7e08e255ac31d2cba27441c58937129a1d641b783711f1207cc16b80ad001a3cb471393e527322d8c3bd873396c22ad45ad41fb8bae3e7418e81fb0446380c01b86771b1a48b2111d4c70a1d07ee2eb8f9d063a0e2c1b7821f035a06d40dc8e2c81cb003c2eb877d013e4494733801711aa039401a91790d8a1af460f81fa81cb399c892800f013e1df4072873304464c5c01b86771b1a4c12399c09f1c061ccc9208d8c81cb003c04f80e49ccf4494007809f0efa175c7ce8e670062030c1048325023a016c6f18a2e841344ec018803527ba003410481d9255d4f762238f6f27e652dc3298b6328024e5cabc93d3958e4ede52293af96a24e3e5a98b2515ae4de62a390789ccf003c2eb8f9d224a027c3be80e5262e00dc33b8d8d22764dcc73381d9152e4de43938ec508a2554c0134e679cce4dca9bcca9713414dce9bf8bd0a62f027c3be86c78bae19ec08d8d8d018205fc46a86c72b11039698980370cee0392989c67b1d754496007809f0efa4c4c98b9125006a4dcc0fd8009064a04745178339077e0fac01193f309a24c2a0fdd13b271a0c8c14083b7077e07ec08a89a10e494dce01a86ef050a4dcc16f9379271a33e61928cf8a6f34de4759538da0364dfe223800ca6e70a1437789cf064a4dca9bcc32303f64aba9b9c2850dde3dac3dc942b203544968929084813f18b404f5125a3f2088c3be894d262e00dc33b8d8d260a039626580e50c5e44949f95305a2764de49bf9305088e1144390937300194c16393901b151e4c129bfc7230e4a111c5478c01076d4de69bc87270e462a5c5fc5379888e1144600800d03f61c949b9d553100107ee54781fb17f14d6e40781d6a62f19ec08d8d8d1e1e44ec9f988171edd4c4e8fc877d001e175c00a80cf07222534989803122fe1afc6c680c527854c4e98b822503b23b1488e8264a6170eb4300530586460eda964c5db027d4a8e18b8dd9076e045408e95992a3d48564a79214a51f237c48e8d1713bd49c61bb9269a2020efa7dacb6316a23ed45ac523b8d822352917c115134115be15a856ea45b389c05f83770372087a8e2c8df2389485644686b911a9483e15a81eea3ff4fcca5b51d78a8e28b44f9835b238f027456b51b98a8e46be4c589e52c85465e3c28c74a29f0b4c446514d96ea2e1459c8b21133e2baa312cd8d0e6504c60988624a24b1bbc13f86eb0f6d43464a68730a16b1bbc713409f929a027c4864bfb9ede2fec39150a1ab8a2ca282fc8df1a312a2e5458b7c8d9f0c04367501f95c62b9c0698ae081cb467c60f905f01ca17fa7fcc1e70add3f765598c911fd2246a7d9cfb316b53f563bd891a8e674e4c3998e269edf1c9c15a87229e1f046cac449e39672278c5984ebb9d62046c6c68eb900193ac6018803327c53a861c88f109c07046c18e840306724fccac4450f929a18b46c4937f07ba301427a8c430da21b2ca9c85db031d003e00780750d12010c2e294950b4211642348465243e24dc4a08947242630a401b84071f0e3ab46c688072186003419193930a1e4e2490893e50782380c05e8cf716b22d6c59288c9242e29e465a8b6111fe5204a9f4e6991b6038c2534e038b8a02ac7ce91ef002e233c8354c29806630a420494372a41376e0198f269b8b2c645908b1f1d422c5a6d4c06d066d31a6011802110091cbeaa691e6890b1d747fc437589f62002197c37d1b6d081692189e2826f17144b141339e922d8a055c0b307160cbc80c407580ea010c3298133001e04dc3ca820506ea1cbc2428b5b279a500c76483790b8a57fc04985a308b22d8c7a48ac714f602aa5f1cdaf1e911cbe3c18c6d27122d6c9fc940316c62d4476c8b6116762d5c5928ad715e60dfc7ee44858ef21bbc3ed88b30e4a171419d8a9e86eb04cc09b800f0f0a171464a4205826604dc007807500861a2c34383871e1e166c3974137801e01d40218653026604dc1ba820487eb002400584331c0509c63c290ac840b510ca018b6316c23b645ab8f49158a32d4a17951a826f01d402186530266177c09b9381040a) (ReplayFast.packedGroup 6 0x3c2c1dd4bcf88d64a42399c46f179d18be06c80428bef2e645bf8bb52a7e3f5c599456fa88e58da176c0430ade18bc5e882ed1b1a38ac90880d90e663c042fb481786464e52399c0430c5e0bb46c680d90ade48445e88e2b1c0617de8f99229001a4cfc21a84ed0ca244a49d6828a85db010c3178bd10bee11cc17645f78c6e17dc37a8c3c8bef302431b82331c4e22cc6f5832318021ccc99f88170bee378a5e8cc1f0bfa0364399c8b31c4e0c8c99f943e8c5f010c31788b10dee1be4006811d1b1a307c19c8c088c5f1ccc01a80330ade010c3b9846b1a6e146c712862f1b1a2f440058c511a864a425e8d21117a118be712860500861ccc01a80330ee634dc41e862b0d8e11ac2b786390c5e064455a8c511166180c9b782ff064a0c5c7608bd1086e2d8c9c393811d2e2d744738b590db650245a84e258e66527c01a8033254217ea6f4cb1706022cba664d55116b91cce02187331b1a0364399856f0086332471587731bd2380e75d9107006d3326399804319921dcc6f4cde308ce527a6f1c7530e9e0b7c4274dd18eea08443a94cc99b1a010c75d919f001a3dac631c83f006d1cce021873318b31bd46108637187b37ac06c4c218086307c06c45f7981208cc21a85f7187a29364278de68e671ccc11988b30ade293417f8e270c6e30149518c20988b424c5cf4c219d2e2d445a98b6315e62c345ac8b5f16ba151c473823a8e67010c3b98732953b1d4410b81b52aae00da526c043153a010c3ba8c21116608cc6008467149a1d4c1088288846718dc6028c090c722f7413f82329843010c3ba873297ef2d445a98b5716c62c345928ad70cbe267a131c8db090e098a399c8b30bf617f43998c00956b0e247864a9d8dea03646f58637183d2936604842f0bee1d3c61e884e93472f746f44733885e046c312c75321861d3a2b7c0430ece1bb42b789511b1a235c3128033006a18ac235908526e634dc6288219035a20f454e83928c4b010c3b3856f12a2235c37690850e661894a8183928e6715bc4a880431b1a1d9c37689690e6648a478589a306ea1c9439181d926fd268e6c68eb3001a2006233844715451cce6c680430ece1bb42fe811b006e08449c985fb0ea61b36217800c8d93002ca2646c78a4214743a7462f8c6e301471391808c571d4429287528adf010c3b386ed0ade30247b78447293d15be2fe811519721c8c48784511809010e04f800f0cf2010c52d8409129224b4624850f0bae235446c877d0f0630ec29c88410d961b4c3fd862f051e063c077849e89774f9472588ff1c4a2d62221c38f18c50fa6301811d0762576214bc209006d09168808370846b253c3c280ce84130e2478f413f8a3a1272098c0250c562fda072c01507224f0a04fc00f013e4a6c07240db81b62d8a072c09f001e19d4021850f22b219d41e585c127260e1423295932aca22aa04fc00f013e04c206dd01f15d1027e00785d7013e253c66440ad9f3e453c20b409f801e039404f9159129a18b41ec890c813f039405680db027e003c04f8209152e08d48af88011ff20aac8ca4235801e039405680db027e082431584ef231208d2104c77d062e110c379913b1c263b9c08e8c5907aa079c5178a4c827f003c868813f041209148af880500420b942b742458c561314a9c91891f3e105c62a82d9001a1bec3dc4209862e082437e86fb001a047412286770cf600dc7cf82d907d228ba09fc6ef097608243f393f324ae0a143d39539082d036e09f80e501b64a8c1ec915881b702b407280db052d110e392872303be079c2288c2085fb1b843cc4297862e003c7098ee7046a001c08e833918b108d618b95d881b712ec28140ad827e039400785d7272e469c1c394011c062a7c9c480ad07da100499b86770a72594432693e527321ccc5b08b63070e0c5c7ea8ac5196a4fdc71883c10c0a0d241a593a10d9a595c11a80db18ed02b600785d7070e236c54f91a7062e0dbc1b892a322be0f54315853f236e46741a680ad01b6268c33b80372966449422184c10ff64f02104d3d92926105c9f9867b17ed04fe07295d3001d03961ca800f01ca04fc10482fd052e2ad44a6862d121a242460283a718890bf617e8209827e03941f6800f0bae4e5c3be809f2802510c1048b6116c6237c3638f3b1faa18145628b5f1e1e32d420b803505b2535c47b83c1232a44ec9c6800b27da11d471681dd022a009c29f845109391b1e37783ed11be1b1c17082d927b21ee43dd86eb099a04543648e2c8d8f1bbc36346c987821b22104c00f013e510ca00877d027e03941f69397052e2d846e8939916c63cec3028f0f082e030c16c8209064a04748ca8de300b53cee7ea8ac5196a2d74a538e309ba3003c07283ed027e027c14b8b61288650049cb86ef1ba20b8416c93d90f721eec3f386eb099a4fcc08a85fd0ca638b41e0928f229938b6517919524c53746377800f01ca04fc363c4170cf61b1c3f395b28d933f744ef46c7a9264fcc78742978bae00541c89623082e00d414b413f801e1b1c7169159001e1b1c71694432802175c7ce801701ca100420183ed272e1df485a93990d922d8c00b8fd5158a32d46e88e310c0a00dc33b8539094a1b3428e813f0bfd37465638a3924ba00dc29c84a7086e37443df8b71170214445734dd196de2dfc2888ae48d932ebc5de8bb9176a)) (q (ReplayFast.packedGroup 6 0x1db46c0823305ca002c1918d4f006e19ec08d817d05963ae4a818f0b187a35f2172c043012203943b682331b02540c1b588290312268c9ba81150d8631041724bd191ea2d82361cc590d8600da1b5c04301ca540c6c0809106d600c433d811b188200345e8842f218248a4785828b14012f46021809101ca0dac018811b02fa1a2c99c8e971b021db4a81867b280608cc329874f0ea62f44403821d0c0212a48208deb1c4a356c5628cb512ea2d84ae8906316ad0dae3b6823318b20dac00680370a1e33e21b5c76d0466002401b86b9106a1acc90a42338a46149c3a740e58086205c021836b2b7e03940488d89023605f400682330ee634a2119c2331985362602180912b7e22cc6c48d8d8ee6010a6c4c00d0d7218944a6862d085e3624821860086d7010c40b836a95472314592436b80861dcc072804306d622cc192800d08ce111c5518de28d731a7499f862486d71ae40728091008634a41b5869d0c4a3164ad4933e86d734a435c95030122046c0be8c41001a13348608e2b1e161ec41dc8807063a010c233804306d648e2620c17b02fa4dea1b5c68b2802194c2668aa3218210dc302910318822d84a218d8d06d6237c5b14d8d9d2e2ae45598a391922356c8fb4d298d72039404880431bc634a40188f330a1e316467c933e9a53010c0728091006e046c0be84670da330042a6c54d077d1b0e41f82850f7233e485846b980860394048867b18b2189401b850f19f20b92359c2d505a21d4229ec6b90d7a2352287c2d705b61d42144c6b30d6e2352072c091008600d4aaa85230a4e1d3c3ba88b31c4e476a048c04301221bd407282ed01b10396072850f0086024437c86f7006600d4006811d1b1a307c30184170a4214743b9875506ca235c36188da81230394021809105121db44a788330a7a1b1c446888505624fcc36886cb259217fa653cb1716f62cbc7198ae098e32e145908b391c662baa144c62f0511318e23983ca8513010c04880e50512143c63187670ff60a3c399949e98c703940218091006a18ac3638603023a0034237874f0a362ff4713821c97fb175c252824f11b5250e55c8a6f16b23db482443d196ea250c5c24289899620f4b1493f30bf50246072804301221db45fe82890016353c01b82f182363f4a144c0e5008602443b68bfd05da00348ff8ca705e20a2421783d085e3253c3b682f1247635021e8c04301221db40728bfd05da00348ff83d10a1e540ca219399129e1d3c3a9883503e60a247238f6f11660bfc18e91db11ae3a5c11a837916a62d445ac8b5d164a1b6c8eb4bfd905256cc4d1c27f0fc21eca4b2d03316c50246048862f8646170e9ca804287a34cfc1e5409180861dcc04880431bc60bb4172c467001902460218817012104c64b283d08123010c048876701ca143c09895b30b8618bc60f82e5006e316c883462f98c600342668ce88b873ac4ab3409181ca143c02181312b66540c01089a300623ac4989800d249605e404885c30c5d268e62c8d8d1c0600343f384cd006e20fc674462f8086039428781312a0656cc010862f1d2e5004a21827f1d624c4c006925907da0b9430283c117fa201c5b091c516c518be18e862f18b2380c4d092c28c5f100c98940e5808618bc6c080e50df21bd406c811d183e0bb43019229006a12f44d142ed823a31c460f40e5808618bc3b682ed01ca353c69480330c56086420b4d29808618bc3b680e5064636046ed82ec99573c2c2fe4c3d80463c22072c0430c5e1db407288330d8e1d3c301846f282503963178d8105da010c3b68c59280605e4201811b187a4e641f695031a524fec30185fd05fe0c94302800d085e1d3c91c87531956201c74b8b511bd6389470b85a901ca4e1a712ce9728862c845db8ba90db645c270bd44312362d4c5ac8ac7158a151c4d68703277537ae3b68d3d0e46091c43888d6987b3604021876d22fa010c61e8c589b0f48a44d1c651051605448ca462f8c5e268c02186f90dee003408e86030a3a148428a86ed183e350c01a803305da105c3b98c838eaa084c9484c2184f60ef24d1c2ed0c5e00d401994508c5f010c4d186f50c5e308408e8c71ac2e37aa4d1c9a30086385c3b38775190631c4191800b0086540c694924903e200949148d8698e3010c70b87670eea320c4d183230086540c6948037249231c48834e1785da320c19189a30086376e62c8d29aa063c9a641c0430ee6268c176804318b230f46f1811b2a06376c301842f180130f608d8c3c98b3189466b8c490ea130f6a8185fd0c063c2c27684cd0ca200340a78325145e492a4d1c04318b20bb402188171345309e170884e949b239c3cb95871c2d268eadf8c271166389c1d885fd0c0618e44d1800d085e293417082dd0ead268e4d1800c984f00344598ca7076218e430189a3085e378a176c04305da1db46c08d8d184e036469488171879309e1768d811b1a010c3b680d9184e20cc3a7846f190514de29b8b7a984f36046c680430eda30f41918d4f006e046c19c83b9077e06bc0da8c2702a217f2613c3eb237638941c780c1184d389682c8e70987b36046c680430eda30f40068ca717a210bc1448603106a04543a8865105a213ec2798888994f17ec2fe811b0d9a189261ecd8d1c063bc40068115194d2f466c0922900861db43a9874f106a430c145811b2a06) (ReplayFast.packedGroup 6 0x472c2bc49a98db2239445a85af1bea154c18491e3013a07f41bf89a906b623d431089f30c3e29b453449a9957232d452291d91ec901a634686890366251c4a4806917da1dfc4acc5d121c2114c93686312332151424e4069836624dc4a48941128e1a2434689a9247a503434793e50e36509411385d10f0e236c1bc8b5b16be2cec56b8b5d16ae2d845ac8b0d006e51a4404875b1be60aec7538ea912ce01a4297895897db005c5f64bf396ba20245ad4bed8ba21df487091790c6215124d4c71b0e6317442b6471ba70a2d6c5af8b3b15ae2d745a98af3164a0c2404e837f1cde07f45f641b397b206ca137cb3b20022c320d9c1b304de480c38d8931219a52b238dd203081a1c6c5f9892c8e371034608426f836609bc39887cd0cf24b9c4964679908230ea137c26f0b9a19e48ef426f83661c6c13792ef1d1a2c345b088b9247a549c2ac85df07da17446be88d924622d7c1bc839316b6031c5ac87cb28824004a73812b007a057c7fa43e98baa0e4a137c9a903661c6c1f4915104de005a4d4d0290d125824496471b926224bc866868f2a5d0fa60d98f311d1a4bbc9f485d111aa04f4347892b081e0b641f485750aee35dca1143e9a57618c42f98ab70a8a1ed44589199093e316c15a8d048367310401980350d1a5574498892d1892146c29085fb0c064aec6f583e907620e9c1d988b3036638cc38d85d513511c6e83f85d10e3538ce1c694c0836759243fd82fb057206cc0f686ff25f6005c2e88f249bd73104346813d1909310662092ef109a52b449643f5881e24ac0ba860307ea3f4a687cc47125e1a3c2074c419a1e4bbc6204ddb957235c2687c6290b9619e4a0e4c41988224bc203840b1d1a5034a938d0f0baa2364690871b06f248f4586805d25e22d842ba86052a2e0752687c40b1a1e22cc2e888d511b21c6c3c3833d0725343e203840b1a1e3a3489d87fb0ba2235446c871b0f0e40d41c98343068a52a495d4d0f9bb637dc6f54c41900e0b8416d89310d1231042ea8d0f1c07156c8404d0f8baa1c6c041807911b203ac02e83791f8e4e1469088d51352549c68788b305fe42149f287fb284a2d8414785750c0a18c42fa8545093e11647a7800b064e0eec1e08b5911fe2ae44f48a7b0666485c58c4d0fa33244ec3fd828f2246127c01285448e37235450185790e36343a620ce031c2e310445985d11afa235446c87fb051e4d1c19e857898830b847018e1712621a245ec9199002e44ec3fd85d109e20a3c24f8c410ae9385e31995f5121a156c897857a9c07376c6fb90cf1bd737ac5ecc5d117b137ae1c985d111b1376e6be8da48e37235438d85789b031a3466e4d7d8efa32120eac8b903a9343e3fd828e99f320fc89e4cab907a589a5fec213071247c474e4a9d929a235252dc62b08d614e45fe4a4d929a4372358c6c7085e1892317d30d155d14de5ae8b5920661b6c52644bd967e2cf49dc8b2320f22b52237c7bb0e464f920b2c83f0f710396021809101ca1a3c204816526be296c4a088170236102434780310a9a0c5c2fe8cab24521ac2072c09101ca251cab6961281cb024402180e50a6e0c74202862f08de002408e84bd19f20ee434692cd006e25049838f87070e35f2317c4050df2086491f91ef0ea2233c497446f812214dc202831d008611bc6c0868d006e4c1c46792de88df14dc048804308de1a3401b8847001a086c37b87508a6f010c3b980910c5e1a34344865301ca010c54e8ddb00120c9408e8037145e211c2038f8725be0f0467c893712820b5c2878d7d0eaa1bb422c8b330a6e2d42599c38f133114de9c493e5023a0c949c380c300b6017429b8b331bd62d82599cb7f166654fc4658d0e9bd72924110c2211571098e1c68262953b1be419180371876211c54e4ddb812218bc3468043006e375e423800d1b13119c790462f81ca010c25e862f102e36026c3d5d503213606021876701ca12f406c80e5097a010c0488cc3006e02440218845001a1ccc71c9210897b010c0488cc3000e047460f80370c06211426584bd1c72361a661c40724bd18be317846f8122010c06c846e988313cc2a2446f801a0a2462c925f006d0a26422846f0e9d03960488043129219e452d80ad99ba30ea048c0430122039437b86f90dea02b408d817d0d8502b614480ad18823604021876d01ca1bd437c86f711620244661868701b200dc200926499871a74799800d0a461464293811d27421d542a6922904260bdc7c18c5b11110a260218c410eda0a22056c0ad18823604021876d01ca1bd437c86f71162024406c811d1a5200d441a8f33145e35f42cc875519ae330a2ccc59d0b32016c1a188da9afb30f4785956a9a9f1bb423685c5210e168c46d80e3002d02b6021809118821db429e894f0cee02b46a7803719f20b3c6a04d4f808603640724d29882e1532620c0430ee63102641cc4323113106021809105123104291846d0d39310602180e50dda1bd437c86f71162024462080350a32149c006811d274215346a18c83082d31066208cd7184e1d52620cc41006e1d540068cc385ae33e2620d49d05b633e4006428980860244072853d051219dc37a86f90dee22c42eb88d511b625340068037023a4624517904109a2129c8a88c3c8da3267c56f46c380621b421b5c8df1bae2462172d59907790396048804301ca)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x376c0e089e92c022cea02fc5d10ee62ab499d88d5126e4f944e092f10aee18142228fd301f62564723940d06f22f0491586f9272a01a40db816b05fe0c643a9942508b211f40788b3b16ae2d4c5b08b2516b22d7456b8b0d1ae251a4465826f1bb61b6c02f8ab3246629144fe8425294917d602685d126761dcc46a894125de4f9438d8949126e2ab4346868f124a270422285f5001a1be49ca81b70ea117d62e88773155a4cec46a893727ca270497885770bea181421b822f281a250c86792f519f60e2c36b8f2316c22d647b69176928717442bb8605086e4cec9f2877311aa24dc5568bdb1162016c7a98b3322c650945b0894328e52f6e01b88b30c4a1d446fb805708fa0844890839293830de42e885750af218c402e8545094e45441378b608e371744026877311aa25249778aad102e1c6c4e08cc317b600cc422846b257e34dc9818f21043a22c4a2e800d22c6093c08e80c3094615cc02d4bdb85da2f068e985750c6200342a284670939270638d804d102e17443b988d50d1a1a3c49480371bae0c9408e938312cf4d942ba49599dea13447e9802324412386176800c8e37013460790071f0e0c9438d800d18264f8a2adc8cf051e156c3fd47cd80fe1ea64599395261d1e8e10887548e7f24d40ba8fd30c0612b62178f20870b00c449a81751fa6180c00586f7085e379a140c84529b506ce4a38fd88333003437b88b2827f20c462340d7806e02ee20592de80d30c7c9ca404d836624dc4a0894700d2013434490a70b76317c05c80bb24aa564c97a8c7b238600dc0cf90d31d5a46ec16d93e517da509486f934704622d8430284370782250c47f404d80d206cc4a38941129224dc2e892f501ae01341409651027e0de41c588cf25f2066421b838517b618147918b61095a2cec5ac85539ada2bca256cb19162e1d6c3d44385895a13c20ccc069027e4be40d988cf071625244a380d725ea0134b2890d303da17449a38385094600247a7413f836625044a4894700d2035c97a804d2ca2434c14085d1126e236c3e6868f12522494117813f03321114147800d219e1b5c3d18d790c0a3c8c5b084370eb22ceca9a8b58833315e49a38321009e0dc209fc13f088a1254006807901f104fe2ba8579156e01e437d800c81af174454f877d08a64be48fd8958809b01a497a85d10366251c4a08937009a0e2c1c380d7086e111409f92f10aee18147918b61281a392c5ac91770eb62d6a09fc4051c4e0c7437f81bd037249c2026c1b3128e25043fd806925ea174449b88db051e15d43e6868d0d1e24a42f9803711c2035c0268b6081af01a406b85d1027e4d1a026d3e50ba2236c3ac92f50ff60a3c2ba8605281a388455c8a7b14de3e2415d92bb0af2392c1a989a900f250945ac81ed07ca2d6c0068f6316a610641b788c711620bfc21a804d08b2154c39d873f225a066468989c091c30c749c147cd827a4c0c71391ef037242923d4cb0b2c6a54d458b4385978206cc4a0806905020f944a38579268e41fc86786030f521e8c3d789350572102c17d42c9a1462cea140c4050f99067e18f8c38827f01a418a83871166369409f81b9001a10cc0cf820f085a54c460996752bb617ea0cfc21f05be42cc8b48f2b126904fe1c3831518ee067c1b74069836625045b080690366251c4a08937027e15fc34485bb25ee30a422c82c9115649541c284651352458c9a78037284a4f940068b59080e0a041918ead076e201c1e08c3d164a13442fd860511fe2ae453d8ff71192485a164cf87200e1c6c01b413f80d206cc4a38949059217443be845324da2564346913b023a180c28a813e8c3f175475042c9a70a01a40d989471282252449b8b5f16ae2d4c16490070f9a1c6c61d42c996b21f2c45a8b5b0db21d6c59285d1072a2d74ae088e11012310458682c90602259c5799163268e10dc2228f3d22ee342c115800d079e187c22d8553032e2f92620c7cb116a1d6c2e883170e6222cc737802d14f130465378802805b29b465a802d0c0a38d238dc68d1082132caee86030df6504a117c191028e4ada034c1b3128e2504034813d0e3617544d488db07222c345b08c1118be03742de8453045d304638d8069027a175446d83910366251c4a089a9161a2d84608822fa7922d7c5ad8b2516b208bc579471b80d204f40d989471282252449b871b0b76317c0978ef5115617f43028d0518822d82682c6ef24d9310628a85bb11b60de45ad8b5f16762d6447286d90f961d6c8bb84370af2129c02e915104dd29a63b091768e3706cc4a08b6100d204f40d98947126e174446d837918221c6c5ac873116b62d7c59d86d9116a1f2c3ad8b0d214629a48004c118ba201a409e81b3128e2524870845312b249b4318857900664fa4377913b22ea4f1c49a4bed97820094a909439245653249a34bc1aae64aecaf4471b8ba201a409e81b3128e252400b871b2b9614542fd86310a8a4fa486640698366251c4a08949126e1a2434680690baa26a45b08b5f16762c94586916315e60dec6b68b590efa25624d4c5d522f602141c792950baa0e3c5e0828f11b501a60d989250d12194c4a38941129224dc03489a90dde2adc87049a9a70a2d6c5af8b3b15ae2d5c5a98b61164a2d6447283090db222d43e5875b0ba226a4579873128d22c3485185611be629a655c805d14de) (ReplayFast.packedGroup 6 0x32ae5a988cb1649315e2d48f8494132d445a98b5d16762c945ac88bb16b21b6c47785471bea1cce5998ad68c4f2d4449b8b0d16ae2d4c592909d20da2b5a2c2c68f050224dc6c092c0870b01340724281809a189c5048043050220ec1c28fe30e663e3c77985848e67013423580428b0b013402182810dea20ec1c287670ea23a340728a090e6608740da81ad0f6634f43dd843716a22d4c5ab8b61167643ac45b8ceb0b091cce0268043050220ec1c280e50c4e4d7c9c88a09081e1bd43b387511d1a503c1068b51001a49646fb860516a62d8459d911b16190e1602680e51412189c021828126be20ec746813f070a215c37a87730ea217f49148e2b195a1eca1c2c6f51f1e132c780962119550a060268043070a1d9c313813f0dda282414090cf151a21143994281809a010c313813f070a282414087338e661bb43b38d3718ae3c32399c04d00863a341c287670e661bb431385fb0c0648a41ba810f284e009a140c04d01ca0a040214385809a010c3138aa719ba3a3402680e50086189c1c28931125a103441893e51ad925663ba8d90870b0e144938e8d128e4f9466e804d01ca010c3139211242635b40198ff51ff225649228fd29ff31dcc23386f717fa4a427facaa517ae119c9484d6d96a250345ab8b5d16762d6436d8d6c9a6b0c2436d92328e7f51dca8f438599ba189c49a840d0066013402183850e7d337669a804d008628243138cdd006d34d669a8e8d009a03940218a090c4e251c2078773006e3ab49089213179d34d602680431412189c69a89349fbb1d9c376909b2c8e17f462d85889d1b189c4a089311fba05d42068e8d009a010c71c883b19ba381c0728a0927f60fd4301851512d24a427eec04d0086189c4a08cdd141200da746c04d0086189c71c883b128224c47468c56952724244868a93279d3f5e5a98b5d1196266c36d85809f6f26dc2c947658dda1d943a74a678162299a647c17902ea35c46474fb5946e279c91185629eab3becac28f549f6706d410e4f8f9f1e4d7a7c4c27f0f690e0e0f28ef907053e1e10993569d2b1be4106862a9413189c504804d154e010a504c627009a010c50487731de9282601a804d0086211c313925f05ba00c4072915d1c72311c9f2940d08161dcc62c87550dae11645ab8a0916a235b65b08b2506122d4c6b0c8cb24692826a069389167a4ee459f8b4d2a0a2c8c74a8d6d2466581c91e8ab9166629146b08ad48cc319845044f638a2a4d4a346c8ef0db63912313c68f0d1a189c01b4f0d8ece1bb431246278d12189c7868f871f6e3d8a7c3c04d00861bd4421821b0ee61d427b1c68916a63d8c02686530d1a1a3c3138f8700861bd47868b3b11ca22dc396854716ae2c9430d88cb06123e2422c839914861c0c8068abf16b13e263b986249ec7189c02680430ed244144a08b609ea71bd43ba8cf88ed3013402186f50d1e1a343b98c588c4f01343b488390086189c4a3876d05ba0b4c79eccd51e771d5423f8d409e3f186ca8c4f0b967640845864dd799d643aa696cf6d16b11da63288d2d16bd19460268043108e1a3c34687670dda3f8c3b48c590ea24b7c10d8211042e250480d847d08f222cc6eb845103ea015c02c8053072653e4078814b0ca134b65ae8f0d009a0394021868f0d1a1a246968f0b009a010c344868d0d1e03947868d2d1e12194c5998b3b16a6151c5ac8b2515ae22ec36d8d669a5b211c69685a9270e1dcc8b18f1f04360e2c3a888b1260d3c7e6b688ef16a616ac5ca8b2d11964d9a6b6cb430b562cfa696d381108e194c3b98b3b11de34b478f821b081602ec3a88755128222c422c930706ee0de40498d6d1e4a290c5368b0d15e63c9e6bd8b589adb2c445bd8af71ada2e0a792c5470b1d34b6423865304221e8c03284590dae34b491e8b53164a151c4658e449e3f2d4c2a3923d16762c345798b59164a23bc465823a9e1b01345a84f0b96664e1a3b4c04d00861a3c34687689e130e1c18a93068ed31bb43b4862508ce4d723d1c7770f452a5e4868a9712113bd6018803526be1bd462c4ebb8012250c01b4ead84264afa746c1751ae335c43014e7188ee222210ac40b042a0c7c1bb4e33960a1f2c5814deb98b64ac26edc7cb0db2464447a4da580a600326b8c51d085e3f4a6b7d52102ea24d26b1c4072b8d330e37688b28307060c7b44c4189fa457a271c3172705137627184dd0d5130a65da86db174d304e2338434884b11742124bed8dde3dba5edcd6f0bf92f0637191e2956f0ddc0f9870e808f428c0238c6e83bb1bcc0ee8724952f3a3c86c4a93856e096a2afc55f121927065498862928704647e947338dda1b1c7238723152e2fea38dce2116c117d637b8733006d0a26376826f889a05ae9c9956680bf1bdc144404d809a017c3448e1c80bf1744026877311aa25044a4893726762ab41bc92ef0e36017c37a883b181e1d3c3a8846708d60d840db800d00a637dc02b85790aee509423e8ab726be0fb466b816f01e22d7c5b0921b16762d5c5a98b2515ae428c2d7809d1ac62ae202fc71b009a2ab43b985f500be211414092bf06ca24d202fc5f5009a174499d877311aa250497793e50e3650344a48937155a0de44e08437088a4bc47e985770c0a4aec02f811900b200dc459925f0dae2d7c0b5873116c22d645348af282d71fec1f28b612952)) (q (ReplayFast.packedGroup 6 0x1e365228ac70f190b9618b894b22860f644858ccb28ee05141724ed9a1921d943b6941516663b643ca8c199ad20de45ab8ad720922cec60c8e3b9c762d6260ccfbb164a2d8c5a986270612062422c8c189db343245998ed9224b43245ab4ed9a80641245a98b631db2448e32f93d319c144863338398a1bb143c3dc5083a10601346b64eab9d562cea7ebcad71fae2d62864c76d269542961f683b720913aae5a985470c4d35b67558d6d16c9412677f8b3a86bb3ddca38835c9e8f3d1c5de4f7b97122e443e08b8c9e0f0c649ca476583421d92129d40316c6094c4408f070ca617fc7bd4f079d2e4f4c6ad42539e0e2d44129958a9c0316345a94a8d810e15da3b2c6ed0eda41240048765151a429482488711c011d96824876d0ec93aae6b68eaa8ecb111c2338c970ec9429682486ed0eda179c6c888d70eca10a469e833b1165424e5b0906f8c222d426a2ceff1eed1d963768d450ec94126376946c9c17562c56389f506be2cea43fc94f10fd042e18d810b28653806376876d088e1c8a05bc0b721921682657c7851929319e8008b3a96970ce490583b8968f18f42af478d9572294c586835311be23147a489191e6e182c2a785ed0bd603ec4b688b7116a2d445ac906f168e0f048af88fb08aa1eec3c687230dde2d725a3c353118a3d2418b891d07da0ee24b6c8df1c6223e426d812d25891a264b6865318be024c5a3951b0c0a390402e8c67195e1a225a3d0dd157125b646f85bb12da01742bb8605141125b676c8f49158e27a45b08689a47a2c3419983c71675015e2dd8bd9128225343c388db215a0e24824805685eb2a8c7f94277804e01f603e800c80af015c229878717b22a44741890104ed015e2dd878711b60e2464a90ad17b2250449b909300ae2a442bc9081268e1914741907f000e00240278053298a317c459845924ce194c37f95150d11015e3c390ad0b76325446d838917b2424c02b8c7908d2250462f894d08b20bd434d81770826113c222893712da3014ab0496d98be194c63c84590d110bd6329844f128224dc2dd8a03214a1a2c83f904105ea1a265b18713158e29ec4b688eb0d1125b65a58b45149e2d1a344ceff16b62d647008b5e85eb0bd460292c3145e105a02bc5bb0f0e236c1c48c95215a015c501863321be05ec4b640578f0e42b42dd8c9511b60e24222837917b2424c70592f708fa015c01086471c82477489794c312da00c417c92ff0d11446e3bd91032b151a26323890f11661bf47474057889e382c97b926724aa04bc2228941004e1a248ee80b700ae00dc88d8905145e1042344c12f0126250449b85bb001a02242bb8905120252fc6108b630ef6319c4fa8ac70d1235ca88dd255012625049fc8937000e477405b8057006e240419c88b316c61bfc7bf8f75100e319c4fa8ac71f2e1a2674c86889c17024c4a0894d126e16ec329817b12da02f434d8577006a241420b8e0b16c61c4c881cac721bb27d463350d99cfa243a868c6051521433647388e91719431680b891898430c8c61050b1917a0cca853cdff16c5429650186332189424e3c2894b2051421e04e88cb0b5e43b2824d1391916387402780b714061a6c7b88527049e4c2221ccb9324fa10e2821c90d0fd63a02488c5cd1539183639188cd122106163068184a06b2dac5c486071729295e52b8b91173a181c5b95021929a407e485890907b63a027fccc5b25d53f763ba88d69f1f23cc4a84f3d8d5e021448285b5089e15f279dc6f50eea2ff278bc60726c13c3636384d09e0305ec34b468d8d1a2eda751c467088e1282746c02719723a8a72dc8b1086938ae23284630d2f1a5c026869c9b0313ec3254d2b9ada34ac2b34d6d8a92151c5bb4d2b94ae181c5c84a8b95162e123e2c0090189108e536919303921f1465a86db1c6a2924acd832b079e28b44bb902b0845343e48484f50da9337628d85270da503e6043838f0baa4ae407c4cab85ee0b3c16983b685ab214c39182d509162212429c8530e4532664a585b2991f25344858909176719042da4a93862e0d2c8b080871a5528267a48d172a35080e33f820291df2c8c8b38b088ed706dc458862b0ea220fc3cf90c1006d1da6492892702fd1a3e2cf85a30d221a4c02b800d006e210c78b42078dde1bac39481e703be081c93c46898c6618f45a086591685035e02680d682b7056c0ac835881af1a1c2368de2809b035c02680430ca325248844627964a2d6456b83091fad0d5e2b083568bb3079c39242418ed609021c2c40512610a063e88c9881af0134140893701ae010c882883b0ed224b206bc281126e013406b8689125a24c41708c8f006e039494440d7850224dc02680d7008636041c280370d1e04fca934385926e4b7c42382dd05a6549c3b68f3c81af0a0449b804d070a17640218d8101ad17663478e5a87eb20e4b054385850224dc02680431b020e141fa876d20a604fc418868f1a1e24bc66b82d31e75161623f875487eb0a0449b804d00860e145a88585126238e44038847081e215c7ee8a93181218e431b93c719560fd48da83df1216547c3dd82ff0c0612a43138b5d16a62cec5ac854711de22ec36d85d88c4f4efc5a58bb3174a23bc45d86db135a2a1c3cb43f58502013449b8043108e36041fa4585809a0a0449b804318ae0e14329868f0b0a103c32886271412) (ReplayFast.packedGroup 6 0x5c31991d512822d8c4a5894d126e0f642dd8a911c8213e4043917b15262f741c38b251156194c65d44ff87b225345ab894116c62b5c6cc83170cb223a427f8ed9158a28442f688a901f62d4c1de8a2f1bb2015cacc841306920e1c20b48a9958e29142e888a91f3a421c5924ed992822d8c76c894b126e0c5c8ba88b2915316bc4748659062e2b1c5628a451422421c87985ed164a024c07d838718ee27341de8aad036a42ca27fc94116c623a44a68b570cb20f644a58ad71b322d6449b83171152227c2a785570aaa2d4c02b88b3002e2bcc6969175158e29ec5a98b5f062e45ec5ad8fe9149e3a7c0fb8db508b207cc4ab8b2525ee46ec50e82cb0802117c27f8036a2f716ec23687731c3a45e67b884f0a2eb2d7c6cb891916ba1bd47f44ed9918a23045928b5b070e2ab26cccb59126e0c5c0728b5116aa181c45d85b10cb2152447491750d5214ac8bc8a35192228146cc85ed118a230446180fb164a2d6c5a983bd070e3b64acc8348a2f3158c2b3843700ba0d2c8a888cf11a2129a8bac5490c0e0c5c5308a5f14ba28e45088c910ace366402e88c5069645c61c38b24a2d70c5c1ec890b121a321c65c87f9028a51dc0ef8ca0a2c324fc45a87cb1d7d3d1e63685c91e8e02cc24485a4904733f4411850d0e814136476904c9cff1f8c3778e7ea087410c80f4a1f943e1d8c355514f8c0e1524173485d939229e411e885d2379410e60390429ff7230c87986671ff545360e78dc6a2731cac46b8341121515462a886e71459444e88988d8a24b0e342cd511391b61e144a84f818b3e168c3458687025e00dc6a88a2e9ef715e427b8e409ebf2dd430d8bbc9ebb0c5495246258b3a05ec3124d819d1e36024bcc8e912f22462172c59b070e0b927a3c38f062a26cc80c816f1b0d3b663ba8315263a4cc45fe4ec788da36ec152851b1bc539663768fe31c434a143a94dcf89ee0d3ca3b85730c9533fe36586d31037052c0c7479787123c423c6c4b310361e5a366cc5b02a21bec27b842b19fe009a317c44d0af6316c39444e38cbe195459c804d165508062e690ca81bf43245ab820101be194c09f8b6281bf08045b180df128e397c5a940df81be166c1c78ad681bf08042cd838701be1d943b685af16c62c9402689471062232c04e84e316aa43b43548a430a5632d444287bb1d7d138e52f8cb514c229142d788f314823d9484388a508b223d40c48f47009a3dea100c8f30b360e341c3876512260804892862f09c62d62317c72d0ca6197c7fb44e38b360e1c59289130b360e1c2718e97224a0e3447982010ba2237c8a8838f06f2037c3b686cd11f238d41e08ce1158e27d45ae86f510521d440f9862f20920d72317c5d119aa166c8a8838d21921d943b6862f062e001c03f878d0af215dc88a84f71ad30084327462f862e03643a8914d08ce595c1a780870c5e2d72670c91d12323d245ae83ed100e0c5c37a8f6b14eb3cb4a3646cd95722af45228a6315ae2d4c2d791131d8e3d92271d1250b360e341c388f3122608042e88cd511be45441c7837921921db46dd8e1d08da322c89c853b10f21d540bd944919ae1a6c27186cc903f421c570478d9b9e372a366c78d0d9a2cea3c6c0df0eca1db447a8e210f76062437a88291db210bc3d846cd9226412446f8ab3196a324467093d11226412446f8b53164a16ec64d46a5956632447a4459b8d4a06cc864859b103e2d5a2cdc59b16a61a962e28fda8b372ccc2cd462f831220a47af86cd1eb9166e8648b570eda1d9486480df036635a47ed85a911ae24dc556859b16c24e241948ad716b22c945b18b5111be230c31786ab14ea37ec55c8ac723ce23e435287d5258918be52e8c9114be32d418a88df11f233841e083ed06923a748dd89cd035a013a2cdcb6106a615fc1948b5716c64ebc2cd8b5511be291407295488b37153c5b08ad7164a1e34520458796aa086e5ab860b16c1037e2c38387155a161c1c38d6903660c543b68cfb0c0a43243b28a570b36037c5fe8883227a015406c40df94ae039418a838719f654ec06f8373139a18bc10d8175082918be52b80e5062a0e1c3028373139a086c73b85fc8b3743242c383871ad2295c07281b3062a1db467d86050eca396489e862f1e56166c3458f8106e518be86486050b0e0e1c18a8d6914ae039472c85fc809f2abc027862e9e570c541c38f331cee46ec4e682192c720024795513d910617f4300859b0a3e3c022c3d0c90b0e0e346b48b5716c2186c410c73116a1161e3028587104244f28a6c74f10f2129289ec76d0aee15d4783807f001a1e5637b8794a25f2b1c896c9f506ba2c926a3cac713ea264252ac3170f5120862e88586903f4f845b147958852351a399c0d116c1161e86491250b0e08043ca871b96a2181c5aa45878c0a01344a3858714ad0b9617282010b8a414a14ac6db16b9080617290c928064494100927d16c22d8c8648a570eca4e243b68c6d15ae2d645928b5116aa23142d886590a9211b40c48b5d0db64a4c14a882115722acc40f804519223b944c142018eda4324a01876505ca31b452a80e504023b643998ab90e351cce3998b3a9db31bd4a43473396c627d48248ad7164a2bcc462830906fe0d640498c728403080489242e58e663b64072876505ca4324a018f790652031c8928b61164a2d8c5a98b55275e))) (q (q (ReplayFast.packedGroup 6 0x21045f48b571ada3e548e18ecd15ba195456d51cb8a922d528e1c8bf16b62d545928b5d11921b8418088ed034d46e66ab8ad6a36f2d8c80bc0e5202d46d649d86592485464e31a8042a28f17348a38577216e01f2197c301065d01062d6804120b946469cc9558a3132bd45b58b6d0db21d74384503ba4b633ac81d5181862a0e1c8b4803102f2087c8dd517d850e56c28b8c60b20d23afa811c6e3204512762338445093945be37b84710b3e19f4312c5a30c4a167a8a3c63b262132fe392872303ce32fa895c0870c7e15da859ce810d96450448484f50ffd350e6a186b5093d423601b821d2aa940de15a81ea9d5b1bd427792671d593e965c2836b17053e1e99f87571c9e335a76cc7510c56213a727c17d1c9d3ab63cf874e9cab043c3004c5d98ba097a705c5db2021216e8418b8507a2305442d4df1809a2dda60cce551efe244c8248e5706523de45ac8e0b16a62d4460c8b250ac22d6c5ab86d91be130664898d6d0eda3062705cf7f12262d84a018a571411372e5708761159d366646d92f91ee11a4e348869308da1e8c01b4d03a97a4ddc3004ced83e6075a40dc81b0d9533860d6821c994315249194c61a1e231fc8794c5182a2193a524c8eb11e226065b1804d16a902e6205840d1d5a00da05bc46d0dea2d7447386ed16b21be437b800d1162244c3b9907b154e171449b865311b653142d18379016e024c05c8055164a231448c8ac7158a27d465a8991167634a401a8a2f078229245b08a9d120a1a6c72080e48d7732b43dc46b988e22a92044c7970b520bac49b89130efe084c5e28f870dda2ff43158459100e0c74190831f154a022499f8429085e21c45a98f6f11861ae45aa91270cce260235cc6b912024fcc4a846b98bf6430435d86b893734aec81b40898f2e16a44588e0d161a2a9418f82eb167623ac3bf82ff0e4a1c8c0f18437085211342159279178a2d440218b5d16b622fc5aa88190dc223042a495e725021964849894d16ad011e3bf88d5126e3c441c68b0d06f21e5c5928ea105fe22c44908a9d01122d8c5b088b911be26e45a98c51167641240238c9a98a32a745b08b0d12422d8c46a893715ae0bfc4588325064631440068b5518c210a45a887230e4e1eec0e0925b19da36da4dccf11071a1dfc4908b63153a2d8446f87970112235449b8ea115ae0de45928b5f013a26e4192832319c200347f48d030852091c69e49b9961a22e44588b3b137227cc023ccb513ce011a044cf11071a2c343bf892116c62a745b088df164a235449b8ea115ae0de40448ca11fd22d4c04e8ce1137236bcac54ce196c62b5c192832318a200345aa8c611ff616b45a84ca18796168c3408d5098c311349a34c5186460c9400680910c5242da044cb25118a4f5446f88f312260ca44588ed70eea31441c888d50ea61d3c56b895103e6201c63091cd1c1627d41928ac7001a2464329859f16a6449c5aa809123fe432c010808898c3024c2d1809d16a52ac631e890c859b2464166891c952700dc3419204951b199c87f8ce0950b1df455084531afa454425386c521c124864a488d48b131bbc3f189090e4613dc2c447f7966a2cbc3ad8b308e7f170454e47198d9e2c9238bcb5315e61c36194938116b22d440e791b88a0b44ac4d643d9a21e1ecc3da86410df6133a163d3e9125e149c49842a7958e29ec82b8b5e811713e42ba407f806a105a03bc2a700ee0f6418b8073002e01fc27f808b000e0b1c4a688b31a121414088805119720d2c84691d5119e234438c864b09e6129a282c31707b20ef46508021004a0aac32591d480ff022c163831707b201fc6e5834b03ce2344741857689ff022c0048007058e2504048891f183e4624ac88a852081022e16384ff0e1a022c8ea87f90fc60f6418b850500ee220461c8ca08e1b0c5c04591d5211a1c5c45945058116475416383d9054e32e43fb80871526423446887210af90a9e27f82c681170b1c4a0894d00ee0c5c1ec8901123e14140458e83054e0d246e788cf0e5613fa045c73f035e0a9c006808b11521bc4459408b801a022c013834b222a13dc467945e858f0f6448682c70e1a013448fc63301210b1e1ec890b121a13ec8b58317000e22a48228027058e014495948a98042053c88a470d87b2242c48684fb22d60c5c28282ab1d06009c39f814f035e445203bc31707b20e3c8a3834906960394040807711520a9c013870d121613ec48648a9862e0f64859489b92822d8a3d4c9211136247a386ce1309ff252c4a0894d126e0c5c1ec8b5716b22d8c5af84ff071e451c1a4834b01ca2d440e0805d16aa181c45d86590a9223a45998b5b1fd21b643ad88c112322b1c5628a6f147229ec4d68a110e1a159c74f8a4f034600ac2f5843b0b56142422f80491f4913fe4a5894116c625345ab83d915ae36644548b5509fe18148ea8ed91a5a2ac41c388d1164a2a34630894116c625345ab8659126e0c5c5ee87a919752ac618b83d906920d2c5589599010e42ce96e916e9db30c5c1ec838d255253541a58a9300fe021c3f482c7024200c40ba828b22dd22a61ec894d16ae25045b18ad71b3218cc8ea88a9071a2a4c27c8a558ba215d2454c3d9129a2d5c4a08b6312962b5c6cc8d2d11522d4c32f85d10c6647544a08b63126e0f64501908100fe021c27c8a5517ba2a4c65d91709153) (ReplayFast.packedGroup 6 0x2c62e2907b0ee611b44a8892511b6169499e923f01620e4a5d9c8e3196a284447c85ed078203ec1dd49d79c421d3a0c1c6ab03061aa204fc09f1c75272e1f090788fd345045d990a88b33481c9018e52868b2c447ca865f009a2c82158c7e913ad09960db9394813f027c9ff424192824212085c6ed071a079412082650562042a04fc09f29d10b7689b8d08821707944e5409f85ba01dc64c88550efa3b242e2873f06f245441c38e0d126e250404f88ab1f5611a423291371a123f5404985a10d3605dc9ae913b24d6166408583451972321c3954fd5a092326442a889111262d8c8818fd49f5745e42cf48ab8b8a1df46dd846d1de6146c278409f9d920e1c2e28e130efa01dc04f811f0dda035c4554e0d85ba32c63be8cb08ef736d459245b3a0ae2d6a1c1d14b0bd50b762d98387062a0b743bf871111650b762d983871f56599c85d831505ba179c1c18e0d1226326442a94830c3a225c44888930dda1bbc021877b22d23de448c80930d8d3eae8fc85b28d8f2b1c522859116a516ce70982dd122642ec03b8c9910aa224c5a994832092448c5ab4583a4de1b1c64642dd96a6428c3b382dd1136179a16ec89b21462d8c3768767206e42ec68f8e2d07c2008c46b837912b2315c103858300ee3ffc48687bb0c0a068472c84590b662d5c7d588070ea224bc16e8ce09f57224444b8f19148625d4508910f07da24c43298897112a224c59d8b5d1f562d52887c89711223c6444c8a4b13f62b5c4cd8b24a14742ec03b8c9910aa428c44d820716c6406416392011c7205f434b50a3a1461dfc1c182eaa147226c1c390a30bcd42ee4a68c8f213a0f8465c50a38e22383264ccb5f1c7653a464c93fe9fff24247ff890a85ab1bcc0f442ad85aa0ab417b4c998fda252c3bc8c992271373e740910e990f373c48745b38dda34f4214935c840f45ac3f19141190e16cc0a88206a13b242c48687f91d0101ee03d800ca06f1fe42ec4bff8d062ffa80cc9411f6f24c449795211f47149c34b4e7f9d46119c2a2851b1fc5391e37787db1f45271e3bf89c71e22124c39349d78dde1f8c643890902a2009c15989d68fd31fa44848c4309ee39fa716c77d1d192ffe342803697f71d9c5fd41bb9c5a28bc0dd8bfe8bff15d472385fe9f4b3edc4da4f778ba234127a3cc8d0a421eca789c1431d71399e37790071a12406c1928f1299eb0a2480d4ca191b623643c189508e8f002c00396570e8e1c92573c315071640648f68cf51e8d23fe4a6965c90b7216c5904863929a2422416d06911e920a63bb838911ae236c408c5d712a113863ad881109c2218a21ccae7166a2e0404e85ad18c101fe019807e81db0c5c1de40d1905620a43ee8ef10fb61e7c417882d006e034421c816f02fa05d443a887110de1e84208917d077a089418b83250c06483c00688d711aa1a1c1c985db0baa03b432481528d0f097c24384931cb5160618485811eed10e6aa2843908062cea21ccb6116c6100c797886f10e210e40b7817d10e6201c3dd83ed0d0e1a8ca0185d70da51a8e48d8d1721451a1e438886f0bcd10e62f3942481a305bc0be887110de201c3dd8c5b279e43f406884030bce0f92068c3c116c210e4068432d95722acc4fa8c91124631c2068d42524fa0fb4a0180d114ae0cb221cc3d708210cb69fc91c517522c845d88b3917262dd436c830119410346a0193f9284a0fb42098f7916ae2d8406891c511fe3e945d48b2117622ce455c86d9060210e20f5c31703d6303c34341eb862e00d41428a2f076e1004170812f0d460d3c1a5900711660cb40f590370df616ec0128f7501ca133a503c7b30f7213bc267432d806a0c5c80388b30b4607ac81b86fb065a00942678f748d470c5c51780511e5a399a343c3170d460d241a59599076e0ef40ba8687006d1a8e18b8387213a5664143834f11661bec00694c300a20ee4503803702fa1a8a503c033140e105a84ec3b7077a28fc0ba812f006e281e348920711a21682343c0510282220409085bb0d0e59445034fef925a24bc73291569e3316342c986551e310d0e8af83430aee3b0627b8578958310047f74a4f8bba00543c393c31d820024906803308ea13c2131c59b16661e1c18a931d2642084c8ce817903c2105485d82e104c61d520d1c6d9087610f453d854911d2230474f880f149e26b448c81a3158a28444ba802b0bd60124284895b13aa289c25c87bd1582314c135829286230c1c1888b1500ee2d0a817c09318ed3dce072864900ee2c345ab80e516aa039430286491d9a252c7b98b51213a25045b1902f0a9223a48dc9175926e28d464885c51f3a2c9446289191f2e45d440382a4a13b33dc7b9c0e50c923b344a0894b126e01dc302940f16c62c345a88f7916aa2d5c5a98f73158e28e49da4f739186449c87883ed1ee60d4c3674f73964a2ad47f44a3f877a0edc0ba84169363203c89346cf96a62c34592886915ad152e5a88e6b1362152c5ab8b0d16aa2c9456b8b63117e0c042a4923711d2231451a8a3f131627bc36783c112161f743f684909d9b3b346c18b249d9b3b345f48b51236e039432480770c0a35b460a8ad71ee62d4a83cce8f12153dce84e8b0c982b2c545bc8adf1b42305483c4cdf99be30ec66f893125be3dca8dbcb510ca6039432480770c0a46dc496838512620b842048037108a)) (q (ReplayFast.packedGroup 6 0x2d4459d8b550606073c8a7447f88fe2e821e8caf106062bb20a4c94b1909026e4a58bd923ea252c11f805b228606dc665890d22e64b9404d81490fba1fcc0a1814f0d190b465a8854917150b3e38d8b56837f49ac06c414f80ea18042fe851f09a21bdc726409b8136252c46a805b228617042e68d6d149a19ec02186770a7a4ca46978036813706dc4a5805b228645cc0a487dd11aa235c1bc91f5047e053c2e085cd279a412404d414f9296016c4869173029247d446a92e5078217142e88bf68293252c46a85a911ae0de48fa805b25ca450c8b981b7199624340a483c10fba06fc977814e84872d6445e8b0c837f06fc87e8c46837f2ffc29e8e62829f244c7359083013e0134443894b058e48f411f85e3051a20c47259385115e26d44f789b716a2053c1f68ad721de1c643298b1114822c220a7c8870137027c3138b3a80b706dc3fa87dd047e252c6a58e83037e21d402d8e6b125e24b414682d30d2e0bdc7b99173058d016e0db87f51d06302411f87dd1a96252c1e8805b1ee645cc28291f50b09016e11f81b70fba1fd46a58c0907a23a0c0df8c5b0f76252c02d809b0a0a18140a788d5059e4e5c7258d6d05a22c845c98bb711da090a168ce4b1ada027c8668a2d14f2090c58b8b1b15da2c64584875d2025090e04f82d1172a2dac0d3824285a3027c4c38c1b05a24b448c442d1936a25ac4c38c1b1b420b446898c4c85a3177456742cf970a2c445b28af716f62df4594848516fd053e17f8cab2479026e04d805b847e06dc3ee87f51a9630241e88e831ada06fc43a8ccb029e0514302894b1fb2414c1728c5706f20bdc16982d1059e1acc3aa91290dae22c437b80d508b2221c02d8da7012609f45ac809f034a3e9404f8b1116ca2de456d9073034d0f464a58505036e1fd47418c09047e1f746a5854b129623542e4850511ae06fc0db87f505ee0e4c01a803105a6026c93280d90d6506fe0db87f51d06302411f87dd1a96252c46b8505037e47d47b9838907a21a362a58585961a30645b143d1836e1f743fa8c091d0608fc6a581bf1ee6221c282894b11ae0e2491e91f506f2027c30289131cd60f4484185e3051a20c47259385145a26d4521896b2c6e4ebc329893107da3f5a146c92f02fa24b20dfc505129623542d488d7047e06dc3ee87f51a9606fc1468e6b07a252ec2c285e3806e1a5c41c8c468b0b1fd474189130fba392c1bc8ccb028a30246a58c5b0c0a1eec1c98ce3081a221c877892f0ca6201c4398b5b08fe16142f18b3c88ff2c5c5a28b7b118e11fa2f1c8870b0a2c2c5788b4316822b546898a71246d161600b9083013e2d4c463847f16362bb4589875d1f9e3814535845912aa3ce223fc3030e2d0f467828c36851b06fc282809b1296235446b85dd0725026e0db87dd047e392c282894b11aa16a43fa8e831812352c30287bb1f82171414690cd161a0a345ac93971ada027c5ad8af31ef2344c5358c6b1a1a28144c593fd060a0c1c5a9858d0b22178c04d815f0bda2b72146cb21160e2ea45d895c907a106fe4a588d50b8a1a3445088ad05fe06dc3ee87f51812316c66581451296235c429888f110e141411f81f111aa053c0a58e831a961fcc4c28f790d2a2d242c288a308ce11fc4468d4126521d343a4828d037e05fa2c2c5a907da0d942c2880710e6248c5638a4516a61b042c64b49969e0c0c590468d836e1f743fa8c5b199605144a588d710a6223c7e0850511aa053c0a58e83181208fc6a586050fe61714346898587ea20c47038d3b006e22a60be892e8d1b35b444381f106f23de434a8b59034a1a34451846708fe11e44468d4126521d243a6828d02fe3fd40dfc1bf016b02d400648a3930a228c7ab87551e4203541b4805a914721cc994929102fe462c1b487528d1b16a404f83ed06ca161440388730d1a1b0622c929123161d4a0d2c1a5173e230c5bc41a59f8a069457988c31622461c56d41a5834a2c82346c6c1169e1a345c246c18d820af22c2c5851119223e18e83b908060ef47c18365265206f43a848538a0a252c46b906d07251b064518c8120e514164a588d50b52235c1bc81b70fea3a0c604823f0fba352c62d860519961fcc1c380771cda347c36089131cd60b1c841850509a622c418c831b001a214c3ca8c1290a7221c7258852910f4bcc5a488f11719214e9c282ff013e22bc4da89fb12d626dc5ab8b531abe4d8478c843708b2396a360c2e5279a392c2e286c08fdb472c5a846c1a7f2027c7bc8d6d0a0a0bfc4da89b7275d1416a3b90911151122e1c6834a86c314145ad4251a47a2d6c1288c1715da42c457e425196122cbc57781cf117a0cc20dbc48b12962424485815111ae23541288379004e16d460282af111e221c78186c1100e17142ee85d108fe3ffc0268075031220d43a987ed11660d840db83268fdb07cc02693cd219e3aec8248e970ca62d8c89789228917252c484890b02a2235412880270b6a0abc44788871e061b042e8918f08fe3ffc026807503124ca441a80d924d63aea128c94b02a20094320864509e610fc7b98e6d07c508fe4a587790fda08fc46b890912160544157802709ee13cc72e8251087d0ace04f8b3d16ca2c9c9de8df4847f1fb43bc894b111e2354484890b047e0544013848b05663972156c853055a1c92312c5c50ee611b455385270c49) (ReplayFast.packedGroup 6 0x180a0d2c055023a016c02680910c5a03540a7948320923a5c5af8b5116c613445638ad716a62c945229614833322c418c9137062a119c4eb4059829e015431b862d0c72302402d811d0086013404887670dda1fe439181dd0332005c45980591156069202cc04d00b210a42638de280b33c3400680590c0506967998233293a378c3a88429154a087205bc0550c5a0474021804d012206943ba80d7016e0bfc91e8bfd0712036474e888320124f2c7808e1881af01345b140b780b6047402181a50eea0154316814f009a2d64302809f064a2d745a88ad716ae2c3481986db05ea02dc06b8aa685eb3f0c5a98547034d069602a862d029e013402d811d01222d64302896b138a227c45080d50349096e3b39036829f0154316814e83331bb4523405580b60474021804d012201540cc894d0bb632246908a96833301540a7c05b023a010c0268091013e2ccc4cc940f29060e2ca3280d580b604740218773154e353c06b405580b60474021804d012203540048199126e25340a7825b226e015482482f5071a2d8c09b8e9716be13d407d805109de0f0424544f5809a04740488199126e253402d804301aa053c12d8009226e015482482f516c60e3409b8e9716be13445638a450bfa194c9d744ef89a22b144ff8b3b1d362c92268cee316b90bd608e805b008603540cc894d029e096c0268009226e01546fb8937000e0bd446688d1155e22042fe86531a9e3a5c5b183e7a7a63fca17ac04d023a02448248043013e0c943b98d4f11b60de47558b5080ab001c0268091070e0bd402780550eea44f464a42f5809a273463b925919e5096e0cc894d126e035408e8043009a024412d8601218217ec02c805511660f9c17a44ad87123b5a1f3c04d0ee631cc25686971cee47046cc42f58dae194c02d811d00860134048832518e648f404f8e9716c62d4c17a8ac72c9626b212dc199129a24dc026811d0122053c06a800900b6010c25483e70a2a096cb2084d10a3e14742fe80550b4e2f3c3ba87550426412474b84ef0782243c3dd853716c513be08e804d17ed096e27790d8829f06644a680d5023a010c02680910dda433c6fb88b300b218042fe814f2082008c5fd419981aa002408e8043121206643b386ed2c8e32e478685c28333242448682b71d16016c08e8043009a024454b825b0ffe256486084f909ea41ec5e791090d39035608e804301b2035402680912a52047402180d5033203642e1491f929a44222e1c11d00861d9c3468601218217ec0a182332136253434b419980b603540cc8e8f1b46243a27fc0231d1e56820ccc0d5023a010c02680912a3a066406a804d023a0244a8e85c2895b013479985fa81ab016c026811d0086247c06a84c1001a12b4487809109fe39f248fc11d1b1913fe89b9394895b016c08e8043009a13bc3b980d589fe12b406a8f0c91db11c479044ff8a42213cb20803101b21ac208ec11d09fe4bc481f411d823a13fe2e89080823b18cc5ae891f129a2d5c02d8b5f009a2d8c4768b531c6e2b1c537811d09fe2c3421b9365022a2bc45ac88bd0f7a48645ad881723a523b63198b5d00b62d7c27f8b0d123e253402b85bb152239045798b2b26ca0174041811b03222bc44768b59164a22f40e78ca31af523b605988ec965718ccaf5411d8c66001c08e48ed8716236c24a80f6864b23b4026832495e3115465c92da864b2d744738b62823b013408e8325183e2184799869d24b2153248fc04d123e0394701890d0baa30146418e16959b0e447ee40ad815a24c2538c3bd145e0a2a526c31d080a0e1449785272a42213495582db04620efc1ee8055024126165868301130926d602d8b5e930b2bcc5668b5c9037337428d881a92d72b5c586838115e525566c08a9691db2d744768b54929723546ac88d891471a44927489b9c3e5462447cae9173a355c5b9488794ae21ce51c885396a246e45ab470d8e1a2e6209ccb5115ae2c3409c8b548feb2a5c6c084848e1b1c345b747499fd62d8a39fc09f16e22bd45b78b6d159a2c9a0b5c77f215a05ac12ac00b001204dc2e284650712167c2d1817b1c4505ae804816b04a915862b08b0c84ab1a343f9874900ae016c021877f0e7e04dc2e287f50dde1f8c1b1872304aa49bc22892671f551fd602d805717d224dc38b8043026e0de42e2923d013e446c5ae80930b42194c5ad91cb1fd51fce1c681368e93015c5a8416b80ae1a343bf90ad0e7e3dcc0b586ef25b21fcc3a48b508fe71dfc39f8b568e93015c021807716ba2c343a48b55246e2b5a3eec6591d691d2602b804316aa016c476889b0cb245d238bc89b17d11c365728b8d246e2c6a360cae317162e5c9a48b188d67250466f46278c4e213c0198e0e8d1b1bb423686251fc5189e730949c8b0b2d847978b51013e2d5ca018f1e8a9712cc5f845058dea441441d8e2902fa1a5c1638f5b0a46362a242c90b1cfa3ffa1facaf90a922bd214acb290a9e2caa11fcf3f16e906de72588871459016e3c1805a8293073c586409b87e6266a02dc23f129606dc3ee805b22864b9404d88d711aa0de40a485c50bba0fd448993cd16b20a545a988c308ff2c345798b5316760c0c38643f58136252c02d92e511ae06dc46a85dd0726442c2e2814906f2450c3fa87dd047e2d8c02683f5110e0bdc4c28e4b08fe2b5c5ab8b0d15e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c9c386eb021e027c2fb915d100e1e7c86086030c0a194c42d8919158e2b1451c8cb511ea12da065c09f16862c545ce95b915be2da48b383c700da2ae480089e906f20e041be8da903ea2bec59681c1178a121c065465d8c4e1f8c3ed80530c73013431bc95120d918b6265883d0d7618aa2b4ccf90ad1189e02186258fce4aec87045ff80f60d2a2fbd0db1e5e2d3211fcb3d16e22dd411f8b2716da436c184935a8b9f2b4494f8ad4842f133422689b881fb027c59e8b0f16ea08fc07e411396222e145948b3f07e603f61e3928e80a71f9c9f985db0dd61f8c37780fd000e044c2fe9147008637dc459910900a61afc1f2815281fb1f9c9f986ef01fa00348cf84cd298e451c02187670a1e059207ec21701fa0c6468442178fce4fcc3f286ef177e080402187670ed622ca07ec7e727e61bac30094ff01fa1e7c01b82170086173c2fb8200842f085c8ae45f78fce4fcc870808c8bb7039437581150fce4aec30084cd0b873004684459d809a28bc8be94a08ad300dc41e8d368ac30cd42b4841b1eb114de4588373037245a228ec647197113d604991cc85df182c8da423d86021b641bd875d2299059e3ae81fd139227cc53c8ac5047a059c9fe882305dd13be8f78405129224c449786850d06430a07bc0b307160c745e380f70912537a271c3e11e3903de1b880f701ea588c0418190898f0c040e7907c897b1bd441d91052a0238a4282828d080e423434b851f18a912762ea88d888231dcc06ccfe1012202bc06c432199e20cc2058c77320f6336c490894101610c7e3b9846d20f6336c3a98937100e33b2055c38b0b9240945e38473064205f418f88b101550c864248410863f17245e38473204a05f40558c49063e0c847c34411a67e1674748439f82fa31621abcd4f01210b2602b82c8865b4aec2ba857726ca113c5df42f5810a05b2176c5d1194106fe02c85cd232e06fa171c20d283d06fe3c381be84233ad4108884a837f01641718391071a06fc02a804d00b2254464242e380b20b8c2e888dc85c7013402a895100b2173446d42c992a240a2108c65308b24bda106c0590ba201920f0d3290ea906962b08b2482332cb42718b2880cb01640a7877500aa01348aa88d5284a019408c81a512a206fe10085cb0c5246820d2c835106606fa08cc0650eea235402a804d1dae04644a88879034a093c3a684a4834b1dd402c806511aa0154026811912a221e424e862510f64ca40a791550ea6078445981a5001a4d1c23e92fe83c31dd402c806511aa01540268ed712a221e424e93290712053c5b08807126e4554a1283250ca605f40bb89670c0a078440b86c283c33a5c824832d2a350466032805922aa053c10085cb0c5241fca64860080cb016476b838906f201548aa94250eea23540a7804d00ca078401b81bf01221d443a781f3041a0934233800d02320844314867b0bfd0846006804d11aa24dc02a942516c22544108847711121eec32e89a11dda465416490491d2e44b455c4211801a15e402988b283c311ac3aa824f094a14e429d8950837f06fc01b406580b21dd446a89371dae0e241bc9155029e0154026803504221e8c98480651162036417a8b6112a23ccc17982ed08220784171847d18b90bd610085cb0c5241fc9b141e18af2017483f8b4b16b22d7458687c118cd06fe06c86f911620154026877511aa3b5c1c48b61126e45541928119034a194c0be81bf0a9a4bc42ba860514122d8a0a7c5d507223b5a02cc04300b204761c889988123189466d405980b2010c08e8091154e4c24345932881ab3244ac54091809a024402180d5023a4024824923d00b21dd402a81f310fe500c5b18b612c0e2ae44fa8b25161a23141ab411d8086013402a811d126e4424a01411d80aa035406b80590086013404890c9013e2d645b0960715662d7436d8b5116a6151c4618f0a80b30354021804d01220154192811d00b220a45b193e516c240cc0a7405980b2010c0f085c10cea33346318e1883c30154021804d03bb254483d41a5801200cc4a1411d809a0154a004059808604743ba80591b11053e74b809f20921a8c59d4059809a010c08e814f00b203640d284671ba10696021877501b2013452d884e829f002c06c8775267e23b46e887530426189a02cc055009a047402180d901aa1dd4048832508ce4e1ca0293e5013e1d4c7908213100e48f474b8e2500b217dc0a78c2916e62d34a708b1e829f4f9404f8ed10db653c40a783c7162a48d4588414f813e2b545a18b0b2a0a4ee40d3411d8086036402a93e501aa1dd40268325001a3a541068751109e309c0188043001a083406c8c7d00861dd406c800d041a1d44403804d0122027c05f8e9128022d8c8248e9712362b1c56289f5196a0b24a4b40d580aa013402191250eea36444a880430bae455205bc77512a2364202cd3e5013e3a5c02c8bb7173e2d3c5d4908316722ef47af8d3480b33a5c9f280b700b24e7205bc09f1e8a2b1c5628a45196a12f49fb8c2915d22cdca3f8df51705016604f93a511ee2acc64880590cbe31141cf8b4280b3027c5948b7f167e53cc4058d5280ab047402a8c09029e016405b83df01aa07841c693ab06a20c6c98d40d5823a010c3b9814f002e047402a8059016e18b402d8043009a024406a8199116603640d2953b1e564a0c440874b1ec6) (ReplayFast.packedGroup 6 0x518c36040a5957228e45af8a571ada027c0d7861d0ace029458a806d25962b7a052cd6d013e18741a98abd14c61aa42968ab91472158c55e8a6309ba1aac2b38ab3140a29145aa8b53105a17b487686a1083637ec25c815f014a267451541af9572291496593ae808f1f8c5b080fd0efe42b43dd87db0fc6014c0308169008e2d445868b552a4e027c5ab85491d7e221c55c40478fb603f42e080471a1105a608980fc82cb2b5c8438b5282271dfc7bb40fd8c5a02ba066c9192a1e50ea057c0af0fc61f6ca0087e316c201845868113019a02bc3ed8b5116b62d7c02987e30fb61eec37788c1253e05a407e8164833f422c2b54165a3f2005c0b241698a92389c5a04165901e1df48fc809f24fa2b5c5aa806d0c22496c81d8ea5157216b42958a3916a646b4835402f918200bc94f8d19123205a41fe4113815e2d8a06ac6c116d903363ed80af0fc6500403080530dd61eec08980d5086e2d7c0b28b61161a4fe493e8b6316b6203c5aa809f16a22bcc59287ed2126496c3af83f9060207f41bd924324663a9455c86e50dc6033451c89f512ae15ac01d91cc82cb1f6c3f18061015e4fe4375811316be5004029927d0f760cba06ac7db16be1f6c3f18061015e1bac3dd805302260354377877d20361c9c0d881af02ca0fb478990a482cb1eec3ed87e300a650049fc927d065d0356a0093f901aa4df2089c453154235f42e883931a62254206ad40116c62d84a8b904927f249f404f947d11ee044c9b68ab3101e0352057c7db16be2d6c07e819f0cba08a43be88d5126e1f6c03088db07262d7c0b287e3161a2d84a8b87bb00a618b452b862706f22d4404f847b16ae1bbc91e8e1f0642070439384371ce62d4c55989fd15762a64633805d07ca192437586a30d76201c3dd80530c4e111c55e8a63156627f491e8c6700ba1bac09387e50dde00d415d84cf0f7222cc133828305b21a3c193893508fa02bc59d865301e255ec1f8818102c21ab457981cb1ed11aee91e951706421eec633805d16be049c3c48ea716762194297852d05322fbc4bd89d90d460aec00c957b07e205845e546a39cc21a8c49a840f10ae05bc0a946a39082299c01b465d8efa197234ecceb10a51a2e5be875f15ed19ee5b08b531bae3afa33acb6116a6238c32a882c8cbb1bbc45980610dde0c8c3fe8c00845318b42e285dd0efa16a43f1805302ca295c04f80610fb61eec377952716a608a49c9901b086e2d446cd8a3916aa2d5c55c8ebf16c108a64b58138833f0184377877d033e406c22382288c5b1df47bb46279c3e545c47d462592ba03020b2c9490aca059418dd203081a2a4a0b2c949210a01844a485d71c3501860b2831b00c1176e31f91468637175c16ec77d1241018668483150dde0b746848319063600343758061010e113421cc5d10af1018670987e31a120c6418d800d062e0c5417f81650fca1f6c00b806108721df4223906a8b9f2b5c579837f164901869c3809f16a22d7c5a98b5715e62c9459d938516b62d840308ad68adf25242b28409080e2a4a2b2c949126224bc4218bfe88f7295c04f8a3915722d8470f88f48873151428c93e926290cbe5b18b5b101e246c5628cb516c22d5492d8b5082cb29cc0b286eb0fc61f6c197835d92a235f2197c5cd225505963f1805324fa1f6c3dd809f02ca0c549fc940120922d8c5b0811320de2d5216ec38d03ca271a129cafb0cb22be20b2c7e300a61f6c3dd86ef1416059438e8a0b02ca235c11fcee712a1085e8798b5282cb027c93e8379070e50048248b6327f22d840898165042e18445aa4217a7f211ec11f4165a6da2db2089cfe91a3103f63af8af280eb2dc421c8b8e80a71f9c02685db00a6032c08980fd00e9044e3f385db019603f43778df70ece044c02687e30fb6014c37587e50f76254484288d50bce2004006831903be51dc69e84791fc6201c3cf825316ad03f6377821701f9044e37782dd099a4c8c23894af021f4eb40b240fd9166068489a40cb8c4a1f8c5b086ef0f761f6c3f1804d0bb6014c32e86270ece501406580fd021e027c2fb81132a0a2cf45858ad511ea16c40368ab914720cbc2b241138f7601342ed87e30fb6014ca02865d01fa0d7431380cb0ade044c55c456fa2ce4a2c58741138f7601342ed87e30fb6014ca02865d01fa0d7404f8cd31186005c313811311562b6a089ca390f7601342ed87e30fb6014ca02865d01fa027c669889f0dde189c3b380cb021e044c587861b0b62158c197c0692039044e51c804d0fb6027c02980fd0fc65014669889f0c4e1eec2ed865d01962d4430d8d56821f027ca02811306ba0cbc59188ef19a62ae451c810e86bb2d3c5ba8aeb160e2c841c0806d20010cbe04f9405118a334ca3e85cf2a0a2c2c94585b100da2ae451c89e90aca422c1974113977a50f44628b36821f227c462856e81fb1f6c3f1804d00a6189c1ae85db280a1eec32e80cb10521714087811303e603f21aec9511911044e74b85f7177a4e94a46891d1b5e525a07ec0fd169e3d7c5ba8aeb16424fd45c240fd9d2e17dc089861b29e6197c07e41139d2e4e1c04f88f5157227d408983450cbe046459f8adb07e60df41ae4113813e23d455e8a631566324455c8e9701fa044c3e18f50821f01343ed87e30c4e1bbc3f385db0ece18b402994050f7619747a980371052)) (q (ReplayFast.packedGroup 6 0x2c942eb80c512421dcc5ac8b5b1292442c5af86d912922cdc2eb8cd1124223641c6910b0ee6110c0db8379031a09f41f6865305521fa45b0440d8d6a12342ba42a996760c24026832505522be45678af7160a153c11b809f05610aa61928b3b061201343e489f713f229f44db92d5171a2dfc5728bb50a9e4de411b873e84fb38e45b041b792922cdc94e418d809a387c45a8b3b031a0fb45ad8b5f0aca2bcc5aa8b2516a62d742a793a6831b4e1470f88b515e62d545ad8b2516a607f42a786d90b0103164a485d71242103413e8651166e0134489878315e22714496867f270a2d7c0628a970c7a027c84181b714f216ca062c9490bae2364578840d138a20041469341006e0e4c328892d0cfe4e1416c83ed06f224843ac827d16b2013448990a905520f043dd8bdd18b6049c0c6814d0daa123424d857d01e2420c5a880930f8a03146a680390f721b5c4f88aed17162c645988b0b098d2bb65328b0c93e32bfc5768aef06b227c4a4249c595e2175c4908783129223641bc827d0ca22cdc5ac804d284a24b433f8b5f161a2c1c57f8b0515f22bdc71986d91c3e153c4e24b0792922cdc59d8b0716c20f1c5328b5a960f1f2c5b04933a7ca392ca128b06881b09f43288949166e2cec5ac85d7009a0c6c59583251c96509449088d92cba0de41c4840d081624cc33f8b530f064f94583cb0d1672153c5838af896732d7c4e28bab175e324c57f49c5918e262c53594e2881b2ffc4e2840d006e14e467f427d92922cdc13e923c966f24bc496840717fd09f6277827c96574d04146960b006d2c8e31e8a96964308ec5ae4b0797222e3c6498b8c89df252420284ef070a24bc775838b0d0a2ffc34182db160d2c7e31e8949156208dc2eb88d9168e03a6602857d01d2343a585c32511e215bc59d484d80ee25242eb8cd1058e323c02d8bff125a42cc48f87eb10990ac64659182840f081c1584b07863a49a49554af18bae1e1c4904aeba84a2b5655f8b3a95831dd46724abf92262c347e1800095271bd47134a8d8c16153c8b88793246529de45a8a6d196a1c1c47a843721a1299e4a785cd11b929361c590589147251cab688a31ca1291e14785ca93d7230418081cf047a059a48ac75d0602073c19889eb13ca29f45ef8db5122a12c2505d41328cd28264a380ad0a323fba4fec8c31db922167b08e6086db362ca10836d0dee1d5a05dc76d128e02ec418813f196e22142068519006d166e1c3859a93a336bc69249c597fe24ca0b9c9c502e6001a4e2d50702e604822ffc9511f091416a7d850484b747e43b3825b062a0e1c7ae8e2d1f9a005c01183e11cfe17fa4dcc5cd202126c637a888a933b1c9465f81e703be176a4ccc387062a0dbc63b817924c108661c3831504322662034c31500d222cc37b942293330dbc63b8179017d259e8cf9533219525762ea91c8928b1dcc048494382223cea49ec46d29a523be3be8cee86370c6c2b248ed8ef231d216ac4532a8e1514677872b004a0b5245fc6f1284522ee4a39172911f487c97b4887a05a3fe48a0487b8712444a344c5bb00b609c465781a50d11068e32c86070a921d6c49e85c7158e28e40d1856290cb0c040d3485d8caa184449f81ab22c10f662ea88da855342a40268dcf05524d041ec485ba26e0d3a42bc5c50ada005c83d8dbb0ee611b47d586bd0795213eb288054909723d426e92c48a671104767853289cb139496248498cca466a41ac30700ce0cd2419c6f70df2530a414c5b924d9208e3748798903705ec9954801928224ba211c8bd08451ffe4618a8c8ffb22ec7da44bb91e612ea022c8bb00890ace9c282b288ff25ac23f47f99e5e2822102c8f304091cbe49d872e863f231418f435591920d523f3c8b7157d131e45e84c68fcb01345264263a5ea098a3edc5591a551f0e3ad885c805b22d401641a7917e069a3cac8cb1be91e364898d5a8ed722d49d8474d81a6412a270c6d909c11d2e02d90188e3b244c8c846e3916e3d520ebc8c503ad1b0e04f94448d7f2a945f346bb86a63512351c00b0f291a860bb8d6e8d1f231c5e04661918a349a32ed1372c71189e04f8bcc8c3b027c6ce45c7918226c204dc3090135150e370878c8963232460b447d918643fa23dc8c322410a0645b828087e3232c33043e5916e46321a2c08d0d850cbe3ad9152864f43242a143218b563b4a172c8c3224d0a0e89282e484530c7456041cb907636aa08bc4b100a904465eb8aa4801b0444006408d822e003203cc07900190146028800c807300e4006400980120232047c009011d04860048120818300240604007800e048205ec007017902fe00380be818b001c062415fa1262d52052c4690b8e1692030c945103629da023c0530fc61f6c3dd878900c203f40b48047014a057c0d78b610efe072c5af89d1013e2d8c5ad880f164a2d545a990930cce490a0e5c5d70f2e2c345a88b63164a2b5c5aa8b53212625ba0d7c7bb0fb61f8c029806101fa05a43c48047014a1dfca2d415f8f761f6c3f1805300c203f40b48789008e02943bf945b28010296a9380a516aa238c5b040a596a2295c04f80a502be23d455c8a39259635b404f93870ace30cc1a28d5715b60d146ab865515b9057e5c88b9d0caa2e0a052ca57013e2f4452b8d6d157228e40af80a5163e4b2c447415f9ada4e148fc8ab91472) (ReplayFast.packedGroup 6 0xc6e1a6831b06a10b9e32a865f13010b56479940100c24e2a13dc5c71b5a3a7a12ec4530efa174425384a30a2e0b520f5c32912263f0c4628b2520122bcc0e780ab002e25ac56b88a1113e016c3b68b6120f6253c5ab81eb16a216ec7ed8c8b08da12941b488790ea907ae30d82e683b7010c0268b630ba2076c5928cfb1f3a1df43c1884f299d076e02185d116b601345b188c106a6097456389f514f6076c5a989a90e62173c57981fd0d762cec18b88b30dae09ec3c188db06863e0422c8a0f16ba34140f5427b96b62d7c7f4873684bb010c2e8804d16c609747018077126e1c4a12ecb5b009a2d8c460804316c2237c1ef8407126e504472f913f0cee0c9a0edc04d16c6010c5ad89f5148a076c2e58b570cbe560456b85af1eca2904398835315e6173c0fe858a83b729bc1a98b5b009a2d8c4608043086e076c30285730c5218cc5ab8b612806197c46f8453088a2d64a679137116a101c5628cb511f20f04245834f15e6070439a41db96b6010c7a0840d13ea0d4c0268b6315ae027422785d1088a009c2bb9137284609ec0ed8b3b07ae026c1af834922b6173c0f982af051e0972206c0870c6a40f213dc31706a60134227915f04f604542ce83b884f70c5c1a98b631182457c01386af255209ec56b8af30b9e429404e9570880f35cc7a4891d257a0fb428184c50fbe18c4300871f28250f7e5b18f971fd25004491807720910f467e18b5316c62d7c329865f0cde19c45ab8d8516c250041e88b3b07be2ae4563907712fe1b8c5a882010b9a33ec46d958b067a40cc37a8f3114e90f7e32f8b5707be175c67d43df93ea194c32f8b5707a22cec59291ab07af0de41c7809b15ad0f4618b80e5040218a42e58ca5272a1b24028414996b23db45798b6116be01345aa91611566281455c8a6f11c61dcc45a841116a6153c32a86750bda12a407d81490ea21d3c235846716662d647b68af316c22c34aca8b5d15361ee46748cad187a300461d83b882931b5c3848b33029106b680d87270e4606b44388dfc868f0c240fe81d6863722c43179136852b0a5413ece8307be09f214ac29519720aa604383e10af61c84226885a852b0aa414a857505ba1ca41a3860c85bb1bcc45f42a98af60a5622a95a084fb191c7418cb903ce09f41a788b1226e1134394427d9d06079c3238cb90ae61ca488f88be84a3182c9d94239925a24bc2038e60845730c42584203a39247aca6241b7813e057c0c7c95f16b506360a0817283171bd4a4f4101829a0eea078c2ab077501862eb82dd00c103be4ba85e51e850316133879916b901860778b0d01e225242eb88d906f224843ac8af1018a01845ff8843108e392c19288390d061a141018b59009a110c6689151270a06340db8b61046e323c4e5809f0f76063c080890d1d021904269818b22ca37ac45882ff045610dc5af8b5d086a2d6c22c9074820316d462d8d0e81e325242eb88d9018a01845ff82db108e24ac34186850406013407881010886454418b83b7077e457c1eb931f024214fc36a818b88ea350a080c0ef161903c607780c500c22ffc16d892b161a25242eb892108860c5c1db83d507ae18ec206823881df25242eb88d906f224843ac8af1018a01845ff8843108e392c101880716b201340c581cf01e222b46b68dc714f2040427780ef10ed0406026820301e235b419489490bae23641bc8af1018a01845ff8843064a211c41c8b5916762c8c24640f184062d4c0268b55031603c452983291292175c46c837915e203140308bff1086211c19288390576194c1018b59009a094459d830316be0aa454b86051d0218f42f685eb05220404081827d2cba0a54463854b17550a560e788bd1c96262c11d8b5113ca36dc572427d86064e145904251831625242eb89210eb203140308bff1086211c72583251072080c5ac84ef270a09443dd901f27c909462638b2483172bc457940f196b222f419489490bae23641bc89210eb22bc4062806117fe210c4238e4b064a20e4101804d0316073c57f8af715f2231c2a780f1135a13bc1e8418b93d229bc45e87090f764f9480f890b215e2cea078ca6f199226b2077c2950a9e36d45c540e196be2d6c047c98516490186062856505c20fb407082030bae2524489892111b2442c7c28af106f209f442680ef1676018418d90a9081e4e141c983c102de062c36986430c7a126c04f908301e2017404791d11b4a22cc36b8a49247a28b44c589f313ca0942030c5d712924804a9093e92cba0182077c565018a0b8413e884d0bae24843ac8af112923e1488588d904062d64489856f080a10248108b1f064a48047259385072631243dd809f210614e466e86cb01de190424f918b086e22cc17f822a84fb175c490875915e225247c288d90aca03144038b5904fa0e542b7840518761024725853919ba149467f80ef2cb2127c21b93a90ed629ac6358af30ef62d6a13ec9490bae23641bc8af11f0a442c062856504062d6402685b3063609f22d9cb3b064a48042468cd127d115964a4893084fb06345b040e1818a2524070827d126112365a982a9a86224ca13ec2e12921038606285d7129200cc29c8cdd19fe038446c41b7809a35b411b8b830a9e2e42062c0c51292175c46c838d06f224846688b3716b2442c3b981b7031a09f44008b6084fb25242eb80c519a2))) (q (q (ReplayFast.packedGroup 6 0x2d445af860715f22e342058b128d1b1a345af40e3854e1df403a807b0d162d8c5af903301c61a365a88b9915f6102c58a468b8dde0d8c3f18685951e1c8c7a387b681c747e474b8b5f0bba01ec1538f790c8201d43be809f16c63fcc5638acb1472291453d8a6316a21a0c5888b7715ee038c18546839ce616ac21b86a91a720e62051cacb14c62b1c5228a391ce616ac898841b213e028c683467f9ef235b400b867f170e2da456f8b79162a0b946068da08cff3f0c48c8c0d0cf74e1c04f8919158e2b2c5228a6316a61aa42c6852b08b2128421b856316a1134660a8b68822f027c03a8b3b0efa01ec33a8117002e0a9c5b1864119a6230426888ab16b5134604f8abe854f1df487d41178efa2d8c08b90fb0c82334a08bd1f90efa4f5c74b8461014b1bb4052407b80ea027c5b181170086039432086ed128a2b5203ac77d00ee01d408f805480eb2d8c03b8b3b11d61df433a807511621bb437990bb0c8201ec67d838722d216a42e280931ada3de49cb86c7019901ee3208b632066562c1538b5a80eb1df481b8e2d07c201d43938447226e0d3c0d0807a80eb1df481b8e2d0046384c00b81df26ba42ec73f8075062a33ec1c3918122d217149304075a1761df403b86751c26005c2688b630c8201d2268c5c508ca3eaa03ad04900ea3de474b93d309a119d637783630fc619c69378723191a11442238035222e17fa337c31d0af2129c83f853b169608a499a465d8cba458232fc4f3093d19766088ab88ca302fc32e46438aee15d40418bdd180502a604280a88c83500c02d94828c7301749394635847a29e2318c0790aed18be4a682068c1b05d400345ff8f661edc29084ce8bcb115c87c877d0ee62cec0308fbb06f217947df8b5b11821fb404f8b5915e62c3436c81cf060646ba2f2cfbb013e4fe45af8b630bca0f0459290a916b61fb44c245e5961a00045928b5915e62d6c36c89148b8f265c48c45bda30a2e822dbce03008516d699b83b68b672bac5b14457929e442a21acdaf0961029e2ee8b63086a156422b85b31722029c02189371f0916ce5b18b5f127210d42ac809f08ae47e42ee877d2596157459986ed03ea02945aa80e515a91576a008043036d029e04f85dd014e2e44462804301ca2ccc8b1943c886b10d42ae8b510bba47e42298a850efa0c9c936455d86ba2da221acb6316be05248fc869f06ba10d404f8b2716e62d9c5b787bf05dd11d61808fea88af156404f8b6316be2d745b089390c2237b45598c9108fa115c8fc8b5f127217748b1818e88af17743be86ed03ea02945a944358c72010a205c05516aa47e4842893716ae2d8c0718659044e35cc5638a7b1cde2d6a071c5dd0efa181c5b186590652089c2ac809f02920c9437681f5014a3a5c000891916762b1c9c98a39203610dc739840a814b11b47638de301c608cc052440b8d1a2d4a185c68b10ed0bd61c68f10849f1df42298cb301d616f20a4c2f500bf017c2778b5280bf40cc5b18149086a11d405c8b25086a017c4798149049e0e3422b8391009a2d7c5ab893f0e5a0c9420585af2a262d545ae854f0615115e04f856f2849102e465893f15ca2b7456887bf0caa102a127c435155a11d421a8149017201345af805f16ae24fc39683252a262d545ae824f164902e605c838902223a720a4c05f2a262d5c8198b5f086a13bc02f8af3064a05245ae845716c6420c04f893f11e601345aa87330c3a08b41738b5115722af456b93870cf628e45228a63086e363c8f286ab0a56032494884590b1d115e49f88f3155a17442b783870bfe4b3c5ac8b0d009a35ec5aa8c1b15763afa0a4d03301ae2d7c02f8435064a2d545928b5d127e23cc39688070a9e182c22b8f8b0ade3e3c0a48b5915ae22d42d7830a88af24fc396824f813e153c1278b5088170c04546424f8b560c2a02fc43508ea201c02f896508162d8202fc80708ea10d42778b610b66259471c84d3100225042e8817d11ae1a5c01a852304664afc02f85190df2087412782c709423b342ae84568b6710d48198475100e1bb47f1846b0b162d8a2cec399148628dc6cd458b9c720e7c400456f8ba24cea185c65511963afc546917115720c341858a451f5216322b2c54f16a50ac65bc8b2d170e2e5458a82b115bd102e71c88011282102c0be88d7006e0d9429187548a971efc75e453f87160f6229cc5231c7113be4b28435100e13bc3498aa689df13bc4b28061086a11d400b846d0b8a45e4553450399b6322c70e88330d6e16da277c4110869134e4a088d4891b024c07d9466891728d468690f281d317344a688d90c7a2d1c55880e9046d11d63b98434888735ec5ae42b1917a153c1be830105610bd6030896481f30e3c2ea80f905e910d65f98b5e80d301a4a9d440f863a3cb471390d328b2504c114860110c200dc92c8e14881b147c3dc4407929a410a1efc5c10796168c340964c87af1d9c7cc4369871225447ee435f86be28bc2fe8c1d0c010d7e08d8c2286a3239c405916c868741fc5a54327961a1bcc37885750af2392402e807900a2069470d8937064e0d0c3be872a868722c43dd8c5b09f632e40138b6105560ef463343278de21bcc2bc80791c3624dc0d280510aea18147248b0d0dde22c40e0871511b60e4c0f18e8316c20fac4df8a71167502a618d81e7015215e41a5844d226d) (ReplayFast.packedGroup 6 0x459c47c8edb0f961eec3028b5d16b21bbc025837903ea2d6c4608f110001012e16a83c711720c0c1948c6f0666070402e87251c821dfc55f4029819e0064025802916b1012e00c80cf13722d6c460894f0b9a279c47283c711720c0c36c8a2d00962bcc663838106f6403a025c94f0b9a0ca43c2823522e640a40d28b530666153c02e90cb16a900a62e688ec80332d5c1f389ff196a23941e388b911e60c0c49d8ee922ce23e43dd84e70c0a0064380802903820a848288e5d1c8e25ec9f789bd0022089c0e9873303362aac9b24029803222e41e380cf13ce38f41bc8aa080332d6465a893b11720f1c1ca89c316aa32d449d91672a6e22e447283c711f2181406789e7060600648728336803332d449d91670f7622e447283c711f2181438f81630f12139c7748395138627fc18181c90e0a25ec4b089d913560e8407d85fd0ca6006459290d30072042401483f704ea55ea00cc8b907e61984abd804b00310df61be8d471e6d0f9e65a83e70d0a2d7a00cc019005204221f3ccb511e6244ca0291670f7622e41e380cf16be2d6476d83e716b9057e377888a8277186c49d8de0819f04ec021891313ce32d41e388b911e60c0c19483950b0a2d440af868516be1db44a785d711ba0de41998cc700da2bcc0678ad682bf2d44021872d13ce32d41e388b906062d6480686ed02be0b548b387bb0e4a070471e83791dcd057e4a78fd91c160de44c4413b922632d447283c7117223cc19483950cf61fb40af8b550b0a2d4447e8de105aa04ec33f86ed16b104ee3b68913027621fc7e146859272537233dcb550cf62d4465a83c70a9241849f796250dae0b5433fc3c7196a418449b85490c222d6465a83c711ca22e447e87bb13ce28dc3bc87230e4a10dc0e085631c7a16a41bc88dc8cf719ec5ad413b8f821f543eb89ff13ce23941e383032c4a04ec36e87051f4e0e8482392508cf7239445c830311821b643f68a2c819f1dd40678235126e46fa001c7050005197e95d9383067204bc62f4657888a47242bc45ffa8260ef22d6d44d20821802296c52d0cae1aa205ece1d191605ec05e45a58b724d6454885791c92005ca11802708ca197a2b0ca37196a36f445293c48abb430434b85fa8a1b1074220445f88be142428685ea8a2312dc96b902c896f57c4484447d82a2053472a84cd28cd111e3148f0e881701e42bc43f580161bf42ff41b1809a22cc0d88da5140615e44a8828f11a90f9e37788ee87a3504c30095e506bd094e2ee8682847f1a94a8641b7836e1dcc0cc8b63047e303c819423f836e2ccc42b877304a63a5ca00809716c608fc2e38ac7148a0b465a990e7275d08fe5b1940101ca0f420dbc02f22b1055649c80d30f964db471841178f9638c45598c91157228e448c891d059a20540b08bcb144a045c26c843b0971045e534856b007a425a04bd27d01ca17da017c77d02aa045c01786ef0122025a0c7c77d00f703f403d402f80ea045c0aa80a51d920e4c00b940116c60c9481983f500862c345b0835316be2d745aa8b510c22027c3df8ded15722acc53d8c9115e62d6c460875f103a00ba08bc0a502aa005c03a94010efa027c5b1818f022e039411f81b7163a2c3c5888b1324ba2c6c23e8d1724b508fe5c88bb916e62e0c5748bb508fa16b45638a39148a12dca2589fd14ae10dc22c90e8836f2d4c5af815f16aa2d4456b8b5d1b42303423e418f82aa01d4a00809f16c62b543778e2702aa029403a94010efa027c5b18b0d07263a5c0008b3b01ca063c03d8047047e46a203dc6ef00f5063e03a8155014a0e4c00b809f16c60b442eb81f5031d0556052801700ea50043be8b6304a6055481981b7008603941fa83d196763a645638a4500860f449d741b782aa1df403a8253014a005c04f83e707ea063e0db818f16c215745c741b796c250040db8b70831f2d84a008611031e2d7a1fac77d0dda3b1a1f3cb63132e05545b18075280202943be82531d2e0f9a1a3cb8d0c222dba168d033064a50043be809f12a2295c5b08cb11d2e35b47bc8ff3158e2b1451c8a45196a19ec7f88ded173105563be807504a605540cc8d0884a7179c4088cfa82ab1bbc07e877d0e4a1c8c0f381df02aa1144013844700fe094c8af800d1bb1094e05285cf00ea010c93e940116c6038c59d41558086323472140e3a092029e5798b2516b63fa41a340a59c2602943be91f900ea029c20880e308ce027c2e18117a8022b545b140e38dde39641328752814b01d405380978dde1df407e804300f71a1439240758efa027c5b1807500f60a9c08b86410d16025c07191f9014a2c340aa8aff04a62bbc1fa8475160105565af8b5108162d72052cec90efa0292071ccb11d9217143be868b20660c941538017072622ac5ab815516e22dbc57a8b6d01c629ec288415595e61df4153868b064a40cc2e28ec91962005c4558b570726055451c8a7b0e1a2d7c28882d10d81144618e88c10dc21d7c39d845922f2169499684a509e20d9c2958535180a0edc54787250f7627043534155958e2d6c46089190cb22e34071cac70fba2d5204bcb630efa01d403d868b20660c9415386410e02027c6b68f7901c64e1c4b5867f0e362e1c57d8b6915be2de458a8c3305ca3fec307861311862b1c04b8a3913d229142b081550a21038e03d82a70efa01d434580e30d1a)) (q (ReplayFast.packedGroup 6 0x1d641548b0c84af114c27d84f304ae431a0d6c6ed03590bc62e882a885c707948aa838d192e15c418d42a9813e114c2bc82dd24d9079e377926f0e51046e04f827d19720aa404f40838106054a078c17b1aa1021e04f95a108aa027c13e857b010e0b7465f872903ce077c013942309fa12047ef40e7863a039c01b40658062046c178800b0cfe019418b854d02fa180c21988b280cb19fc02a867f05e2002c0788447023600c4026868500ca194c0be93390a9a22c42e882e3158a32d434685ad0ae91a369cc9403284a181423e8b6085c7013474b8b6328062d746b98ff30f1a0b8c10e876d19510196018811b0cfe1a1422380f105e2002c2fe86031ae218142198e2716c21744a12804d28064e6423e8ab319223a5c2c5804d16c635cc7f980650eda275a342d4af1ae24bda33fc2f11d62133437d90c1257609fca5182b71401039e201854c81bb039c06e857888fb54dc47a42f1823611f42fe863301e255cc0268c0106720bc413f84e707aa50941e084472806100c1f6860516c6104c74b8b6111be23e45598c910cf7162c48e447d85e230040be817b270611f486042f19802046c01982f102fa0efc970834489830c04a58447d82360ee419c84c51d7211f401340f1823600c49c980f1257655cc860817d0b2615ec33d84c1099a009c145814d140119ee9c985c30689164e22685c326c903c608d80f1089a30042e193fb067103c69c9811b0b260ce445883171ede1dfc2fc8729056e03c22c9c17d0efa00cc7b78bed0de20bc207fca21143a0cbc0e4801f01fe255a1aac3550b25195653186828b072d545208a4516b62d5c2c185d28c5f153c04e85af21da29142e9423d847a27ca2c1c8b90602153c7f5809d0b5e421c2c18ffb14861b644078cb51422136a2c1c93b0a9e344451689ad07f6290c52f8ac5210e160a174cb631ef219047cb8ac7148a35b45a986550126027c4d6862f005e0ba45ac46558b222d5c2d58b508c5f0e4452746239622153c58945db80b623cc5d686d90b7d081e7fe877f040d066e0cd8b7c8bb3045c5d045d394a62ae456385ed0bd63cdc4b645bf974a016c5d345b78f0a0e3453345b589622bca069caff01a62bf20edc58b03b51096212960c8b172d5c1738b52834716ac0d14589925e0efc0bb8fa286330c6484845698eee1bd42b445878dee1be4926458582e6168a2c1c2cd1d12287a08bc6110a92237c3e5882d11ea2acc6488a051b2e045c2f6439fa26e174c042839e81b31ddc06c4551925e24b49ec8e608a73431c0f18e8289b7238c49d860b1d7e23e42f585ed0546136c09687d889d3010c2e6894d0b6d102e37986f108150b4e3b78d4105a632da273c031006616d451f448ba13e02842454479a4ce33a208ccbd5023224621f9d21b1c610a962e380e52b15047608e87750dea20ec1fb8b61009a2d5441d86f515822c9456b87750dea20ec3a882a503e61d3c22c806116ae2d4c84383f314862c3465a9155224a2d7c8b08b59090e042a1f9c65507e50fde3a785390b150fce2d78ed480c71bd441d87510e9e013445980631d5a499c3d9802519590a9637a883b05490f9e18e8f3a878f22d43118f9a802725c400943498f0207941a488b128f505c62ea9027136605c411743a1888a15d21b1c941005d06c637687670e49057e1b1867512fa563a08fc5890fc60d8c37a805b0c5e250408f868b151e057c5f581b1005d047e37a87e30e460d8c03b811f0b05057e3f183630dea1a2c54787b317d620fc1d0815f19c10e8637a87e30e4611e43a9439f888a15e21c0c6f508e21d5c2cf881b0b450d1e37785d8866f1bd450a43338df6133438f94a327e50766391872508aa07640f185db004d0ab60ec81e3228d09d636c87cb1ac102de14180b6846b133460042338b7e24f20fac6ef1049066e36c8b7a8097012c0cd81d325de0b52025c19b03a6012c65a916725de4872001c2a11376000a0e9c01916c6074c02589ff196a23941e388b911e6018452b88fd1bc21eeca9b893703ea3454415892f07da05f4abd82670f661ed437d851f006e133c274932e83eb489ca2a41d38032035a0cdc01916c5012e00c80d700962d52067c233073d012e00c804b16c6018447980cf0ba2295a067c04b078e239465a88b911fa1eec6f089370336033c0e987790559074e65a82d51bc1033e0cd8cb51bc2239445c80190096033c18183290dae1bb40e9893705aa0e4c83241d38baa172484193851459066e65a8de1126e0f1c47288b911fa1eec00c804b16c6018406789e711e60c0c3bf95271bba3ee41bc8ad718de1c640e08b5120a21c942dd93850dae159451640cf80322d8c0258cb511ca0f1c45c88f306520184067885505aa459c47c8edb0f76295c7a685d50dde042461587230efe25aa084c44d1115033e0308b5f0ef2251c45d88d71f820de45ab89e718de070472388b90606012c2d48cb511ca0f1c4798329072a2bcc3998b5d02722b5c47e87c70b76331480187bb16a642f482891fd0aa1012e00c89e7196a23941e388b911e60c0c02588d511b624dc1bc916711f231bc19987bb0c0a070402e87250dda1bbc2bb8043068e295c3df8061129e2eea025c019196a23941e388b911e61de416a8b6301ae23e403085868053232425881fd211d006601480cf003217344f38cb511ca0f1c45c82d516be) (ReplayFast.packedGroup 6 0x8aa39fc6d91b651cde0728059036e2baa39ac8c31486291451b8ac71b36159c21d89788c572b1c3158aca8e57201c68e81488c272b145088ac71472184c2b3812b0bd90166021894300b1132e778827f28261ed411484cb006d1c9618e85bb0f0633ec43d80170a7219bc796840f21a615cca108a0a8a0f141c4bf959e8a7b45ec70e8dbb0ee614f2390c9d113211c6e2e889628c6b1b6431a8db4847b0c0411e84b0846708cc02140918efa003c37680908e2b133c3da470b91921d6c53c8a9519ce283427089dc88d7013437a883b0ea21d3c2358467140e1b8e16b8fb28163353c05846dd88da251c03092f726a245ec49287a3002d1b562028f6a8da7251c65b46cb908e40a4730874525ed13fe27f89348d9300c4204854c8d8f1bc4a8146c59d2e334a360c8170dda1d9c67a46b58dde1d9c41d935f1dea3f8c6fe8ef724ce1ec454d87b925d249d4981821c8bc31efc4718a8715723d0c2f088f48d5f050c0b946a78dde06bc39246a596f219745c0418da4e61014671818d1399042e0f28775192a042c2498d3c89bf1dd405c435fa4c2530a06fc765286a037a11ac931125a102441b8454822b18cc7e8811509be08d41af46919f763dfc5a741258c8a3a0c3198c05024a3082205c45308164daa346cb8316f62e0454591611be10b4e3b7883105a64c9a33fc3ed07c5195613f91148663230436c81cf116a0c041bd833114ca24544f387d702cd19465b1832524fa101c7bf463d927622d49d145398ba20c7479683370d7e434c234959328421a6c01884030a7118ae51c8a450ca9180e2dd8a911c92193a0d5c7cb0356479a2fdd2f901d5129e4a7802f0efa174422980eb094e1b1454845ad82d6016c127802e8abb101465e92fd02f614e60bb92088a3b1bbc3b380cf9c52033c88245179cb6300227fc03500621a5a1aac8ad1132229c6358d0d06a90dfe1bf84b0888f0dfc04d8daf201506165f0878f03090bf65ce88b517290bc62e6894f19a10686a11918124c103ae22984a3094e145c8cc926c80c703aca91806281d703ac08dc77d05e103aea1a806380c62d82054c5d5071e02a2031c06301d6021e19f809e80c7016c5af809f046e0bf404380630236090c1f6809f1122224c03b8887167624dc4a08b631dfe2d6c5ac880f237607cc74f8a7d159224642c580572ca1046e04f823716ae224404f82fd01d6221c4a08b630952018c49b8b5b101e046c44a889312362b1c53d873d03e62914043844703422d545a98ad70b5e421c7fd902f1649068603b809f0ba20682223c09f110e25045b1893700ee2cec02d889300ae59442e780a687c7201c407880116c508ae11592d485fb018c27f82fd09e2021c1f1874b1282090c03b93e90a72334217ec087048613fc04f8941088e018c02b805b0ca616ec02a8149023601dc9758cd116761eec289890d0c0a027c44b889511262d54592903116b62bcc6da8a79142225d413582fc89ff016c04383e3013e13fc075807700ae0154031811b16be520c5b181491122224c28e8a7d1592431228ec89116b6027c2dd8149112a1cec39e845903e6167c2d1817b0d364f2c8dd905687c7016c04f863d0b9a25340748ab110c608dc15b8e8f1a420f8a27fcb6300aa016c0a4808700c6046c04f88951122224c7bc948328d62b1c53d80eb0e620cfc5ad873d16be2d740f98b631cde0e1c9ed91bb133205e4328433f8ba24bec1cf8f3c81d7090c043c09f0a3a0cfc043890121c1021e28e805b0952027c27f8539010e243c3be88db067a097407580168a3b147429cc5d1013d14763be809f11aa241487044ff8c7a17344a68911213a241c43142a794021a6a127c05700b60a9c12e824f002d13ce97c825c89e301843a5894100b61154900828c888f223c62f433f813e242c28e890c867b1e043238cb90a710cee348925483eb00946b4405380a607d20efd4230aed068604f86331af1018e3b9806282475004030952680c7018c0918199a86a2d82031c199024612a404f86ed0eca077c19e85cd1166540c0d09137089a3dbc393833b067e46a42bd9149088e2d8c41d90dd00c5111e3b2891312a10cf60cc86ed11b6027c4599137067a2f0a178c2f1013d09f62b7809e8333548c5b0812384fa090c04f8123071e0f62091c077088e09f404f891100b6046c25488910aba005c2e888571f16066426984f3126e22cc9ca8b631ef2048c37b86f51fe613c4a118ac708b215e42bb8a6f148a10dc4828b5f069e070427f8b5316ae0aa42d78dcd0e1513fe44b88911c01048e04f8033018615c445886f90dee1bd4a1194670246191c27f4571806a22cc8ed862a89e701dc04f863300aa17ec27986f51e623d6a2aec731013d13ce319855c888f09f404f84470e6201a2223c27d04850c6e2d78ad685532e2440f8b2e84fb027c22986ed013e3dbc74190e083bf027c392872303be1134a364087810e027a08dc31b055212a404f8447010f09f408d8086888f0c6c1548759013e111c2e88d7d217e240429c4481a952571a22ac697006e51bc4984447813e0aa43ac891100b60c6c223801704b9111e04f82a90eb2244418d83d901d7027c2ea805b08a609740758578849f093c12e431b84860c6c154443388661d84561443396061d745d6431b813e17443ac805b192a34b2154cb61286a027c2e88b611172))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee01e812b020d01ae0a48dd508f9006e5ab8b631276156409d804316aa1964035807b00363df45a98b5b0e9a2d6200dc07b16ae04cc09d80d310aa2d8c2ac804316aa19642a493f9127623cc04b861b116e2cec0488ab915662af46488a0514c6246448e82cd16b217ac2f68b5b0a16058436c8bcb135a269c0248107003604a428386ac812301ec5ab81330276034c5b1855900862d542a4893b11e6025c45b9061012221549fc8b6316b22d6c0ae8b0d071e4162048c5590276010c5aa8b5716c624ec83083c111e6025c03d861b116e11f4035865927f212cc1118b0d123a4af418b83ed214a0ee413f8881222901ee0358b57026604ec069878310aa2d8c2ac804316aa19649fc893b11e6025c30d88b700f60244586816704461c4c48c891d1ae60c5c40383ed058a03f43778347139e3d9c14282f682cf15643c18b6300862d5432c93f902ce18ac5a941678e2629cc6b9407b81a61e0c5b1855900862d5432c93f91276186c45b85dd1c262d4c315807a80d72d5c099813b01a61e0c42a8b630ab2010c5aa8659127601ac380816718da060c03dc07b1ae5060e32c8549127622dc5628cb514222c945ad8b0d08ea136a0b3cb2511e601ac764813307262d5c09d80d310aa02445b1855900862d5432c893b012e059c59d8f4920922d6c1848ac715ae2bcc4fa837e82cf196449d861b116e0e5418b8167158a32d48f3906115ae2b1c51c85490b62184c272856282cf34246b9406b96b204ec5ad8b57026604ec0b38b630ab2010c5aa86590a924fe449d88f3012e186c45b86d903060ca45928ad715e6174c2d88fb114720f1c2b3804500d625da0c1c6d916ae04ec2ac804316aa4fe4479809704a62c320b3c0d30f0621545b1855900862d549fc88f3012e31b45ad8b590db224ec45b8549161a0574830829b1571057636c83cd164a2bcc180837b039e28b40b340d396c615640218b550cb24fe449d88f3012e186c45b802f036e278c6e2830102ba031c5af80d306f6060c40781fd040a0dac48c81d70fa61f441e78acb07f20fec7d78f691ad5060e45b85d882bb23cc4f183010cb215249fc893b0c36036c13c85b100da355c0d3914f2076075451a8a370e0a0a841e78c9114be060c5d2413b8ee604cc5ab8b63127623cc2ac80970c3622dc09d802f0dda0a0c0ae858b1d2e2d4c3fc85ab0a8e1f9c07291a314862d5448c8ec308f505763768773196211b47798e590ea621c43a3413b8ee604cc2ac83570ee61cb40998b5716c624ec4798559012e186c45b858b1d2e057411f81b701ca2d4c5ac8b5f16aa35b42d591610f962ae48b88b0d064204ec81d415d9d2e1cb45b1893b11e6156404b861b116e0a0c5a98b590ff216ac2a380e516aa1cd423d8459031254dc23e9171161a40ec55c813b80ce07e47d44133826606aca0784b28267156409980e516aa15240d584b511e6025c45b813b27f209c45638b5b164a2d6436c815c84e304ec9fc8b5716c6156409980e516aa19640d584b5127623ccabc88f30ab2025c9fc8b5916b61b6413882538a92186c56b8865164904ee2ac813301ca2d542a481ab096a2d5c5b1893b0c3623cc06c81dd066e1a748314133835612d45ab8b63127623cc2ac80971676074c562813b026619645aa8043041a1bd44a2413b96ae06ac5b1813b157228e42ac81d3158a297c52183290f0e24ec30d88b70b163a5c79b90a12c6e094c59441ab896a23cc2ac809716c62d5ca0784e90086039410686f5167625142c593871d2e06ac1418b0c835724ec30d85310a8e06ac5698f5115c20c243818ac48a6324ec5c08b2916f63cdc3e5966a835724ec30d88b70a622cd40d58b2e8a633cdc63f937889d31e1c4798b0d1b2225445ab8b6316aa1964a078787127623cc2ac80970c3622dc1418c9527f2171456b8b250c5e2d4a25ad2cb096a21540488b5716c624ec4798559012e186c45b8ad7164a2c342d888c50506010c3f98d6d0b16160c5a940918e022d5c5b1893b11e6156404b861b116e12cc0488b550a92196456b8853164a16c40368a3514720c04462903b1922281455c81a712321e2c26d44b386522d5c30d84b2896b4b2c4798b570c36254465889690967162c367446b9276186c45b88f30dae1bbc397871d198249720c1c2cd0305101e4a882ea831f01340c7432b8db21f2c51a8a3b1472262c60d8ab910060cac47e43cb823a11aa1a8c65919b23cda0cac14703290a4e2e0806116c60f2c2d18653012637bc491423796c2253402d891f0bae2a743be8787046e596447f8b5f16b2016c0308b6309d22c341218af327f2253446c8379153a1d643288b55039e2c947f48b5b03fa0c0474f81f714f22d744f38d9f215108de5b085d7153a1e1c5798b6100b62d7c11b876105262d7211bc5d70ec2469c54e8787129a236448f84e900c22d8c20382370bc90a4e2eb91a7153a1df43ac8061123e13a43288b5516c61a7c586876b060a0c1c1818b3b20421eec5ac880b1af629ac5368a83152a0d4462984b3096a12bc4ab895b14622754298829310cd1dae48f8b5b00c22d8c40585d7153a1df43ac891f09d219445aa88c116b207de3de8d7b047629ac2a785550aae31ac5418ce703ee150c4ee476180c2247c4a685d711b20de454e878700b60e4c03b87e9167641243a2cb5d16be2c945ad8af30612) (ReplayFast.packedGroup 6 0xafa048c07301ea006c4a38937009a2d544718b570c3622dca864073816603d4468893702c2022400d804d16aa156404883152cce041c83083c1069601cc8b4918106bd041e38080b301ea006c4a389370112058409d85a90b1601345aa88e30a922d5c30d88b715722acc55e8a39140a298c2b385630bd617b43558b5316be055401e84d9083a37ec07f89950dca2b8a048c701016603d446888cd126e006c0448161027616a42c5804d16aa15245ab861b116e059c55c8107147202420b3c04d116e418444d83c1063a10141228ce281eb006c04481610ab202cc2d4804d11e6059c1bc8387071203d40c78139080a01647db410791c6152430d88b70ab22ae45598a39148a28142b3856316b61c342f585ed007a136420e84410dc204ac4ca8a13135a2694182830f15a22c44334810681eb0e241c380b306f2006c0b085590b52013447980f500b204e20b3c01b02c215645ab861b116e360c46b87590efa1e0c07a82d523d204cc0e09651097505862ee80b28277022491240ff91c6152430d88b7127e41846e98ab915662af451c8a0514c6159c2b185eb0bda14b426e803d083a055c220899514262694511897f00f612e4406826d189502ce04480b3244a03fa059c01b011202cc2c5804d16aa238c5ab861b078204ec099951716b2338c07d802b140a2d7c559916082670f040268b55026635d209dc3c10036162c0268b5511c615245ab861b02aa28d450285ed01f6338c09d951682ab0f0400d804d16aa15245ab861b116e055491b91f915ad05560aa85b10ace18e4586415582c216ac6c7805d24e647e456840ff8166006c04482d50b1601345aa88e30a922d5c30d88b720c22ae45598abd147229145028a630bda03fc0b3898b0092060c09d815483071c042c5801b009a2d545ab9237060a05842d590eb083613744ca416781fe1c04059801b01120b540268b5520c22af45318b570b16186c55c8a45147222dc09d8155246e05740b0d1f915b505762d58399143647920aacb110efa1a0a09dc387153d03fe5ab861b0112162c059801b05aa01345aa906116be2ae45228a39116e03fc09d96351c96066c18a8cfb0b5641746c7965101260174a3a824b1b2504ee00d804d16aa238c044858b0a922d5c30d80b305aa41845598a050bda22dc4c5804901fe17ac55c8a6f06a62c341c38cfb0eb204ec2d58b7d16f63e7435287cb24324fac57b81cd038a10747d383128277152430d82d520c22ae451c88b70ace0174099942881ff006c0268b5511c602242c5854916ae186c05982d520c22acc50285ed0bd62af45318ab9148a28e445b832916be0554409898b16760bfc202813b01fd05560cd85ab0732479485c8fbd143503fe47185490c3641845598a050bda17ac55c8a7b14de22dc1b8836f012607cc0aa85ab03362df45bd8d3f0e1e4fac32e842101fe117a0aac8e30a92186c45b90611ba62ae45598abd14de28e45228a7b140a298c2b1909f278a43b42f585ed0a5a137420e819b16fa2dec69f8157065e07fa09dc38901e902ce976801a8113006c2e292ed003617140598089009a2d545ab85591f3a03d41c391e90267070407ecb5f16b219745ad40f5803601345aa8b5716be2d645ad8b0d15e6073c32e40b38716537c2e480b31cf239ec07a4089a3f2022400d804d16aa2d5c76482d5070e0e245af8ad7161a063c91b8b5d14722ae41f240918ac606bc37791a4811339ac00d4059928e15741c2401b96c601644608b5b003602442ac876d06ae3f0c02c401b96c6006c02c88c320122d4a02cc09100362d5c5b1893b116e156407e8b55008603941418b3b19a6022402c40fd812221545ab8b63127623cc2ac80970c3622dc2ef85490cb203f41ca81331922281448e8919059a2a042f585ed0a1604141cd8bcb13161e4c21388270dca255a099c01b16ae2d8c49d88f30ab2025c30d88b7146a2acc47c889b07820c5409940fd96ae2d8c32c854900360d4c49d88f30ab2025c30d88b71676034c18e8a35156623e41e080fd161a04ce1c3834b00ba159c2d48ca081fb2d5c30d8559146a1524048801b149a214a069cc91140a2474069891881b719646488a05123a0b348f085ed02c20ff2069c2cd0bd617b40b0850b07f9024600d8b5716c624ec4798559012e186c45b80910b16036c0218b551ada034c0998ac501fa32d4508831d11f217b41e08d5c82672d5c048858b01b615645b18e93127623cc04b8f9681a72d8c04880db1d26156402180d30b162d5c49d88f3012e186c45b83ed26322b1465a8b5f02aa04cc6e280a3151504ce47985590036101c01740fd958a32d42ac80db00862d8c0698b571276186c45b889a81b715645ab861b16c624ec00d80910b16036c4798097116e254462b802f0e6e2d546b68b5f07e62ae45598abd147232445028a630fb617b4355852d16a604ac0ab88c31bf60b343b140db91e60da2069c55911e6034c05b88f30ab206da069c8f30ab206dc2ac8091008635b45b18e9300360e1c194858b11e6025c5ab80d30efe1e5c7ae85a908d5034e5b180911d26162c5ab893b0c3622dc4798a8b0b56503c06d8df916ae23cc54585ab0ab2010c6b68b550b16006c5b1893b012e186c45b931914a20fb44e68093212a1cd42de40918122034c47981dc81a72d8c4798559005e533a048d0090035)) (q (ReplayFast.packedGroup 6 0x1bc03d80b9126e2d6447185490c3622dc2ac86d902161e1c2e2811d06020c1c3fb8b350cba0cac8bb81c12c6e06a41c88015024e09848e8816c823b006c0268b5511c615245ab861b116e489c91940b981722fa402240b981760114037807b01722d64085c03d003601345aa854916ae186c45b8b5f0db2238c49f87cb0cba130491940b980e6006c0268b5516ae02e45d08bad22c21f2c55c8a6f17d210cc9a68afe8173006c01e804d16aa2d5c4648b2f166a19740e78be915dd01ee00d804500e601bc45b8b570c3601345aa8549017200f4085807b164a23245ad410b9146395a05cc947009a2d5447186d71c96345441586531cc208e42a8892f05b2545c3dd87b911fa12a4834407b803601345aa88e30a922d5c30d81a729762b5a037c0450afe01cc01e801b009a2d545ab8b09163258d458b80671cd62c72033c8c911c6152430d88b7127e45843e5875b0cba2ae455d8cb5246645dc0ce8a7b15320afc186843b087a00144ab84e10e1628ac5e588090cb612e48b8404580e600f400d804d16aa238c2a48b570c3622dc479858b270a02e4063806f0216215449f811d0b56019c5848b192c6a2c5c8b087cb04ea1d6c55c8abb156645c45228045057e0d5428483f11305019e2d5893f11c6152430d88b700ce2ae45598abd147229145028a630ace43ac84f90ed0bd617b4355841b027205644d688131f9601ea09cc5ab0732427c7de815c80cf45840338ba0823b4e145948b110d1a066c435410b81722d7ca5d801a811316ac1bd808880df2d4c03780bb80e62d6a037cb0d017200f403993850b16006c03794bb16bd01be38080c7003601345aa8b5700cf24fc2d588e30a92186c45b8067146e32d450885610ac636fc14085eb083a3d2a033c93f0b56238c2a4861b116e290c52f80670ace28e455c8e891b7e5392033c93f0b56186c52f86ab148643b40ac839908b601bc03394e5030e0f344d780ff0dca254a058c2a916f5024652193ae81130c0434786d91a46073c5168987115e262c940845d1392290c53c8c1b13de28d421e83f1106a4f1414e40738ee602ec08580890ab202c49c3858b007a006c0268b5511c6152445b8073128e20c45928ad707960b4c5a98b5d16b2282436d8795167501ce05d810b01121564058858b007a006c0268b5511c62d5c30d88b705aa041c41d86f5012201cc3a840bb821602c401e801b009a1d9c37680bb1076147435a8929012102ee00d876701761d94044855901624e1c2c5803d009a2d54471854916ae186c45b811d086e158c095ca351a1a4eba08ec8f305aa1bb42ac861b116e11bc07a88f482170224058858b007a2d5c30d811d0d9e1d94085411d8036047404485590162162c01e804d16aa238c5ab861b116e02ec89282d5020f11f407ad3b7157102ee04480b10173162c01e8b570c361b3a058c0b1003602ce83d85c508da167c49286928163006c04480170ee641ec2e2846d128e3eaa044c01b0ab22ccc3b985dd1cea022406c80b08113503c2c58b5700361dcc2ee8e7516be24fc01e83cb009a2d5447185490c3622dc04488b10df21bdc3768b5308fa16ac55c8ab3157a28e45028a631b1e43ac2f691e500ba10dc07d852b1cd2519a044d06d0b162d5c00d87730bba39d45af893f007a0f2c5998089009a2d5447185490c3622dc0488845108e00dc05c89d708ce0d1492395172a322d4c55985ab140a374c2f68181016502e600d803d01121dcc2ee8e7520da02444228847006e162c5ab8b5f127e2ccc0268b5511c6152430d88b7102e22cca8b951923b62d4c55c8ab30ea616ac5228a0508b2374c2c785ed0302024c059c0fb0ed1024627f875123b622ca044c03d003601345aa88e30a922d5c30d88b720da24dc49387730822503c1e5858b00e645743aa875108fa2d4c22c846711621be455c8ab30b5628e45228a050ace3c942f6805d091901ce1329354807b01cc1168073003600f4442801b00e600f40488089126902464228847267a00dc99290f70d72169a044cc7b08e60db42d3403d80e6006c0268b5511c62d5c30d88b70ab200f4044906111ea0f043dd809101663c246ba818d222e4b4c41d9070816722dc5ab861b003601cc2ac803d011202440268b5511c623d43dd906107822d7c0b3889b22c20e241188b59151e06c2048c04d16aa238c47a87bb017502269c3804d11e624dc09188310b3606cc6c1837905a6282409c403d8ab2006c039804d16aa15245ab861b11e62ae451c803d0246214c2cd8b0c807b156400d8073007a1c045ab861b157a298c9c3858b16a601345aa88e30a922acc50285eb0d52140429588b7157228e42b1841d09b214cc048889d02aa03fa01ecb570c3615649c3858b157a298c354852b00e6006c01e8b5f128e22ec169403d96ae186c55e8a630ab24e1c2c58b530d5214ac355801b009a2d542a488b7157228e42b388e3156628142f6812b0bd6158c20e84d9086e00f45228a6f00e6024444e80b3019202242c740b395c21f2c3b980b91b962b3c8888708812301345aa85491472158c21b8a450732022622c877301724a42039c353003601345aa88e30a922d5c30d88b70112162c05985a90276058407a8937128e01cc0488ab915762acc55e8a39148a281453185670bda1aac5a98b5f0a5a00f40ab8dfb20ba38fc5718ae10f96) (ReplayFast.packedGroup 6 0x4144b089771326285c038850d0ad500a60028b570b622b5c00d804d16aa2cec471854916ae186c2ac861d156628142f6810317c22af45318abb153224fc45b9171000a16c4022800318da1d6403d806f0052435c356886d05861d8a03dc5010a163a92037c003003f0e3c00f4029800a2d5c49f801b009a2d542a488b711c645c4280852f1676186c2ac861d156628142f68103020a2f842d8802912e63da451189ed22ee107425c880d1f9d00a600d804d16aa238c5ab85590c3a2ae45378701147224fc022801500060ca403985490c3622dc1e48029131a01c42b5841d01fa0a640e38ea912b613bc5138789097100a64f691770e1210740e38952800b2cec5ab893f008a00540018329003601345aa88e30a92186c45b8559000a031c636806f0eb21aa4296852f005218748b88ab915762acc5378a39151228142b385630bda2f8420e8105020601c403d898d132627b44a98961038e1c22014c003071e1f2c00fc46116b1001659d8b57127e011400a8073003601345aa88e30a92186c45b806f0d5214b4297802915722aec5598a39151228142b185eb0bda2f8420e8105020601ec3e5808f09de1e2425c8a2b000a007a047c8e30a92186c5598a050bda04142f588b7157228e42b1841d17c2023c48b89730dbe288c7e784b8811f238c2a4861b156628142f681050bd622dc55c8a390ac610741e48005145612e41359286800b1c0430d88e30a922acc50285eb116e2ae451c8563083a00140e380fc80f71074220899514262864511897f003e12e440682690fa6208a014cb570a5e14ac59d893f008a00540018073007a006c0268b5511c6186c45b8b5b11ea1884a868efb164a217c42c8bef0fe60c242e2877d26d2005c2e78af3094a1164014406f91c6152445b8a6114be28e465a8a110ac623d4969950d0bd610dc3dd84a903cd011600a8b5716be24fc5a9855901224e1c45b8b57003601345aa88e3007a01cc00a806f16be2cec9c2804500f62d64047885d061209d4571407b80060e342ac8091270e2d5c00d804d16aa00f403980150b162d7c380834903ca0f044e386d701fd01162ac8091270e2d5c00d804d16aa00f403980150b1601bc5af8b3b270a152403d80450efa06bc37786710d4d024645b8b57003601345aa88e3007a01cc00180150b164e142a4861b071e1774230950d16a62ae455e85ab14722914531809080f7238c45b808f00f62b8c42e8ba0811f22dc597885d15a501ee184827515c22bf425582a880df005447980030036048c1ca858b065200f40268b5511c615245ab861b116e156403d808f1c264e1c0378563271e290c5228cb514c23a2442586c2811f00540a488f3024600f403993850b16000c00d804d16aa238c2a48b570c3622dc23e8ab9157a28e45228a7b14c62d7c04785dd071e458c18585ab012343b42b386ab012601740c080f2811f238c30d88b7044211f203dc07b002a23cc001801b02460c5c01e858b009a2d542a48b570c3622dc2ac8f310122023c9c380bb0182159c2b1805d086e0d2c88a834f22a2009413f82b50f6a145493395831ec5030600a803d003601345aa8b57146a28e46868ab9016245845af409194e6000a03dc003062e01ec684801b00f6210c42080370812156402680031e6200544798123062e00f42c58b5516ae023c05d82cb076e024432a40bb8ab2238c30d88b7078203d447c4091832a22040bf80c12985023e00d804d00063cc418b801500e600f45aa8b570bba2d7c1c79163155e017404785ab16522df45bd819b00cd023e00a88f30006006c09183950b160ca40268b5511c615245ab861b116e15642b38a3915723a2430e906105024b1203dc807002a23cc001801b02460c5c01e8073270a162c0268b5511c615242ac864916ae186c45b952100f61774709838f22c61fec23e8e4b2a6e236c6c38ab9246645c43ac917f147229ec2548877092a126c2d584fd22be30b203dc0150006006c18b8073009a2d542a48b570c3622dc2ac938700de159c02e807b071a0d340e081e501f901ee00d804d16aa15242ac9387116e2d5c30d800300de159c02e8563086e00544798123007a01cc9c2858b0c92005c03d892721c6023c04893931d0a2ecc5218a5f017315649c386a916a614ac6ca83988123156400a88f30246162c01e801b009a2d544718b570c3622dc083408f8ab24e1c00a88f3024600f403993850b16000c00d804d16aa238c2a48b570c361df44678e4b193a024203dd521062e3edc22a8c490a361484250849f0efa234c3fd8c41069501be2ac858b007a04aa00ac00300e6006c4a3824929761e0c72f801700de0c5c11a8e65002a0b2c0be915f07aa24bc2c48541087e20ac14584f900163d3c250406f8036251c72f858b0ab252ec9c38073007a01345aa85491676011468a882b128e0b1c45485e2808b22dc5a98b2515ae2d747f68d66802b251c73282350f06178c7d1853b264d000e5868045003639ac4798123017601bc00a804500e600f400d804d16aa238c2a48b570c3622dc764837900f60e4c1138b250602023c55c8ee911ea2b5c0d3914f16be1f44001408f803601345aa854916ae186c2ac887280f701345aa88e316be4b2c0c7808e80df01cc5ad88c9007a2c9200ac03d002a446405d401580e62d6c5ab801b009a2d5401e8073008a))) (q (q (ReplayFast.packedGroup 6 0x2bcc6698b3b0e4a2d740478091156632d464880711d6a1d743298b592b261bcc7134091863a4bbc5b188df0ba21e0c45c832911e611f48f384530f7615e472491fb2726431c83f80e717f228ba047c6050e662a448d0857680f7000c5a888f3000200f497782ed06f22d6c5b188c111be500c3c185d110aa2d5c2bf82e700f6023c43d838b25f22bcc56b80eb0b5e2d6436c875d039e02445638ac5159629bc4f48a7b196a298c51490f527fa501c31e8a32812316bc1a98b3b05ce2d6c4608cfd059a247475a83fd16ba01145aa87330a9e212406d8a5c811f00040018b510ba200f49778b5b16c623045ab82e700f62cec47982ed06f2500c3c188b906522c94180808f15e60e4c0488a591cce00443ae8b588123000c5a892ef16c6237c2e88b5b158e2b144fa8a7b196a35245ac90e1081618143dd91e6811f2c9418082e71182237c45c940f15ae16bc04e868f011e2b1c4fa8a45013247342128a40811f000c5a8940f15ae16bc59282e71182237c67e82cd12322964772897f02262d640478cb51dd218f40b18972811f02744f98a43239a1ce47b2407b96c6237c479940311720ca41ca8cd3009621ec5628f4880e329e45628210808b0c740329007258e103c796919309964aea008c00111e6500c45c8b5b16c623040088b3b11be2bcc01e885500062d44194807100f62d6419883cd008901ee3bc8e6680e32bcc5ad81fd06f62d8c460800111e6500c5ae8cbb2026194c2c58a7f0b4227ec27a404586f627aa01ecb5b00022d5c47982d516be00f45b1804d16aa1ccc4718071008a2d6407e91610db21f2c3ad917703a207240e78ab9086e2bcc4f48a4516aa238c4798b570e66000c5a888b91f3a1c6ca078b2506f22b5c18088c91dc2421c9198b532056180c26a8976808b0004038800316a20ca402280738f2e13cc5504071800617445a8404591e6000c5a8832921c2114c3be832711de3dbc0b48374807b23cc0018b510002244c1ae94ce800323cc0308b630052000422b94cf0b9a1e5c0308aa11afa4be4253400188ae2c9401e8af306f62d6c0fe830100c22d8c46080290b9a237c45c832911e64f54a678fe90002075c59d83ed00762d5402281690dde01bc2e190b7089a18fc31d872904fe17e43d9904f024101be1438eb3187a0fd201ecb25060200a42e6806116c622e419488f3232e4f545af94cf0c3e00f40d28b5d0f7e01145aa90cb00760174633404596ba3fa45af93d516b601bc333804516a501be3df88c111be55647f5924301de2b12022c6e11182237c329866d0cd617842cf8a7b135a11643a185550aae30ba01ec77f02d21bbc0ec403b8b9a18a42e58593216e4e4ca09402980062d4200fc03b06b1006e62c850f0775005655c8a45042d00164a7894a800723cc2ac800300c2025c5b185d7000a2a7c476802f1f3a00549ea801b16aa010c072823316763a5c00f82a5158a074c586401f8dda201c81993570196091c412401b91e6000c2eb8061000a23b42ac8015005e3e745af8b6327aa503c45b86110036095400f951b1bda170c5ae401f916e000c0308b6311e6156404b80050efa175c476802f1f3a0054308940f161a152454f837915722acc51c89e91546007c180898b15ae590c36b806d033d007e00180610bae00144768559005e3e74592401b961a2b5c3088b5312de2c92002c00308ae000c2ac801f00c2001459d8b63116e4f54014803d0002230400d8b5a807b001401480030ab2007c1198b5511e601842eb80152a2e2d8c9ea90611566324455c89e9012e533c2eb806116c62f4c06c84ad0ca61c647a840298006156447980610bae0054586401f91e6156400180610bae005458688f30ab2000c03085d7002a0014a8b8b6327aa2cec2d9916315ae2d7c181806d000601845b193d511e6156404b94cf16b212b43e581a51be500162ac800300c2175c002845701ca2d543088b63116e4f5400f8b5f07e62ae45229163000601845b1855911e60b4425694ce803f000c0308b6311e6115ca67800300c22d8c4798559000a115c9ea85d7002a03945aa8b5f003e0c74001806116c64f542ac80e516aa18442a488f3012e22dc1f98ab3192228145a98667118643c4172806b0bd617b41f688070dea12a407d87b1077231a44d0401f916e2d4c74b8b590cce045c57940158ada06da002c0052536000a002c8f30ab2000c0308b63002a533c3c380050bae41ec23680d90b462f4c256916f025e1af433e8681180222cc77e8037231630f451740158ab2005400dc77306ad00565af8b5b0006018434c40058bae01842b6929b036d000e001801516bd000e002865316ae24fc022857f002a000c039803d003601345aa88b70b8a15b47578b5b164a2bcc01488c90ebe07f45ac8e130efa005c7d58d0908b205245ae874114f61782002c01f018e01142e280030ada005c5ab85b1003600142bf801500e600f40268b5511c6186c5ad8b2500522d64363877d1d923eac2348c3b00de0f048af834101fe114436b872680df0c5c1dc80fb0056294c2e19088803f2b5c001801b008a15fc039803d009a2d545ab8b5b164a00a400f40678c1a0ef2014c6d900cd00165ab893f002a000c194801b009a2d54471861b116e2cec00285b100521f2c3e987d115ae01bc709950c80df152455c8ab3147228142f585ed17c2) (ReplayFast.packedGroup 6 0x5c01588f3046e4e1c40380e521a62a4c03b8b55013e087c08583ed08061014743803716c603147bc851b0f52128456384371472189c78b8b5082170c741bb80e5063a042c3d588b283071bd441d83f682ef116439540b9863a303c05c4169980a301c62187b08173039401588f3046e011c5aa8e270dfa1bec0b489371282233c5b185370172024cabf83ed270e060a0b4ce270df61bf402388f3046e01dc0728fbf096e10c40b48177012600ac4798237270e03945aa83ed080a2d8c062818398c22d4a0bbc4b711e608dc07280471c4e1bf437d8077216a3efc21881690126181401593871ada2d5404f831d02161eac4978b63018a3de49cb8b5916a22d4c39a859082d312dc18e9467028a2f74822864b074e0eb462183770f6a041c10f40b9808e039418e810b05820a1410f40498c0e2d5a015c077008e039401580490efa1a2a024c0490d660552024c02b00ee16b2015c57f11e608dc02d804701ca2d5404f815d01720c9402f8e4b02aa2d8c0628b570cb205a40cb8b510c0e2d6c2a488c112322b1c5628a7b135a284401585eb00922d642198ce70a1210844ee416982ba02e40aa85c511e608dc02380e52b26389c99c86ff1c561a6c2168bc70a324b8a05cc5c502ba039471390070df6564ca1086bf08d202e40188403011a482205cc8f3046e00dc34d8941240502d637d87a5001a0ef2023c389026e040c47982371ee605dc072817d01720c746848103281e011c880809311e608dc7b9817701ca05f405c84b71f3a23342d48b51018a01dc02d820907122d5404f831d02d20fb41058eef07720be48d98c05180e124c24c81830b2a00dc26180b482d32d8c474931918c22b1c5658b8116f22df45318168808f040ca0788f3046e3dcc0bb817d01ca3de405c84b71f3a23342d48b5516a215245b188e9018a01dc02d82090712027c18e8d9306e207cc1f6840326320a5c0c98ac7158a28e453d8a1101aa011c0c18bdd180e061c2b385ed00ba03ec0a9418796aa181c81a8e9f1735060e48783db180a44748d98535097e124c2ca4047808e1bbc78d872282fb250425b815482ef0e240728b55063a0f9c80484ad04262ad44418fdd0b5247bc1f68093126e2d8c630816716c902e604f8b5516c623a4479805b00ee031411b864d02ee1c043cb816b0efe16a49c98f790d2a4e5c6b6946b02fa2d445658a63158a28445638a45147216a41048b5511d2181c2f685eb0ac61aa407d84a9086e14aca0780e70172121c294417d91d2016ca358ac514222b1c5228a3911e608dc04f8b15172e2e645b48b79209a025ca07839906220c14313845b132905de479823716ae027c5a88b6316aa196402d8149018a23a45ad88c1123205b65638acb14c62d7c0b4cb631182181c32c8389281e3e743c38db90b521aac5a98dfb03462b820b3c00316c2016c0a480c5063a08dc5aa855911d208b43b9815d1ef24e1c0b383891106024c7fd8b5282cf000c5b0805b029208dc00b816396ae05865a986070ab24e1c04f88c305ca2b1c5658a39148a298c6cd8437017105763b9900906ad056618e8cc2818b23cc11b864080cf016c0a4832500aa0c7448787bb018a019c1db4157916610b409dc57512ba15ea090c05511e608dc0aa8f79272e016c1928b63027624dcaac8ac512ea28440a4831d0c0a2414323811711661bfc09083bd04ce2d7c5ac8c5316b904865aa80fb024217b4273854f04ce2e045bf8c5316f504ee0aa8055063a04ec7418647022e0f6c459890b0dfe0aac1de84e7024104ee02d8fc7063a01dc484855f1d1e04ea0aac05b12821f9209dc5d11f1615f48f591c91afd04e674180fc807f0c541b991cf22d1007e01f801e825f16e44f041258a222404092412b921e0496680827f1d05047623981e0822f191c092411582ee1b2207ec3a101f9023e3c0808e82270e840ef410f8d5e0efa085c3b7077e0f740b94107863a0b6c16f8229076e1abc1bb41058646575a081cb5100062d8207fcab9156627d4648891d18e103f62ba8577089e09da06cc5110c66036460083d0819f1bd406740f5858e13c2077c0170efa2a842e8845301d6128c1c9846526ba0b744f040db91e608dc02d829504b9032e68180ca81b318cc08a89030e3d032e26686f5233e15ec7ad8429021e00da060c315181d02ee4218e60813307a48634097895e183c2f54091868615dc05d8578811f078c863407b84aa30043c388d512a221ec0899007018249dc03f8413006e4b1c179828501961e1c95a851304be2224241848f298a15e2008c00111720ca400188f316ae2d445ad803d0ba24bbc3c18b63280601ec5a980910022503c12a8689012e1814399808f152215dc86f9007298a01f4a5784771de24c02008c32900062d442e8803d0f0601ec5a9800116b6024404c8b59164a4bbc579875d0021025e194800316a217443c1809101322c9418088f325de0bb41bc8b6311be500c5ab88b9072609543448c01012e401c06083ed00fe104c64d8037196a0a1447c83c1019717fc51782a72a0e1682060c3430aee15e432f80bb89ee193c0a28c24812f2c941808b6311be000c5a888b906522d7404b847c8133114c1938828812f2d8c5598cb51922326c75a87dd07da194c5aa865f21bd02460018b5125de2d8c46088f305da500c2e88b5711720ca443d838b25f2)) (q (ReplayFast.packedGroup 6 0xefc9c18377076e44042cf83c1055e49540b18459187e00dc40382bb012219943318bcb13a609cc3cc8bab17462c04460875d1a15024696793ef06d501be003805516c20134023802b070e0e2c2e8832d0042019c8f5820128060c9496785770c0a11f45598c91102e4be45b183ed266e0d9c7b885a1272e19ea033c047070e0e2c01585d1000e0cb4010865725f20c7445980650dfe504c3b9833908020d9c01b946710c215cc8fd4047800e0154015804d1542174446d87830ff6291c1764007800e00b697a802a800f00b4202802b063a019c0038047128220040838e830a22149c08a83db1ac600da023c00700ce00b42028061063a07d40238151018a46ec4e68173077e0b5c10f8c0f0a99011e202831d0462338c0a2817306ee0b5c10f8c0f0515001e033802d008e1014030802b063a045c0fa806f102e02440628ce30d42051400340c582a20faa048c02d080a0c748dd80c5139901be75986fd050e3192033c02d080a0c7403380f701221b547598eb9050e2fd40a19371139a26840374091805600b418e80f71e5a019c202806101ce303c68496510ba2024207bc02d080a0184015831d01ee22cc085810f284210b4548410f821e541c880842d2689043e1df83390a9a3a1427f410b805a00ac18e88b300ce101403089cd06e20e2c1a180911c8215ec468842d070a24bc1a28fa281ef00b40238405063a205c07b8377042a3b1490481430d42001a07bc02d00ce011c202802b063a03148f791bb07160d0c07b8e41017d03dea90817b260503160da810f1d89019e202806100562504400810702fa144436588451f463c047489338805b00ac18e802d16c201dc03388b301ee2a4c37b80c501ce042c83f811d121e0ef41dc82ab1f0504760168b610056019c08e83db027104762e8802a821740f401540e78baa18c2062c02d16c200ac3238605046e042c7bc805b01ee2a4c0a4831d00ce22cc37b80c516aa2d8c4748b530a9e0b945628a110bda03ec0738191023a0e2cabf80790baa03ca08ec02d16c2016c062802b01ee2a4c0a4810b16a608dc5ab8e83052218145b18b55072a0474082410b805a00ac18e8067116603dc37b8a93046e16ec085411d805a00ac07b8a9315ae08dc5ab831d00ce22cc37b85a90b5e2d4c085d42118be168c99c90d4820b19642a788e905ca2b2c4ed85eb0bda298c7fd86ab0d5204a47e484d7215503de0168b61046e019c082802b063a22cc03b805b25ea17440f681390042042c37f81570cae03dc090410b87b61fac13f82b909020bea082c02d16c200ac18e88b300ee1bb41278aa10ba21df42fd4067863a30e440b802b25ea00b411b8b6316aa2d5c32c8b5b021600b45b080c500ee016c5aa8b6311d2230408e8ac500ce29b468d810516b22bcc5af84431619041637e810480cf2b144ba802b063a045c03b890f00ce1fac37e81f10209047695e955880cf392c015831d022e016c4878e8f00cd042e18e87ee81a7429c02ccb6100b610cc2df8ba10ebe2bf2016c05911e62d8c06994cf01a623cc0168b63282201645aa88e90056047408585bb10f6058c32c8b63030e23045d081671755061e5aa8b6311d223cca08953702b22b1448c939b02ce2d720acccb5142205620b3cb550c1623cc5b194111c6a2acc6488eb516b5058e7259537172a2e645cb8afb00e31d74038410baa6e23cc5b1941116aa23a42c5810b158a32d4508815905fa05520acc60b1d7e225c03185ea8217162c4798b632822042c5aa8b6311d24e5c48c801124a504760158159089e0474479802d00560bb42e8878307164be43374159805604744798159063a00b43c182ed25ea174429f92f90122100c20092c7006e14ec252888924ce3e2417b415981a60474967802b11e600b45b1941100b22d5447487bb1de205545598c910a720c7479688f316c650449cb858b257a2474459800d07da1e941df411d805a23cc015810b870e0bb2069c8f3005a00ac1ae88f3005a0164015877908a62a842e892f901d641ac2a0860281472b1c52290ed16a501660ac8b5516c600b402c80a3259e23cca0881551566042c1a98395023a162c5ab88e90c162d4c7e1854f01a5055675f8b56823b00ac3b6853f063a16ec048876d005632cc201840106ca047401b410b91e600b401580b992a23e2a051c02d11e600ac2cd895112b201a2016c02d01462d6401585cd0ece33ec25686c0814700040518b0d005617343cb838719f61c4471340a3805a2d62038ca7700e101665499536805b00ac2e68b6316aa016449b894f16be07ec2568f6d005a02ac02fc0170a7900b601585cd005a2d8a02cc02b0b9a33445868f8b000100b65a98fc30cce1f2c18e8e27181e2d740169038808f101436980588057040c479823716ae2d4401580b9136a016c479823700be0c9403b804701ca2d5404f8607021605545b180c51ef24e5c48c8b5b16a6068c051802f162d039e019803101cd042e05c802b11e608dc072831d102e042c4a08405125e041c08a8fa28217059c5b1410792820e1205cc0e5005623cc11b805b008e2d5405c8a93020e4fc4085880116c603147bc801716ae2d447f481608217011c03b801711e608dc0728d6d00b62d541f6840516c603147bc939711d224745638a3901aa3f9c0b18b50820f03940858401020d042e02380b927e2) (ReplayFast.packedGroup 6 0xedc1dd88b11802528c5f5842f0b09030e00a879d0f3e22cca4f8445005b119428b4015805a09fc00a88b11802030c2dd80d10116009c06cc4451c91022e27d808a81a31ec45e484c31c92009a061c02d002a0ed41d48c01062e22c40028f6b01060a1413f800701861ec45e484c3085e132401380371c9217342ea86250256034434a817f0296051c2bd40d196c224bc4668f2100f5030e0168015076a0ea460088b1000a3dac0418285000e036401b80d10852030c0748801024a2f7434a857b01ee051c312817e8187005460080d10852295400a8c0101a210a401688b1000a3dac041827f0c76174406140f78baa190a068c02d0f4e00540688c0081b300b43d380151802118c068c4451cb5030e2ba8f1509f613b43d84015800a3dac016827f002a174407e4015800a030c1dc83c11ed63424796802d01062d5413f860502a23a0c31d802716c213dc47180d101b2519c023857901263c042d4893516c61904a1a801511f1039e2a7965b0b210366016800504fe3a0c0618f2d01b103460028f6b005a09fc74180c3077205440138f2d000e00cc06880d9aa662d2a068c06728cd030e01680051ed63cb413f800d00a2009c06184f70871030e0028f6b1e5a0256028903c81070a1413f80652a164aec01b851f10c2505c1da8f2c805b00147b5802d008a22c49ef8c00808b3cb4a0983be805b00147b5802d008a01fe7968051077d0116022802d000a22c418b8c010f7210ac2ba85d5239241fc0804045805a2d540028605225215cc022802700fe0adc5ee8ef10dd60edc1dd8b610c9e22c418b817320fe01843dc84791a662d8ca0080d9161901fe7b58d010f66457c60288b10df601445a5402da07a00b4022c4fb09da1ed2016c005207a44a4013802d293e4a344d18d770af615e42e6864e805b001401390e311621bd43778eef207a193c030806e800b001c00283b1076605d47969007282601440068045207a00b40628bdd0c8a01fc38a402d800a0ecc80383b11e5a01440038175008a40f40069413005a01fc030864f097e4a9c3da402d800e00141d983b11e5a401ca098051001a05d4022802d16c222cc37a8d09187638ba016cef10f6a00b42678c8d09da15ea016c07f0a3e311a015c30127aa3442002d007005a00ac00380051e5a1bec1d780830b76104c02287b9085610bc2648a911c9215e497b85a3040630ec34d86b72a81020e0028f2d075e0e8c37d802d00562d541f680070186016c0748511018a520c7bc8b631d2e23a448e8ac51422034404186051202039c3db408381d2031402d948316c6001c74b88e9123a2b145088ac713ea27a479682ff0df6106459283951fa23b7c0108153010601740d2824316ae329c04a8b0d21620cd414f80e70f72201c07b85a9027103de0828b5281cf12a42b285ea81a305bc11785d5032502560938153010601740d28b57194e0d6458686092162443419a829f12ee256c050809515b5030e0028f2d075e1bec016802b16aa0fb40038b6111c6039c3dc87b7100e01143dd80d10812048c5b18e970186171c5628a1101ee18141d040f791c6417c44b8063117217ac3338b1081cf2d840028f2d075e1bec016802b16aa0fb4261842b099230ec5b180c30aea3c54724860501ce03b649b910b0245039e2548b5511c6036458886230cce0e0c87840d98952238c45c800113722fec5ac8b5f16a61f2c2a786671059030e0038e9716c62d8447183950b5217342ea858b2a46500c07f81550f762d5c3d9860b161a201c5a9825102090016016802b07da3004a4f80050f5e0ef406c80c30782527c37a85c316aa001c592805b01d214440628c05120a520c5b184eb01ce23a498c857b034a090c563805d161a27a48d840d99802527c00287af077a030c2888c05120a13ac5484005a93e1bd40168005012203164a08510800b0014a4f8c01000e01fc06195151d06031401b8179293601f45ee8fd1074a1ed2062c2d9145e301c3da40c3a93e1bd4016809196c201ee0088b0c80df2d8400084571b890016a4f86f50dae170c600802d00560fb400388070f5601141de8413081205e4a4d904f07822d8c03c805b16c201bc2e6800480df50945aa88e91d2e500c158860b2389019e02380c30baa3b0407340478b763dea016c3171e5a001c803950314e654cca338179005a0114023827f074a4452023c0ed0f6a4a9c8af404597ea3e7a016c7af01da457c27684eb0af500ae003804d00ca105c01582d901da457c262927e8057401c06c8b6100ca01341f6800700fe105c7cf802d0bfa180426685c3293e039c37a802b0b9a00040028dc48057401c06c8065009a001c34b85bb005500b60268b63200e03645b088df000e2c9446286050c524aeca0195b50b86527c0dd92cf0dea0f0462d88f91eea2acc2f98c91123a162c2dd8c5f2bf600ae03d839305d9001e18e802b000e01345b1802d1e5a103c4d88d090c660114a67402d808e4be41c58387000e015418e802b1166174419680210cae00b437986ed13c21df4a09834301d61004342402d8056001c2e8832d0042011c1c5838700ce47ac2bc802d00de1e0c2ad402d800e01545b0804d008e00ac1c3838b0ba20cb4010806723d60804a018325259e0c7445985770c0a11f455d8a890af210dc0de81b9102e065ca9b8291005a1b5c5b18065072a)))) (q (q (q (ReplayFast.packedGroup 6 0x9a03fc5ab11d228dc5168e73278a10dc20f83d716b21cd47c8402d80ee2c3200ac00d00de0014072800900ee001c586805b164a0c04016894112160f0400a406f800a03943298f79008b38e44a086791261005602d8b25060200b44a0801516a100b659288c90e5a2d5404f8b63005a23a48118ac51f2d005602d8d6d040e2d7c5ac8b250602232404f8015018e2d4c5ab8af30b5602240fe837b14ca04d479482590f9e1ff452f8fac802b2c9436784d0801b00140728d6d001201dc02d809f000e2c9449b8b5129062c3410384b712163dcc1e084bd270a2d6c5af8b5906022d4c5ab8af30b5607f41bd81cf026a1ff43e14009a00e301c5ee808311662f7400484b7028a301c02d8007002a1e841dd82e10cf2011403780330a4e1494006406f8f4200140728851054e2a9a022c00501ca2d5400a8bdd001212dc0a28c070f420eec33c8b6311d20fb44038c0108320bfc30281270fc601dc00383951ada3de40228e971246315c5638ac513ea2914586906d142217b474b8b53194e42e47c8404581ca01dc02d800700dd0056600841905fe2f740048005200e301c041807700b603940038015008a01bc4978e39075e103461d406f8c8200b2022c0151802001c8038c07000a002425b8f7317ba051403780830fc601dc02d80e50eae10bc3dc8285075e20043208044802b30040039007180e001400484b71ee62f740a2806f010608e4999801480df1b8c9aa83ba802b016c00287e301ca001c17f864100dd00268038c0717ba020c3f18005011a30040048015006a01fa004c08d1802106417f800501ca250400389370fc6301c03b805b0f4202541538009154e01ba004c007000a039402d8077126e25040468c01083202543d082ff1202401c6038bdd010600b441f8037021a0eec0b781530012119c3b9940f13ad025617f80330a4e149441e800d005902368038c0717ba22cc041c8b1016900563f19007000a0054142949f00ff250449b807700b60394003804511660bfc0378471004d01be5aa8b63202a2d544748b25118a3e5c5638b5116aa23a4462809f0a920d82022c41916c62d5404f8b25008a00b41808de9161e2c4458a8b1903462c72022c467004d00b67bc8d6d16aa2d8c4748b25118a0ba47cb9387034a2b1c51c89f5148a03545a980470b221e4461a4015800a03945aa894116c623a40038b25118a240449b87e317ba301c803807700b6027c50382a70f7212a421788b305fe00541dd80fb021a50fc01b8d6d1ef20aec2f88a53142229144d68ac516be0a9448e8b59102a0fec5a88b5316ae2f2c84a80a1212d005617f80e516aa2d8c4748007164a23141d88015006205bc727815300120ba4013cde70e9d005617f8b5516c623a459288c519ae1d5c00682e9032600240a9400d8b3e169c2e48d50800b00b400a8807000a401c01380451802170ca4f800d00a2504c04686f50f562fd496383b700fe020c074863b21c601ba041c60507822d8c00393851ef2020c04a864516c25094a02836a812b3014327408396c601dca67407fa00e011404a8026808b009c0028f2d0df60ed402287b7085601fc894905480ff009c79683b50df601143db842b098612a48038083062e03ec03f813b16aa00b400a8807000e18143278511018a24dc5b18e971ef223a42f7914b123101fe0138f2d076a1bec02287b708560c5c2e6857900ba030c8e44045804e3cb41da8317005a00544038005000e1eec022912909f62f7477886eb284a01fc5b08605164a048c068806104022d8c4cb924280ff00140138f2d076a011489486eb062e2f74a128ef109f61eec0168015100e001c592805d239215cc09180d10b9601fa068cb610c0a162c327924301ad01167968317004e11142bd857502822572013d007002a001400380dd1e5a0c5c02287a10f3e0eec15b8c5b180e0344224844d004e20140f7814d189e20bc438887510de15dc11288d70d0e0fa2068c57b0aea05344ae4045800a005406e8f2d008a036421c844901a2009a06cd007000a005406e808316aa0114796831705fe1bec20c802d100e001c592805d2392175406180f716c2162c06c88e3119603f413f87ad004e135422485170aea302c22c8605284a03fc415883b16be048c0088b1716321d6c6ed40ff88b2201c5b19425164a232c2a78b6111c61e343208ac7158a490c1b58a45135a28441518b590b2e17b436f80a1025a2f9207ec6fb07761edc632842b0ae9020e0418bea81ef144432189051d0609fc1dd40d9805a2d4a061cf2d005a0054403833300ff2d4c5aa80e900c249f40038e9716c608dc2ea83170cce01fc4f28c9112322c3449b812319aa000203fc237062e0bfc0038b25161a22e4000814f0d822bcc5ac837b1c110116002801501ba1114022404786b6471c5a940458ba23922016c015000a401c0168045001a0372022c5bb01b100b60619007002a00140228027008e01fc01680dd9802370ca4f402d808a009c7968449098600b203fc0511e5a1bec2619562808b030c80385bb000a09fc02285751c8201fc068c8b1180210aca514045800a16ec06180d107b609fc0128007008a0ce44588c0129462fac366842f0c9e168c2cf83df01ba1adc46c4045800a16ec06180d107b60f5413f8025200e00541d58f2d1a1201140c5808d0c9e2fd403740d184fe) (ReplayFast.packedGroup 6 0x34a2035c06f000a0c94018802500b650945b0806b11ea2ae43b680470062509400d8049000a0c940038b2507262c345ac8cb3060201d45ab406f800a0c94018802500b650945b0876d008e01240038b250baa39d45b188c516ba2d5c586865905de0c044038a8d21322d4a035c047004a016c10d40258092009403589411f1501ae002802500aa02540468149008e00c400d8325000e2d8c74b8f7900de2462012c095011a011c018801b00920014192800716c250942c585d10ee602d4026832d16c63a5c31b8817004a00840358017131e195c3029452816b2d5404a804716c200c4a12808d000a0c940038b2516a60554465854f15722c341808491135902c602a81dc815b104436e4095809200c400d800700fd023602489371f15011e0038049003600c4023807f955a10441c9404780fe1bb4023407f809215bc4a2804780fe1d640238007164a01845b188c5000a01244dc814901d208dc34f80310ab20c9409185c7161a2d745ac8423158901fe0238007164a01845b188c5000a01244dc81490b9a00c400d832511aa24dc2e3806f96be2b1c5378b0d00cf2bcc7938b5c808f01244dc80e900c2001431485cb0076205ca2694530ff619dc37b8429051e378a018c049000a01dc18b8b6100621734033804716aa1f3486540678f7654dc37687671339011e0028077009200c44dc812300c22d8c0038b25118a0c940238ff315922a645628cb5003605242e68b6106520e54542943500d623dc30a861715e62d7c6968130808f00c40308b6300921cb432986671fed00ce32c81591fc900c6024807700622d84a0180df017100c65ab8077001a048c002804d16aa2d84003804916660c94592856f10ae54dc2c5815914860592015d08715ad006e02487310eea01240a78005000e01bc00d90290056251405e856f1c3a322c12a88b10b0e0834419950700ce34a47208a2f0d6e3142015c0490eea006c814814f0db9006e0248f8b009215bc49b800700fe01845b18005009226e40a48e97064a02342e38ac512ea32d45aa85cd00de2d840a78b25259e54dc23e89df0c0a0f0400d86d7116215dc83f8b4b16a60ef41f6826700561e6458d401b926e001c03f806116c6001402489b902923a5c192808d0b8e2b1465a806f16c254dc96789df078211f43028ac7148a27d45aa85cd029e06943ba8b250aee41fc5a9854f0cce006c01980311bc63b6422c81f30b2e011c04e8eca80371dd404a8035003502563ba8a5b006d023602480050076083203fc06f0092001403f804d00ca08344a882890dda1dc445985f5180101fe024814f000e2c940378b612a4624dc0028b55010654dc0aa8ab9148a01fc58a8b11210e2b4203fc007164a01240a7806f16c20014192952316aa54dc0aa808d012a07cc55c8a450b161dd41808b530a9e26b436b875308b201fc2cb408d800a0c940038b2516c2548c5aa953702aa2ae40d28b0d011a02564658b52811b27d48e6807f80fe53d45bc407f8602291403f8b5480eb2d4c522807481132ae44fa8007034a2c9474b8db1008d020e2b7804880df01240a780e900ae01bc2b78007164a25045b18937000a016c0a480551d2e0c942e38ac716ae2c341808a4516aa090c03fc0b116a601d62a79087135a1b6c572406f9f1601260038b2516a2000c5b0823700ee01243598941015a194c0378f73159a24341e08075162a1b445bc407580062d8403b80e516aa001c30386ce80df01245a8800316c2250403b800720da0e4c7d040498092001c5928b63118a2d440018b6100ee016c0728b550a9200141928b0d16ba2d7c5798301047601d45ac404996c62d440018b6100ee08dc0728b55009205ac7bc802700fd01265a8800316c2001c59288c5000a01dc11b80e516aa15241928b0d16ba2d5c0138b590602503c36d81a715ad01168428393235100363b68831027e251cab68fef14124c9c0d9888d0a4609343aa4009805208da002c009000a08da004c00916c20016001800516a1002600680830c8200140728b55001a020c5b188e9000e2c944629007001201dc02d8045011a01244878f73012a2b1c04488b3293e0bfc05a910700dd02d6072807716aa2d8c4748007164a231404f87ed16b626b436c80a18b5a2d62044cb5511d2231404f86d7161a0c043f689ac8093011400280e516aa00340418b6311d2001c59288c50092002403b805b01120284a4f86f519ee3e5c5638a3901ca1fb44298b0c8143301437d84c31bca22ca044cc0507b60f04022800501ca2d54006808316c623a40038b25118a401c004807700b607a404a80890b86112c66740959f2e246437a9107100e527c10e9332811b011400280e516aa00340418b6311d2001c59288c5001201dc02d8207096e242c7b983c101123e5c48c86f5100e05a2044c09f000e2c9456389e9161a2bcc5ac830106f62aa2041c941047219e405d8930808b194c041804516c5020e002901680df08742388381119a275a024c00501ca0b3a006c00501ca2d54006802780922d42006c06f000a01dc0038027001901fe003802796a22d5c00ad40f0d9d0036004800501ca0054006894116b640140e5400d800a03945aa8b6311d2001c74b8b25005a0c0400a800d00de35b40049007013e0e545a88b5316ae2d6c2d5848b0dea441c03f8a43158a11ec1528459100e)) (q (ReplayFast.packedGroup 6 0x248768a4b13f6290c4ba82e7000a2cec59285cf061226441ac8b6316ba2b5c1f686d316be052401b856f16b100de2a788f10db645b403187948067016c06f8b608063000402d85c5194100b618a8aaf034245a200cc04b158900564a0820680170004002848480132d5c000c23711e603b411b800316a2001459d806116c6173400089b9129e002446a88d906f2002c178838f20924a6c00689f5158e3df4329813d132d00360028b3b164a0c243e4899120b62d4a005c001046e26e401840018b9a001459d823711ca01845b1800b001a1cc400087970c3e2c94824923d034a2d4c64d801916190006005800d0e6217340028b3b046e23940308b6300024bd476b8775164a412491e837911aa23145a9846d0a06201c149400d846e23cc0308b630b9a002c00682f522aa533a006c00b0b9a01845b18237000a2cec006800125ea3b5c0a78b25209248f41bc8015029e17348658629037e41fcac48568801b002c2e6806116c608dc0028b3b0f2e187c5929049247a0694006801596aa43c45638ac513ea00644cd8ad0801b173400290cb0c52172c156805325e1002e11b88f300c22d8c005800d06f20052006c00b046e23cc0308b63001a005655694ce801b003400585cd000a2cec11b88e500c22d8c1c3838f164a41245af801516a62bcc56b8b59014e111c04d88b516ba27cc4fa8cb5158e54343ff8f7d0c0a2d543298966802b00348a8800b046e23cc0308b630a7a533a006c00b046e23cc030800500022ab42d9807f25f214f2000c23711e601840008dc48017173411b8a850ade00c2004c5cd232d001e002894101e900160058037000e2c940198301001200340028b5316ba2d6c0088b5715e62d841bd805b16be39bc1158a7d07da2b243a58e3716c5002e01b800700660ca4004800b01ca2d542c58b5716a2009c00a400b8ba200dc0038b2500660c04194800d00124e140028325005a2d8402a8b5516a6162c5ae8b5b16ae1b8401d839115ae16bc04e80e70016090a01dc00500aa2d540048b530a9e00345ad8b5d006e162c0038b2500660c0419488d91e2224dc4a082430e9100b60168032806f00cc0068001046d00ce01b8033046e000c5a885cd161a23cc0308b63001a16dc17a94ce806f00cc11b800316a21734586800d16b600245a9803700c22d8c0038005164a2bcc0fe803b16aa199c6ff875d150a2d6201dc033046e000c5a888f300c22d8c006803b08ae533a01bc03300c22d8c11b8939126e442c5af4033806e016c5b08003006619049778b50806700240068b0d03b62c3401b8b5500b62d840018b5116ae00345ad800516ba001c0049385064a4bbc3c185d116c60bb440c803322a203aca9b4037801200340028325000e01245af858b16ba2d6c5868b5700ee2d8400187bf16a21cc40ed8e6f006e2d52028c5d1005d01265868077024500de0ac8a78803717443be80ea80170cf4870400980162d640248037000a002c004805b16c254dc4518b6300360034725832500a22d740388af280a300345ad40498012011e02d8102806f002449b8e5e8013006c005800d000a001c5928149001216ec01b812305aa01dc5ad8059161a01245ac4037801216ec00281490036002c0068007164a00dc5b0805900ee011c5ad8b0d009318d4579404780162d6201bc03700162d5c5ac8005001a002c7258009003610cca9b88b5009201345aa88f3006e16ec75f8ab914de1c1c21b8a910af207d4008833b18762c340268317116616940de80468093002c0068e2e806f003400580611c5e08da004c00901ca2d5404f801b001a00141928007164a2d7c01b8b610246000c5b78b6d15ea00d45b4403796a2006c003800d000a0c9403b809f01ca2d542a480e0803700dc586801b0b7615b2023c3bf0d4244ca01bc01b00ae2d84016c00d0021006e5a8800516ba00345ad800316c2006c48987168037001c5928003046e03945aa8549013e2d8c320801b060240547f5401b800600b45b0400b8016006c0b5810280373b2400d800b000e0e4c03b8102806b152c6ef92d48037002c2e48ea10206016c12080a48017006c00586f1089a00d4054861f0efa406a01ac5bb003611342bc8e490de2540c8e4401ba726006a018c0011619006e00d94c3025d006e00d8c010b760034002800718be519ca11807d00f235f455084530efa093c9a18031009a0cb41ae80ef0fe2023a018d0bf03ea193c12b808b0131006e9c98051025d003600687bb00361bb4024826f07ad006e01a800d0f7600c400d8005064a001c592953716c208dc02d8055121605241e98b55126e25045ab8b630cb2231448c8ac714de009201ac005001a020ca9b8b610f7601246028645121224dc0038b2512822d8c462832500b6052402a8b55046e006c0188b570cb224645638a6f07a600960338b5e801b020c0238025001a19040038b25004a00345b188c50eda011c00d8049000a01ac5aa8065102e00d401b8cb30d2e23840248007164a00940068b63118a01ac5aa8065008e001400d876d102e00d401b8cb30d2e016c5b083d9265200c4a1283250dee1a8c3a88bdb03e6181404488f4806f001c024801b004a011c032876d006e1bdc35186b1182500de003801b00620e4c0248065000a1db40068817006a00dc99494131fa642647994035806a15c445886f72826) (ReplayFast.packedGroup 6 0x2d6445a87090e0e070421b8d7510fa3c52010c00d02920e1c2ef80231c960c940048001000a2d8c32c88c1019a2b1c53d873d0e7607cc22c8c7723764f2c0bc869b25ee02fc016401f8bbe003419280230002001400f838d0e6215b409b8ad90b5235b47c982b2803f2bcc2ef80230042027c00f805b25de014200fc063164a008c0068e4b029200ac00f8db50ebe3cd2015c00d064a29e44ba8b5d16be58ec5ac4021964a07f4464800516760c240068325004600848248b5916a22d74977843302922d7c8de803b0f7a29e42aa855713fe25d48b68c530a8617a41cb83ee8043173c0028b3b164a0c242ef800d004612c44fb8a7d003e040c02892ef0e89007e72588f300b6052402c8db4801b00345a8802100121e6c011800d00862d542a48037004200ac081803300b623cc0028b3b164a0c24478809f003e25a402c8b5b11922d7c5ac8af300761b640fe83e307da160201dc8c916b21cfc579401f8a920024303800516762c9418488f1126e25045b1904927f219643308351123a176c5638acb147227d453185670ac61aec4c8815b0a5a007c064841f185e2b8a01bc023001a010c010802b020600cc5928b55013e0024000800516760de45a885cf0c0e152409b8969270e24dc4a08b631ef219845ac819b0e6a1b64a7b402b862a001459d8023001a010c5aa88f1013e008400480010206016c0158d6d270e00ccb288d83126e25045b193971ef203345638a3914f600dc0498c9f139a07cc107841502ea22cca4d805d00762d4c2b38b6d16e209ec5b5403b96aa181c81a8b6d1d3e2dc201bd387014500ce002877d0ce900ae0118387026e3b24b28400d8092008c0108731002e00cc00d802b00421cc42e78033004600040028b3b00b6221c49b894116c64124475800d263100ae0048001000a2cec5b088e50b1600dc0268b5525de182c0918b530a9e00ac5298ab90bd6018ca86402b964a00ac00440378002162c0028b3b11ca190401b40338ba21cc401080230002001459d862d00922c942e7803b0066016c9778b630c8217dc82480511e5a3cc40ef9533257615e43f083ff00c22b1c4fa805316b501863c1800516763d2474c8653100e39c497b4053861216d2028c005209217dc000864116c62cec59283090b9e00245aa865916b63d2421a8af2809318b439880232ca100ce01085d1006600ee89b8eaf08ca03c463c40338ba23cc408980011e5a54cc2bc803b009207d46f5804d051e00ca024c005252e445201dc0051676008439885cf0046221c319893712821a440718b62806f2d8c00290490b9e00da006cdaf001900de5f1800c80430e3c0108037093a250401cc0850baa0e3c1ec800101f200141cf84950ce60d3494c857c806f008497d80319282040a010ce13281e008cb28838f00424164000895125f500860029049164a008c0108b3b16c623ac0008641071e002402d8087067e2d7c98c8043158e2b2c5aa8d6d1ef228e453186610072066c2d5860718c2363c355809300ba06042ee80f28043001459d8b6311d60004320838f004600246e085c915ce00c44a88b2520922d7c043833f0612010c5aa86591e922b144ff8a1100422f7401c86070a9217ac33084a90dae390c3d887b70a4e3abc01b4039892e2db201bc2672b3235941ce402180420204271403396c2000c000895120522d42011cb33004641ec42b89370065008e5a9803b0206016c00080230c8224dc00285050292018401d857f1e0e2d540048b510c0e25645998ad7270e2cec4788d6d013e0b9c3b985e7164a00dc3ca937916ba2d643738a430dd2396451b8a1108ce4d8404b80391329008e2bf803b00022ccc9c3805b000a2cec0308b5511e235b404f800905ce012438087670dda40dc0af806504b63a34592802307c20c24465805112820b1c4ac95ab1e0e151400b89d70c0a3a8c22c80390b1a2d44722859d148a107c53084dd1f1a2d72028c05306920142024c03b16a200ec3b9857f00022ccc9c3800500c22d546b6809f00120b9c3038b590092454400b88d712822d8c131873505a101260308b5500121dcc2bf803b00022ccc9c3805b000a2cec6b6809f05ce01a45b189410306179c0a48049164901a600486070ee6016c173857f0002230c39a816102ee1632032c8db09a6014a030cb33009a2d8c000864100120b9c0028b3b00d201940308f7c80d300ec1418001016e06da032c0c100a901865638a450afe00ec00482e7275d014e5b180010c8200240028b3b06f20e3c1c38b25238e1c8201dc0010076013432080330076013400080051666014c37a8f07116644dc03086330171018626690c10195014e000804d00aa02e201dc03b00c215bc029406180021db40198937019e1902029c03b0002001402989370a0a1902029c053164a00ec5aa80051666002459d8061110e25045b18d2500562b1a030c053164a001459d8b5511e22ccc0048b610c1650d4a868ab900572914015405380761bd4599857f062a086453a403b966600ec46188cb16c62c9470884df00d100ee004831b0075012656b8037a10e290c5ae8b5f12ea00da01dc03b0126014c98e804880a700ec8e38b248077001459d8b5511e200248768a43148a32d4563803b12b24494171893702922d741728b6312822d7c5b081990a9500ee01d8049862a330c034403b96aa))) (q (q (ReplayFast.packedGroup 6 0x2d7c00185c516b600f43af8b61049e2d6411e867f0c69000e00c80051676005c0268b5511e217140088b25001a2c345a887ed15e6000c5b0894109a641ec658800b0eb22d6c5ac87bb11921b642634019801e005c4898717001a2d84059803d1619005e0088b25001a00040028b3b16c61904462801919a6005c3be8242802f001459d8001001a00445928b63118a190400c8cd3002e003c81489510b5a090a00cc017001e00043c382c8802f003400c80170142040a00cc011001a003c000800516762c945b188c50c82027c6698cf7034a23ac82485c5247a0c7c36b86f5193628b405887ec802f003c002800d16be027c0088b2516c6231459d88eb209248f4004804316aa19645ad8b51101e1b642a482bc8023003400080051676004400b8559013e006400d85c51f3a007475b8b62803b005c2ac80190086000c5b08011001e00340008005128232c42cc87f48037005c007800d00022c342ac801900862d540048011126e419c56b92371476306c32085990b8a3e7465880248033004400b855902b9005e5a8801716b6004400780ab25ea017a00bc019001e1cb44608b6300362d7c0268b55113e2274008800d0002001459d8b510676008463d801704ba2c345ac803d16c225041f18599255a2a5c0338b5d0c0a007c535401ba012004200ccb5125ea003400c872d003650940028b612a2e2cec472800f024600442dd8009000249ec0268b550c16270c55c8a7b067631ec0108b591e461b643ad9177086e39242bc8657040600745528459156d008600880010a7e05c42448dc88037003c00885bb001a0004039401980220034127801100ae00640068001000a2cec3208022803323cc00880570e5a01640268b551282166400c800f16bd00660078149001a001459d8af311e20064586830316422d6200ccb0d115a23c45ac81f716b9004600c801b1f7e503c0084019800a2cec00c801b00862d544788d6d00420c0c0048b5115ae181c0139225034d009e013801b126e00646c1800f02462d6c36c86e10086003449b800b16ba02bc5ac4027803200040028b3b0036010c5aa88f11ada0084181809f001e00240138b63272e3de45a8950f16b6181c56389ad0db2341c5a940278032006c010802d004e00c41754027800a2cec00c801b00862d544788d6d00420c0c004800116b62b5c5a88027244a2d6436c81a6805b001459d804316aa23c4006802d16b648945ac86d908fd00b65a8800316c225040028b3b008635b40008b550012181c5a988f106062d6c10388c715ae2d7437081a6803700643b9801b16aa01345a8800316c201544a1811f0055006e00c8001004e00645a8822d003200a45b0801b126e25045b180190bbe35b40028b3b11e21dcc0108303013e003c006800915ae2afc7e18111034e1b5c5fe401b845a00640148b610002177c6b68005167623c43b980210606003c00680091b0625ac5a982e70036190456b81831aae28f48a78af3001605245ae8a350786070c3dd8fcf140a1b9c2f680971f4d006e0028b3b060600049c3809f001a25ac004800f00522d842ef8d6d11e20b9c56b8af310a62afc0c28a3d229e28d45b183c3038628140c185ed0bd635545ae4019a5ea006400d8fc7002324dc0068001000a2cec586922500222d844a08cd323f2090a00dc019001e00340028b3b002e25ac5a98a4916b62c345798b5f244a0c0c0088b61005a01345aa89410a9e006c1218b590db208ec0e788af206227bc6cf402d802e006c0154019803215bc015cb53000a2cec5b180010c82003446180238486334a00cc00f001a001459d822d1f1615bc4b5893712822d845af8b590aa62c32007c00f25de011a007c05b16c2001459d800d0002190400c954300b62d840018b51001a2c34006800f00322d8c4628b251f86008c0f58b5880471db481486ed021206b200cc05b16c2000c5a892f5000219045b1800500b62d8400680192a461a2200cc00d0002001459d858b161a00647be4021801a2c32007c05b16c201ec006c00f071e4164007800d067e00e2006c00f0046503c1c7846125f624dc0068e4b064a002400080051676027c0218b5516a2000c2a48b6112822d8c32c8661164a2b9c069946b03e62b1c63b8a45012642545a9400f801e1df40158021070e179c550810300b60d8a015c00f0efa0e3439889690692079477c81028043003c011802100b603bc08140218042005c007811b001a008c01580db005e2504658800680572c94192800916c2048c015804d16aa2d7c579803516b900ae000835d005d00860118b5a801f008c0078b5a803f1ef47e7400f8046003c5aa801f0ab200841c38315005647a401f8319009d00ae1c3800316c2016c2ac809f16aa00240068325004600040028d83026e24dc4a08f79272e2d8c0b680cc804300340078b55003e000c5b0805b0292156404f85490046392c1928001000a2cec5928309119226b45638021071a25a409b8937128204645b14021801e2d5400f85490ab2027c0068325164a008c0028b3b0612000c5b0805b0292016401d400f801a0c940118001000a2cec026800f00aa2d8c320873105da0de41c38b2520920c245ae88192a9e075a00fc023001a392c1928009000200142ef801f10422d442e88cd119f624dc3ac8783004225045b093e50c1604cc47d8ab914de) (ReplayFast.packedGroup 3 0x2c345a98af316b2232c2a7837b228a08ec5b08b5d128212f2003cb5b001a1cb40488011164a1cb40028b3b009a2d54478800d0006000491e88f31282001c163805908aa0a3440388c916a62bcc5ac82430a9e1cfa005c003001a0014008923d164a000459d809f002e244c0268b55210623c40148b611282002c00382c700b21154146801516b5002e04f801700522d844a08011001a011404f8017009a000c008800f001a00040028941001612f44aa4015900e00ea003c04d000600440008015000d005e0018011001a00040028b3b0c821b12001c017000600640568f8a80330044592801915e60034586837b001e)) (q (ReplayFast.packedGroup 2 0x2f6449b837d16c601345aa894121da2d840258a42801f0274465899f10d201b430c83c3078a004c020400ba81e001e00180070056001459d800716c623ac00b8011209200043208b25001e00345868af306f609f405340078016001c2b78007000a2cec0268b5511e2003c006800300222d7c91e8b250012) (ReplayFast.packedGroup 1 0xa2cec0008009001a00445928003000e089c5868b530b16232c00581a515ae02742d7800f16a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1822003 : (runProg 6 (evenMask 217) (s1822003,get4 s1822003 0) p1822003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  intro h32 h60 h96 h100 h105 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1822003 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z3593,Z913,Z913⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z459,Z2899,Z459,Z459⟩,⟨Z1041,Z3799,Z1041,Z1041⟩,(R u100 Z1831 100),Z2415⟩,⟨⟨Z590,Z3198,Z590,Z590⟩,⟨(R u57 Z1220 57),Z4043,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1962 7),Z2541⟩,⟨⟨Z739,Z3384,Z739,Z739⟩,⟨Z1389,Z4128,Z1389,Z1389⟩,Z2171,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2821,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z948 u67 67),Z3651,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u1 Z1653 1),Z2345⟩,⟨⟨Z490,(R u57 Z2922 57),Z490,Z490⟩,⟨(R u6 Z1076 6),Z3835,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1848 100),Z2436⟩,⟨⟨(R Z628 u69 69),Z3236,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1258 121),Z4062,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z2000 71),Z2586⟩,⟨⟨(R u1 Z804 1),Z3437,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1453,Z4147,Z1453,Z1453⟩,(R (R Z2219 u105 105) u123 123),Z2730⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2846,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z976,Z3716,Z976,Z976⟩,(R (R Z1716 u2 2) u36 36),Z2369⟩,⟨⟨(R Z524 u67 67),(R u57 Z3010 57),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u7 Z1118 7),Z3880,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1883,Z2472⟩,⟨⟨(R u70 Z664 70),(R u124 Z3291 124),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1306,Z4081,Z1306,Z1306⟩,(R u100 Z2049 100),Z2619⟩,⟨⟨Z845,Z3500,Z845,Z845⟩,Z1481,(R u124 Z2255 124),Z2758⟩⟩,⟨⟨⟨Z425,Z2875,Z425,Z425⟩,⟨Z1001,Z3760,Z1001,Z1001⟩,(R (R Z1769 u3 3) u36 36),Z2389⟩,⟨⟨Z559,(R u57 Z3110 57),Z559,Z559⟩,⟨(R u71 Z1156 71),Z4025,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z700 7),Z3327,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1350,(R (R Z4100 u32 32) u96 96),Z1350,Z1350⟩,Z2126,Z2660⟩,⟨⟨Z882,Z3550,Z882,Z882⟩,Z1526,Z2278,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2807,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3602,Z925,Z925⟩,Z1576,Z2331⟩,⟨⟨(R Z468 u66 66),Z2908,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R Z1051 u69 69),Z3806,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1835 100),Z2420⟩,⟨⟨(R Z602 u5 5),(R (R Z3205 u122 122) u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1229 57),Z4048,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1971 7),Z2563⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3390,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,⟨(R u124 Z1410 124),Z4133,(R u124 Z1410 124),(R u124 Z1410 124)⟩,Z2183,Z2700⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2833,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z952,Z3666,Z952,Z952⟩,(R u65 Z1670 65),Z2356⟩,⟨⟨(R Z500 u3 3),(R u57 Z2926 57),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u70 Z1091 70),Z3841,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,Z2456⟩,⟨⟨(R u6 Z635 6),Z3247,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1269,Z4067,Z1269,Z1269⟩,Z2005,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3445,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1459,Z4152,Z1459,Z1459⟩,Z2223,Z2738⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2853,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z980,Z3722,Z980,Z980⟩,Z1724,Z2376⟩,⟨⟨Z528,(R u57 Z3014 57),Z528,Z528⟩,⟨(R u7 Z1127 7),Z3884,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1890,Z2481⟩,⟨⟨(R u70 Z673 70),(R u124 Z3296 124),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1317 u122 122),Z4085,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2070 57),Z2632⟩,⟨⟨Z854,Z3509,Z854,Z854⟩,Z1490,(R u124 Z2259 124),Z2762⟩⟩,⟨⟨⟨Z433,Z2883,Z433,Z433⟩,⟨Z1008,Z3767,Z1008,Z1008⟩,(R u100 Z1777 100),Z2395⟩,⟨⟨Z565,(R u57 Z3117 57),Z565,Z565⟩,⟨Z1170,Z4030,Z1170,Z1170⟩,(R u70 Z1935 70),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z706 7),Z3335,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1356,Z4115,Z1356,Z1356⟩,Z2141,(R u100 Z2676 100)⟩,⟨⟨(R Z892 u66 66),Z3566,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1531 u96 96),Z2294,Z2787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2812,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z931,Z3620,Z931,Z931⟩,(R Z1582 u96 96),Z2335⟩,⟨⟨(R Z473 u66 66),(R u57 Z2914 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1057,Z3824,Z1057,Z1057⟩,(R u100 Z1839 100),Z2425⟩,⟨⟨Z612,(R Z3210 u122 122),Z612,Z612⟩,⟨(R u57 Z1235 57),Z4053,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1978 7),Z2568⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3415,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,⟨(R u124 Z1421 124),Z4138,(R u124 Z1421 124),(R u124 Z1421 124)⟩,Z2193,Z2707⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2837,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z963,Z3690,Z963,Z963⟩,(R u65 Z1682 65),Z2360⟩,⟨⟨Z507,(R u121 Z2943 121),Z507,Z507⟩,⟨(R u70 Z1099 70),Z3868,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1863,Z2461⟩,⟨⟨(R u6 Z644 6),(R (R Z3260 u123 123) u125 125),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1291,Z4071,Z1291,Z1291⟩,(R (R Z2033 u8 8) u36 36),Z2600⟩,⟨⟨(R u65 Z826 65),Z3470,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1466,Z4157,Z1466,Z1466⟩,Z2236,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2857,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z988,Z3735,Z988,Z988⟩,(R u100 Z1731 100),Z2381⟩,⟨⟨Z540,(R u124 Z3097 124),Z540,Z540⟩,⟨(R u71 Z1142 71),Z4016,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),Z2485⟩,⟨⟨(R u70 Z679 70),(R Z3314 u96 96),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1321 u122 122),(R (R Z4091 u32 32) u96 96),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2078 57),(R Z2642 u123 123)⟩,⟨⟨Z863,Z3517,Z863,Z863⟩,(R Z1502 u32 32),(R u124 (R u100 Z2263 100) 124),Z2767⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2887,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1022,Z3780,Z1022,Z1022⟩,Z1786,Z2401⟩,⟨⟨Z575,(R u57 Z3124 57),Z575,Z575⟩,⟨Z1193,Z4034,Z1193,Z1193⟩,(R u70 Z1944 70),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z721 71),Z3353,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1371 u123 123),Z4119,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2158,Z2680⟩,⟨⟨(R Z897 u66 66),Z3572,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1546,Z2302,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2817,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z3641,Z939,Z939⟩,Z1640,Z2340⟩,⟨⟨Z480,(R u57 Z2918 57),Z480,Z480⟩,⟨(R u6 Z1069 6),Z3829,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1843 100),Z2431⟩,⟨⟨Z619,Z3232,Z619,Z619⟩,⟨(R u121 Z1251 121),Z4057,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1993 71),Z2577⟩,⟨⟨(R u1 Z795 1),Z3425,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1431,Z4142,Z1431,Z1431⟩,Z2201,Z2722⟩⟩,⟨⟨⟨Z368,Z2841,Z368,Z368⟩,⟨Z969,Z3710,Z969,Z969⟩,Z1698,Z2365⟩,⟨⟨Z516,(R u57 Z2953 57),Z516,Z516⟩,⟨Z1105,Z3876,Z1105,Z1105⟩,(R Z1875 u5 5),Z2466⟩,⟨⟨(R u6 Z651 6),Z3266,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1295,Z4076,Z1295,Z1295⟩,(R u100 Z2042 100),Z2613⟩,⟨⟨(R u65 Z834 65),Z3488,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1477 u125 125),Z4163,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u100 Z2251 100),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2862,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z994,Z3756,Z994,Z994⟩,Z1746,Z2385⟩,⟨⟨Z552,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z552,Z552⟩,⟨(R u71 Z1150 71),Z4021,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1912 6),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z691 7),Z3320,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1345,(R (R Z4095 u32 32) u96 96),Z1345,Z1345⟩,Z2117,Z2647⟩,⟨⟨Z875,Z3524,Z875,Z875⟩,Z1514,(R u100 Z2267 100),Z2776⟩⟩,⟨⟨⟨Z451,Z2893,Z451,Z451⟩,⟨Z1034,Z3786,Z1034,Z1034⟩,(R u100 Z1827 100),Z2411⟩,⟨⟨Z579,Z3181,Z579,Z579⟩,⟨(R (R Z1213 u72 72) u96 96),Z4039,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u70 Z1950 70),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z729 71),Z3376,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,(R (R Z2167 u105 105) u122 122),(R u124 Z2684 124)⟩,⟨⟨Z903,Z3578,Z903,Z903⟩,Z1552,Z2317,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2804,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z3595,Z916,Z916⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z460,Z2903,Z460,Z460⟩,⟨Z1043,Z3801,Z1043,Z1043⟩,(R u100 Z1832 100),Z2416⟩,⟨⟨Z596,Z3199,Z596,Z596⟩,⟨(R u57 Z1223 57),Z4044,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1965 7),Z2547⟩,⟨⟨Z746,Z3385,Z746,Z746⟩,⟨Z1403,Z4130,Z1403,Z1403⟩,Z2172,(R u124 (R u100 Z2690 100) 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2823,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z949 u67 67),Z3661,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨Z493,(R u57 Z2923 57),Z493,Z493⟩,⟨(R u6 Z1077 6),Z3837,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1849 100),Z2437⟩,⟨⟨(R Z630 u69 69),Z3237,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u121 Z1260 121),Z4063,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2002 71),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3439,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1455,Z4148,Z1455,Z1455⟩,(R (R Z2220 u105 105) u123 123),Z2732⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2847,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z977,Z3718,Z977,Z977⟩,(R u100 Z1720 100),Z2371⟩,⟨⟨(R Z525 u67 67),(R u57 Z3011 57),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u7 Z1120 7),Z3881,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1884,Z2473⟩,⟨⟨(R u70 Z667 70),Z3292,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1307,Z4082,Z1307,Z1307⟩,(R u100 Z2054 100),Z2620⟩,⟨⟨Z847,Z3501,Z847,Z847⟩,Z1486,Z2256,Z2759⟩⟩,⟨⟨⟨Z427,Z2880,Z427,Z427⟩,⟨Z1002,Z3762,Z1002,Z1002⟩,(R u100 Z1773 100),Z2390⟩,⟨⟨Z561,(R u57 Z3111 57),Z561,Z561⟩,⟨Z1158,Z4026,Z1158,Z1158⟩,(R u6 Z1923 6),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z701 7),Z3328,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1351,(R (R Z4101 u32 32) u96 96),Z1351,Z1351⟩,Z2138,(R (R Z2668 u36 36) u60 60)⟩,⟨⟨Z884,Z3559,Z884,Z884⟩,(R Z1528 u96 96),Z2280,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3603,Z926,Z926⟩,Z1578,Z2332⟩,⟨⟨(R Z469 u66 66),Z2909,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R Z1053 u69 69),Z3816,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1836 100),Z2421⟩,⟨⟨Z607,(R (R Z3206 u122 122) u125 125),Z607,Z607⟩,⟨(R u57 Z1231 57),Z4049,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1974 7),Z2564⟩,⟨⟨Z772,Z3410,Z772,Z772⟩,⟨(R u124 Z1411 124),Z4134,(R u124 Z1411 124),(R u124 Z1411 124)⟩,Z2185,Z2701⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2834,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z953,Z3670,Z953,Z953⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨Z501,(R u57 Z2927 57),Z501,Z501⟩,⟨(R u70 Z1093 70),Z3854,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1857,Z2458⟩,⟨⟨(R u6 Z638 6),Z3257,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,Z4068,Z1274,Z1274⟩,Z2011,(R Z2593 u122 122)⟩,⟨⟨Z814,Z3446,Z814,Z814⟩,⟨Z1460,Z4153,Z1460,Z1460⟩,Z2224,Z2739⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2854,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z981,Z3724,Z981,Z981⟩,Z1725,Z2377⟩,⟨⟨Z529,(R u57 Z3015 57),Z529,Z529⟩,⟨(R u7 Z1129 7),Z3885,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1892,Z2482⟩,⟨⟨(R u70 Z674 70),(R u124 Z3301 124),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1318 u122 122),Z4086,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2072 57),Z2636⟩,⟨⟨Z856,Z3510,Z856,Z856⟩,Z1491,(R u100 Z2260 100),Z2764⟩⟩,⟨⟨⟨Z434,Z2884,Z434,Z434⟩,⟨Z1013,Z3775,Z1013,Z1013⟩,(R u100 Z1778 100),Z2396⟩,⟨⟨Z567,(R u57 Z3118 57),Z567,Z567⟩,⟨Z1176,Z4031,Z1176,Z1176⟩,(R u70 Z1938 70),Z2511⟩,⟨⟨(R u71 Z714 71),Z3337,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1360,Z4116,Z1360,Z1360⟩,Z2142,Z2677⟩,⟨⟨(R Z894 u66 66),Z3568,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1533 u96 96),Z2297,Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2813,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z933,Z3632,Z933,Z933⟩,(R Z1583 u96 96),Z2336⟩,⟨⟨Z474,(R u57 Z2915 57),Z474,Z474⟩,⟨(R u6 Z1060 6),Z3826,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1840 100),Z2427⟩,⟨⟨Z613,Z3211,Z613,Z613⟩,⟨Z1237,Z4054,Z1237,Z1237⟩,Z1979,Z2570⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3417,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,⟨(R Z1422 u96 96),Z4139,(R Z1422 u96 96),(R Z1422 u96 96)⟩,Z2194,Z2712⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2838,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z964,Z3696,Z964,Z964⟩,(R u65 Z1685 65),Z2361⟩,⟨⟨Z510,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z510,Z510⟩,⟨(R u70 Z1100 70),Z3873,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,Z2462⟩,⟨⟨(R u6 Z647 6),(R Z3262 u123 123),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1292,Z4072,Z1292,Z1292⟩,(R (R Z2034 u8 8) u36 36),Z2606⟩,⟨⟨(R u65 Z828 65),Z3472,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1468,Z4158,Z1468,Z1468⟩,(R (R Z2244 u36 36) u60 60),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2858,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z989,Z3737,Z989,Z989⟩,(R u100 Z1733 100),Z2382⟩,⟨⟨Z542,(R u124 Z3098 124),Z542,Z542⟩,⟨(R u71 Z1144 71),Z4017,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1902 u69 69),Z2486⟩,⟨⟨Z682,Z3317,Z682,Z682⟩,⟨Z1322,(R (R Z4092 u32 32) u96 96),Z1322,Z1322⟩,(R u57 Z2080 57),(R Z2644 u123 123)⟩,⟨⟨(R Z868 u2 2),Z3519,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1505 u32 32),(R u100 Z2264 100),Z2768⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2888,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1025 u5 5),Z3782,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1789,Z2404⟩,⟨⟨Z576,Z3158,Z576,Z576⟩,⟨Z1196,(R (R Z4035 u32 32) u96 96),Z1196,Z1196⟩,(R u70 Z1946 70),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z723 71),Z3372,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1372 u123 123),Z4121,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2161,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨Z898,Z3574,Z898,Z898⟩,Z1547,Z2304,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2818,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,Z3642,Z942,Z942⟩,(R u1 Z1644 1),Z2341⟩,⟨⟨Z481,(R u57 Z2919 57),Z481,Z481⟩,⟨(R u6 Z1071 6),Z3830,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1844 100),Z2432⟩,⟨⟨Z622,Z3233,Z622,Z622⟩,⟨(R u121 Z1252 121),Z4058,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1994 71),Z2579⟩,⟨⟨(R u1 Z798 1),Z3427,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1440,Z4143,Z1440,Z1440⟩,Z2203,Z2726⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2843,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z972,Z3712,Z972,Z972⟩,Z1701,Z2366⟩,⟨⟨Z519,(R u57 Z2954 57),Z519,Z519⟩,⟨Z1110,Z3877,Z1110,Z1110⟩,Z1879,Z2467⟩,⟨⟨(R u6 Z653 6),Z3267,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1297,(R (R Z4077 u32 32) u96 96),Z1297,Z1297⟩,(R u100 Z2043 100),Z2615⟩,⟨⟨(R u65 Z835 65),Z3491,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1478 u125 125),Z4164,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u124 Z2252 124),Z2753⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2863,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z998,Z3757,Z998,Z998⟩,Z1760,Z2386⟩,⟨⟨Z554,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z554,Z554⟩,⟨(R u71 Z1152 71),Z4022,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1915 6),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z694 7),Z3321,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1346,(R (R Z4096 u32 32) u96 96),Z1346,Z1346⟩,Z2121,Z2648⟩,⟨⟨Z876,Z3534,Z876,Z876⟩,Z1516,(R u124 Z2268 124),Z2780⟩⟩,⟨⟨⟨Z453,Z2894,Z453,Z453⟩,⟨Z1035,Z3787,Z1035,Z1035⟩,(R u100 Z1828 100),Z2412⟩,⟨⟨Z580,Z3182,Z580,Z580⟩,⟨(R (R Z1214 u72 72) u96 96),Z4040,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u70 Z1951 70),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z730 71),Z3378,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1377,Z4125,Z1377,Z1377⟩,(R (R Z2168 u105 105) u122 122),(R u100 Z2685 100)⟩,⟨⟨Z905,Z3579,Z905,Z905⟩,Z1553,(R (R Z2323 u105 105) u125 125),Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2805,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z919 u3 3),Z3596,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1573,Z2329⟩,⟨⟨Z463,Z2906,Z463,Z463⟩,⟨Z1045,Z3803,Z1045,Z1045⟩,(R u100 Z1833 100),Z2418⟩,⟨⟨Z599,Z3200,Z599,Z599⟩,⟨(R u57 Z1225 57),Z4046,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1967 7),Z2548⟩,⟨⟨Z752,Z3386,Z752,Z752⟩,⟨Z1404,Z4131,Z1404,Z1404⟩,Z2179,(R u124 Z2691 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2824,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z950 u67 67),Z3663,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u1 Z1656 1),Z2348⟩,⟨⟨(R Z495 u3 3),(R u57 Z2924 57),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1079,Z3839,Z1079,Z1079⟩,(R u100 Z1850 100),Z2439⟩,⟨⟨(R Z631 u69 69),Z3245,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1261 121),(R (R Z4064 u32 32) u96 96),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2003 71),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z808 1),Z3441,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,(R Z2221 u123 123),Z2733⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2849,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z978,Z3719,Z978,Z978⟩,(R u100 Z1721 100),Z2372⟩,⟨⟨(R Z526 u67 67),(R u57 Z3012 57),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u7 Z1124 7),Z3882,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,Z2475⟩,⟨⟨(R u70 Z668 70),Z3293,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1309,Z4083,Z1309,Z1309⟩,(R Z2061 u72 72),Z2626⟩,⟨⟨Z849,Z3505,Z849,Z849⟩,Z1487,(R u124 (R u100 Z2257 100) 124),Z2760⟩⟩,⟨⟨⟨Z428,Z2881,Z428,Z428⟩,⟨Z1003,Z3763,Z1003,Z1003⟩,(R u100 Z1774 100),Z2392⟩,⟨⟨Z562,(R u57 Z3112 57),Z562,Z562⟩,⟨Z1163,Z4027,Z1163,Z1163⟩,(R u6 Z1924 6),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z703 7),Z3331,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1353,Z4113,Z1353,Z1353⟩,Z2139,Z2674⟩,⟨⟨Z886,Z3563,Z886,Z886⟩,(R Z1529 u96 96),Z2281,Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2810,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z928,Z3610,Z928,Z928⟩,Z1579,Z2333⟩,⟨⟨(R Z471 u66 66),Z2910,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R Z1054 u69 69),Z3817,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1837 100),Z2422⟩,⟨⟨Z609,(R (R Z3207 u122 122) u125 125),Z609,Z609⟩,⟨(R u57 Z1232 57),(R (R Z4050 u32 32) u96 96),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1976 7),Z2565⟩,⟨⟨Z778,Z3412,Z778,Z778⟩,⟨(R u124 Z1416 124),Z4135,(R u124 Z1416 124),(R u124 Z1416 124)⟩,Z2191,Z2703⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2835,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z956,Z3684,Z956,Z956⟩,(R u65 Z1676 65),Z2358⟩,⟨⟨Z503,(R u57 Z2928 57),Z503,Z503⟩,⟨(R u70 Z1095 70),Z3861,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1858,Z2459⟩,⟨⟨(R u6 Z641 6),(R (R Z3258 u123 123) u125 125),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1277,Z4069,Z1277,Z1277⟩,Z2019,Z2594⟩,⟨⟨(R u65 Z821 65),Z3456,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1462,Z4154,Z1462,Z1462⟩,Z2227,Z2742⟩⟩,⟨⟨⟨Z391,Z2855,Z391,Z391⟩,⟨Z982,Z3725,Z982,Z982⟩,Z1727,Z2378⟩,⟨⟨Z532,(R u124 Z3095 124),Z532,Z532⟩,⟨(R u7 Z1130 7),Z3886,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1895,Z2483⟩,⟨⟨(R u70 Z676 70),(R u124 Z3302 124),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1319 u122 122),Z4088,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2074 57),Z2639⟩,⟨⟨Z858,Z3512,Z858,Z858⟩,Z1499,(R u124 Z2261 124),Z2765⟩⟩,⟨⟨⟨Z437,Z2885,Z437,Z437⟩,⟨Z1015,Z3776,Z1015,Z1015⟩,(R u100 Z1780 100),Z2398⟩,⟨⟨Z569,(R u57 Z3122 57),Z569,Z569⟩,⟨(R (R Z1184 u8 8) u32 32),Z4032,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u70 Z1940 70),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z717 71),Z3339,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1365,Z4117,Z1365,Z1365⟩,Z2143,(R u124 Z2678 124)⟩,⟨⟨(R Z895 u66 66),Z3569,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1534,Z2299,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2814,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z935,Z3633,Z935,Z935⟩,(R Z1584 u96 96),Z2337⟩,⟨⟨Z477,(R u57 Z2916 57),Z477,Z477⟩,⟨(R u6 Z1063 6),Z3827,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1841 100),Z2429⟩,⟨⟨Z616,Z3220,Z616,Z616⟩,⟨(R u121 Z1246 121),Z4055,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z1988 71),Z2571⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3422,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,⟨Z1428,Z4140,Z1428,Z1428⟩,Z2195,Z2713⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2839,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z966,Z3707,Z966,Z966⟩,(R Z1687 u105 105),Z2362⟩,⟨⟨Z512,(R u57 Z2951 57),Z512,Z512⟩,⟨(R u70 Z1102 70),Z3874,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1869,Z2463⟩,⟨⟨(R u6 Z648 6),(R (R Z3263 u123 123) u125 125),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1293,Z4073,Z1293,Z1293⟩,(R u100 Z2038 100),Z2607⟩,⟨⟨(R u65 Z830 65),Z3483,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1471,Z4160,Z1471,Z1471⟩,(R (R Z2248 u36 36) u60 60),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2859,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z991,Z3739,Z991,Z991⟩,Z1736,Z2383⟩,⟨⟨Z550,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z550,Z550⟩,⟨(R u71 Z1146 71),Z4018,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1905,Z2487⟩,⟨⟨Z686,Z3318,Z686,Z686⟩,⟨Z1336,(R (R Z4093 u32 32) u96 96),Z1336,Z1336⟩,(R u57 Z2081 57),(R Z2645 u123 123)⟩,⟨⟨Z872,Z3521,Z872,Z872⟩,Z1512,(R u124 Z2265 124),Z2770⟩⟩,⟨⟨⟨Z448,Z2889,Z448,Z448⟩,⟨(R Z1027 u5 5),Z3783,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1798 u67 67),Z2409⟩,⟨⟨Z577,Z3179,Z577,Z577⟩,⟨Z1202,Z4037,Z1202,Z1202⟩,(R u70 Z1947 70),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z726 71),Z3373,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1373 u123 123),Z4122,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R (R Z2164 u105 105) u122 122),(R u124 Z2682 124)⟩,⟨⟨Z900,Z3575,Z900,Z900⟩,Z1549,Z2306,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2819,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z945 u67 67),Z3644,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u1 Z1647 1),Z2342⟩,⟨⟨Z484,(R u57 Z2920 57),Z484,Z484⟩,⟨(R u6 Z1073 6),Z3831,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1846 100),Z2433⟩,⟨⟨Z625,Z3234,Z625,Z625⟩,⟨(R u121 Z1255 121),Z4059,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1997 71),Z2580⟩,⟨⟨(R u1 Z800 1),Z3430,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1450,Z4145,Z1450,Z1450⟩,Z2214,Z2727⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2844,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z973,Z3713,Z973,Z973⟩,Z1710,Z2367⟩,⟨⟨(R Z521 u67 67),(R u57 Z2955 57),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1113 7),Z3878,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1880,Z2469⟩,⟨⟨Z656,Z3272,Z656,Z656⟩,⟨Z1298,Z4079,Z1298,Z1298⟩,Z2045,Z2616⟩,⟨⟨(R u65 Z837 65),Z3495,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1479 u125 125),Z4167,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2253,Z2754⟩⟩,⟨⟨⟨Z421,Z2868,Z421,Z421⟩,⟨Z999,Z3758,Z999,Z999⟩,Z1763,Z2387⟩,⟨⟨Z556,(R u124 (R Z3103 u123 123) 124),Z556,Z556⟩,⟨(R u71 Z1153 71),Z4023,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3323,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1347,(R (R Z4097 u32 32) u96 96),Z1347,Z1347⟩,Z2122,Z2651⟩,⟨⟨Z878,Z3545,Z878,Z878⟩,Z1517,(R u124 (R u100 Z2269 100) 124),Z2781⟩⟩,⟨⟨⟨Z454,Z2896,Z454,Z454⟩,⟨Z1037,Z3789,Z1037,Z1037⟩,(R u100 Z1829 100),Z2413⟩,⟨⟨Z586,Z3183,Z586,Z586⟩,⟨(R (R Z1215 u72 72) u96 96),Z4041,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,Z1952,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z732 71),Z3380,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1378,Z4126,Z1378,Z1378⟩,(R Z2169 u122 122),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨Z907,Z3589,Z907,Z907⟩,(R Z1555 u32 32),(R (R Z2325 u105 105) u125 125),Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z924 u3 3),Z3598,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1575,Z2330⟩,⟨⟨Z466,Z2907,Z466,Z466⟩,⟨Z1048,Z3805,Z1048,Z1048⟩,(R u100 Z1834 100),Z2419⟩,⟨⟨(R Z601 u5 5),Z3204,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1226 57),Z4047,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1968 7),Z2562⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3388,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨(R u124 Z1405 124),Z4132,(R u124 Z1405 124),(R u124 Z1405 124)⟩,Z2181,(R u124 (R u100 Z2693 100) 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2829,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z951,Z3665,Z951,Z951⟩,(R u1 Z1659 1),Z2351⟩,⟨⟨(R Z496 u3 3),(R u57 Z2925 57),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1089 70),Z3840,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1851 100),Z2444⟩,⟨⟨Z633,Z3246,Z633,Z633⟩,⟨Z1263,Z4066,Z1263,Z1263⟩,(R u71 Z2004 71),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z809 1),Z3443,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1457,Z4151,Z1457,Z1457⟩,(R (R Z2222 u105 105) u123 123),Z2736⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2850,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z979,Z3721,Z979,Z979⟩,(R u100 Z1722 100),Z2374⟩,⟨⟨Z527,(R u57 Z3013 57),Z527,Z527⟩,⟨(R u7 Z1126 7),Z3883,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1889,Z2477⟩,⟨⟨(R u70 Z670 70),(R u124 Z3295 124),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1312,Z4084,Z1312,Z1312⟩,(R u57 Z2067 57),Z2627⟩,⟨⟨Z852,Z3508,Z852,Z852⟩,Z1488,(R u100 Z2258 100),Z2761⟩⟩,⟨⟨⟨Z431,Z2882,Z431,Z431⟩,⟨Z1004,Z3765,Z1004,Z1004⟩,(R u100 Z1775 100),Z2394⟩,⟨⟨Z563,(R u57 Z3116 57),Z563,Z563⟩,⟨Z1164,Z4028,Z1164,Z1164⟩,(R u6 Z1925 6),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z704 7),Z3333,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1354,Z4114,Z1354,Z1354⟩,Z2140,(R u124 Z2675 124)⟩,⟨⟨Z889,Z3564,Z889,Z889⟩,(R Z1530 u96 96),Z2283,Z2786⟩⟩⟩,⟨⟨⟨⟨Z141,Z2811,Z141,Z141⟩,⟨Z929,Z3613,Z929,Z929⟩,(R Z1581 u96 96),Z2334⟩,⟨⟨(R Z472 u66 66),Z2911,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R Z1056 u69 69),Z3823,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1838 100),Z2424⟩,⟨⟨Z610,(R (R Z3209 u122 122) u125 125),Z610,Z610⟩,⟨(R u57 Z1234 57),Z4052,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1977 7),Z2567⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3413,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,⟨(R u124 Z1417 124),Z4136,(R u124 Z1417 124),(R u124 Z1417 124)⟩,Z2192,Z2706⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2836,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z962,Z3689,Z962,Z962⟩,(R u65 Z1679 65),Z2359⟩,⟨⟨Z504,(R u57 Z2929 57),Z504,Z504⟩,⟨(R u70 Z1097 70),Z3866,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,Z2460⟩,⟨⟨(R u6 Z642 6),(R (R Z3259 u123 123) u125 125),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1290,Z4070,Z1290,Z1290⟩,Z2025,Z2595⟩,⟨⟨(R u65 Z824 65),Z3469,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1465,Z4156,Z1465,Z1465⟩,Z2230,Z2745⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2856,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z985,Z3733,Z985,Z985⟩,(R u100 Z1730 100),Z2379⟩,⟨⟨Z538,(R u124 Z3096 124),Z538,Z538⟩,⟨(R u71 Z1139 71),Z4015,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),Z2484⟩,⟨⟨(R u70 Z677 70),(R u124 Z3307 124),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1320 u122 122),Z4089,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2076 57),(R Z2641 u123 123)⟩,⟨⟨Z860,Z3515,Z860,Z860⟩,Z1500,Z2262,Z2766⟩⟩,⟨⟨⟨Z440,Z2886,Z440,Z440⟩,⟨Z1017,Z3778,Z1017,Z1017⟩,Z1784,Z2399⟩,⟨⟨Z570,(R u57 Z3123 57),Z570,Z570⟩,⟨(R (R Z1187 u8 8) u32 32),Z4033,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u70 Z1941 70),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z720 71),Z3341,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1370 u123 123),Z4118,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2154,(R u100 Z2679 100)⟩,⟨⟨(R Z896 u66 66),Z3570,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1545,Z2300,Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2815,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z937,Z3635,Z937,Z937⟩,(R Z1585 u96 96),Z2339⟩,⟨⟨Z478,(R u57 Z2917 57),Z478,Z478⟩,⟨(R u6 Z1067 6),Z3828,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1842 100),Z2430⟩,⟨⟨Z618,Z3231,Z618,Z618⟩,⟨(R u121 Z1249 121),Z4056,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1991 71),Z2574⟩,⟨⟨Z792,Z3424,Z792,Z792⟩,⟨Z1430,Z4141,Z1430,Z1430⟩,Z2196,Z2721⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2840,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z967,Z3708,Z967,Z967⟩,Z1693,Z2363⟩,⟨⟨Z513,(R u57 Z2952 57),Z513,Z513⟩,⟨(R u70 Z1103 70),Z3875,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1874 u5 5),Z2464⟩,⟨⟨(R u6 Z650 6),Z3264,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1294,Z4075,Z1294,Z1294⟩,Z2040,Z2610⟩,⟨⟨(R u65 Z832 65),Z3486,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1476 u125 125),Z4161,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2250,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2860,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z992,Z3746,Z992,Z992⟩,(R Z1744 u66 66),Z2384⟩,⟨⟨Z551,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z551,Z551⟩,⟨(R u71 Z1148 71),(R (R Z4019 u32 32) u96 96),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1909 6),Z2488⟩,⟨⟨(R u7 Z688 7),Z3319,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1344,(R (R Z4094 u32 32) u96 96),Z1344,Z1344⟩,(R u57 Z2083 57),(R Z2646 u123 123)⟩,⟨⟨Z873,Z3522,Z873,Z873⟩,Z1513,(R u124 (R u100 Z2266 100) 124),Z2771⟩⟩,⟨⟨⟨Z450,Z2890,Z450,Z450⟩,⟨Z1032,Z3784,Z1032,Z1032⟩,(R u100 Z1826 100),Z2410⟩,⟨⟨Z578,Z3180,Z578,Z578⟩,⟨(R (R Z1210 u72 72) u96 96),Z4038,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u70 Z1949 70),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z727 71),Z3375,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1374 u123 123),Z4123,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R (R Z2166 u105 105) u122 122),(R u100 Z2683 100)⟩,⟨⟨Z902,Z3577,Z902,Z902⟩,Z1550,Z2311,Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2820,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z947 u67 67),Z3645,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u1 Z1650 1),Z2343⟩,⟨⟨Z487,(R u57 Z2921 57),Z487,Z487⟩,⟨(R u6 Z1074 6),Z3833,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1847 100),Z2435⟩,⟨⟨(R Z627 u69 69),Z3235,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1257 121),Z4061,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u71 Z1999 71),Z2583⟩,⟨⟨(R u1 Z802 1),Z3434,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1451,Z4146,Z1451,Z1451⟩,(R (R Z2217 u105 105) u123 123),Z2729⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2845,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z975,Z3715,Z975,Z975⟩,(R (R Z1715 u2 2) u36 36),Z2368⟩,⟨⟨(R Z522 u67 67),(R u57 Z2956 57),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1116 7),Z3879,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1881,Z2471⟩,⟨⟨(R u70 Z661 70),Z3278,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1303,Z4080,Z1303,Z1303⟩,(R u100 Z2048 100),Z2618⟩,⟨⟨Z840,Z3498,Z840,Z840⟩,(R Z1480 u125 125),(R u100 Z2254 100),Z2755⟩⟩,⟨⟨⟨Z424,Z2871,Z424,Z424⟩,⟨Z1000,Z3759,Z1000,Z1000⟩,(R (R Z1768 u3 3) u36 36),Z2388⟩,⟨⟨Z557,(R u57 Z3106 57),Z557,Z557⟩,⟨(R u71 Z1155 71),Z4024,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1920 6),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z697 7),Z3325,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1348,(R (R Z4098 u32 32) u96 96),Z1348,Z1348⟩,Z2124,Z2654⟩,⟨⟨Z880,Z3546,Z880,Z880⟩,Z1525,Z2276,Z2782⟩⟩,⟨⟨⟨Z457,Z2897,Z457,Z457⟩,⟨Z1039,Z3792,Z1039,Z1039⟩,(R u100 Z1830 100),Z2414⟩,⟨⟨Z587,Z3184,Z587,Z587⟩,⟨Z1216,Z4042,Z1216,Z1216⟩,Z1958,Z2537⟩,⟨⟨Z735,Z3382,Z735,Z735⟩,⟨Z1383,Z4127,Z1383,Z1383⟩,Z2170,(R u124 Z2688 124)⟩,⟨⟨Z911,Z3591,Z911,Z911⟩,(R Z1558 u32 32),(R Z2326 u125 125),Z2802⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1822003 ok1822003)
