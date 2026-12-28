import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2157809 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1423172670715166748) (lf 16175194343) (lf 141841429446674)) (node (lf 84122774184073) (lf 125908377247941) (lf 3260685) (lf 84122774184073)) (node (lf 89464347826477860678582308) (lf 121510330671253) (lf 3408249) (lf 89464347826477860678582308)) (node (lf 1387139475112755220) (lf 1908841) (lf 1387139475112755220) (lf 1387139475112755220))) (node (node (lf 1679533) (lf 35738356211759) (lf 9445818464107210014896) (lf 1679533)) (node (lf 10805813397) (lf 99135754527527676485877828) (lf 3506473) (lf 10805813397)) (node (lf 4094042157) (lf 66526426865689) (lf 1245208) (lf 4094042157)) (node (lf 35737953558581) (lf 66528037642281) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 46730922074131) (lf 141300197744801) (lf 140754200363192) (lf 46730922074131)) (node (lf 1297071879269613592) (lf 14832738507) (lf 3424585) (lf 1297071879269613592)) (node (lf 4228259887) (lf 14832803997) (lf 1736788) (lf 4228259887)) (node (lf 35737953443865) (lf 128108474212521) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1237015) (lf 55530236715075) (lf 17248952513) (lf 1237015)) (node (lf 98967590600869) (lf 7583965257) (lf 3391845) (lf 98967590600869)) (node (lf 11215908654132681343016) (lf 130307497435301) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136901614280873) (lf 62129722662957) (lf 136901614280873) (lf 136901614280873)))) (node (node (node (lf 40134926082057) (lf 12685058221) (lf 16040911055) (lf 40134926082057)) (node (lf 7969822190145161576596) (lf 1630279) (lf 3244303) (lf 7969822190145161576596)) (node (lf 128104447402149) (lf 990909030104334484) (lf 3506553) (lf 128104447402149)) (node (lf 846776247694688404) (lf 57731273498665) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1695903) (lf 106115691372719) (lf 1859763) (lf 1695903)) (node (lf 14832345237) (lf 128106595147973) (lf 3391797) (lf 14832345237)) (node (lf 11879686315) (lf 66526426767385) (lf 1376296) (lf 11879686315)) (node (lf 35737953558569) (lf 136904835916005) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 46732801155093) (lf 9445602264933595545760) (lf 17248788669) (lf 46732801155093)) (node (lf 105563922088092) (lf 15906513101) (lf 3391829) (lf 105563922088092)) (node (lf 11879702699) (lf 15504023779) (lf 1867876) (lf 11879702699)) (node (lf 106115288719541) (lf 9150666052579048063144) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 10268893331) (lf 55530505183301) (lf 3195139) (lf 10268893331)) (node (lf 56628003282983) (lf 1745107) (lf 3457383) (lf 56628003282983)) (node (lf 1080961229026328744) (lf 1062975421309026468) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136902151184537) (lf 1941733) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 11275534473) (lf 106115557138605) (lf 111225898279995991999184976) (lf 11275534473)) (node (lf 10537361555) (lf 13893181639) (lf 3211543) (lf 10537361555)) (node (lf 6789194545579406164104) (lf 118761350283414) (lf 3416479) (lf 6789194545579406164104)) (node (lf 1396149973103861782) (lf 57731273269289) (lf 1396149973103861782) (lf 1396149973103861782))) (node (node (lf 10134659219) (lf 864796144030826654) (lf 1693423836756508728) (lf 10134659219)) (node (lf 10805829783) (lf 8560262142083443753096) (lf 3178813) (lf 10805829783)) (node (lf 11879686309) (lf 16711885001) (lf 1490998) (lf 11879686309)) (node (lf 66524279136297) (lf 136904835915977) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 117108525670547) (lf 13356277955) (lf 17181671612) (lf 117108525670547)) (node (lf 29140078370853) (lf 8707854109071898132676) (lf 3539285) (lf 29140078370853)) (node (lf 12819226791) (lf 15504007363) (lf 136355548954736) (lf 12819226791)) (node (lf 106115288719529) (lf 15906660523) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 12282159251) (lf 117111478853827) (lf 3482023) (lf 12282159251)) (node (lf 56628540203047) (lf 1728659) (lf 3309935) (lf 56628540203047)) (node (lf 12148170899) (lf 1612349146718330918) (lf 12148170899) (lf 12148170899)) (node (lf 9150449853405433495704) (lf 132507057823949) (lf 9150449853405433495704) (lf 9150449853405433495704)))) (node (node (node (lf 630829) (lf 12953559197) (lf 132507192107185) (lf 630829)) (node (lf 4093878293) (lf 1035941177416278210) (lf 3375401) (lf 4093878293)) (node (lf 1417387) (lf 5973385289) (lf 105563317338136) (lf 1417387)) (node (lf 828762948696850582) (lf 66527500738633) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 12013723795) (lf 96718788228421268288241696) (lf 141303956185305) (lf 12013723795)) (node (lf 35736342732825) (lf 7315529805) (lf 3547567) (lf 35736342732825)) (node (lf 15906218149) (lf 119311307448473) (lf 125357748158536) (lf 15906218149)) (node (lf 66524816023605) (lf 132506789388489) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 117110136316053) (lf 13624729795) (lf 8658034753) (lf 117110136316053)) (node (lf 99517413531813) (lf 16040714443) (lf 3473761) (lf 99517413531813)) (node (lf 62126769446959) (lf 1603340847951945764) (lf 62126769446959) (lf 62126769446959)) (node (lf 136901614297241) (lf 130857723052202) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 84628054252200188107210772) (lf 125908377182403) (lf 3227913) (lf 84628054252200188107210772)) (node (lf 126455515512999) (lf 1531272257522401300) (lf 3457393) (lf 126455515512999)) (node (lf 1482805) (lf 1071984270166999238) (lf 1482805) (lf 1482805)) (node (lf 103366039781530) (lf 15906676941) (lf 103366039781530) (lf 103366039781530))))) (node (node (node (node (lf 1597587) (lf 1423171020843745308) (lf 16175194319) (lf 1597587)) (node (lf 101715094462601) (lf 954875284611965122) (lf 3326221) (lf 101715094462601)) (node (lf 89464347826474012186542088) (lf 990910679573217476) (lf 3424633) (lf 89464347826474012186542088)) (node (lf 846777897163571364) (lf 62129454243941) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 13691617436) (lf 12953575607) (lf 9445818464106941382832) (lf 13691617436)) (node (lf 12684894365) (lf 99135754527523827993837576) (lf 3522857) (lf 12684894365)) (node (lf 7315267629) (lf 8120901705) (lf 100066832859176) (lf 7315267629)) (node (lf 31339772813353) (lf 62129453998121) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 46732801122323) (lf 106115557171377) (lf 140754200232120) (lf 46732801122323)) (node (lf 106113677910169) (lf 15906480331) (lf 3457353) (lf 106113677910169)) (node (lf 7449485359) (lf 121510263619740) (lf 126459138850916) (lf 7449485359)) (node (lf 66524816023593) (lf 136905372803273) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 30238247673875) (lf 46734412128323) (lf 141303889133760) (lf 30238247673875)) (node (lf 125355869667493) (lf 1513271052884082760) (lf 3457381) (lf 125355869667493)) (node (lf 106114751766697) (lf 1062977070778040516) (lf 106114751766697) (lf 106114751766697)) (node (lf 136901614280857) (lf 1639371844329504812) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 145138219417609) (lf 1548469) (lf 16040911023) (lf 145138219417609)) (node (lf 7969822186296669536392) (lf 56629748359235) (lf 3260687) (lf 7969822186296669536392)) (node (lf 101716705222823) (lf 990910679573102740) (lf 3539321) (lf 101716705222823)) (node (lf 846777897163456660) (lf 66528037642343) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 1695919) (lf 106115691372703) (lf 1728691) (lf 1695919)) (node (lf 14832607389) (lf 7969930299079227113608) (lf 3506485) (lf 14832607389)) (node (lf 11611234469) (lf 14564368585) (lf 1474612) (lf 11611234469)) (node (lf 35737953558553) (lf 128108608659625) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 46732801187861) (lf 9445602264933595480224) (lf 15906611389) (lf 46732801187861)) (node (lf 1351717) (lf 14832738501) (lf 3424597) (lf 1351717)) (node (lf 11879702695) (lf 1876195) (lf 131956831289446) (lf 11879702695)) (node (lf 101717107974313) (lf 8855486620552901755048) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 10671562903) (lf 55531042054213) (lf 3219847) (lf 10671562903)) (node (lf 56628540153895) (lf 14295916739) (lf 3195245) (lf 56628540153895)) (node (lf 1080969475564880044) (lf 1062977070777794724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136901614182553) (lf 1941709) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 13423018121) (lf 106115557138589) (lf 111225898279995991999184944) (lf 13423018121)) (node (lf 10671579283) (lf 15503794375) (lf 3490073) (lf 10671579283)) (node (lf 8560081976655523119240) (lf 14497136790) (lf 3383707) (lf 8560081976655523119240)) (node (lf 1396146674501730326) (lf 66528037642341) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10403094675) (lf 1581121) (lf 1693423836756377656) (lf 10403094675)) (node (lf 10671579287) (lf 113263389532354) (lf 3277117) (lf 10671579287)) (node (lf 12685025453) (lf 14564270233) (lf 136352327729216) (lf 12685025453)) (node (lf 66524279136281) (lf 136904835915945) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 117110136283283) (lf 13624713411) (lf 15839494332) (lf 117110136283283)) (node (lf 55528357437477) (lf 14027448523) (lf 3318163) (lf 55528357437477)) (node (lf 16040452263) (lf 1859779) (lf 1966192) (lf 16040452263)) (node (lf 106115288719513) (lf 15235375275) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 819742003801809042) (lf 125907571876035) (lf 3514795) (lf 819742003801809042)) (node (lf 100617059377319) (lf 1744981) (lf 3342703) (lf 100617059377319)) (node (lf 1499315) (lf 1612345848116068390) (lf 1499315) (lf 1499315)) (node (lf 104466222563498) (lf 132507057823917) (lf 104466222563498) (lf 104466222563498)))) (node (node (node (lf 147339658756124) (lf 12685058221) (lf 141303419363561) (lf 147339658756124)) (node (lf 10805813403) (lf 1646665) (lf 3408169) (lf 10805813403)) (node (lf 1433771) (lf 8120901717) (lf 109961363914776) (lf 1433771)) (node (lf 855785096552431766) (lf 66527500738601) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 7748434236364146507923) (lf 96718788228421268019740704) (lf 141303956185273) (lf 7748434236364146507923)) (node (lf 2214830105) (lf 7315497029) (lf 3227973) (lf 2214830105)) (node (lf 15906349229) (lf 136903762026649) (lf 131954818023496) (lf 15906349229)) (node (lf 31339638497305) (lf 132506789388457) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 117110136348821) (lf 15235342531) (lf 8657969217) (lf 117110136348821)) (node (lf 125905692598437) (lf 16040714439) (lf 3490145) (lf 125905692598437)) (node (lf 35737416605737) (lf 13134568226422339960868) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115288703145) (lf 129757540335786) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 84628054252196339615170568) (lf 117111747322053) (lf 3178765) (lf 84628054252196339615170568)) (node (lf 126456052433063) (lf 186922882998292) (lf 3482023) (lf 126456052433063)) (node (lf 11363464596172608667668) (lf 1071984270166999206) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1548349) (lf 15906676909) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1589394) (lf 12953559221) (lf 16175194287) (lf 1589394)) (node (lf 6789122479188201341064) (lf 1026932878649893058) (lf 3162383) (lf 6789122479188201341064)) (node (lf 89464347826477860678582280) (lf 990910679573217428) (lf 3449251) (lf 89464347826477860678582280)) (node (lf 846777897163571348) (lf 66527500755045) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 2211886) (lf 12953575599) (lf 9445818463007429755056) (lf 2211886)) (node (lf 14832378013) (lf 99135754527527676485877768) (lf 3211569) (lf 14832378013)) (node (lf 4094009381) (lf 5973286937) (lf 105564391079976) (lf 4094009381)) (node (lf 31339772813337) (lf 66527500509225) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 29139004497941) (lf 7121298999747529801888) (lf 136904768684216) (lf 29139004497941)) (node (lf 106113677893785) (lf 14027432133) (lf 3539273) (lf 106113677893785)) (node (lf 4228243495) (lf 663585) (lf 131956697071716) (lf 4228243495)) (node (lf 66524816023577) (lf 136905372803241) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 152833727062034) (lf 55530505150531) (lf 3162371) (lf 152833727062034)) (node (lf 1368103) (lf 114912791199944) (lf 3539301) (lf 1368103)) (node (lf 132503030833321) (lf 1062977070778040484) (lf 132503030833321) (lf 132503030833321)) (node (lf 106115288604825) (lf 16175177957) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 145140367032329) (lf 1548461) (lf 1974385) (lf 145140367032329)) (node (lf 7969822190145161576584) (lf 13490512067) (lf 3293455) (lf 7969822190145161576584)) (node (lf 101716705222821) (lf 14497235142) (lf 3187075) (lf 101716705222821)) (node (lf 1499191) (lf 62129454243913) (lf 1499191) (lf 1499191))) (node (node (lf 13825851550) (lf 12819292335) (lf 15168323762) (lf 13825851550)) (node (lf 8117414157133615939732) (lf 8560262138234951729288) (lf 3522869) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 16711885013) (lf 105565330604086) (lf 12684992683)) (node (lf 66524816023607) (lf 136905372803303) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 99516071190675) (lf 1597507) (lf 17181802716) (lf 99516071190675)) (node (lf 55528088969251) (lf 15906480325) (lf 3473749) (lf 55528088969251)) (node (lf 16040468655) (lf 15369789635) (lf 136354877866086) (lf 16040468655)) (node (lf 101717107974297) (lf 9150666052579047833768) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 12282175639) (lf 55531042086981) (lf 3227907) (lf 12282175639)) (node (lf 56628003266595) (lf 14295916691) (lf 3342701) (lf 56628003266595)) (node (lf 12282405043) (lf 1892455) (lf 12282405043) (lf 12282405043)) (node (lf 9150449853405433594024) (lf 1941677) (lf 9150449853405433594024) (lf 9150449853405433594024)))) (node (node (node (lf 13423149193) (lf 12953559221) (lf 111225898279995991730552880) (lf 13423149193)) (node (lf 86871888846994) (lf 15503777987) (lf 3522841) (lf 86871888846994)) (node (lf 8560118005452542083208) (lf 14094483606) (lf 92369177608216) (lf 8560118005452542083208)) (node (lf 101717107957927) (lf 62129454227529) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 14161191059) (lf 35738356260913) (lf 1693419987324829752) (lf 14161191059)) (node (lf 12819095707) (lf 1679437) (lf 3350935) (lf 12819095707)) (node (lf 15906250925) (lf 16711884953) (lf 1572928) (lf 15906250925)) (node (lf 35737953542185) (lf 128108608430249) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 99516339658901) (lf 14161584323) (lf 2105473) (lf 99516339658901)) (node (lf 55528894308389) (lf 16040730831) (lf 3408225) (lf 55528894308389)) (node (lf 16040583343) (lf 1876069) (lf 2031736) (lf 16040583343)) (node (lf 136902151184567) (lf 130857723248842) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1253401) (lf 117111747289283) (lf 3547567) (lf 1253401)) (node (lf 127005875314855) (lf 48933972254741) (lf 3408241) (lf 127005875314855)) (node (lf 12282388627) (lf 13208364209916567142438) (lf 12282388627) (lf 12282388627)) (node (lf 104466222563482) (lf 16175177933) (lf 104466222563482) (lf 104466222563482)))) (node (node (node (lf 1417373) (lf 12685058205) (lf 141303419314385) (lf 1417373)) (node (lf 10537361557) (lf 40136939708425) (lf 3424553) (lf 10537361557)) (node (lf 1417261) (lf 5973385241) (lf 116558433779736) (lf 1417261)) (node (lf 855784546461073558) (lf 57731139051561) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 1220629) (lf 96718788228420168508112928) (lf 141303956054201) (lf 1220629)) (node (lf 4362346525) (lf 14027432139) (lf 3375433) (lf 4362346525)) (node (lf 8707709976289488486564) (lf 136903761928345) (lf 136352864600136) (lf 8707709976289488486564)) (node (lf 66524279119913) (lf 136904835899593) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 810733705035423890) (lf 1613893) (lf 17249018097) (lf 810733705035423890)) (node (lf 125906229469349) (lf 1712209) (lf 3514795) (lf 125906229469349)) (node (lf 62126769446957) (lf 1603338648727093284) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115288703129) (lf 1941613) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 84628054252200188107210760) (lf 125907840344261) (lf 3195149) (lf 84628054252200188107210760)) (node (lf 1384489) (lf 121510330785941) (lf 3252619) (lf 1384489)) (node (lf 1387141674337476644) (lf 1044962122311188646) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 35738221977645) (lf 62129856897071) (lf 35738221977645) (lf 35738221977645))))) (node (node (node (node (lf 1122313) (lf 1581245) (lf 132507192058063) (lf 1122313)) (node (lf 7969714099905612644488) (lf 1026937276964839618) (lf 3211535) (lf 7969714099905612644488)) (node (lf 89464347826477860678565896) (lf 972894631594852500) (lf 3473785) (lf 89464347826477860678565896)) (node (lf 828761849185206420) (lf 57731273498697) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 1433759) (lf 12953575583) (lf 1859795) (lf 1433759)) (node (lf 12684861589) (lf 99135754527527676485861384) (lf 3309873) (lf 12684861589)) (node (lf 7315365933) (lf 8120901657) (lf 136350717116456) (lf 7315365933)) (node (lf 66524279136309) (lf 132506789404901) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 46731190542357) (lf 9445602264933595545776) (lf 17248919773) (lf 46731190542357)) (node (lf 88521290514584) (lf 14832771277) (lf 3178833) (lf 88521290514584)) (node (lf 7449468967) (lf 1585337443484827680) (lf 136354743648356) (lf 7449468967)) (node (lf 66524279021593) (lf 136904835670185) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 100615582834835) (lf 55531042021443) (lf 3187075) (lf 100615582834835)) (node (lf 56627600613411) (lf 131955422773452) (lf 3359079) (lf 56627600613411)) (node (lf 864788446912544936) (lf 1044961022799544484) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 136902151184553) (lf 1974509) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 110512261243017) (lf 1548445) (lf 62129856946257) (lf 110512261243017)) (node (lf 7969822190145161560200) (lf 127007083520195) (lf 3326223) (lf 7969822190145161560200)) (node (lf 128105521160329) (lf 14497235094) (lf 3219847) (lf 128105521160329)) (node (lf 1396149973103861798) (lf 66527500755017) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 1543675923) (lf 12819292319) (lf 1693423836756508760) (lf 1543675923)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 3359031) (lf 10805829787)) (node (lf 15906218155) (lf 14564368537) (lf 136351656640566) (lf 15906218155)) (node (lf 31339772715033) (lf 132506789404841) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 117108257235091) (lf 4765294659) (lf 17181802684) (lf 117108257235091)) (node (lf 55528894275619) (lf 15906611405) (lf 3490133) (lf 55528894275619)) (node (lf 12819226795) (lf 1892579) (lf 1884262) (lf 12819226795)) (node (lf 136901614297269) (lf 9150666052578913616040) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 10671546515) (lf 11953868503918762827842) (lf 3350935) (lf 10671546515)) (node (lf 56628540137507) (lf 1728707) (lf 3285391) (lf 56628540137507)) (node (lf 1482931) (lf 1612349146718330950) (lf 1482931) (lf 1482931)) (node (lf 9150418326558640242840) (lf 16175177957) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 368669) (lf 12953559213) (lf 111225898279994892218925104) (lf 368669)) (node (lf 1286173) (lf 15503843527) (lf 3277089) (lf 1286173)) (node (lf 8560118009301034107016) (lf 1777753) (lf 100065759117336) (lf 8560118009301034107016)) (node (lf 855785096552530070) (lf 62129454227497) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 10403111059) (lf 96718788228421268288241712) (lf 13872528070709319761976) (lf 10403111059)) (node (lf 12819095703) (lf 5436448837) (lf 3522881) (lf 12819095703)) (node (lf 12684992677) (lf 136903762026697) (lf 116561655005256) (lf 12684992677)) (node (lf 35737953542169) (lf 136905372803301) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 117108525703317) (lf 15235326147) (lf 8658034801) (lf 117108525703317)) (node (lf 55528894341157) (lf 13893198023) (lf 3440993) (lf 55528894341157)) (node (lf 35737416622121) (lf 1603340847951945796) (lf 35737416622121) (lf 35737416622121)) (node (lf 136901614297257) (lf 130857723248810) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13745439023113) (lf 125907840311491) (lf 3178761) (lf 13745439023113)) (node (lf 100067236446375) (lf 186922882998340) (lf 3441009) (lf 100067236446375)) (node (lf 1466515) (lf 131407143297191) (lf 1466515) (lf 1466515)) (node (lf 104466222497946) (lf 16175177901) (lf 104466222497946) (lf 104466222497946)))) (node (node (node (lf 1679517) (lf 1564735) (lf 9445818464107210014928) (lf 1679517)) (node (lf 14832345243) (lf 44535120453641) (lf 3457321) (lf 14832345243)) (node (lf 3288703013) (lf 66526426865737) (lf 136349643374616) (lf 3288703013)) (node (lf 1515577) (lf 66528037642313) (lf 1515577) (lf 1515577))) (node (node (lf 29138736029715) (lf 141300197744825) (lf 140754200363224) (lf 29138736029715)) (node (lf 4362346521) (lf 13758980293) (lf 3408201) (lf 4362346521)) (node (lf 3288719399) (lf 14832804045) (lf 1638472) (lf 3288719399)) (node (lf 66524279119897) (lf 136904835899561) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 954848893111279762) (lf 46734143692867) (lf 17249018049) (lf 954848893111279762)) (node (lf 125906229502117) (lf 7583965261) (lf 3375461) (lf 125906229502117)) (node (lf 62126769446953) (lf 125909316706469) (lf 62126769446953) (lf 62126769446953)) (node (lf 101716973658265) (lf 62129722662989) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 84628054252200188107194376) (lf 125908377215173) (lf 3244301) (lf 84628054252200188107194376)) (node (lf 26940786663461) (lf 121510599237781) (lf 3375481) (lf 26940786663461)) (node (lf 1387141674337476628) (lf 1071983720075411622) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 35738221977629) (lf 201218144985134) (lf 35738221977629) (lf 35738221977629))))))
set_option maxRecDepth 524288 in
private def p2157809 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x81c0f9419b86660c3a079c0f30452066a333c0d703fa05f208dc11b07ad0e6e1cd80d5096f12dc218466580d60322239c0d508e60602331c3350cc307ac221465f81aa138a31ac3c70889033e31a80d7019e012c13682670ad9197610d821d0045196e23385408cb303741b2456b819e15aa059c0b300e506460c881450325195e1cd843085b70b6c2d7465580620172154c2a904a20a122cfc3f90b3d194e0e080bf0475194623c847e8c5b032c316464f84fe1936174832b0605192e19783048c930d941b483bd0505191e13f8306896b0cf425a455b8662156a322c1fb02fd0f961f28362892f0da4240c0e107b503060608481092d190e04e803300b919061f484528c7f0fa41b4463d85d20c1a31dc38906b918e619384dc8c6f09fc1b5463580860bea2edc04700fd12ae13585ba88e712ac239831d0bb518ce1a5836484c71214244800104c611ea318c49b0201185619a86148c5f050c0a3810084c7098c17b462d84ba0da21adc26b06b516460f485908c57012c0bf462980120a9a313c3df05be1042312c565089d164619a844289db01242c88467863a119a00dc3e3003613b2311c32d087d178e27085a706ba178c0c0462185d20cbc30fc06d061d039e07480e70ac1187603681968b8b0fa42e2861b8bfa11322e2c3fb0696113c09b812d06d20f5c1ed827905b2171230cc0ab0685185e0af85d88c2b0764221461384320d0419f8565042e113a10cc44d08a208642b2461184da0bda307c2df090d183602d82130309182e2a4839b0a51175e294854f0bae14c2304c2eb0ba30d4c21645a38b460c8c193851a8b47147c192853c8a1f0c1c054830289fb05c4176842c89d705c427544ef874210c2275c05309a7061c0c2813701c512e619b84b587621112070c12b01c112560698358891b088c2d1401b896a006a012c4d300491206277848088db13bc236400189fa000223cc4fd08f1122e28784ea890712e424a4025891a0092240c48b0049006e241801a88ff11fc00d446d8902006a000c46d00010e1e1c385d0864306fc19045a182de1682289c3890a25180622f8600891f076c2474607877e1112046c00f01190a5e14b837e8c0b0f9c227460388420b5421244a5823207ca242c485004911a6234800088d7058400d846b094912ee27e84ba8c03081c22740ef81de0dc2247c0dd091d17fe146830c813702bc04d80c688ef0efc22043f3804a121423b43f187e60fc22bcc4330af205f22fec341067e008a2fdc3850862140c1b9451185920b92264c51109920bda2fcc3190bb517de1db836a8a1b0ba41968304895b05fc25684b909a20bea242c50d0909138e17b84e306b914160af84168997141426545f582e610b2260c505098117a619585e889f705b421644f989f613e2150c2e1054117ce0b7842c8be30e7c18f85bb885e16ec17b45ef85d20c322f6c3ab06c5122624480248bd70e9c1b144dd837e10ca26dc4dd09b517a6174855a8bcf0f7422745e3807a178a2f2c0530311178e12e83068a2703541ac44af8a2612ba2dcc3350b71178618d842e8bbf01240c04321864201242e984348bbb174c219410582be04122edc26b05ed16fe2df8358896f15ec1ac447588ea12da2ecc45b05c2105a2ebc0eb06e511a62878468890f121c01245d5824a047c11e447b88f6006a233c04905f5119623384648ba7142423982fa8ba309ac1ab84e305ed173e23085cd042e166e1fa859a8b9b114422785cb86820fda2e4c03900e5085e10c82168b8f0b2416283628b8b15f41594407852e101a1cec53f073a15222e1c32d0a8116de10a8184895316dc25445c188b210ca2dfc57b085d130e27d84c2880f101c1bc45bd8b2a10c22ddc58d0a0116e60f184428b6f144424d45138a26137a2dac15f020d16ce1a5842c8b6303741dd834b07ca0d92247c16f040a060a237c02508de123a2d7c251053116b60e7844487e30fc401141038206128e23a84a283ab0754221449d8a0a12722d5c27f06c50fde1fa83f6893f088c24f45a985260de2258c4b10401169e28884a889c3144427043f787ee008a2d2c5090927137424945a382e6081c0fa45a1841607d224fc173032d11c6238849e8b3f0fec011459d8766079c220459b867e11322ccc331087d162608184350b12127a2cbc4750959085e10b80228b2b1404267c51109520602239c473099d164e22f844289c7138c27d84cc8b23060426784dd0955163e25f858d8a2213222c5c1e10889140e27384fe89ef140c28284f68b1313ec2834585852616122c3c3e9089d1616174832b062115e62bc84a88b0705b40e7819889cf144c273457d858215f22c0c2e9065a0c3a2bfc36706ca0b341f9802282ab0b6c0aa802c893306841c1815f01d603541b8810109ce144c24c457d858611322bdc4e10af3144428044e989f613a22bbc0ef01e215862b080008aeb03ac0c74573869e10b22b8c36906c60efc070456b8002035c2b5456f841e1592243c48708fb006c235c46b08f9119623280008adb00042b5c01b08ca143423d45698a2612ba2b3c39306b115961f683eb0045158e0b7820503e9158601284690a1e121a2afc4870049157603683108ab70a4c186455981ea0df22abc2950619153629685238386148a2a5c54b0a8e15341c185508a97152c2a1838b0a89152e1c283930a95) (ReplayFast.packedGroup 6 0x7ac30341a5834a177a20fc3310c6902be22f80af0431053e0a781f882cf109420f814d02cd146e22e868487e30fc429b831d0a350fc618c83250a390b9e1f88362858b0abc15682c505cd19460f186028a230f1c24fc1eb0c0503ee1df81e101f50a1e1568257050d0dae06d836a88b3036c1b2438d8a521ac4290423b871a19420acc22102b208ea225c6ed08f90456379817c81f7037408b8115029603ea1f2c34b07c9108e1f485488843108c28884208827012c17d42b988b20ae2194c00f0825091e1948246815f02bc300419d83be127a0bac1750339039e1c480e688270ce433943a58706104a123c3a5048d02be22580ae8cfb00843734435865210d224fc2e90d7110ae18e849e83eb10ac0fa42d385d20b4a338c1c90d9511ee1298670827704ec33e446588fa11ec2af80ed08c918ce0f286ae87fb0fa431940ed87fa03b41b84603866a1112172c4250c060b92307c60f068d1bf61a683628df700cc04e805e8df30b3c16384248def09ac29f44d3839e05b4269842d01f20d4c36f46f380961bca034c0690009104e27484f907fa0dc409f84128deb0ff42af46f38086102a15ec2bd05ce0b541ea40a38142028c0c241f58bfe05c20a7c14f03e91a4e34985008de3082406c816f0305137e32e8452883b107415542b98a12136c28084e1017e0c9c15c8347056e137a377c12b01c51bb605e83468dd70c9c03f41978452065a28ac1c3038a1452033c0670009021600a80848dcf1b3c0b7812b0dcd04b609683da8dd3155422c85348dcf19740f9454d8a9a06b40d8852481d31524294852b01d214c2269c16d039e134a372c1890306078c02f46e38ab210b2370c0370009105602b830483db14ac0dc8534824710540918410810b07b404246df806200120f8c1f109a519ce339808b03ca032236ec0d903051b6e08c83da8db310b436bc17700091b3e0b786ce8dab154c22d853482e305c400246d3815202ac0c446c782da1b1a0eac45f03a91b4622f85908d9f19740c445e58aaa069c21842bf82e21792141c2bf04a60a0a0d3c531034e14aa366c1df03091b2e0b685b68d93154c22b85548d1f14a434785348d8f0844362c1c903051b0e0b1813c8d83114c226820708c5140e1c283710a0610c235fc3b90b55170618d85c0886b06fc1c784348d7b109c187466d82de19b235dc2f100de0c52343c2e9065e1a1a35cc32f0bb6016418282cb0bfa197406c818a801702f405f800a8bb7016431545a586920eac1bd455982ea0012169c32b05a514b6183850f00b90dfe1a4855884570a541bf40b98172176a114c22b045200b221bc0410ad9092e178824985de0012123c1c7001210dc2d2807a826b0bbc18a40af859e117c09a824b014a008c09781f703e602bc0bb8094826b0b3c09a80230cee05241f381688427079c123824902c602940114211842608440114517865a17ba252c20d094906ce0d98519035a145a0d9c1c5036614b21fac5cd07ea1ade227844d067e1972329c45b0ca51ad622f86128ca7057c32943f587ea1972359c1f9016a0252107c20f041a008a31ec451089a083c2cf4237824e08da092c1250c7915ae0fc81f3016a15aa26fc38506ad0f661f383d88963016405180a50cf210ac1824367827206220c3c0dd0cb20d9c166818686bb15941eb4235861a0c541998072824300c403940e9834603ac1c480d506ba137c27284e70ad2128c2cb818f01d204040be8181024208d404c84850961054e0a980f687db087435a83dd07d20f9c225856507da02a40b786b30312067c06584950a9215542a984b788ae0e4c25b46b58416113a10ec21d08991ace105862508a202a40c2469985ae1a620cec07103390b4e148830c85430e54135831905410af616982bd05cd127e02481b7093d0a1e15682af058a0a1a358c0d509d91abe00781168d5b054c0164473837611ca355c09d00450e6e0de839a81a306d406840f383a203ca14cc2d7053102ce01b80b2834306840be46a985d210b2353c0090382041a352c06d01f11a8e191842e8d4301240d2817e8d3f143434ec0310b0111b61058452840711b4101469b8636177234cc25905651a5e185830505d60a1234ac00300b91a4e2d3817a8d23048c093823c85730ae41a3468f8386195a14cc259053116d61d18009038216d22acc3ab0ab1095612a842c8d1b096c14c4237824608da345c42f0af715ec1ae468984ae0a12343c05906091a161e281d708811a06105816f03e503e60cc80f9032d061e0c38183014e1a02341c16f0cba060a340c13b004519fe174832d060519f616780ab004508762b2821d08a119ee147837c8cf301640c246778156027c0fb40cf819e0bea33ac2cd050919ce19c80868ce30afc159462f81520d0c18082ff055515ae04f8094892b06140c481e101c5102e13682670ad5039e2b6840b01d2039a205c359092a102a073c0e70abe0404091847c81d303a431783708adb034c205c0cd0ad9046e1a7840b02350aee15d820082b7056c0698100899f0354267466f84c20d7224fc0bf00f10dde1bb831482a3074c036849e81f3054407c463f869618fa171c2e3068d19b610581888cd7057c328c2e1082903460fe80d102f918f608f82368c570cbc31e400b8ca2002a0ffc1ff0c5512ce1d9844488e701242394201840211b623684b28cd3)) (q (ReplayFast.packedGroup 6 0xf7c00540b583f207cc05a8230813f027c2a0410988b6044a04fc0c70062066429586630a42119c2c684d509a2165c2418535021214fc2908013085601840e7851b0a62069435080cb03f6113c1fb80a9013e042a0e7c5350daa154c089c2e102f9042e1ee81090a7e0f141f784410a920e1c2a781cf080e044c085842104960dda089c11308320dea0e7c427085200ec29b419982120c5c33083f082130f1c2cc40c78a82117c2ce81e70a9e107c08484770a9102be10382190c02117c05783eb0425014602880048147028c063415585da0bac00240ad816202b20a7c22703e50536113802c827f076c30682110ae104ee174830882730ebc200834f07ce0f541bc8259025f0014096c177049610b2084c53f06320e1c07ac3dd0c0102de0e6861c80bf072c37885fd08d90136104812d01ea0dfc0aa80b703320a542ac403787321a8a01ac3c10b5500c609f8037006100ae0158230806304fc097844302760db402f845f009a05bc10581390df600d4018814f085a042411880290d760c3c198868c8213082c221845d00be04ec09f8139006a00c40b7836d039e160c26981830212162c20f80cb062e15242e1814d0a76138a09fc16f00be0bc42d9413b82de017c178842d069e153a09cc16f04161254010801d068604fa01bc05f05e205bc10582bf065a017437781f9006e0c3a097c05f02de082c2d080330cfa125202fc04d02de082c02f846d025e04e40c286fb03f20f44124413983c604bc02f846d02de082c0f081390dca007c00e813b0493092421641398272038a0f1c05f07d211b2097c05f08da110c105812f0b3e0fe402d853d0cda10f41b0830a825f04bc02f846d02de082c0f1825504b6008c02d849484b7110c02682cd05920d64008836b08760ac212ac46d0aca0fac02d869683c7110c105843d062104be02f846d003a04bc1ae405f888601340b7820b088e15ac02f85fd0256062400282fd085a096c28b405f8a4604ac002805f0152078c0c2834d087609541b1405f800a017c0118185092a0b2c21d86fc8887082c22882d502de18940f1c01d01521252026c16f0416078c0c2804d08850d760b7820b06b9110e002824b0ba10dae0b7820b0306061427586ef00b60d76359868086b3082c0f0831187d614f216ac20b0b0d0806353862d0c5105f605f8325068d049e0c0817d0132049c10042bb8af20d6434581810132049c15d42c587d20d2c24b42af8aca114a154c0d50bc50a9e00e811906b909d62308604830f0b1416a82ae82eb06b42e0408f82da061a023c04705f5022e19681e3054e0164045808f08be19920a9c15306f904ee214865d0d9e1aac1e881f8825b0dfc14a80f502ea0012090c2cb03121b4c180834280e700f402c82fb0a8101be09d80ab06a60da41658253025a008a02ec32d05d201cc24f858b00de17a4090805d067e09d41a8868905520c1a13ac2e9085a0cb417485170b020a5401c82850a5901760908073093e0cb403785e90b1619fc28685ef04a20a1400f869f00b90486039831100de09d41a4827902421434154c6df0b0104862fe844708b101be1968073088a075c24f806f04ea09fc2c082a90a1a16bc09042a98bfa036c1fe427580e60c4433f85fd088e0daa037c32d00e6162c24f82e90afe1604039849f065a162c22281d7062209d416980b304e2001434f806f007200b4224814e84eb0cb42de407386220efc1e383b300e60aa42fe867f0a1a015c027802304ea0012154c32d05d20c3401082990552158433f84470db6096c002407380e619fc2fe832d096a1692039c3b3078e0efc2c08073065a0ba42c0807108860c322b8c6dd0045110e128800486230cb41888623088615c41df83b303c2075c2dec5a50b0201ce19682e900e616be01485af0a2d01ce0908073060a000c19f82848b4b0ba42bfc3070d3a14b22b0c33b05da177a18ec541063a0a6c29d84cb05ed0a2e14585608aa304ec35b45438ba610ba167c2cf068508d61778234896306fc01f8180854f016c0f1833b0962023a005c4cd0b1a130c26a82a700160d1a150c5410a76150c150454785ee1502150c529029a14fc2a4855308b60b8417b85f1099a155426182a10c520a2429083350a8b092c18645438a7e0c7618c854083ff07840eb853103d6079c0cf843f02b3115429585350a42150405f8467063a13b4268858d08ba165c23a84d50aa607fc0ac85d50c1d14f60b781850d06016c09c802281030204189453b8a821bdc2a441ab8356147a292c3ab0cb1146629281c70a31148e36986e485f3097417c419b80d6066a08ac58d0b4e045417b420981ea1692064c0c90aa215141cc853a81930824064853c846b000c11a42098726082211ac28d046913c627883fe8a0715fc06d802289bf06b429144878732150a046c1e501190d9e1b48381019616f211dc349085904fe26f865d06cd048e17081230476140c313813f090d14e61c2838f0a7108261cf853881930e542a340a582de1b3c104812b03f1028606480a1014a0c122efc04f060d15c619d8660896b07843784311866e0f1c21f428783c612d2041c349084e0a4c1988287062211140418010829b154c2a483950a7d052e0a6814b06f5086622f82188a6f0d4400244738a8214fc29585290a4211cc2a4451d869604642cf83da858700841618570884b) (q (ReplayFast.packedGroup 6 0x1f421680830dae0a3c0a940838dc6065433d407d82aa00be1a780310a5614a400a8535036a00241d8854901aa0a4c19885a906fa102408681130d59005600481090a5200c429585210376152406a86b5021900260048335005e1504174861f002901be22a8591007302ac36a40158a620054004802f0a82022c29582e9066a14fc29480ab0da2154c29a83a302be01bc2a7807b0072152203dc0eb034603540ad863080df0d3c17486d9052a145a030c34f0db100be0048335005e00c401cc08f0752027a017c2f30a7e0c6429d82f70156154c00486d10a6a14fc2a4815d05e614ec29483a30daa0c64266858d09f2135406e812d07be07842a7865f0105002629f85290a420c940308541001202ac22f855300de0e8c17085490a7617e42c786288013018429480ab0a4214d40e080bf0a8214fc00483250aa60e8c17080390a9214ec31484bf098a13842c68483094611d409180b900fa01fc08285b50ca600bc0a280cd04c5018628b807b065a14a429f852100120c9414480fb04ba040c2a785810722018415184c5090601f40ea853480fb02fc0e0807c820701ec07d825105d2040a07dc07b05d203ec14a81038ab215ca07dc32d00f608442d280fb01560f2a07dc32d0cfe0ba410c830680f70ba419685210a7e14a429881af00f6145c14481770a9e03ac07d83070a1e16940b48103076e0b9a081c5290a9e0e4400483250aa60b841f482a506d21314065810282ef01ec1aa817681f701ec13c80fa80f7145c13b8529073a148429881af0a7e002403d833f0cfd01ee14482e9065a14fc290832504ba0b2c151850d098a00f4241807a84ef145c294839d0a4214c40d782e9065a14fc0048325051202ac2a982e1054a12f426284e70906175c14a8285060e00f403dc07b00c20c3a0bbc549075205da135c3d707b60b64159422d83e608bc116802c84b700140c2425986760284027808684ab05cc35241cf839e14fa124c3550c160e1409c854e823f104420b811f028611aa06fc5fd04360d042fe859f01be08640c4842902e2090e13c8368843317f406f83410b3e0c0412141e98b8a05bc0f485fd088e037c10c8189048705a41b441e982de0554236859f07f2016c36781e9085908c6199830c828f0dcc0a3836e843b073433c4211865a11142d681d90b49082629c8486832f05b40cb41e1881e112c37a4169869a0012097c12f0aa20872084c33d0211057618c839504d60f840ae84c909ea1762091c39507c2034c1ad40b78666187a04ac3850245014e0b680b6800b014c002409181220012049c093000901c60388004809f013c002403380660012001c0030129059e27e8609000902a605485fd00a604ac1ae40f9885203e2037c3ed00dd022e04585b882b7068c1c482a881a306d406884a902b50526097820d0ade186a097c45106821892096c5350a52185c29f411380d60c4a086c54109da148201cc013011e0ea401c803100de10e404fc54507d20d2c14c82c505b60f5201cc32d05d216cc01c80310b4900e613c858100720012047c013011e027c07dc2e90dae16ca04fc34b07d20d8c1fe828300621202047c34b07d20d8c1fe827904ee094c0188210802701741df849f013e04341a680fb0026023c1f483fd06c609dc129821081f70bbc19885fe811f0efc07d81e1011d04361a5812e813f0d240968005006201741df809f05de156c1a4820907d209dc2e382c305a102ae089854101560f0c29f803105e602ac1e183c5021a11740a4861508e5052605583ad0a9e04342a480ab078a09ac08680e88227117408985cc807700ec0024133871a14aa055c3e708ba113422780ab087e059c01181330291059e22e844100421be419f82c70486027c0b3410d88ba0edc1f781690882113422780ab0266090c01182cb058e17dc086816682d30fbc22e83b7087e113437c814985ca0cdc118409d82de082c33681f9006602741ae412982e609140a4812903e505260b98169029207ca0a9c15306f108ee36d82a705b211ea100c451059e113a037c20100dd08c62268619089d089e1a485ea84330484229406f86960fa42c3844d0156008c09b806f0c91084e108834b041e0acc32082d9013e03841eb421186960f6c070820f013e1902104c34f07520ff41f48031041e0d8c2298283013e1202100c3eb089a15f416582c483d30d7c18441778a920d2c17485b302ee001413c842306c5078e20184050059075e0da84ce836f092c11d402b805200aa0ccc5490a9e14c429481a30a2612bc2ba418782de07e20b5c42702b30f5c16c83da8297102414b411782be0e5c0804113841e11742cd410983d2164a06ec40d0a6a1b5433540838a560bcc20680dd0a7e042c1d8828706620a4c0088083030e0de206ec52b05e6103429a829b01ba19441d983a90541037618c82e105360bcc20686d50a6a004c290810909ae135426c849d098213e406e853b099103762958535081a0ea41a481130a5214940f080dd07f6045c0a5816a8227057c1d1850507ba0802085c10b00ba1502085c3c705e6107c19881fe813f00c42958541013e11740638031021614d42a98521036e119c0ac858d0a6213540eb8109083e14fa085c541013e117422a80c701fa07ac28883350c06181c25983810a9214d42a9853f0a9e14ec2fc831905c2138c1c380d70017) (ReplayFast.packedGroup 6 0x1ea055c45507e902a628a8518807303c4110818e8033115c00c862707be0b7c01c8347028602fc0b08025094d027612580b6812f0e1411b81250b7d020604080958c261ad42e7816f012a1b042fe8119094a027411f80a90b6d02560b7861307d215941f5860d00b604fc11f866d0dde1a02040c0ab012e1ad42e7852b0a4202041ee83e90001020635a85550a9e14fc21a850909b6141c26184f9037e173c2a982e10c26115404086c10bfa0cfc1a3811d023202ec06483cd0a52031c314854904d2025423e86f4819304742aa854f086a141c27485010b4e13842a9807d0196036c2588549000219bc1ef84648157173c01740978d6a173c01785a281031ad42e78381018e0322017c2e90c260cbc04b8081005e02ac2fe833f0db61a642f740818c260ba419780970d6a1b0410385fd067e046404086d7009e01a40f98241047e0222040c32f04e20a341a9862b057a020415540ab8c260ba404b86b50d8100be1a58353009e02ac01740c786960fa41fe8363050209e410b826b0c8204ac2fe40b98d2610c203dc27f00f61afa05ac1bd01aa165432b40678692019a03ec2170d8501561e0864f00aa167c03e40af85d2192a033c34d00ce03e2055c689067e0c12053c16d0439027e0b681cb0db9025e22384150ac9023e1dc8636811709ec326400180021522041c24b0666066c11a8069061d00ce22b803280fb18dc06d85fc80f7109c039c34d005d00a61c083630a95009e0138029045a02d2037c20704e90176125829304610156195827f02aa143a00bc57d041d004e0b682150d89004612483930aa5002e18d85408013002c02e8008801702ac2a98011001203f42a0801303d6005c2a784250a920e0c085859300de14fc29d853506320b842fc838702ba002a00bc009002607ac00884b2802714840098011001207fc22240138156004400483bf078e14fc18e84d7039e079c2c94011865a00240858011018e0022008c3170022135c2658009002614ec2a34011866a148405581ce801f1b8418a400d84e21a5418340018aaa1b242a98393085e14042c684e106aa00c42b3835701960974000801705ba0b8429f800d0a56085402a80110656003a008c5550d92154c1c9842f006214042c6821500aa14840238540801f07d40c181db00220aac1588293079100360658555072610bc280858d01aa033c29481790a7e025c12e8393085e1424249850709d21504174832b0c9a0c1c2fe833f007a058c00785210caa02ec0df858500fe153c00683a507e5003e045800f051218ba00bc5550aa60e4c217850709f2104401c8143002e140427085670196142426d858d04660d1c05d8521004a129c0b0839b0a56085402ac1dd00e6062a000c5530aaa1b241c9842f0a0213842b380cb06ae142426d84ff0ad2141c27c80310466015400c82b504ca0adc31383470072050c0608489004a129c0b0839b019a071c07f852b00021b1c2988063032501562aa855307261b24217850109c20d5c2b380cb0a0e13e42c680310466015406a80d70a52047c23f82e108f2003403d80cf0a8101ee170853f08fe12ec12e8393085e141c27482f304de093c03e803d00f61484045833902c617f4041408b83ca003c3198111076a03941b9854e80f70e4c2178509092606fc03d407d85d20cac183407b868a01fa02ac5530aaa1b241c9842f0a0213842b380cb06ae141c27480310a56085402a807d00f60934130824f02e214fc0c181db0bd2175a03dc0cb042a01f429882f3072610bc27f85690a0e13e403d819f03b60774294852101a615b423f80630976064c13780ff05c200e203dc0cb042a01f429882f3072608cc0c5803d00b201ec290847f097609bc170811f0ada018c123407d82da1b1203dc2150196047406985fd0a52076c0c5805b055d015601885530aaa1b241c9842f0a0213841ab854104ce14ac2b382150a8201541c9854280ab032c01e818b03b6077429484370a4100e621784f7082d00ce1cf86a2806315542a980310a920e4c36484630292150418d85bb0bc214042c6803305f60fb429581150de607ec2f384b6806714d40cf81ed038a05bc10581850a42015410040318d92118c2aa863d0b8a161c16a854103f6083c29581ed06360b2c31f80cb0af100be0278306802b04dc0538022801300c40048015077a0d2c019836506c609cc13e802f042500ce1f48014805f0d2c1de83e90b55005605580150a6a002401c83370a9200bc2a78529071200c429580d50aa6057c03e84e50a2618ec1ee825d006614c40aa807a806700cc041c155060500ce2fe820d02e60464304822d03f205ac019830680fb14a42a480310a5600bc2a780390012005429a855302be06d41c480d50946165c23a8117020e03ac0038531029205cc304807d0bfa11242238119094a08b40fc821f045e05ac370865304b2148203ec33700fa07ec107817b04f600f4185407d82e61824157815500a20c1201cc08b007214a42a480310a560354004807d021a0cf4041408b805e15042a4854f0a5200c429580090156154c03e8133067a020c29a808b03b20952045c52902be15241c4852b01aa14c407480eb093209b408080d10936128427081d709b6144c17a81e0810700bc018852b03aa02bc07a821f033101f60da81bb0a6a0424290402f80120ec41a7802f0972)))) (q (q (ReplayFast.packedGroup 6 0x97431f822707ca032c2a78381077203ac29f858902020a740ab805706e900360188003001a0174081840d01f614d42a08549001614ac01b869b002214040258043021a16ec20581fd04da006c2df400d80ba00c40b7820b081a03ec00185350a821524298800b002206b40ba85bb0bba01cc05b85090a1609b401e854f09b611d43368185001a032c03e801b012e1a4401580bf0dde077c290400f8836161a006c0bd01320b8c11e8239098e0504242400782f2001c10f8097040608e2004c3e907ae0f5407082830c7d001e0b780530229000e00184550291000e001805c800b0d2c1f4845303f6083c1408309007a02e2001c535000a00c41f78003000e1afc03d808f0852033c045805501c20052003c00700621034004800303da0014174800d0a0e13fc28484e90ad2124c29f854f00760c8c1c780bf069617d42988039001e009427880ee801f00fc0318078801b0fbc219843101ba0e0408e8621009e0212004c031000a0e9c1f7811d0dae06da003c0030a5500161748005000600c4045832b0076083c03a80090bfa0d0400686d70232001c01381e280130014045820f06561934182802304e20142003c11901160a9c1ec835305a60aca002c2e9000614ac02e80ff00761524018853f064e13741cc840d0a0e13a41f3800501b601c42a7831505120dbc0a38056800b0174193853f0a6a137427f85690a02169c018840d0a9214c406980070a9e00e415c832709ba140427080750abe122c23e83e3008a001403f400788020d3c09c811b01c9001608280ba800702ac105800500b2029c09780690bfa0d0419f80030169001600281550152003a002c06901be0cfc2fe800900d204bc00282ff060200f406f800f00ba007c05a828d0a92004402f8007083a0ab202fc4310a12124c29a8521017e1baa015c21f0d01008e01883f708a5003e02f85fd025e0cfc1a080b5001e0164053800382de129408c80a5004e00ac00182b30045003e097805f016a17f40aa8093015a05b40c48167025605b40138109001e008a056c05f015a024e0aa800506a613ec02f8005049a0bfc01e80df00ba007c049807e815b037c19f80090bf9024e2f78295000901fe06e84330a12124c26d853f0a6a152429085310a9e02fc0be807900fe018c14f85770bf500260b786cf01b2002202fc6410d0e024c02f835302da1aa202fc2af00b61904049813b06a60944354805f026901a622983e700d102a60b6832b0c12035a049c453055e19d402d813a80d302d4097405f816602b42e4402383c60f6200fc093019a02a4011833f003e01a4105805f02421142066c11300d1027e29a81c30a51008e049806902da067c32e80a7030a060c02d802301b202a2049c06902260334034816d033e024c0e080d1013e048c32e802300b60612091c01f041601a406680930382034404f85fd055d04861fb80b4813f086c04f406980d2067405040ab81561b52050c0a10a9a033208bc0f1022e0a042fe821708a502e61b183690702032c05c40c388520d4c12d406b818601aa078c3490bd903be077837106de03c4145408d8bc20c6c2e9406b80d60ccc046411f837a14a208ec34d04f20d8a08bc3490756116208ac20b0d02168437d81850312072c377411382e6082c10e40a189be02840d480d08217088c0854111865607d200ec01d0a39043e1a8829502a5043608a84ac8217074c094400d85d60032039c31f00e501f61c285be8043008403e4027829e009a052c021014904260b9822c820f0d3c0a540cf85d2033a045c33f0115041614d82088023004402e4103834e017207fc1ed00b9002600481f080630024018400180120002014c009005103ee00486e881f300242f240f580121b22074c0090d81037600485a281a3002429340cd801214ca05ac00908c502be00481ee8143002429740938012147a044c0090799021e00483ce80e70e642554069801206cc29781ab0a65015e1ff846f09e500ee290803b0c4214c201dc00901ea154c2e786e90a6a148402e81ad00e61524043852b006e14042d3803b007a015c05a818102fe0fdc29480cb03f6114c06885fc807703d42a98521015e172c01d403780121ba402e8431070a00dc2a7403b8a4202bc2fe862b01ba148405785fd0c5600ec12b823a80771484057862b04ba0d0419f80f50aa6021c039818d05d201a4142803b0b0a024c2a7832901d1021e00480730a92173c374805d02de1a1c2ed820b019a0974090860b0d1e032c2bd407380e6082c0f44073801201741f7807b0a7e0c8c2e78535035a0634374832f05d214ac21985010b4e021401e864500e5021600483ef00f6173c19782e9015e18ac19f834104f21b5c03486bd0076024c0508089010e0214087850281eb0024290840d01e901ce01e80570b3e114c180807306ce0d8a07ac02f0061039636c80f70455038e0a484490bfa04640fb40dd88521b5c12986da80e305cc304807081b705cc2b940d780e20c3a02ec0090aa900de2198037064e14fc02e852081a3083408c80d081a706e433340d182ca04f2067c32b0c8d00b6148802c819b016436640c9869a090a063c20502de06240c281db01c5003e1a983d305ae003c0c340b7849602da058c2250299028e0e4816d0452091405180b1032d0056321801503f102ee1308356816f0d3c2f9407b8672) (ReplayFast.packedGroup 5 0x81c1d08001001a150400584670b76148412e81d300ce042c1b480c50b3d0036003800502e6005c07080230001001e2a980030a56000400280070a9e0e2c006853f0036150419080150a4100362a980030a56000400280330a02163400681510a410036233801b0a81001e0e8804c800b040c000855301ea000c1f4834b000e14a427780e90a021634002854100160bdc12e863f058a03841608159068602c433b4005801a0012003c00500ea00041a583e90a5614c408180f5000608cc00d8541001610cc28484db09fe15a428384e90a0216342a984130d360bdc021825d01e20d8c2a78029078214fc170825f068e001c07680c0800b00041a583e9020614c429580f50006148419386390a0216342d3801f0a82006c05782e9040e00142fe833f023200740ac80b10566038c064809b02620912000c5530a920e4c07a80210a82178428085a709c2002c295800304660004294811f003100062a98549072603d401085410bc214042c68003000200442fc80150a7d0086001802f002314ac07a85210c7214042c6865b00020044001401981aa0aea000c5490002154c1c9852b01ea03e428085a70b1a13840818003046600342a0800b0826023402185bb08160aea006c02f0005000629085530a920e4c29580f501f2142426d850709f214042d3858d020614c4233854105d200042948019065600340ad854e80330ba400180870102043c0304001864e154c2a4839301fa006400083dd000608cc103812708a6032c2fe81190041008e1f480030c7e032413f8559010205542b9401f8092069406582f90c7d006e1a583e9000600d408b8080802f000c1118668802b01b400a806b01e600b200ac33304961572008c48d0c8605cc001848d0446081c25281550bfa036c1578309010209c4048400f800605bc2b184a50df6031a006c55700c10026001808b022204fa003c4690922157c032819080070174001800b000e07b4006803107ce03ec00184330a0216342a082f704ba003c1a583630c7e0ee41dd80e1058a00240ac841b002e0422007c1ed01f610cc280858d0a8214ac233852105ee027429d400780ba003401880fb000614d42a08007013e07142d885210a9201cc04e853e800f00340b6800f0006002c2a085350b8214042c685490c22142c23a80fb0d3600f4006816d041606140e68521016e02fc02380070a9d003e12585b2801b01740088103001a0d2c01880030a6a1504298800b0a561704280858d0b4e0bdc12e863f07ca032c1dc83bb034200240fd800e80230174018800d0b6202841f3840d000614d42a08531001614a42e085010a0e163423884e905ee)) (q (ReplayFast.packedGroup 3 0x32c04485890106148403b8192801b0d2412585f280130014001848f0001001600180010aa603d42a48393000a19c401e8009011a1502004c003002607243388215014e016c0618565055e17f4095813102b2028a002c007001615042a48531000a14a40d880f50cae141c27484710a0216342708553072600042fc808d0c2214fc2dd808304ce148402380410012039c2a740098006003c058822501ee041a003c001012a000a002c0010006076c2a98549072603d40028541011a00f40b785b6800b0004001800500120202002c34f02aa17ca000c007000a05cc00b80e10aa603d4295811f0a5213bc280858d0006) (q (ReplayFast.packedGroup 1 0xe840028671007a0232002c0090a5214c40d88007001603d42a983a1085e13fc2b48541000a0d54000808d0b760974006854f01d6108c1a5863f06c6) (ReplayFast.packedGroup 0 0x201bc001400180ba000c07a85530002001c2a080090a52)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2157809 : (runProg 5 (evenMask 217) (s2157809,get4 s2157809 0) p2157809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h37 h41 h45 h46 h81 h112 h122 h123 h127 h173
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := negOk (f:=f) (i:=173) (fun eq => h173 ((endpointIff z 44 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u47 := (R (R (R u45 (R (R (R Z2298 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u61 := (R (R (R u45 (R (R (R Z2301 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u45 Z3111 45) 57) 61)
  have u63 := (R u61 (R u57 (R u45 Z3117 45) 57) 61)
  have u53 := (R u61 (R u57 (R u45 Z3122 45) 57) 61)
  have u29 := (R u61 (R u57 (R u45 Z3124 45) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u93 := (R (R (R Z4089 u29 29) u63 63) u127 127)
  have u48 := (R (R (R Z4146 u63 63) u112 112) u127 127)
  have u117 := (R (R (R Z4161 u53 53) u63 63) u127 127)
  have u126 := (R (R (R Z4167 u62 62) u63 63) u127 127)
  have u43 := (R u48 (R u47 (R u45 Z2383 45) 47) 48)
  have u39 := (R u48 (R u47 (R u45 Z2384 45) 47) 48)
  have u15 := (R u48 (R u47 (R u45 Z2386 45) 47) 48)
  have u107 := (R (R (R Z4131 u43 43) u63 63) u127 127)
  have good : Claims4 f s2157809 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1505 u29 29) u62 62),(R u117 Z2833 117),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z555,Z1736,Z3376,Z555⟩,⟨Z973,Z2161,Z3859,Z973⟩,⟨(R (R Z1293 u25 25) u58 58),Z2647,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z279 70),Z1539,Z2907,(R u70 Z279 70)⟩,⟨(R u70 Z670 70),Z1820,Z3514,(R u70 Z670 70)⟩,⟨(R u6 Z1071 6),Z2239,(R (R Z4031 u63 63) u127 127),(R u6 Z1071 6)⟩,⟨Z1376,Z2665,Z1376,Z1376⟩⟩,⟨⟨Z425,Z1623,(R (R Z3100 u122 122) u123 123),Z425⟩,⟨(R (R Z760 u8 8) u15 15),(R u70 Z1940 70),Z3654,(R (R Z760 u8 8) u15 15)⟩,⟨(R u7 Z1118 7),(R u126 Z2374 126),(R (R Z4122 u63 63) u127 127),(R u7 Z1118 7)⟩,⟨Z1392,Z2689,Z1392,Z1392⟩⟩,⟨⟨Z474,Z1696,(R u126 Z3305 126),Z474⟩,⟨(R (R Z892 u66 66) u81 81),(R u48 Z2028 48),Z3776,(R (R Z892 u66 66) u81 81)⟩,⟨(R Z1184 u8 8),Z2586,(R Z1184 u8 8),(R Z1184 u8 8)⟩,⟨Z1416,Z2766,Z1416,Z1416⟩⟩⟩,⟨⟨⟨Z161,(R u93 Z1512 93),(R u117 Z2844 117),Z161⟩,⟨Z576,Z1746,Z3385,Z576⟩,⟨Z981,(R Z2168 u122 122),Z3863,Z981⟩,⟨(R Z1320 u122 122),Z2651,(R Z1320 u122 122),(R Z1320 u122 122)⟩⟩,⟨⟨(R u71 Z312 71),Z1565,(R u121 Z2943 121),(R u71 Z312 71)⟩,⟨(R u70 Z677 70),Z1828,Z3564,(R u70 Z677 70)⟩,⟨(R u70 Z1086 70),Z2243,(R (R Z4047 u63 63) u127 127),(R u70 Z1086 70)⟩,⟨Z1380,Z2675,Z1380,Z1380⟩⟩,⟨⟨Z437,Z1636,(R u126 Z3200 126),Z437⟩,⟨(R (R Z789 u72 72) u112 112),(R u70 Z1947 70),Z3708,(R (R Z789 u72 72) u112 112)⟩,⟨(R u71 Z1139 71),(R u121 Z2516 121),(R (R Z4152 u63 63) u127 127),(R u71 Z1139 71)⟩,⟨Z1402,Z2695,Z1402,Z1402⟩⟩,⟨⟨(R u107 Z504 107),Z1705,Z3319,(R u107 Z504 107)⟩,⟨Z905,(R u121 (R u107 Z2093 107) 121),Z3789,Z905⟩,⟨(R Z1212 u72 72),(R Z2592 u122 122),(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨Z1420,(R u126 (R u117 Z2784 117) 126),Z1420,Z1420⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1518,Z2880,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u93 Z612 93),(R u107 Z1777 107),Z3424,(R u93 Z612 93)⟩,⟨Z998,(R (R u107 Z2220 107) u123 123),Z3875,Z998⟩,⟨(R (R Z1345 u25 25) u59 59),Z2657,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1585 u127 127),(R (R Z3074 u58 58) u59 59),(R u65 Z396 65)⟩,⟨(R u71 Z717 71),Z1851,Z3598,(R u71 Z717 71)⟩,⟨(R u70 Z1095 70),(R u107 Z2257 107),(R (R Z4076 u63 63) u127 127),(R u70 Z1095 70)⟩,⟨Z1384,Z2681,Z1384,Z1384⟩⟩,⟨⟨Z454,(R u65 Z1670 65),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z454⟩,⟨Z856,Z1952,Z3715,Z856⟩,⟨(R u71 Z1153 71),(R u121 Z2528 121),Z4162,(R u71 Z1153 71)⟩,⟨Z1406,(R u117 Z2733 117),Z1406,Z1406⟩⟩,⟨⟨(R u107 Z516 107),Z1721,Z3335,(R u107 Z516 107)⟩,⟨Z916,(R u121 (R u107 Z2106 107) 121),Z3824,Z916⟩,⟨(R u121 Z1252 121),(R (R Z2616 u49 49) u59 59),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1426,Z2791,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u126 Z1523 126),Z2889,(R u6 Z263 6)⟩,⟨(R u6 Z650 6),(R Z1795 u67 67),Z3508,(R u6 Z650 6)⟩,⟨(R u117 (R u93 Z1039 93) 117),(R u48 Z2234 48),Z4019,(R u117 (R u93 Z1039 93) 117)⟩,⟨(R Z1372 u123 123),Z2661,(R Z1372 u123 123),(R Z1372 u123 123)⟩⟩,⟨⟨(R u65 Z408 65),Z1610,Z3095,(R u65 Z408 65)⟩,⟨Z751,(R u6 Z1921 6),Z3620,Z751⟩,⟨(R u70 Z1102 70),Z2264,Z4106,(R u70 Z1102 70)⟩,⟨Z1388,Z2685,Z1388,Z1388⟩⟩,⟨⟨Z463,(R u65 Z1679 65),(R u48 Z3283 48),Z463⟩,⟨Z882,(R u71 Z2000 71),Z3761,Z882⟩,⟨Z1172,(R (R Z2563 u49 49) u58 58),Z1172,Z1172⟩,⟨Z1411,(R (R u117 Z2750 117) u125 125),Z1411,Z1411⟩⟩,⟨⟨Z550,Z1727,Z3353,Z550⟩,⟨(R (R Z947 u67 67) u81 81),(R (R Z2139 u41 41) u46 46),Z3829,(R (R Z947 u67 67) u81 81)⟩,⟨Z1269,(R Z2641 u123 123),Z1269,Z1269⟩,⟨(R (R u93 Z1479 93) u125 125),(R u126 Z2796 126),(R (R u93 Z1479 93) u125 125),(R (R u93 Z1479 93) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1506 u29 29) u62 62),(R u117 Z2835 117),(R u65 Z32 65)⟩,⟨Z561,(R Z1741 u66 66),Z3380,Z561⟩,⟨Z975,(R Z2164 u122 122),Z3860,Z975⟩,⟨(R Z1317 u122 122),Z2648,(R Z1317 u122 122),(R Z1317 u122 122)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u93 Z1561 93),Z2910,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z673 70),Z1823,Z3515,(R u70 Z673 70)⟩,⟨(R u6 Z1073 6),(R u48 Z2240 48),Z4033,(R u6 Z1073 6)⟩,⟨Z1377,Z2666,Z1377,Z1377⟩⟩,⟨⟨Z431,Z1624,(R (R Z3101 u122 122) u123 123),Z431⟩,⟨Z771,(R u70 Z1941 70),Z3656,Z771⟩,⟨(R u7 Z1120 7),(R (R Z2377 u109 109) u112 112),Z4147,(R u7 Z1120 7)⟩,⟨Z1393,Z2690,Z1393,Z1393⟩⟩,⟨⟨Z477,Z1698,(R (R Z3315 u112 112) u127 127),Z477⟩,⟨(R (R Z894 u66 66) u81 81),(R (R Z2034 u8 8) u39 39),Z3780,(R (R Z894 u66 66) u81 81)⟩,⟨Z1200,(R Z2588 u122 122),Z1200,Z1200⟩,⟨Z1417,(R (R Z2777 u53 53) u62 62),Z1417,Z1417⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u126 (R u93 Z1514 93) 126),(R u117 Z2845 117),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z577,Z1749,Z3386,Z577⟩,⟨Z982,(R Z2169 u122 122),Z3864,Z982⟩,⟨(R Z1321 u122 122),Z2652,(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 Z313 71),Z1566,(R u121 Z2944 121),(R u71 Z313 71)⟩,⟨(R u70 Z679 70),Z1847,Z3569,(R u70 Z679 70)⟩,⟨(R u70 Z1089 70),(R u107 Z2251 107),(R (R Z4062 u63 63) u127 127),(R u70 Z1089 70)⟩,⟨Z1381,Z2677,Z1381,Z1381⟩⟩,⟨⟨Z440,Z1637,(R u126 Z3204 126),Z440⟩,⟨Z845,(R u70 Z1949 70),Z3710,Z845⟩,⟨(R u71 Z1142 71),(R u121 (R u117 Z2519 117) 121),Z4154,(R u71 Z1142 71)⟩,⟨Z1403,Z2696,Z1403,Z1403⟩⟩,⟨⟨(R u107 Z507 107),Z1707,Z3320,(R u107 Z507 107)⟩,⟨Z907,(R u121 Z2098 121),Z3811,Z907⟩,⟨(R Z1213 u72 72),(R Z2593 u122 122),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨Z1421,(R u126 (R u117 Z2787 117) 126),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1519,Z2881,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u93 Z618 93),(R u107 Z1780 107),Z3437,(R u93 Z618 93)⟩,⟨Z1000,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3881,Z1000⟩,⟨(R (R Z1346 u25 25) u59 59),Z2658,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z399 65),Z1587,(R (R Z3075 u58 58) u59 59),(R u65 Z399 65)⟩,⟨(R u71 Z723 71),(R (R Z1900 u69 69) u109 109),Z3602,(R u71 Z723 71)⟩,⟨(R u70 Z1097 70),(R u107 Z2258 107),Z4099,(R u70 Z1097 70)⟩,⟨Z1385,Z2682,Z1385,Z1385⟩⟩,⟨⟨Z457,(R u65 Z1673 65),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z457⟩,⟨Z858,(R u71 Z1988 71),Z3756,Z858⟩,⟨(R u71 Z1155 71),(R u121 (R u117 Z2531 117) 121),(R (R Z4164 u63 63) u127 127),(R u71 Z1155 71)⟩,⟨Z1407,(R u117 Z2745 117),Z1407,Z1407⟩⟩,⟨⟨(R Z521 u67 67),Z1722,Z3337,(R Z521 u67 67)⟩,⟨Z929,Z2117,Z3825,Z929⟩,⟨(R u121 (R u93 Z1255 93) 121),(R (R Z2618 u49 49) u59 59),(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,⟨(R (R u93 Z1476 93) u125 125),Z2792,(R (R u93 Z1476 93) u125 125),(R (R u93 Z1476 93) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u126 Z1525 126),Z2890,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z661 70),Z1799,Z3509,(R u70 Z661 70)⟩,⟨(R u117 (R u93 Z1045 93) 117),(R u48 Z2235 48),Z4020,(R u117 (R u93 Z1045 93) 117)⟩,⟨(R Z1373 u123 123),Z2662,(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨Z417,Z1612,Z3096,Z417⟩,⟨(R u48 Z752 48),(R u6 Z1924 6),Z3635,(R u48 Z752 48)⟩,⟨(R u70 Z1103 70),Z2265,Z4109,(R u70 Z1103 70)⟩,⟨Z1389,Z2686,Z1389,Z1389⟩⟩,⟨⟨Z466,(R u65 Z1682 65),(R u48 Z3284 48),Z466⟩,⟨Z884,(R u71 Z2003 71),Z3762,Z884⟩,⟨Z1174,(R Z2564 u49 49),Z1174,Z1174⟩,⟨Z1412,(R (R u117 Z2751 117) u125 125),Z1412,Z1412⟩⟩,⟨⟨Z551,Z1730,Z3372,Z551⟩,⟨(R (R Z950 u67 67) u81 81),(R (R (R Z2140 u41 41) u46 46) u58 58),Z3830,(R (R Z950 u67 67) u81 81)⟩,⟨(R Z1290 u25 25),(R Z2642 u123 123),(R Z1290 u25 25),(R Z1290 u25 25)⟩,⟨Z1481,(R u126 Z2797 126),Z1481,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R u93 Z1508 93),(R u117 Z2836 117),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨Z574,(R Z1742 u66 66),Z3382,Z574⟩,⟨Z976,(R Z2166 u122 122),Z3861,Z976⟩,⟨(R Z1318 u122 122),Z2649,(R Z1318 u122 122),(R Z1318 u122 122)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15) u39 39),(R u93 Z1562 93),Z2911,(R (R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15) u39 39)⟩,⟨(R u70 Z674 70),Z1824,Z3546,(R u70 Z674 70)⟩,⟨(R u6 Z1074 6),(R u48 Z2241 48),Z4035,(R u6 Z1074 6)⟩,⟨Z1378,Z2667,Z1378,Z1378⟩⟩,⟨⟨Z433,Z1634,(R (R Z3102 u122 122) u123 123),Z433⟩,⟨Z777,(R u70 Z1944 70),Z3660,Z777⟩,⟨(R u7 Z1127 7),(R u48 (R u47 Z2444 47) 48),Z4149,(R u7 Z1127 7)⟩,⟨Z1394,Z2691,Z1394,Z1394⟩⟩,⟨⟨(R (R (R Z496 u3 3) u15 15) u43 43),Z1699,Z3317,(R (R (R Z496 u3 3) u15 15) u43 43)⟩,⟨Z898,(R (R Z2059 u72 72) u112 112),Z3783,Z898⟩,⟨Z1202,(R Z2589 u122 122),Z1202,Z1202⟩,⟨Z1418,(R u117 Z2780 117),Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u126 (R u93 Z1516 93) 126),Z2859,(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z578,(R u107 Z1774 107),Z3388,Z578⟩,⟨Z988,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3866,Z988⟩,⟨Z1322,Z2653,Z1322,Z1322⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u93 Z1571 93),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z682,Z1849,Z3570,Z682⟩,⟨(R u70 Z1091 70),(R u107 Z2252 107),Z4064,(R u70 Z1091 70)⟩,⟨Z1382,Z2678,Z1382,Z1382⟩⟩,⟨⟨Z450,Z1640,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z450⟩,⟨Z849,(R u70 Z1950 70),Z3712,Z849⟩,⟨(R u71 Z1146 71),(R u121 Z2522 121),Z4155,(R u71 Z1146 71)⟩,⟨Z1404,Z2698,Z1404,Z1404⟩⟩,⟨⟨(R u107 Z510 107),Z1710,Z3321,(R u107 Z510 107)⟩,⟨Z911,(R u121 Z2100 121),Z3817,Z911⟩,⟨(R u121 Z1246 121),Z2594,(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨Z1423,(R u126 (R u117 Z2788 117) 126),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u126 Z1520 126),Z2884,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R (R Z628 u69 69) u109 109),(R u107 Z1786 107),Z3439,(R (R Z628 u69 69) u109 109)⟩,⟨Z1001,(R (R (R u107 Z2222 107) u111 111) u123 123),Z4015,Z1001⟩,⟨Z1350,Z2659,Z1350,Z1350⟩⟩,⟨⟨(R u65 Z403 65),Z1589,(R (R Z3076 u58 58) u59 59),(R u65 Z403 65)⟩,⟨(R u71 Z726 71),Z1905,Z3613,(R u71 Z726 71)⟩,⟨(R u70 Z1099 70),(R u107 Z2259 107),(R (R Z4101 u63 63) u127 127),(R u70 Z1099 70)⟩,⟨Z1386,Z2683,Z1386,Z1386⟩⟩,⟨⟨Z459,(R u65 Z1675 65),Z3264,Z459⟩,⟨Z860,(R u71 Z1994 71),Z3759,Z860⟩,⟨(R u71 Z1156 71),Z2541,(R (R Z4166 u63 63) u127 127),(R u71 Z1156 71)⟩,⟨Z1408,(R (R u117 Z2747 117) u125 125),Z1408,Z1408⟩⟩,⟨⟨Z527,Z1724,Z3339,Z527⟩,⟨Z933,Z2132,Z3827,Z933⟩,⟨(R u121 Z1258 121),(R Z2619 u59 59),(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨(R (R u93 Z1477 93) u125 125),(R u126 Z2793 126),(R (R u93 Z1477 93) u125 125),(R (R u93 Z1477 93) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u126 Z1526 126),Z2902,(R u70 Z277 70)⟩,⟨(R u70 Z664 70),Z1803,Z3510,(R u70 Z664 70)⟩,⟨Z1057,(R u48 Z2236 48),Z4021,Z1057⟩,⟨(R Z1374 u123 123),Z2663,(R Z1374 u123 123),(R Z1374 u123 123)⟩⟩,⟨⟨Z421,Z1613,Z3097,Z421⟩,⟨(R u48 Z755 48),(R u70 Z1935 70),Z3652,(R u48 Z755 48)⟩,⟨Z1105,Z2269,Z4110,Z1105⟩,⟨Z1390,Z2687,Z1390,Z1390⟩⟩,⟨⟨(R Z468 u66 66),Z1693,(R u126 Z3301 126),(R Z468 u66 66)⟩,⟨Z886,Z2011,Z3763,Z886⟩,⟨Z1178,(R (R Z2565 u49 49) u58 58),Z1178,Z1178⟩,⟨Z1413,Z2753,Z1413,Z1413⟩⟩,⟨⟨Z552,Z1731,Z3373,Z552⟩,⟨Z951,Z2150,Z3854,Z951⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2644 u123 123),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨Z1492,Z2813,Z1492,Z1492⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u126 (R u93 Z1511 93) 126),Z2838,Z141⟩,⟨Z575,(R Z1744 u66 66),Z3384,Z575⟩,⟨Z977,(R Z2167 u122 122),Z3862,Z977⟩,⟨(R Z1319 u122 122),Z2650,(R Z1319 u122 122),(R Z1319 u122 122)⟩⟩,⟨⟨(R u71 Z311 71),(R u93 Z1563 93),(R u121 Z2942 121),(R u71 Z311 71)⟩,⟨(R u70 Z676 70),Z1825,Z3550,(R u70 Z676 70)⟩,⟨(R u6 Z1077 6),(R u48 Z2242 48),Z4045,(R u6 Z1077 6)⟩,⟨Z1379,Z2674,Z1379,Z1379⟩⟩,⟨⟨Z434,Z1635,(R u126 Z3198 126),Z434⟩,⟨(R (R Z787 u72 72) u112 112),(R u70 Z1946 70),Z3689,(R (R Z787 u72 72) u112 112)⟩,⟨(R u7 Z1129 7),(R u48 (R Z2461 u46 46) 48),Z4150,(R u7 Z1129 7)⟩,⟨Z1395,Z2693,Z1395,Z1395⟩⟩,⟨⟨Z503,Z1701,Z3318,Z503⟩,⟨Z902,(R (R Z2061 u72 72) u112 112),Z3784,Z902⟩,⟨(R Z1210 u72 72),(R Z2591 u122 122),(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨Z1419,(R u126 (R u117 Z2781 117) 126),Z1419,Z1419⟩⟩⟩,⟨⟨⟨Z187,(R u126 (R u93 Z1517 93) 126),Z2862,Z187⟩,⟨Z579,Z1775,Z3390,Z579⟩,⟨Z997,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3868,Z997⟩,⟨(R (R Z1344 u25 25) u59 59),Z2655,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u1 Z370 1),(R u93 Z1572 93),(R (R Z3073 u58 58) u59 59),(R u1 Z370 1)⟩,⟨(R u71 Z714 71),Z1850,Z3572,(R u71 Z714 71)⟩,⟨(R u70 Z1093 70),(R u107 Z2253 107),Z4074,(R u70 Z1093 70)⟩,⟨Z1383,Z2680,Z1383,Z1383⟩⟩,⟨⟨Z451,(R u1 Z1644 1),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z451⟩,⟨Z854,(R u70 Z1951 70),Z3713,Z854⟩,⟨(R u71 Z1150 71),(R u121 (R u117 Z2525 117) 121),(R (R Z4157 u63 63) u127 127),(R u71 Z1150 71)⟩,⟨Z1405,Z2699,Z1405,Z1405⟩⟩,⟨⟨(R u107 Z513 107),(R Z1715 u2 2),Z3328,(R u107 Z513 107)⟩,⟨Z913,(R u121 (R u107 Z2104 107) 121),Z3823,Z913⟩,⟨(R u121 (R u93 Z1249 93) 121),(R (R Z2615 u49 49) u59 59),(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,⟨Z1425,(R u126 Z2790 126),Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u126 Z1522 126),Z2885,(R u6 Z261 6)⟩,⟨Z633,(R u107 Z1789 107),Z3472,Z633⟩,⟨Z1003,Z2223,Z4017,Z1003⟩,⟨(R Z1371 u123 123),Z2660,(R Z1371 u123 123),(R Z1371 u123 123)⟩⟩,⟨⟨(R u65 Z405 65),Z1609,(R Z3078 u58 58),(R u65 Z405 65)⟩,⟨(R u71 Z729 71),(R u6 Z1918 6),Z3619,(R u71 Z729 71)⟩,⟨(R u70 Z1100 70),Z2263,Z4102,(R u70 Z1100 70)⟩,⟨Z1387,Z2684,Z1387,Z1387⟩⟩,⟨⟨Z460,(R u65 Z1676 65),(R u48 Z3281 48),Z460⟩,⟨Z863,(R u71 Z1997 71),Z3760,Z863⟩,⟨Z1168,(R (R Z2562 u49 49) u58 58),Z1168,Z1168⟩,⟨Z1410,(R (R u117 Z2748 117) u125 125),Z1410,Z1410⟩⟩,⟨⟨Z529,Z1725,Z3351,Z529⟩,⟨(R (R Z945 u67 67) u81 81),(R (R (R Z2138 u41 41) u46 46) u58 58),Z3828,(R (R Z945 u67 67) u81 81)⟩,⟨(R u121 (R u93 Z1261 93) 121),Z2639,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,⟨(R (R u93 Z1478 93) u125 125),(R u126 Z2794 126),(R (R u93 Z1478 93) u125 125),(R (R u93 Z1478 93) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1534,Z2906,(R u70 Z278 70)⟩,⟨(R u70 Z668 70),Z1806,Z3512,(R u70 Z668 70)⟩,⟨(R u6 Z1069 6),Z2237,Z4029,(R u6 Z1069 6)⟩,⟨Z1375,Z2664,Z1375,Z1375⟩⟩,⟨⟨Z424,Z1620,(R (R Z3099 u122 122) u123 123),Z424⟩,⟨(R u48 Z758 48),(R u70 Z1938 70),Z3653,(R u48 Z758 48)⟩,⟨(R u7 Z1116 7),(R u126 Z2372 126),(R (R Z4112 u63 63) u127 127),(R u7 Z1116 7)⟩,⟨Z1391,Z2688,Z1391,Z1391⟩⟩,⟨⟨(R Z469 u66 66),Z1695,(R u126 Z3303 126),(R Z469 u66 66)⟩,⟨Z889,(R u48 Z2025 48),Z3775,Z889⟩,⟨Z1181,Z2577,Z1181,Z1181⟩,⟨Z1415,Z2765,Z1415,Z1415⟩⟩,⟨⟨Z553,Z1733,Z3375,Z553⟩,⟨Z952,Z2156,Z3858,Z952⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2646 u123 123),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨Z1493,(R (R (R Z2830 u39 39) u53 53) u63 63),Z1493,Z1493⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2157809 ok2157809)
